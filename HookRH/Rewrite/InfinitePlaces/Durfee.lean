/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.InfinitePlaces.Hooks
import Mathlib.Algebra.BigOperators.Fin

/-!
# The Durfee decomposition of the hook product

Let `ν` be a diagram with `d + e` rows whose Durfee square has side `d`: `i < ν_i` exactly for the
rows `i < d`. Its boxes fall into three regions:

* the square `i, c < d`, with hook lengths `s_i + t_c + 1`, where `s_i = ν_i - i - 1` and
  `t_c = ν'_c - c - 1` are the Frobenius coordinates;
* the arm region `i < d ≤ c`, which is the diagram `μ_i = ν_i - d` (`armDiagram`) with the same hook
  lengths;
* the leg region `c < d ≤ i`, which read by columns is the diagram `ρ_c = ν'_c - d` (`legDiagram`),
  again with the same hook lengths.

So `H(ν) = ∏_{i, c < d} (s_i + t_c + 1) · H(μ) · H(ρ)` (`hookProd_eq_durfee`). With Frobenius's
identity for `μ` and `ρ` (whose shifted parts are `s` and `t`) this gives the hook formula in
Frobenius coordinates, and with the Cauchy determinant the Giambelli expression of `1 / H(ν)`.
-/

open Finset

namespace HookRH

variable {d e : ℕ} (ν : Fin (d + e) → ℕ)

/-- In an antitone diagram, the box `(i, c)` lies in the diagram exactly when `i` is less than the
length `ν'_c` of column `c`. -/
theorem lt_iff_lt_tr {N : ℕ} {ν : Fin N → ℕ} (hν : Antitone ν) (i : Fin N) (c : ℕ) :
    c < ν i ↔ (i : ℕ) < tr ν c := by
  constructor
  · intro h
    exact le_tr_of_lt hν h
  · intro h
    by_contra h'
    exact absurd (tr_le_of_le hν (not_lt.1 h')) (by omega)

/-- The Durfee square has side `d`: `i < ν_i` exactly for the rows `i < d`. -/
def IsDurfee : Prop := ∀ i : Fin (d + e), (i : ℕ) < d ↔ (i : ℕ) < ν i

variable {ν}

/-- The rows of the square reach past it: `d ≤ ν_i` for `i < d`. -/
theorem le_of_isDurfee (hν : Antitone ν) (hD : IsDurfee ν) (i : Fin d) :
    d ≤ ν (Fin.castAdd e i) := by
  have hlast : ∀ i : Fin d, (i : ℕ) < ν (Fin.castAdd e i) := fun i =>
    (hD _).1 (by rw [Fin.val_castAdd]; exact i.isLt)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact i.elim0
  have h := hlast ⟨d - 1, by omega⟩
  have hmono := hν (show Fin.castAdd e i ≤ Fin.castAdd e ⟨d - 1, by omega⟩ from by
    rw [Fin.le_iff_val_le_val]; simp; omega)
  simp only [Fin.castAdd_mk] at h hmono ⊢
  omega

/-- The rows below the square stay inside its columns: `ν_{d+r} ≤ d`. -/
theorem le_d_of_isDurfee (hν : Antitone ν) (hD : IsDurfee ν) (r : Fin e) :
    ν (Fin.natAdd d r) ≤ d := by
  have he : d < d + e := by have := r.isLt; omega
  have h0 : ¬ (d < ν ⟨d, he⟩) := fun h => by
    have := (hD ⟨d, he⟩).2 h
    simp at this
  have hmono := hν (show (⟨d, he⟩ : Fin (d + e)) ≤ Fin.natAdd d r from by
    rw [Fin.le_iff_val_le_val]; simp)
  omega

/-- Columns of the square are longer than `d`: `d ≤ ν'_c` for `c < d`. -/
theorem le_tr_of_isDurfee (hν : Antitone ν) (hD : IsDurfee ν) (c : Fin d) : d ≤ tr ν c := by
  have hd : d - 1 < d := by have := c.isLt; omega
  have h := (lt_iff_lt_tr hν (Fin.castAdd e ⟨d - 1, hd⟩) c).1
    (lt_of_lt_of_le c.isLt (le_of_isDurfee hν hD ⟨d - 1, hd⟩))
  have h_val : ((Fin.castAdd e ⟨d - 1, hd⟩ : Fin (d + e)) : ℕ) = d - 1 := rfl
  omega

/-- The arm diagram `μ_i = ν_i - d`, `i < d`. -/
def armDiagram (ν : Fin (d + e) → ℕ) : Fin d → ℕ := fun i => ν (Fin.castAdd e i) - d

/-- The leg diagram `ρ_c = ν'_c - d`, `c < d`. -/
def legDiagram (ν : Fin (d + e) → ℕ) : Fin d → ℕ := fun c => tr ν c - d

/-- `#{c < d | c < m} = m` for `m ≤ d`. -/
theorem card_filter_fin_lt {d m : ℕ} (h : m ≤ d) :
    #{c : Fin d | (c : ℕ) < m} = m := by
  have h_map : (univ.filter fun c : Fin d => (c : ℕ) < m).map Fin.valEmbedding = range m := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact hc
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← card_map Fin.valEmbedding, h_map, card_range]

/-- A product over `range m` as a product over `Fin d` with an indicator, for `m ≤ d`. -/
theorem prod_range_eq_prod_fin_ite {M : Type*} [CommMonoid M] (f : ℕ → M) {m d : ℕ} (h : m ≤ d) :
    ∏ c ∈ range m, f c = ∏ c : Fin d, if (c : ℕ) < m then f c else 1 := by
  rw [Fin.prod_univ_eq_prod_range (fun c => if c < m then f c else 1) d, ← prod_filter]
  congr 1
  ext x
  simp only [mem_filter, mem_range]
  omega

/-- The columns of the arm diagram are those of `ν` beyond the square. -/
theorem tr_armDiagram (hν : Antitone ν) (hD : IsDurfee ν) (c : ℕ) :
    tr (armDiagram ν) c = tr ν (d + c) := by
  unfold tr armDiagram
  have h_map : (univ.filter fun i : Fin d => c < ν (Fin.castAdd e i) - d).map
      (Fin.castAddEmb e) = univ.filter fun i : Fin (d + e) => d + c < ν i := by
    ext i
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.castAddEmb_apply]
    constructor
    · rintro ⟨j, hj, rfl⟩; omega
    · intro hi
      -- A row longer than `d + c ≥ d` lies in the square.
      have hid : (i : ℕ) < d := by
        by_contra h
        have := le_d_of_isDurfee hν hD ⟨i - d, by omega⟩
        have h_eq : Fin.natAdd d (⟨i - d, by omega⟩ : Fin e) = i := by ext; simp; omega
        rw [h_eq] at this
        omega
      exact ⟨⟨i, hid⟩, by
        have h_eq : Fin.castAdd e (⟨i, hid⟩ : Fin d) = i := by ext; simp
        rw [h_eq]; omega, by ext; simp⟩
  rw [← h_map, card_map]

/-- In the arm region the hooks of `ν` are those of the arm diagram. -/
theorem hook_armDiagram (hν : Antitone ν) (hD : IsDurfee ν) (i : Fin d) (c : ℕ) :
    hook (armDiagram ν) i c = hook ν (Fin.castAdd e i) (d + c) := by
  have := le_of_isDurfee hν hD i
  simp only [hook, tr_armDiagram hν hD, armDiagram, Fin.val_castAdd]
  omega

/-- The rows of the leg diagram are the rows of `ν` below the square. -/
theorem tr_legDiagram (hν : Antitone ν) (hD : IsDurfee ν) (r : Fin e) :
    tr (legDiagram ν) r = ν (Fin.natAdd d r) := by
  unfold legDiagram
  have h_set : (univ.filter fun c : Fin d => (r : ℕ) < tr ν c - d) =
      univ.filter fun c : Fin d => (c : ℕ) < ν (Fin.natAdd d r) := by
    ext c
    simp only [mem_filter, mem_univ, true_and]
    have := (lt_iff_lt_tr hν (Fin.natAdd d r) c).symm
    simp only [Fin.val_natAdd] at this
    have := le_tr_of_isDurfee hν hD c
    omega
  show #{c : Fin d | (r : ℕ) < tr ν c - d} = _
  rw [h_set, card_filter_fin_lt (le_d_of_isDurfee hν hD r)]

/-- In the leg region the hooks of `ν` are those of the leg diagram. -/
theorem hook_legDiagram (hν : Antitone ν) (hD : IsDurfee ν) (c : Fin d) (r : Fin e)
    (hcr : (c : ℕ) < ν (Fin.natAdd d r)) :
    hook (legDiagram ν) c r = hook ν (Fin.natAdd d r) c := by
  have h_tr := (lt_iff_lt_tr hν (Fin.natAdd d r) c).1 hcr
  simp only [Fin.val_natAdd] at h_tr
  simp only [hook, tr_legDiagram hν hD, legDiagram, Fin.val_natAdd]
  omega

/-- **The Durfee decomposition, weighted.** For any function `g` of the hook lengths,
`∏_□ g(h(□))` is the product over the square, times the same product for the arm diagram and for
the leg diagram. -/
theorem hookProdWith_eq_durfee {M : Type*} [CommMonoid M] (g : ℕ → M) (hν : Antitone ν)
    (hD : IsDurfee ν) :
    hookProdWith g ν = (∏ i : Fin d, ∏ c : Fin d, g (hook ν (Fin.castAdd e i) c)) *
      hookProdWith g (armDiagram ν) * hookProdWith g (legDiagram ν) := by
  unfold hookProdWith
  rw [Fin.prod_univ_add]
  -- The rows of the square: the square part and the arm part.
  have h_top : ∏ i : Fin d, ∏ c ∈ range (ν (Fin.castAdd e i)), g (hook ν (Fin.castAdd e i) c) =
      (∏ i : Fin d, ∏ c : Fin d, g (hook ν (Fin.castAdd e i) c)) *
        ∏ i : Fin d, ∏ c ∈ range (armDiagram ν i), g (hook (armDiagram ν) i c) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have h_len : ν (Fin.castAdd e i) = d + armDiagram ν i := by
      have := le_of_isDurfee hν hD i
      simp only [armDiagram]; omega
    rw [h_len, prod_range_add,
      Fin.prod_univ_eq_prod_range (fun c => g (hook ν (Fin.castAdd e i) c)) d]
    congr 1
    exact prod_congr rfl fun c _ => by rw [hook_armDiagram hν hD i c]
  -- The rows below the square, read by columns, are the leg diagram.
  have h_bottom : ∏ r : Fin e, ∏ c ∈ range (ν (Fin.natAdd d r)), g (hook ν (Fin.natAdd d r) c) =
      ∏ c : Fin d, ∏ r ∈ range (legDiagram ν c), g (hook (legDiagram ν) c r) := by
    have h_rows (r : Fin e) : ∏ c ∈ range (ν (Fin.natAdd d r)), g (hook ν (Fin.natAdd d r) c) =
        ∏ c : Fin d, if (c : ℕ) < ν (Fin.natAdd d r) then g (hook ν (Fin.natAdd d r) c) else 1 :=
      prod_range_eq_prod_fin_ite _ (le_d_of_isDurfee hν hD r)
    have h_cols (c : Fin d) : ∏ r ∈ range (legDiagram ν c), g (hook (legDiagram ν) c r) =
        ∏ r : Fin e, if (r : ℕ) < legDiagram ν c then g (hook (legDiagram ν) c r) else 1 := by
      refine prod_range_eq_prod_fin_ite _ ?_
      have := tr_le ν c
      simp only [legDiagram]; omega
    simp only [h_rows, h_cols]
    rw [prod_comm]
    refine prod_congr rfl fun c _ => prod_congr rfl fun r _ => ?_
    have h_iff := lt_iff_lt_tr hν (Fin.natAdd d r) c
    simp only [Fin.val_natAdd] at h_iff
    have hd := le_tr_of_isDurfee hν hD c
    by_cases hcr : (c : ℕ) < ν (Fin.natAdd d r)
    · have hrl : (r : ℕ) < legDiagram ν c := by simp only [legDiagram]; omega
      rw [if_pos hcr, if_pos hrl, hook_legDiagram hν hD c r hcr]
    · have hrl : ¬ (r : ℕ) < legDiagram ν c := by simp only [legDiagram]; omega
      rw [if_neg hcr, if_neg hrl]
  rw [h_top, h_bottom, mul_assoc]

/-- **The Durfee decomposition.** `H(ν)` is the product of the hooks of the square, the hook
product of the arm diagram and the hook product of the leg diagram. -/
theorem hookProd_eq_durfee (hν : Antitone ν) (hD : IsDurfee ν) :
    hookProd ν = (∏ i : Fin d, ∏ c : Fin d, hook ν (Fin.castAdd e i) c) *
      hookProd (armDiagram ν) * hookProd (legDiagram ν) :=
  hookProdWith_eq_durfee id hν hD

end HookRH
