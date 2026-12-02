/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lib.GLn.SchurModule.Basic
import HookRH.Rewrite.InfinitePlaces.Fock.HookIdentity
import HookRH.Layers.Places.ColourSplit
/-!
# `FockHookStatement`: the hook numbers of the GRH formalisation are hook products

The GRH formalisation (`leanprover-community/riemann-hypothesis`, pinned at commit
`c5a6c91c7753bcd3e11563c6637b538ecf31b89c` in `lakefile.toml`) defines the hook number

  `New.hookNumber κ N = ⟨P_κ, P_κ⟩_F`,   `P_κ = ∏_τ ∏_{h < N_τ} Δ_{τ,h}^{κ_τ(h)}`,

the Fock (Fischer) norm over `ℤ` of a product of leading principal minors, one block of variables
per place `τ`. Here `κ_τ(h)` counts the columns of height `h` of a Young diagram with rows
`λ_τ(i) = Σ_{i<h<N_τ} κ_τ(h)` (`rowLen`). This file proves

* `hookNumber_eq_prod_hookProd`: `New.hookNumber κ N = ∏_τ H(λ_τ)`, the product over places of
  the hook products;
* `fockHookStatement`: the same in beta-number form, without division,
  `hookNumber κ N · ∏_τ ∏_{i<j} (β_i − β_j) = ∏_τ ∏_i β_i!`, `β_i = λ_τ(i) + N_τ − 1 − i`.

The mathematics is `HookRH.Fock.fischer_hwv_eq_hookProd` (one matrix, over `ℚ`, in `HookRH.Fock`).
This file is the bookkeeping that moves it to the GRH formalisation's object:

1. **Pairings** (`fockPairing_eq_fock`, `fock_cast`): `New.fockPairing ℤ` is the sum
   `Σ_α α! p_α q_α`, and over `ℚ` it is `HookRH.Fock.fischer`.
2. **One place** (`map_highestOne`, `fock_highestOne`): The variables `x_{ab}` (`a, b < N`)
   embed into the GRH formalisation's `x_{a,b}` (`b ∈ ℕ`) (`embCol`), and the one-place polynomial
   becomes the highest-weight vector `HookRH.Fock.hwv` of `rowLen κ N` (`hwv_rowLen`: columns counted by height
   on one side, by differences of rows on the other). The Fock pairing is invariant under the
   embedding (`HookRH.Fock.fischer_rename`).
3. **Places** (`highestPoly_eq`, `hookNumber_eq_prod_hookProd`): the block of place `τ` is the
   renamed one-place polynomial, and the Fock norm is multiplicative over places
   (`fock_prod_sum_monomial`, `HookRH.ColourSplit`). The beta-number form is
   `HookRH.frobenius`.

## Axioms

`#print axioms fockHookStatement` lists only the standard axioms `propext`, `Classical.choice`
and `Quot.sound` (`HookRH/Audit.lean`).
-/

open MvPolynomial Finset

namespace HookRH

/-! ## Step 0: the Fock pairings of the two libraries -/

/-- The GRH formalisation's Fock pairing is `fock` (`HookRH.ColourSplit`). -/
theorem fockPairing_eq_fock {σ : Type} (p q : MvPolynomial σ ℤ) :
    New.fockPairing ℤ p q = fock p q := by
  rw [New.fockPairing_eq_sum, fock]
  refine sum_congr rfl fun d _ => ?_
  rw [Finsupp.prod]
  ring

/-- Over `ℚ`, `fock` is `HookRH.Fock.fischer`. -/
theorem fock_cast {σ : Type} (p : MvPolynomial σ ℤ) :
    ((fock p p : ℤ) : ℚ)
      = HookRH.Fock.fischer (map (Int.castRingHom ℚ) p) (map (Int.castRingHom ℚ) p) := by
  classical
  rw [fock, HookRH.Fock.fischer, support_map_of_injective _ Int.cast_injective]
  push_cast
  refine sum_congr rfl fun d _ => ?_
  simp only [coeff_map, eq_intCast]
  ring

/-! ## Step 1: one colour -/

/-- The rows of the diagram with `κ h` columns of height `h < N`: `λ_i = Σ_{i<h<N} κ h`. -/
def rowLen (κ : ℕ → ℕ) (N : ℕ) (i : Fin N) : ℕ := ∑ h ∈ Ioo (i : ℕ) N, κ h

theorem rowLen_antitone (κ : ℕ → ℕ) (N : ℕ) : Antitone (rowLen κ N) := by
  intro i j hij
  refine sum_le_sum_of_subset fun x hx => ?_
  simp only [mem_Ioo] at hx ⊢
  have : (i : ℕ) ≤ j := hij
  omega

/-- The highest-weight polynomial of one place, in the GRH formalisation's conventions. -/
noncomputable def highestOne (N : ℕ) (κ : ℕ → ℕ) : New.MatrixPoly (Fin N) ℤ :=
  New.tableauPoly ℤ id (fun h _ ↦ Fin.castLE h.is_le' : New.Tableau (Fin N) N κ)

/-- The variables `x_{ab}` (`a, b < N`) among the GRH formalisation's `x_{a,b}` (`b ∈ ℕ`). -/
def embCol {N : ℕ} (v : Fin N × Fin N) : Fin N × ℕ := (v.1, v.2.val)

theorem embCol_injective {N : ℕ} : Function.Injective (embCol (N := N)) := by
  intro v w h
  simp only [embCol, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Fin.ext h.2)

theorem map_minor {N k : ℕ} (hk : k ≤ N) :
    map (Int.castRingHom ℚ) (New.minor ℤ (Fin.castLE hk : Fin k → Fin N))
      = rename embCol (HookRH.Fock.lmin (n := N) k) := by
  simp only [New.minor, HookRH.Fock.lmin, hk, ↓reduceDIte]
  rw [RingHom.map_det, AlgHom.map_det]
  congr 1
  ext a b
  simp [embCol]

theorem sum_Ioo_succ (f : ℕ → ℕ) {i N : ℕ} (h : i + 1 < N) :
    ∑ x ∈ Ioo i N, f x = f (i + 1) + ∑ x ∈ Ioo (i + 1) N, f x := by
  rw [show Ioo i N = insert (i + 1) (Ioo (i + 1) N) by ext x; simp; omega,
    sum_insert (by simp)]

/-- the highest-weight vector `HookRH.Fock.hwv` of the rows `rowLen κ N` is the product of the leading minors,
`κ h` of size `h`. -/
theorem hwv_rowLen (N : ℕ) (κ : ℕ → ℕ) :
    HookRH.Fock.hwv (rowLen κ N) = ∏ h : Fin N, HookRH.Fock.lmin (n := N) h ^ κ h := by
  cases N with
  | zero => simp only [HookRH.Fock.hwv, Fin.prod_univ_zero]
  | succ n =>
    rw [HookRH.Fock.hwv, Fin.prod_univ_castSucc, Fin.prod_univ_succ]
    have hlast : HookRH.Fock.colMult (rowLen κ (n + 1)) (Fin.last n) = 0 := by
      rw [HookRH.Fock.colMult, Fin.val_last, HookRH.Fock.ext0_of_lt (Nat.lt_succ_self n),
        HookRH.Fock.ext0_of_ge le_rfl, Nat.sub_zero]
      exact sum_eq_zero fun x hx => by simp only [mem_Ioo] at hx; omega
    have h0 : HookRH.Fock.lmin (n := n + 1) ((0 : Fin (n + 1)) : ℕ) = 1 := by
      rw [Fin.val_zero]
      simp [HookRH.Fock.lmin, Matrix.det_isEmpty]
    rw [hlast, pow_zero, mul_one, h0, one_pow, one_mul]
    refine prod_congr rfl fun i _ => ?_
    have hi := i.isLt
    rw [HookRH.Fock.colMult, Fin.val_castSucc, HookRH.Fock.ext0_of_lt (by omega),
      HookRH.Fock.ext0_of_lt (by omega)]
    simp only [rowLen, Fin.val_succ]
    rw [sum_Ioo_succ _ (by omega : (i : ℕ) + 1 < n + 1)]
    congr 1
    omega

theorem map_highestOne (N : ℕ) (κ : ℕ → ℕ) :
    map (Int.castRingHom ℚ) (highestOne N κ) = rename embCol (HookRH.Fock.hwv (rowLen κ N)) := by
  rw [hwv_rowLen, map_prod, highestOne, New.tableauPoly, map_prod]
  refine prod_congr rfl fun h _ => ?_
  rw [prod_const, card_univ, Fintype.card_fin, map_pow, map_pow, Function.id_comp,
    map_minor]

/-- **One place**: the Fock norm of the highest-weight polynomial is the hook product. -/
theorem fock_highestOne (N : ℕ) (κ : ℕ → ℕ) :
    fock (highestOne N κ) (highestOne N κ) = (HookRH.hookProd (rowLen κ N) : ℤ) := by
  have h := fock_cast (highestOne N κ)
  rw [map_highestOne, HookRH.Fock.fischer_rename embCol_injective,
    HookRH.Fock.fischer_hwv_eq_hookProd N _ (rowLen_antitone κ N)] at h
  exact_mod_cast h

/-! ## Step 2: the colours -/

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ]

theorem minor_comp {m m' : Type} (e : m → m') {h : ℕ} (I : Fin h → m) :
    New.minor ℤ (e ∘ I) = rename (Prod.map e id) (New.minor ℤ I) := by
  rw [New.minor, New.minor, AlgHom.map_det]
  congr 1
  ext a b
  simp

omit [DecidableEq Φ] in
/-- The block of place `τ` of `New.highestPoly` is the renamed one-place polynomial. -/
theorem highestPoly_eq (κ : Φ → ℕ → ℕ) (N : Φ → ℕ) :
    New.highestPoly ℤ κ N
      = ∏ τ, rename (Prod.map (Sigma.mk τ) id) (highestOne (N τ) (κ τ)) := by
  rw [New.highestPoly]
  refine prod_congr rfl fun τ _ => ?_
  rw [highestOne, New.tableauPoly, New.tableauPoly, map_prod]
  refine prod_congr rfl fun h _ => ?_
  rw [map_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [Function.id_comp, minor_comp]

theorem rename_eq_sum {σ τ : Type} (f : σ → τ) (p : MvPolynomial σ ℤ) :
    rename f p = ∑ d ∈ p.support, monomial (Finsupp.mapDomain f d) (p.coeff d) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  exact sum_congr rfl fun d _ => rename_monomial f d (p.coeff d)

theorem fockWeight_mapDomain {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (d : σ →₀ ℕ) : fockWeight (Finsupp.mapDomain f d) = fockWeight d := by
  classical
  rw [fockWeight, fockWeight, Finsupp.mapDomain_support_of_injective hf,
    prod_image fun a _ b _ h => hf h]
  exact prod_congr rfl fun v _ => by rw [Finsupp.mapDomain_apply_of_injective hf]

omit [Fintype Φ] [DecidableEq Φ] in
theorem mk_injective (N : Φ → ℕ) (τ : Φ) :
    Function.Injective (Prod.map (Sigma.mk (β := fun τ => Fin (N τ)) τ) (id : ℕ → ℕ)) :=
  Function.Injective.prodMap sigma_mk_injective Function.injective_id

/-- **The hook numbers of the GRH formalisation are products of hook products.** -/
theorem hookNumber_eq_prod_hookProd (κ : Φ → ℕ → ℕ) (N : Φ → ℕ) :
    New.hookNumber κ N = ∏ τ, (HookRH.hookProd (rowLen (κ τ) (N τ)) : ℤ) := by
  classical
  rw [New.hookNumber, fockPairing_eq_fock, highestPoly_eq]
  simp_rw [rename_eq_sum]
  rw [fock_prod_sum_monomial (fun τ => (highestOne (N τ) (κ τ)).support)
    (fun τ d => Finsupp.mapDomain (Prod.map (Sigma.mk τ) id) d)
    (fun τ d => (highestOne (N τ) (κ τ)).coeff d) (fun v => v.1.1) ?_ ?_]
  · refine prod_congr rfl fun τ _ => ?_
    rw [← fock_highestOne, fock_self_eq_sum _ _ subset_rfl]
    refine sum_congr rfl fun d _ => ?_
    rw [fockWeight_mapDomain (mk_injective N τ)]
  · intro τ d v hv
    obtain ⟨w, _, rfl⟩ := mem_image.mp (Finsupp.mapDomain_support hv)
    rfl
  · intro τ
    exact (Finsupp.mapDomain_injective (mk_injective N τ)).injOn

/-! ## Step 3: the beta-number form -/

/-- `∏_{i<j} (β_i − β_j)` for the beta-numbers `β_i = λ_i + N − 1 − i`, written as
`HookRH.frobenius` writes it. -/
def betaVand (κ : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∏ i : Fin N, ∏ j ∈ Ioi i, (rowLen κ N i - rowLen κ N j + (j - i))

/-- `∏_i β_i!`. -/
def betaFact (κ : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∏ i : Fin N, (rowLen κ N i + (N - 1 - i)).factorial

/-- **The Fock half of the hook identity**, for every family of diagrams: the hook number times the
Vandermonde product of the beta-numbers is the product of their factorials. -/
def FockHookStatement : Prop :=
  ∀ (Φ : Type) [Fintype Φ] [DecidableEq Φ] (κ : Φ → ℕ → ℕ) (N : Φ → ℕ),
    New.hookNumber κ N * ((∏ τ, betaVand (κ τ) (N τ) : ℕ) : ℤ)
      = ((∏ τ, betaFact (κ τ) (N τ) : ℕ) : ℤ)

/-- **`FockHookStatement` holds.** -/
theorem fockHookStatement : FockHookStatement := by
  intro Φ _ _ κ N
  rw [hookNumber_eq_prod_hookProd, ← Nat.cast_prod, ← Nat.cast_mul, ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun τ _ => HookRH.frobenius _ (rowLen_antitone (κ τ) (N τ))

end HookRH
