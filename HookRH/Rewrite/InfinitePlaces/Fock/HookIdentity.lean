/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.InfinitePlaces.Fock.CayleyConst
import HookRH.Rewrite.InfinitePlaces.Hooks
/-!
# The Fock hook identity

For the generic `n × n` matrix `X` and a partition `ν` with at most `n` rows, the highest-weight
vector `v_ν = ∏_i Δ_{i+1}^{ν_i − ν_{i+1}}` (`HookRH.Fock.hwv`) is the product of the leading minors of
`X`, one for each column of `ν`, of the height of that column. Its Fock norm is the hook product:

  `‖v_ν‖²_Fock = H(ν) = ∏_{□ ∈ ν} h(□)`   (`fischer_hwv_eq_hookProd`),


## The induction

On `n`, then on the length `ν_{n−1}` of the last row.

* **An empty last row** (`ν_{n} = 0` on `n + 1` rows): `v_ν` only involves the top-left `n × n`
  block, so it is the renaming of the `n × n` highest-weight vector (`hwv_of_last_eq_zero`), and
  the Fock pairing is invariant under injective renaming (`fischer_rename`). The hook product does
  not see the empty row (`hookProd_of_last_eq_zero`).
* **A full first column** (`ν = μ + 1`): `v_ν = v_μ · det X` (`hwv_add_one`), and the column step
  `‖v_μ · det X‖² = ∏_i (μ_i + n − i) · ‖v_μ‖²` (`HookRH.Fock.fischer_hwv_mul_det_eq`). The hook
  product changes by the same factor: the new boxes `(i, 0)` have hooks `μ_i + n − i` and the old
  boxes keep theirs (`hookProd_add_one`).

The column step uses `HookRH.Fock.hwv_unique` (uniqueness of highest-weight vectors, by
Gaussian elimination). Everything is proved, with the standard axioms only.

## Main results

* `fischer_rename`: the Fock pairing is invariant under injective renaming of the variables.
* `hookProd_of_last_eq_zero`, `hookProd_add_one`: the two recursions of the hook product.
* `fischer_hwv_eq_hookProd`: **the Fock hook identity `‖v_ν‖² = H(ν)`.**
-/

open MvPolynomial Finset

namespace HookRH.Fock

/-! ## The Fock pairing is invariant under injective renaming -/

theorem fischer_rename {σ τ : Type*} {f : σ → τ} (hf : Function.Injective f)
    (p q : MvPolynomial σ ℚ) : fischer (rename f p) (rename f q) = fischer p q := by
  classical
  unfold fischer
  rw [support_rename_of_injective hf, sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  refine sum_congr rfl fun d _ => ?_
  have hfac : (∏ v ∈ (Finsupp.mapDomain f d).support, (Finsupp.mapDomain f d v).factorial : ℕ)
      = ∏ v ∈ d.support, (d v).factorial := by
    rw [Finsupp.mapDomain_support_of_injective hf, prod_image (fun a _ b _ h => hf h)]
    exact prod_congr rfl fun v _ => congrArg Nat.factorial (Finsupp.mapDomain_apply_of_injective hf d v)
  rw [coeff_rename_mapDomain f hf, coeff_rename_mapDomain f hf, hfac]

/-! ## An empty last row -/

variable {n : ℕ}

theorem ext0_of_lt {μ : Fin n → ℕ} {j : ℕ} (h : j < n) : ext0 μ j = μ ⟨j, h⟩ := by
  simp [ext0, h]

theorem ext0_of_ge {μ : Fin n → ℕ} {j : ℕ} (h : n ≤ j) : ext0 μ j = 0 := by
  simp [ext0, not_lt.mpr h]

/-- The embedding of the `n × n` variables into the `(n + 1) × (n + 1)` ones. -/
def embVar (v : Fin n × Fin n) : Fin (n + 1) × Fin (n + 1) := (Fin.castSucc v.1, Fin.castSucc v.2)

theorem embVar_injective : Function.Injective (embVar (n := n)) := by
  intro v w h
  simp only [embVar, Prod.mk.injEq] at h
  exact Prod.ext (Fin.castSucc_injective _ h.1) (Fin.castSucc_injective _ h.2)

theorem rename_lmin {k : ℕ} (hk : k ≤ n) :
    rename embVar (lmin (n := n) k) = lmin (n := n + 1) k := by
  have hk' : k ≤ n + 1 := hk.trans (Nat.le_succ n)
  simp only [lmin, hk, hk', ↓reduceDIte]
  rw [AlgHom.map_det]
  congr 1
  ext s t
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, rename_X, embVar]
  congr 1

theorem ext0_castSucc {ν : Fin (n + 1) → ℕ} (hν : ν (Fin.last n) = 0) (j : ℕ) :
    ext0 (fun i : Fin n => ν i.castSucc) j = ext0 ν j := by
  by_cases h : j < n
  · rw [ext0_of_lt h, ext0_of_lt (by omega)]; rfl
  · rw [ext0_of_ge (not_lt.mp h)]
    by_cases h' : j < n + 1
    · rw [ext0_of_lt h', show (⟨j, h'⟩ : Fin (n + 1)) = Fin.last n from Fin.ext (by simp; omega), hν]
    · rw [ext0_of_ge (not_lt.mp h')]

/-- **An empty last row**: `v_ν` on `(n + 1) × (n + 1)` matrices is `v_ν` on `n × n` matrices. -/
theorem hwv_of_last_eq_zero {ν : Fin (n + 1) → ℕ} (hν : ν (Fin.last n) = 0) :
    hwv ν = rename embVar (hwv (fun i : Fin n => ν i.castSucc)) := by
  rw [hwv, Fin.prod_univ_castSucc, hwv, map_prod]
  have hlast : colMult ν (Fin.last n) = 0 := by
    rw [colMult, Fin.val_last, ext0_of_lt (Nat.lt_succ_self n), ext0_of_ge le_rfl]
    exact (congrArg (· - 0) hν).trans rfl
  rw [hlast, pow_zero, mul_one]
  refine prod_congr rfl fun i _ => ?_
  rw [map_pow, rename_lmin i.isLt, colMult, colMult, ext0_castSucc hν, ext0_castSucc hν]
  rfl

theorem fischer_hwv_of_last_eq_zero {ν : Fin (n + 1) → ℕ} (hν : ν (Fin.last n) = 0) :
    fischer (hwv ν) (hwv ν)
      = fischer (hwv (fun i : Fin n => ν i.castSucc)) (hwv (fun i : Fin n => ν i.castSucc)) := by
  rw [hwv_of_last_eq_zero hν, fischer_rename embVar_injective]

theorem tr_castSucc {ν : Fin (n + 1) → ℕ} (hν : ν (Fin.last n) = 0) (c : ℕ) :
    tr (fun i : Fin n => ν i.castSucc) c = tr ν c := by
  unfold tr
  rw [card_filter, card_filter, Fin.sum_univ_castSucc, hν]
  simp

theorem hookProd_of_last_eq_zero {ν : Fin (n + 1) → ℕ} (hν : ν (Fin.last n) = 0) :
    hookProd ν = hookProd (fun i : Fin n => ν i.castSucc) := by
  rw [hookProd, Fin.prod_univ_castSucc, hν, range_zero, prod_empty, mul_one, hookProd]
  refine prod_congr rfl fun i _ => prod_congr rfl fun c _ => ?_
  rw [hook, hook, tr_castSucc hν]
  rfl

/-! ## A full first column -/

/-- **Adding a column of height `n`** multiplies `v_μ` by `det X`. -/
theorem hwv_add_one (μ : Fin (n + 1) → ℕ) :
    hwv (fun i => μ i + 1) = hwv μ * (genMat (n + 1)).det := by
  rw [hwv, hwv, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, mul_assoc, ← lmin_self]
  have h1 : ∀ i : Fin n, colMult (fun i => μ i + 1) i.castSucc = colMult μ i.castSucc := by
    intro i
    have := i.isLt
    simp only [colMult, Fin.val_castSucc]
    rw [ext0_of_lt (by omega), ext0_of_lt (by omega), ext0_of_lt (by omega), ext0_of_lt (by omega)]
    omega
  have h2 : colMult (fun i => μ i + 1) (Fin.last n) = colMult μ (Fin.last n) + 1 := by
    simp only [colMult, Fin.val_last]
    rw [ext0_of_lt (μ := fun i => μ i + 1) (j := n) (by omega), ext0_of_lt (μ := μ) (j := n)
      (by omega), ext0_of_ge (μ := fun i => μ i + 1) (j := n + 1) le_rfl,
      ext0_of_ge (μ := μ) (j := n + 1) le_rfl]
    omega
  rw [prod_congr rfl fun i _ => by rw [h1 i], h2, pow_succ, Fin.val_last]

theorem tr_add_one_zero (μ : Fin n → ℕ) : tr (fun i => μ i + 1) 0 = n := by
  simp [tr]

theorem tr_add_one_succ (μ : Fin n → ℕ) (c : ℕ) : tr (fun i => μ i + 1) (c + 1) = tr μ c := by
  simp [tr]

/-- **The hook product under a full first column**: the new boxes `(i, 0)` have hooks
`μ_i + n − i`, and the old boxes keep theirs. -/
theorem hookProd_add_one (μ : Fin n → ℕ) :
    hookProd (fun i => μ i + 1) = (∏ i : Fin n, (μ i + n - i)) * hookProd μ := by
  rw [hookProd, hookProd, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_range_succ', mul_comm]
  congr 1
  · rw [hook, tr_add_one_zero]; have := i.isLt; omega
  · refine prod_congr rfl fun c _ => ?_
    rw [hook, hook, tr_add_one_succ]
    omega

/-! ## The hook identity -/

/-- **The Fock hook identity**: for every partition `ν` with at most `n` rows, the Fock norm of the
highest-weight vector `v_ν = ∏_i Δ_{i+1}^{ν_i − ν_{i+1}}` is the hook product of `ν`. -/
theorem fischer_hwv_eq_hookProd : ∀ (n : ℕ) (ν : Fin n → ℕ), Antitone ν →
    fischer (hwv ν) (hwv ν) = (hookProd ν : ℚ)
  | 0, ν, _ => by simp [hwv, hookProd, fischer_one_one]
  | n + 1, ν, hν => by
    induction hm : ν (Fin.last n) generalizing ν with
    | zero =>
      rw [fischer_hwv_of_last_eq_zero hm, hookProd_of_last_eq_zero hm]
      exact fischer_hwv_eq_hookProd n _ fun i j hij => hν (Fin.castSucc_le_castSucc_iff.mpr hij)
    | succ m ih =>
      have hpos : ∀ i, 1 ≤ ν i := fun i => by
        have := hν (Fin.le_last i); omega
      set μ : Fin (n + 1) → ℕ := fun i => ν i - 1 with hμdef
      have hνμ : ν = fun i => μ i + 1 := by
        funext i; simp only [hμdef]; have := hpos i; omega
      have hμ : Antitone μ := fun i j hij => by
        simp only [hμdef]; have := hν hij; omega
      have hμm : μ (Fin.last n) = m := by simp only [hμdef]; omega
      rw [hνμ, hwv_add_one, fischer_hwv_mul_det_eq hμ, ih μ hμ hμm, hookProd_add_one]
      push_cast
      rfl

end HookRH.Fock
