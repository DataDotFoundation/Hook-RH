/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.InfinitePlaces.Fock.Basic
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The column step of the Fock hook identity

For the generic `n × n` matrix `X`, the highest-weight vector of a partition `μ` with at most `n`
rows is the product of leading minors `v_μ = ∏_i Δ_{i+1}^{μ_i − μ_{i+1}}` (`hwv`), one minor per
column of `μ`. Adding a column of height `n` multiplies it by `det X`. This file proves

  `‖v_μ · det X‖²_Fock = κ(μ) · ‖v_μ‖²_Fock`   (`fischer_hwv_mul_det`),

where `κ(μ)` is the coefficient of `∏_i x_{ii}^{μ_i}` in `Q = det(∂)(v_μ · det X)`. Its value
`κ(μ) = ∏_i (μ_i + n − i)` is `CayleyConst`, proved in `HookRH.Fock.CayleyConst`; with it, the step reads
`‖v_{μ+1}‖² = ∏_i (μ_i + n − i) · ‖v_μ‖²` (`fischer_hwv_mul_det_of_const`), and peeling the columns
of a partition one at a time gives its hook product.

## The argument

Every step goes through the Fock pairing, which is non-degenerate (`eq_of_fischer`).

* `det(∂)` is the Fock adjoint of multiplication by `det X` (`fischer_det_mul`).
* The row operators `L_{ab} = Σ_j x_{aj} ∂_{bj}` (`polar`) and the column operators
  `R_{ab} = Σ_i x_{ia} ∂_{ib}` (`polarR`) are derivations, adjoint to `L_{ba}`, `R_{ba}`. For `a < b`
  they kill every leading minor (`polar_lmin_of_lt`), hence `v_μ`; for `a ≠ b` they kill `det X`;
  `L_{aa}`, `R_{aa}` act on `v_μ` by `μ_a` (`polar_hwv_self`).
* By adjunction, `Q` is killed by the raising operators (`polar_cayley_of_lt`) and has row and
  column weight `μ` (`polar_cayley_self`). No commutator of `det(∂)` is computed.
* A polynomial with these properties is a multiple of `v_μ` (`hwv_unique`). The raising
  operators integrate to invariance under elementary row and column operations
  (`aeval_add_of_derivation`); Gaussian elimination by those operations reduces a matrix with
  nonzero leading minors to a diagonal one (`aeval_eq_zero_of_minors`), where the weights fix the
  value (`aeval_diagonal`); and a polynomial vanishing wherever `∏_k Δ_k ≠ 0` is zero.

## The constant (target)

Evaluating `Q` on diagonal matrices, a term `σ` of `det(∂)` survives only if every cycle `C` of `σ`
is taken whole from one factor `Δ_k` with `k > max C`; there are `λ_{max C}` of them (`λ = μ + 1`).
Fixed points count as cycles of length `1`, and the signs cancel, so
`κ(μ) = Σ_{σ ∈ S_n} ∏_{C} λ_{max C} = ∏_i (λ_i + n − 1 − i)`, the last step by inserting
`n − 1, …, 0` in turn. Proved in `HookRH.Fock.CayleyConst` (`HookRH.Fock.cayleyConst`), by a
different count: the value at `I`, peeled one minor at a time.

## Main results

* `eq_of_fischer`: the Fock pairing is non-degenerate.
* `detD`, `fischer_det_mul`: `det(∂)` and its adjunction with `det X`.
* `lmin`, `hwv`: leading minors and highest-weight vectors.
* `hwv_unique`: uniqueness of highest-weight vectors.
* `fischer_hwv_mul_det`: **the column step**, with the constant `κ(μ)`.
* `CayleyConst`, `fischer_hwv_mul_det_of_const`: the constant, and the step given it (the constant
  is proved in `HookRH.Fock.CayleyConst`).
-/

open MvPolynomial Finset

namespace HookRH.Fock

variable {σ : Type*}

/-! ## The Fock pairing is non-degenerate -/

theorem fischer_self_pos {f : MvPolynomial σ ℚ} (hf : f ≠ 0) : 0 < fischer f f := by
  classical
  obtain ⟨m, hm⟩ : f.support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty, Ne, support_eq_empty]
    exact hf
  unfold fischer
  refine Finset.sum_pos' (fun i _ => ?_) ⟨m, hm, ?_⟩
  · exact mul_nonneg (mul_self_nonneg _) (Nat.cast_nonneg _)
  · exact mul_pos (mul_self_pos.mpr (mem_support_iff.mp hm))
      (Nat.cast_pos.mpr (prod_pos fun _ _ => Nat.factorial_pos _))

theorem fischer_zero_left (g : MvPolynomial σ ℚ) : fischer 0 g = 0 := by
  simp [fischer]

theorem fischer_smul_left (a : ℚ) (f g : MvPolynomial σ ℚ) :
    fischer (a • f) g = a * fischer f g := by
  rw [fischer_comm, smul_eq_C_mul, fischer_C_mul_right, fischer_comm]

theorem fischer_smul_right (a : ℚ) (f g : MvPolynomial σ ℚ) :
    fischer f (a • g) = a * fischer f g := by
  rw [smul_eq_C_mul, fischer_C_mul_right]

/-- **Non-degeneracy**: two polynomials with the same Fock pairings are equal. -/
theorem eq_of_fischer {u v : MvPolynomial σ ℚ} (h : ∀ g, fischer u g = fischer v g) : u = v := by
  by_contra huv
  have hpos := fischer_self_pos (sub_ne_zero.mpr huv)
  rw [fischer_sub_left, h, sub_self] at hpos
  exact lt_irrefl _ hpos

/-! ## `det(∂)`, the Fock adjoint of multiplication by `det X` -/

/-- Apply `∂/∂x_v` for the variables `v` of a list, first to last. -/
noncomputable def pderivs (l : List σ) (g : MvPolynomial σ ℚ) : MvPolynomial σ ℚ :=
  l.foldl (fun acc v => pderiv v acc) g

theorem fischer_prod_X_mul_left [DecidableEq σ] (l : List σ) (f g : MvPolynomial σ ℚ) :
    fischer ((l.map X).prod * f) g = fischer f (pderivs l g) := by
  induction l generalizing g with
  | nil => simp [pderivs]
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, fischer_X_mul_left, ih]
    rfl

variable {n : ℕ}

/-- The list of the variables `x_{σ(i), i}` of the term of `det X` indexed by `σ`. -/
def permVars (s : Equiv.Perm (Fin n)) : List (Fin n × Fin n) := List.ofFn fun i => (s i, i)

/-- `det(∂) = Σ_σ sgn σ ∏_i ∂/∂x_{σ(i), i}`. -/
noncomputable def detD (g : MvPolynomial (Fin n × Fin n) ℚ) : MvPolynomial (Fin n × Fin n) ℚ :=
  ∑ s : Equiv.Perm (Fin n), (((Equiv.Perm.sign s : ℤ) : ℚ)) • pderivs (permVars s) g

theorem det_genMat_eq_sum_prod :
    (genMat n).det = ∑ s : Equiv.Perm (Fin n),
      (((Equiv.Perm.sign s : ℤ) : ℚ)) • ((permVars s).map X).prod := by
  rw [Matrix.det_apply]
  refine sum_congr rfl fun s _ => ?_
  rw [permVars, List.map_ofFn, List.prod_ofFn, Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ]
  rfl

/-- **`det(∂)` is the Fock adjoint of multiplication by `det X`.** -/
theorem fischer_det_mul (f g : MvPolynomial (Fin n × Fin n) ℚ) :
    fischer ((genMat n).det * f) g = fischer f (detD g) := by
  rw [det_genMat_eq_sum_prod, sum_mul, fischer_sum_left, detD, fischer_sum_right]
  refine sum_congr rfl fun s _ => ?_
  rw [smul_mul_assoc, fischer_smul_left, fischer_prod_X_mul_left, fischer_smul_right]

theorem fischer_detD_left (g h : MvPolynomial (Fin n × Fin n) ℚ) :
    fischer (detD g) h = fischer g ((genMat n).det * h) := by
  rw [fischer_comm, ← fischer_det_mul, fischer_comm]

/-! ## Row and column operators as derivations -/

/-- `L_{ab}` (`HookRH.Fock.polar`) as a derivation. -/
noncomputable def polarDer (a b : Fin n) :
    Derivation ℚ (MvPolynomial (Fin n × Fin n) ℚ) (MvPolynomial (Fin n × Fin n) ℚ) :=
  ∑ j : Fin n, (X (a, j) : MvPolynomial (Fin n × Fin n) ℚ) • pderiv (b, j)

theorem polarDer_apply (a b : Fin n) (f : MvPolynomial (Fin n × Fin n) ℚ) :
    polarDer a b f = polar a b f := by
  simp [polarDer, polar]

/-- The column operator `R_{ab} = Σ_i x_{ia} ∂/∂x_{ib}`: add column `a` to column `b`. -/
noncomputable def polarR (a b : Fin n) (f : MvPolynomial (Fin n × Fin n) ℚ) :
    MvPolynomial (Fin n × Fin n) ℚ :=
  ∑ i, X (i, a) * pderiv (i, b) f

/-- `R_{ab}` as a derivation. -/
noncomputable def polarRDer (a b : Fin n) :
    Derivation ℚ (MvPolynomial (Fin n × Fin n) ℚ) (MvPolynomial (Fin n × Fin n) ℚ) :=
  ∑ i : Fin n, (X (i, a) : MvPolynomial (Fin n × Fin n) ℚ) • pderiv (i, b)

theorem polarRDer_apply (a b : Fin n) (f : MvPolynomial (Fin n × Fin n) ℚ) :
    polarRDer a b f = polarR a b f := by
  simp [polarRDer, polarR]

/-- **`R_{ab}` and `R_{ba}` are Fock adjoint.** -/
theorem fischer_polarR (a b : Fin n) (f g : MvPolynomial (Fin n × Fin n) ℚ) :
    fischer (polarR a b f) g = fischer f (polarR b a g) := by
  classical
  rw [polarR, fischer_sum_left, polarR, fischer_sum_right]
  refine sum_congr rfl fun i _ => ?_
  rw [fischer_X_mul_left, fischer_comm f, fischer_X_mul_left, fischer_comm]

/-- `R_{ab} x_v = δ_{v₂ b} x_{v₁ a}`. -/
theorem polarR_X (a b : Fin n) (v : Fin n × Fin n) :
    polarR a b (X v) = if v.2 = b then X (v.1, a) else 0 := by
  classical
  rw [polarR, Fintype.sum_eq_single v.1 fun i hi => by
    rw [pderiv_X, Pi.single_apply, ite_eq_right (by simp [Prod.ext_iff]; tauto), mul_zero]]
  rw [pderiv_X, Pi.single_apply]
  by_cases h : v.2 = b
  · rw [ite_eq_left (by ext <;> simp [h]), ite_eq_left h, mul_one]
  · rw [ite_eq_right (by simp [Prod.ext_iff]; tauto), ite_eq_right h, mul_zero]

/-! ## Leading minors -/

/-- The leading `k × k` minor `Δ_k` of the generic `n × n` matrix (`0` if `k > n`). -/
noncomputable def lmin (k : ℕ) : MvPolynomial (Fin n × Fin n) ℚ :=
  if hk : k ≤ n then
    (Matrix.of fun s t : Fin k => (X (Fin.castLE hk s, Fin.castLE hk t) : MvPolynomial _ ℚ)).det
  else 0

/-- `L_{ab}` (`a ≠ b`) kills `Δ_k` when row `a` is in the minor whenever row `b` is. -/
theorem polar_lmin_eq_zero {a b : Fin n} (hab : a ≠ b) {k : ℕ}
    (hk' : (b : ℕ) < k → (a : ℕ) < k) : polar a b (lmin (n := n) k) = 0 := by
  unfold lmin
  split_ifs with hk
  · rw [← polarDer_apply, derivation_det]
    refine Finset.sum_eq_zero fun s _ => ?_
    simp only [polarDer_apply, polar_X, Matrix.of_apply]
    by_cases hs : Fin.castLE hk s = b
    · have hak : (a : ℕ) < k := hk' (by rw [← hs]; simp)
      have hne : s ≠ ⟨a, hak⟩ := by
        intro h; rw [h] at hs; exact hab (by rw [← hs]; ext; simp)
      refine Matrix.det_zero_of_row_eq hne ?_
      funext t
      rw [Matrix.updateRow_self, Matrix.updateRow_ne (Ne.symm hne), Matrix.of_apply, ite_eq_left hs]
      congr
    · refine Matrix.det_eq_zero_of_row_eq_zero s fun t => ?_
      rw [Matrix.updateRow_self, ite_eq_right hs]
  · simp [polar]

/-- `R_{ab}` (`a ≠ b`) kills `Δ_k` when column `a` is in the minor whenever column `b` is. -/
theorem polarR_lmin_eq_zero {a b : Fin n} (hab : a ≠ b) {k : ℕ}
    (hk' : (b : ℕ) < k → (a : ℕ) < k) :
    polarR a b (lmin (n := n) k) = 0 := by
  unfold lmin
  split_ifs with hk
  · rw [← Matrix.det_transpose, ← polarRDer_apply, derivation_det]
    refine Finset.sum_eq_zero fun s _ => ?_
    simp only [polarRDer_apply, polarR_X, Matrix.transpose_apply, Matrix.of_apply]
    by_cases hs : Fin.castLE hk s = b
    · have hak : (a : ℕ) < k := hk' (by rw [← hs]; simp)
      have hne : s ≠ ⟨a, hak⟩ := by
        intro h; rw [h] at hs; exact hab (by rw [← hs]; ext; simp)
      refine Matrix.det_zero_of_row_eq hne ?_
      funext t
      rw [Matrix.updateRow_self, Matrix.updateRow_ne (Ne.symm hne), Matrix.transpose_apply,
        Matrix.of_apply, ite_eq_left hs]
      congr
    · refine Matrix.det_eq_zero_of_row_eq_zero s fun t => ?_
      rw [Matrix.updateRow_self, ite_eq_right hs]
  · simp [polarR]

/-- **Raising row operators kill leading minors**: adding row `a` to a later row `b`. -/
theorem polar_lmin_of_lt {a b : Fin n} (hab : a < b) (k : ℕ) : polar a b (lmin (n := n) k) = 0 :=
  polar_lmin_eq_zero hab.ne fun h => lt_trans hab h

/-- **Raising column operators kill leading minors**: adding column `a` to a later column `b`. -/
theorem polarR_lmin_of_lt {a b : Fin n} (hab : a < b) (k : ℕ) : polarR a b (lmin (n := n) k) = 0 :=
  polarR_lmin_eq_zero hab.ne fun h => lt_trans hab h

/-- **Row weight of a leading minor**: `L_{aa} Δ_k = [a < k] Δ_k`. -/
theorem polar_lmin_self (a : Fin n) (k : ℕ) :
    polar a a (lmin (n := n) k) = if (a : ℕ) < k then lmin k else 0 := by
  unfold lmin
  split_ifs with hk hak hak
  · rw [← polarDer_apply, derivation_det, Finset.sum_eq_single ⟨a, hak⟩]
    · congr 1
      ext s t
      by_cases hs : s = ⟨a, hak⟩
      · subst hs
        simp only [Matrix.updateRow_self, polarDer_apply, polar_X, Matrix.of_apply]
        rw [ite_eq_left (Fin.ext (by simp))]
        rfl
      · rw [Matrix.updateRow_ne hs]
    · intro s _ hs
      refine Matrix.det_eq_zero_of_row_eq_zero s fun t => ?_
      simp only [Matrix.updateRow_self, polarDer_apply, polar_X, Matrix.of_apply]
      rw [ite_eq_right (fun h => hs (by ext; simpa [Fin.ext_iff] using congrArg Fin.val h))]
    · simp
  · rw [← polarDer_apply, derivation_det]
    refine Finset.sum_eq_zero fun s _ => ?_
    refine Matrix.det_eq_zero_of_row_eq_zero s fun t => ?_
    simp only [Matrix.updateRow_self, polarDer_apply, polar_X, Matrix.of_apply]
    rw [ite_eq_right (fun h => hak (by have := congrArg Fin.val h; simp at this; omega))]
  · simp [polar]
  · simp [polar]

/-- **Column weight of a leading minor**: `R_{aa} Δ_k = [a < k] Δ_k`. -/
theorem polarR_lmin_self (a : Fin n) (k : ℕ) :
    polarR a a (lmin (n := n) k) = if (a : ℕ) < k then lmin k else 0 := by
  unfold lmin
  split_ifs with hk hak hak
  · rw [← Matrix.det_transpose, ← polarRDer_apply, derivation_det,
      Finset.sum_eq_single ⟨a, hak⟩]
    · congr 1
      ext s t
      by_cases hs : s = ⟨a, hak⟩
      · subst hs
        simp only [Matrix.updateRow_self, polarRDer_apply, polarR_X, Matrix.transpose_apply,
          Matrix.of_apply]
        rw [ite_eq_left (Fin.ext (by simp))]
        rfl
      · rw [Matrix.updateRow_ne hs]
    · intro s _ hs
      refine Matrix.det_eq_zero_of_row_eq_zero s fun t => ?_
      simp only [Matrix.updateRow_self, polarRDer_apply, polarR_X, Matrix.transpose_apply,
        Matrix.of_apply]
      rw [ite_eq_right (fun h => hs (by ext; simpa [Fin.ext_iff] using congrArg Fin.val h))]
    · simp
  · rw [← Matrix.det_transpose, ← polarRDer_apply, derivation_det]
    refine Finset.sum_eq_zero fun s _ => ?_
    refine Matrix.det_eq_zero_of_row_eq_zero s fun t => ?_
    simp only [Matrix.updateRow_self, polarRDer_apply, polarR_X, Matrix.transpose_apply,
      Matrix.of_apply]
    rw [ite_eq_right (fun h => hak (by have := congrArg Fin.val h; simp at this; omega))]
  · simp [polarR]
  · simp [polarR]

/-! ## Derivations on products of eigenvectors -/

section Der

variable {A : Type*} [CommRing A] [Algebra ℚ A] (D : Derivation ℚ A A)

theorem der_pow_of_eigen {f : A} {c : ℚ} (hf : D f = c • f) (e : ℕ) :
    D (f ^ e) = ((e : ℚ) * c) • f ^ e := by
  cases e with
  | zero => simp
  | succ e =>
    rw [Derivation.leibniz_pow, hf, Nat.add_sub_cancel, smul_eq_mul, mul_smul_comm, ← pow_succ,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_comm]

/-- A derivation on a product of powers of eigenvectors. -/
theorem der_prod_pow_of_eigen {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → A) (c : ι → ℚ)
    (e : ι → ℕ) (hf : ∀ i, D (f i) = c i • f i) :
    D (∏ i, f i ^ e i) = (∑ i, (e i : ℚ) * c i) • ∏ i, f i ^ e i := by
  rw [derivation_prod, Finset.sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [der_pow_of_eigen D (hf i), mul_smul_comm, ← mul_prod_erase _ _ (mem_univ i),
    mul_comm (f i ^ e i)]

end Der

/-! ## The highest-weight vector -/

/-- `μ` extended by `0` beyond `n`. -/
def ext0 (μ : Fin n → ℕ) (j : ℕ) : ℕ := if h : j < n then μ ⟨j, h⟩ else 0

/-- The number of columns of height exactly `i + 1` of `μ`: `μ_i − μ_{i+1}`, with `μ_n = 0`. -/
def colMult (μ : Fin n → ℕ) (i : Fin n) : ℕ := ext0 μ i - ext0 μ (i + 1)

/-- **The highest-weight vector** `v_μ = ∏_i Δ_{i+1}^{μ_i − μ_{i+1}}`: one leading minor per
column of `μ`, of the height of the column. -/
noncomputable def hwv (μ : Fin n → ℕ) : MvPolynomial (Fin n × Fin n) ℚ :=
  ∏ i : Fin n, lmin ((i : ℕ) + 1) ^ colMult μ i

theorem ext0_antitone {μ : Fin n → ℕ} (hμ : Antitone μ) : Antitone (ext0 μ) := by
  intro i j hij
  unfold ext0
  split_ifs with hj hi hi
  · exact hμ (Fin.mk_le_mk.mpr hij)
  · omega
  · exact Nat.zero_le _
  · exact le_rfl

/-- `Σ_{i ≥ a} (μ_i − μ_{i+1}) = μ_a`: the row `a` meets one column of each height `> a`. -/
theorem sum_colMult {μ : Fin n → ℕ} (hμ : Antitone μ) (a : Fin n) :
    ∑ i : Fin n, ((colMult μ i : ℕ) : ℚ) * (if (a : ℕ) < (i : ℕ) + 1 then 1 else 0) = μ a := by
  have hterm : ∀ i : Fin n, ((colMult μ i : ℕ) : ℚ) * (if (a : ℕ) < (i : ℕ) + 1 then 1 else 0)
      = (fun j : ℕ => if (a : ℕ) ≤ j then ((ext0 μ j : ℚ) - ext0 μ (j + 1)) else 0) i := by
    intro i
    simp only [colMult]
    rw [Nat.cast_sub (ext0_antitone hμ (Nat.le_succ _))]
    by_cases h : (a : ℕ) ≤ i
    · rw [ite_eq_left (by omega), ite_eq_left h, mul_one]
    · rw [ite_eq_right (by omega), ite_eq_right h, mul_zero]
  rw [sum_congr rfl fun i _ => hterm i, Fin.sum_univ_eq_sum_range
    (fun j : ℕ => if (a : ℕ) ≤ j then ((ext0 μ j : ℚ) - ext0 μ (j + 1)) else 0) n,
    ← sum_filter, show (range n).filter (fun j => (a : ℕ) ≤ j) = Ico (a : ℕ) n by
      ext j; simp [and_comm], sum_Ico_eq_sum_range]
  simp only [add_assoc]
  rw [sum_range_sub' (fun j => (ext0 μ ((a : ℕ) + j) : ℚ))]
  simp [ext0, a.isLt]

/-- **Raising row operators kill `v_μ`.** -/
theorem polar_hwv_of_lt {a b : Fin n} (hab : a < b) (μ : Fin n → ℕ) : polar a b (hwv μ) = 0 := by
  classical
  rw [← polarDer_apply, hwv, der_prod_pow_of_eigen _ _ (fun _ => 0) _ fun i => by
    rw [polarDer_apply, polar_lmin_of_lt hab, zero_smul]]
  simp

/-- **Raising column operators kill `v_μ`.** -/
theorem polarR_hwv_of_lt {a b : Fin n} (hab : a < b) (μ : Fin n → ℕ) : polarR a b (hwv μ) = 0 := by
  classical
  rw [← polarRDer_apply, hwv, der_prod_pow_of_eigen _ _ (fun _ => 0) _ fun i => by
    rw [polarRDer_apply, polarR_lmin_of_lt hab, zero_smul]]
  simp

/-- **Row weight of `v_μ`**: `L_{aa} v_μ = μ_a v_μ`. -/
theorem polar_hwv_self {μ : Fin n → ℕ} (hμ : Antitone μ) (a : Fin n) :
    polar a a (hwv μ) = (μ a : ℚ) • hwv μ := by
  classical
  rw [← polarDer_apply, hwv, der_prod_pow_of_eigen _ _
    (fun i : Fin n => if (a : ℕ) < (i : ℕ) + 1 then 1 else 0) _ fun i => by
      rw [polarDer_apply, polar_lmin_self]
      split_ifs <;> simp, sum_colMult hμ]

/-- **Column weight of `v_μ`**: `R_{aa} v_μ = μ_a v_μ`. -/
theorem polarR_hwv_self {μ : Fin n → ℕ} (hμ : Antitone μ) (a : Fin n) :
    polarR a a (hwv μ) = (μ a : ℚ) • hwv μ := by
  classical
  rw [← polarRDer_apply, hwv, der_prod_pow_of_eigen _ _
    (fun i : Fin n => if (a : ℕ) < (i : ℕ) + 1 then 1 else 0) _ fun i => by
      rw [polarRDer_apply, polarR_lmin_self]
      split_ifs <;> simp, sum_colMult hμ]

/-! ## The determinant under the row and column operators -/

theorem lmin_self : lmin (n := n) n = (genMat n).det := by
  simp only [lmin, le_refl, ↓reduceDIte]
  rfl

theorem polar_det_of_ne {a b : Fin n} (hab : a ≠ b) : polar a b (genMat n).det = 0 := by
  rw [← lmin_self]; exact polar_lmin_eq_zero hab fun _ => a.isLt

theorem polarR_det_of_ne {a b : Fin n} (hab : a ≠ b) : polarR a b (genMat n).det = 0 := by
  rw [← lmin_self]; exact polarR_lmin_eq_zero hab fun _ => a.isLt

theorem polar_det_self (a : Fin n) : polar a a (genMat n).det = (genMat n).det := by
  rw [← lmin_self, polar_lmin_self, ite_eq_left a.isLt]

theorem polarR_det_self (a : Fin n) : polarR a a (genMat n).det = (genMat n).det := by
  rw [← lmin_self, polarR_lmin_self, ite_eq_left a.isLt]

theorem polarR_mul (a b : Fin n) (f g : MvPolynomial (Fin n × Fin n) ℚ) :
    polarR a b (f * g) = polarR a b f * g + f * polarR a b g := by
  rw [← polarRDer_apply, Derivation.leibniz, polarRDer_apply, polarRDer_apply, smul_eq_mul,
    smul_eq_mul, add_comm, mul_comm g]

/-! ## The column step -/

/-- **`Q = det(∂)(v_μ · det X)` is killed by the raising row operators.** -/
theorem polar_cayley_of_lt {a b : Fin n} (hab : a < b) (μ : Fin n → ℕ) :
    polar a b (detD (hwv μ * (genMat n).det)) = 0 := by
  refine eq_of_fischer fun g => ?_
  rw [fischer_polar, fischer_detD_left, fischer_zero_left]
  have h1 : (genMat n).det * polar b a g = polar b a ((genMat n).det * g) := by
    rw [polar_mul, polar_det_of_ne hab.ne', zero_mul, zero_add]
  rw [h1, ← fischer_polar, polar_mul, polar_hwv_of_lt hab, polar_det_of_ne hab.ne, zero_mul,
    mul_zero, add_zero, fischer_zero_left]

/-- **`Q` is killed by the raising column operators.** -/
theorem polarR_cayley_of_lt {a b : Fin n} (hab : a < b) (μ : Fin n → ℕ) :
    polarR a b (detD (hwv μ * (genMat n).det)) = 0 := by
  refine eq_of_fischer fun g => ?_
  rw [fischer_polarR, fischer_detD_left, fischer_zero_left]
  have h1 : (genMat n).det * polarR b a g = polarR b a ((genMat n).det * g) := by
    rw [polarR_mul, polarR_det_of_ne hab.ne', zero_mul, zero_add]
  rw [h1, ← fischer_polarR, polarR_mul, polarR_hwv_of_lt hab, polarR_det_of_ne hab.ne, zero_mul,
    mul_zero, add_zero, fischer_zero_left]

/-- **`Q` has row weight `μ`.** -/
theorem polar_cayley_self {μ : Fin n → ℕ} (hμ : Antitone μ) (a : Fin n) :
    polar a a (detD (hwv μ * (genMat n).det)) = (μ a : ℚ) • detD (hwv μ * (genMat n).det) := by
  refine eq_of_fischer fun g => ?_
  rw [fischer_polar, fischer_detD_left, fischer_smul_left, fischer_detD_left]
  have h1 : (genMat n).det * polar a a g = polar a a ((genMat n).det * g) - (genMat n).det * g := by
    rw [polar_mul, polar_det_self]; ring
  rw [h1, fischer_sub_right, ← fischer_polar, polar_mul, polar_hwv_self hμ, polar_det_self,
    smul_mul_assoc, fischer_add_left, fischer_smul_left]
  ring

/-- **`Q` has column weight `μ`.** -/
theorem polarR_cayley_self {μ : Fin n → ℕ} (hμ : Antitone μ) (a : Fin n) :
    polarR a a (detD (hwv μ * (genMat n).det)) = (μ a : ℚ) • detD (hwv μ * (genMat n).det) := by
  refine eq_of_fischer fun g => ?_
  rw [fischer_polarR, fischer_detD_left, fischer_smul_left, fischer_detD_left]
  have h1 : (genMat n).det * polarR a a g
      = polarR a a ((genMat n).det * g) - (genMat n).det * g := by
    rw [polarR_mul, polarR_det_self]; ring
  rw [h1, fischer_sub_right, ← fischer_polarR, polarR_mul, polarR_hwv_self hμ, polarR_det_self,
    smul_mul_assoc, fischer_add_left, fischer_smul_left]
  ring

/-- The exponent of the diagonal monomial `∏_i x_{ii}^{μ_i}`. -/
noncomputable def diagExp (μ : Fin n → ℕ) : Fin n × Fin n →₀ ℕ :=
  ∑ i, Finsupp.single (i, i) (μ i)

/-! ## Integrating a derivation: invariance along a line -/

section Flow

/-- **Invariance along a line.** If a derivation `D` kills `f`, and `D` acts on the coordinates as
the derivative along the line `s ↦ p + s q` (`D x_v` evaluated on the line is the constant `q_v`),
then `f(p + q) = f(p)`. -/
theorem aeval_add_of_derivation (D : Derivation ℚ (MvPolynomial σ ℚ) (MvPolynomial σ ℚ))
    (p q : σ → ℚ)
    (hD : ∀ v, aeval (fun w => Polynomial.C (p w) + Polynomial.X * Polynomial.C (q w)) (D (X v))
      = Polynomial.C (q v))
    (f : MvPolynomial σ ℚ) (hf : D f = 0) : aeval (p + q) f = aeval p f := by
  set ψ : MvPolynomial σ ℚ →ₐ[ℚ] Polynomial ℚ :=
    aeval (fun w => Polynomial.C (p w) + Polynomial.X * Polynomial.C (q w)) with hψ
  have key : ∀ g, Polynomial.derivative (ψ g) = ψ (D g) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a =>
      rw [show (C a : MvPolynomial σ ℚ) = algebraMap ℚ _ a from rfl, D.map_algebraMap, map_zero,
        AlgHom.commutes, Polynomial.algebraMap_eq, Polynomial.derivative_C]
    | add g h hg hh => rw [map_add, Polynomial.derivative_add, hg, hh, map_add, map_add]
    | mul_X g v hg =>
      rw [map_mul, Polynomial.derivative_mul, hg, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        map_add, map_mul, map_mul, hD v, hψ, aeval_X]
      simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_mul,
        Polynomial.derivative_X, zero_add, one_mul, mul_zero, add_zero]
      ring
  have hconst : ψ f = Polynomial.C ((ψ f).coeff 0) :=
    Polynomial.eq_C_of_derivative_eq_zero (by rw [key, hf, map_zero])
  have hev : ∀ t : ℚ, Polynomial.eval t (ψ f) = aeval (fun w => p w + t * q w) f := by
    intro t
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have : (fun w => Polynomial.aeval t (Polynomial.C (p w) + Polynomial.X * Polynomial.C (q w)))
        = fun w => p w + t * q w := by
      funext w; simp; ring
    rw [this]
  have h1 := hev 1
  have h0 := hev 0
  rw [hconst, Polynomial.eval_C] at h1 h0
  simp only [one_mul, zero_mul, add_zero] at h1 h0
  rw [show p + q = fun w => p w + q w from rfl, ← h1, h0]

theorem derivation_sum_apply {ι : Type*} [Fintype ι] (c : ι → ℚ)
    (D : ι → Derivation ℚ (MvPolynomial σ ℚ) (MvPolynomial σ ℚ)) (g : MvPolynomial σ ℚ) :
    (∑ b, c b • D b) g = ∑ b, c b • D b g := by
  rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  simp

end Flow


/-- The point of `Fin n × Fin n → ℚ` given by a matrix. -/
def pt (M : Matrix (Fin n) (Fin n) ℚ) : Fin n × Fin n → ℚ := fun v => M v.1 v.2

/-! ## Elementary row and column operations -/

/-- **Row invariance.** If `L_{kb} f = 0` whenever `c_b ≠ 0`, then adding `c_i` times row `k` to
each row `i` does not change the value of `f`. -/
theorem aeval_rowOp (f : MvPolynomial (Fin n × Fin n) ℚ) (k : Fin n) (c : Fin n → ℚ) (hck : c k = 0)
    (hf : ∀ b, c b ≠ 0 → polar k b f = 0) (M : Matrix (Fin n) (Fin n) ℚ) :
    aeval (pt (M + Matrix.of fun i j => c i * M k j)) f = aeval (pt M) f := by
  classical
  have h := aeval_add_of_derivation (∑ b, c b • polarDer k b) (pt M)
    (fun v => c v.1 * M k v.2) ?_ f ?_
  · rw [← h]; rfl
  · intro v
    have : (∑ b, c b • polarDer k b) (X v) = C (c v.1) * X (k, v.2) := by
      simp only [derivation_sum_apply, polarDer_apply, polar_X, smul_ite, smul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_eq_C_mul]
    rw [this, map_mul, aeval_C, aeval_X]
    simp [pt, hck, Polynomial.C_mul]
  · simp only [derivation_sum_apply, polarDer_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : c b = 0
    · rw [hb, zero_smul]
    · rw [hf b hb, smul_zero]

/-- **Column invariance.** If `R_{kb} f = 0` whenever `c_b ≠ 0`, then adding `c_j` times column `k`
to each column `j` does not change the value of `f`. -/
theorem aeval_colOp (f : MvPolynomial (Fin n × Fin n) ℚ) (k : Fin n) (c : Fin n → ℚ) (hck : c k = 0)
    (hf : ∀ b, c b ≠ 0 → polarR k b f = 0) (M : Matrix (Fin n) (Fin n) ℚ) :
    aeval (pt (M + Matrix.of fun i j => M i k * c j)) f = aeval (pt M) f := by
  classical
  have h := aeval_add_of_derivation (∑ b, c b • polarRDer k b) (pt M)
    (fun v => M v.1 k * c v.2) ?_ f ?_
  · rw [← h]; rfl
  · intro v
    have : (∑ b, c b • polarRDer k b) (X v) = C (c v.2) * X (v.1, k) := by
      simp only [derivation_sum_apply, polarRDer_apply, polarR_X, smul_ite, smul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_eq_C_mul]
    rw [this, map_mul, aeval_C, aeval_X]
    simp [pt, hck, Polynomial.C_mul]
    ring
  · simp only [derivation_sum_apply, polarRDer_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : c b = 0
    · rw [hb, zero_smul]
    · rw [hf b hb, smul_zero]

/-! ## Values on diagonal matrices -/

/-- `L_{aa}` on a monomial multiplies it by its degree in row `a`. -/
theorem polar_self_monomial (a : Fin n) (m : Fin n × Fin n →₀ ℕ) (r : ℚ) :
    polar a a (monomial m r) = ((∑ j, m (a, j) : ℕ) : ℚ) • monomial m r := by
  classical
  rw [polar, Nat.cast_sum, Finset.sum_smul]
  refine sum_congr rfl fun j _ => ?_
  rw [pderiv_monomial, X, monomial_mul_monomial, one_mul]
  by_cases hm : m (a, j) = 0
  · rw [hm, Nat.cast_zero, mul_zero, monomial_zero, zero_smul]
  · rw [add_comm, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hm)),
      smul_monomial, smul_eq_mul, mul_comm]

theorem coeff_polar_self (a : Fin n) (g : MvPolynomial (Fin n × Fin n) ℚ)
    (m : Fin n × Fin n →₀ ℕ) :
    (polar a a g).coeff m = ((∑ j, m (a, j) : ℕ) : ℚ) * g.coeff m := by
  classical
  conv_lhs => rw [g.as_sum, ← polarDer_apply, map_sum]
  simp only [polarDer_apply, polar_self_monomial, coeff_sum]
  simp only [smul_monomial, coeff_monomial, smul_eq_mul]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, mul_zero]

theorem diagExp_apply (μ : Fin n → ℕ) (i j : Fin n) :
    diagExp μ (i, j) = if i = j then μ i else 0 := by
  classical
  rw [diagExp, Finsupp.finsetSum_apply]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single i (fun b _ hb => Finsupp.single_eq_of_ne (by simp [Ne.symm hb]))
      (by simp)]
    simp
  · exact Finset.sum_eq_zero fun b _ => Finsupp.single_eq_of_ne (by
      simp only [ne_eq, Prod.mk.injEq, not_and]; rintro rfl rfl; exact h rfl)

/-- **Values on diagonal matrices.** A polynomial of row weight `μ` takes the value
`c ∏_i d_i^{μ_i}` at `diag(d)`, where `c` is its coefficient at `∏_i x_{ii}^{μ_i}`. -/
theorem aeval_diagonal {μ : Fin n → ℕ} (g : MvPolynomial (Fin n × Fin n) ℚ)
    (hw : ∀ a, polar a a g = (μ a : ℚ) • g) (d : Fin n → ℚ) :
    aeval (pt (Matrix.diagonal d)) g = g.coeff (diagExp μ) * ∏ i, d i ^ μ i := by
  classical
  have hrow : ∀ m, g.coeff m ≠ 0 → ∀ a, ∑ j, m (a, j) = μ a := by
    intro m hm a
    have := congrArg (fun p : MvPolynomial (Fin n × Fin n) ℚ => p.coeff m) (hw a)
    simp only [coeff_polar_self] at this
    simp only [smul_eq_C_mul, coeff_C_mul] at this
    exact_mod_cast mul_right_cancel₀ hm this
  rw [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_eq']
  rw [Finset.sum_eq_single (diagExp μ)]
  · congr 1
    rw [Fintype.prod_prod_type]
    refine prod_congr rfl fun i _ => ?_
    rw [Finset.prod_eq_single i]
    · simp [pt, diagExp_apply]
    · intro j _ hj
      simp [pt, diagExp_apply, Ne.symm hj]
    · simp
  · intro m hm hne
    have hm' : g.coeff m ≠ 0 := mem_support_iff.mp hm
    by_cases hoff : ∃ v : Fin n × Fin n, v.1 ≠ v.2 ∧ m v ≠ 0
    · obtain ⟨v, hv, hmv⟩ := hoff
      rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [pt, Matrix.diagonal_apply_ne _ hv,
        zero_pow hmv]), mul_zero]
    · simp only [not_exists, not_and, not_not] at hoff
      exfalso
      refine hne (Finsupp.ext fun ⟨i, j⟩ => ?_)
      rw [diagExp_apply]
      split_ifs with hij
      · subst hij
        rw [← hrow m hm' i, Finset.sum_eq_single i (fun b _ hb => hoff (i, b) (Ne.symm hb))
          (by simp)]
      · exact hoff (i, j) hij
  · intro h
    rw [notMem_support_iff.mp h, zero_mul]

theorem aeval_one_lmin {k : ℕ} (hk : k ≤ n) :
    aeval (pt (1 : Matrix (Fin n) (Fin n) ℚ)) (lmin (n := n) k) = 1 := by
  unfold lmin
  rw [dif_pos hk, AlgHom.map_det]
  have h1 : (aeval (pt (1 : Matrix (Fin n) (Fin n) ℚ))).mapMatrix (Matrix.of fun s t : Fin k =>
      (X (Fin.castLE hk s, Fin.castLE hk t) : MvPolynomial (Fin n × Fin n) ℚ)) = 1 := by
    ext s t
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X, pt,
      Matrix.one_apply, Fin.ext_iff, Fin.val_castLE]
  rw [h1, Matrix.det_one]

theorem aeval_one_hwv (μ : Fin n → ℕ) : aeval (pt (1 : Matrix (Fin n) (Fin n) ℚ)) (hwv μ) = 1 := by
  rw [hwv, map_prod]
  refine prod_eq_one fun i _ => ?_
  rw [map_pow, aeval_one_lmin (by omega), one_pow]

theorem coeff_diagExp_hwv {μ : Fin n → ℕ} (hμ : Antitone μ) : (hwv μ).coeff (diagExp μ) = 1 := by
  have h := aeval_diagonal (hwv μ) (polar_hwv_self hμ) (fun _ => 1)
  rw [Matrix.diagonal_one, aeval_one_hwv] at h
  simpa using h.symm

/-! ## Gaussian elimination -/

/-- The first `m` rows and columns of `M` vanish off the diagonal. -/
def DiagUpTo (m : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∀ i j : Fin n, i ≠ j → ((i : ℕ) < m ∨ (j : ℕ) < m) → M i j = 0

/-- If the first `k` rows and columns are diagonal, a nonzero `Δ_{k+1}` makes the pivot nonzero. -/
theorem pivot_ne_zero {M : Matrix (Fin n) (Fin n) ℚ} (k : Fin n) (hM : DiagUpTo k M)
    (hΔ : aeval (pt M) (lmin (n := n) ((k : ℕ) + 1)) ≠ 0) : M k k ≠ 0 := by
  intro h0
  apply hΔ
  have hk : (k : ℕ) + 1 ≤ n := k.isLt
  unfold lmin
  rw [dif_pos hk, AlgHom.map_det]
  refine Matrix.det_eq_zero_of_row_eq_zero (Fin.last k) fun t => ?_
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X, pt]
  have hl : Fin.castLE hk (Fin.last k) = k := Fin.ext (by simp)
  rw [hl]
  by_cases ht : Fin.castLE hk t = k
  · rw [ht, h0]
  · refine hM _ _ (Ne.symm ht) (Or.inr ?_)
    have h1 := t.isLt
    have h2 : (Fin.castLE hk t : ℕ) ≠ k := fun h => ht (Fin.ext h)
    simp only [Fin.val_castLE] at h2 ⊢
    omega

/-- **Elimination.** A polynomial killed by the raising operators, with zero coefficient at the
diagonal monomial and row weight `μ`, vanishes at every matrix whose leading minors are nonzero. -/
theorem aeval_eq_zero_of_minors {μ : Fin n → ℕ} (g : MvPolynomial (Fin n × Fin n) ℚ)
    (hL : ∀ a b : Fin n, a < b → polar a b g = 0) (hR : ∀ a b : Fin n, a < b → polarR a b g = 0)
    (hw : ∀ a, polar a a g = (μ a : ℚ) • g) (h0 : g.coeff (diagExp μ) = 0) :
    ∀ r : ℕ, ∀ M : Matrix (Fin n) (Fin n) ℚ, DiagUpTo (n - r) M →
      (∀ j : Fin n, aeval (pt M) (lmin (n := n) ((j : ℕ) + 1)) ≠ 0) → aeval (pt M) g = 0 := by
  intro r
  induction r with
  | zero =>
    intro M hM _
    have hdiag : M = Matrix.diagonal (fun i => M i i) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · rw [Matrix.diagonal_apply_ne _ hij, hM i j hij (Or.inl (by simp))]
    rw [hdiag, aeval_diagonal g hw, h0, zero_mul]
  | succ r ih =>
    intro M hM hΔ
    by_cases hr : r < n
    · set k : Fin n := ⟨n - (r + 1), by omega⟩ with hk
      have hkk : (k : ℕ) + 1 = n - r := by simp [hk]; omega
      have hp : M k k ≠ 0 := pivot_ne_zero k hM (hΔ k)
      -- clear column `k` below the pivot
      set c : Fin n → ℚ := fun i => if k < i then -(M i k / M k k) else 0 with hc
      set M1 := M + Matrix.of fun i j => c i * M k j with hM1
      have hck : c k = 0 := by simp [hc]
      have hcL : ∀ g' : MvPolynomial (Fin n × Fin n) ℚ, (∀ a b : Fin n, a < b → polar a b g' = 0) →
          ∀ b, c b ≠ 0 → polar k b g' = 0 := fun g' h b hb =>
        h k b (by by_contra hkb; exact hb (by simp [hc, hkb]))
      have hrowk : ∀ j, M1 k j = M k j := fun j => by simp [hM1, hck]
      -- clear row `k` right of the pivot
      set d : Fin n → ℚ := fun j => if k < j then -(M k j / M k k) else 0 with hd
      set M2 := M1 + Matrix.of fun i j => M1 i k * d j with hM2
      have hdk : d k = 0 := by simp [hd]
      have hdR : ∀ g' : MvPolynomial (Fin n × Fin n) ℚ, (∀ a b : Fin n, a < b → polarR a b g' = 0) →
          ∀ b, d b ≠ 0 → polarR k b g' = 0 := fun g' h b hb =>
        h k b (by by_contra hkb; exact hb (by simp [hd, hkb]))
      have hval : ∀ g' : MvPolynomial (Fin n × Fin n) ℚ, (∀ a b : Fin n, a < b → polar a b g' = 0) →
          (∀ a b : Fin n, a < b → polarR a b g' = 0) → aeval (pt M2) g' = aeval (pt M) g' := by
        intro g' hL' hR'
        rw [hM2, aeval_colOp g' k d hdk (hdR g' hR'), hM1, aeval_rowOp g' k c hck (hcL g' hL')]
      rw [← hval g hL hR]
      refine ih M2 ?_ fun j => ?_
      · -- the first `k + 1` rows and columns of `M2` are diagonal
        rw [← hkk]
        intro i j hij hlt
        have e : M2 i j = M i j + c i * M k j + (M i k + c i * M k k) * d j := rfl
        rw [e]
        by_cases hik : (i : ℕ) < k
        · have h1 : ¬ k < i := fun h => absurd (Fin.lt_def.mp h) (by omega)
          have h2 : i ≠ k := fun h => by rw [h] at hik; exact lt_irrefl _ hik
          simp [hc, h1, hM i j hij (Or.inl hik), hM i k h2 (Or.inl hik)]
        by_cases hjk : (j : ℕ) < k
        · have h1 : ¬ k < j := fun h => absurd (Fin.lt_def.mp h) (by omega)
          have h2 : j ≠ k := fun h => by rw [h] at hjk; exact lt_irrefl _ hjk
          simp [hd, h1, hM i j hij (Or.inr hjk), hM k j (Ne.symm h2) (Or.inr hjk)]
        rcases hlt with h | h
        · have hik' : i = k := Fin.ext (by omega)
          have hjk' : (j : ℕ) ≠ k := fun h => hij (hik'.trans (Fin.ext h).symm)
          have hkj : k < j := Fin.lt_def.mpr (by omega)
          rw [hik']
          simp only [hc, hd, lt_irrefl, ite_false, hkj, ite_true, zero_mul, add_zero]
          rw [mul_neg, mul_comm, div_mul_cancel₀ _ hp, add_neg_cancel]
        · have hjk' : j = k := Fin.ext (by omega)
          have hik' : (i : ℕ) ≠ k := fun h => hij ((Fin.ext h).trans hjk'.symm)
          have hki : k < i := Fin.lt_def.mpr (by omega)
          rw [hjk']
          simp only [hc, hd, lt_irrefl, ite_false, hki, ite_true, mul_zero, add_zero]
          rw [neg_mul, div_mul_cancel₀ _ hp, add_neg_cancel]
      · rw [hval _ (fun a b h => polar_lmin_of_lt h _) (fun a b h => polarR_lmin_of_lt h _)]
        exact hΔ j
    · exact ih M (by rwa [show n - r = n - (r + 1) by omega]) hΔ

/-- **Uniqueness of highest-weight vectors.** A polynomial on `n × n` matrices of row weight `μ`
that is killed by the raising operators `L_{ab}`, `R_{ab}` (`a < b`) is its coefficient at
`∏ x_{ii}^{μ_i}` times `v_μ`. (The column weight follows, and is not needed.)

Proof: the raising operators integrate to invariance under unitriangular row and column
operations; on matrices with nonzero leading minors, Gaussian elimination by those operations
reaches a diagonal matrix (Gauss decomposition `X = L D U`), where the row weight fixes the value;
and `∏_k Δ_k` is a nonzero polynomial, so vanishing where it does not vanish means vanishing. -/
theorem hwv_unique {μ : Fin n → ℕ} (hμ : Antitone μ) (f : MvPolynomial (Fin n × Fin n) ℚ)
    (hL : ∀ a b : Fin n, a < b → polar a b f = 0) (hR : ∀ a b : Fin n, a < b → polarR a b f = 0)
    (hLw : ∀ a, polar a a f = (μ a : ℚ) • f) (_hRw : ∀ a, polarR a a f = (μ a : ℚ) • f) :
    f = f.coeff (diagExp μ) • hwv μ := by
  classical
  set c := f.coeff (diagExp μ)
  set g := f - c • hwv μ with hg
  have lin : ∀ (T : MvPolynomial (Fin n × Fin n) ℚ →ₗ[ℚ] MvPolynomial (Fin n × Fin n) ℚ),
      T g = T f - c • T (hwv μ) := fun T => by rw [hg, map_sub, map_smul]
  have hgL : ∀ a b : Fin n, a < b → polar a b g = 0 := fun a b h => by
    rw [← polarDer_apply, ← Derivation.coeFn_coe, lin, Derivation.coeFn_coe, polarDer_apply,
      polarDer_apply, hL a b h, polar_hwv_of_lt h, smul_zero, sub_zero]
  have hgR : ∀ a b : Fin n, a < b → polarR a b g = 0 := fun a b h => by
    rw [← polarRDer_apply, ← Derivation.coeFn_coe, lin, Derivation.coeFn_coe, polarRDer_apply,
      polarRDer_apply, hR a b h, polarR_hwv_of_lt h, smul_zero, sub_zero]
  have hgw : ∀ a, polar a a g = (μ a : ℚ) • g := fun a => by
    rw [← polarDer_apply, ← Derivation.coeFn_coe, lin, Derivation.coeFn_coe, polarDer_apply,
      polarDer_apply, hLw a, polar_hwv_self hμ, hg, smul_sub, smul_comm]
  have hg0 : g.coeff (diagExp μ) = 0 := by
    have h1 := coeff_diagExp_hwv hμ
    simp [hg, h1, c]
  -- `g · ∏_j Δ_{j+1}` vanishes everywhere
  set P : MvPolynomial (Fin n × Fin n) ℚ := ∏ j : Fin n, lmin ((j : ℕ) + 1)
  have hgP : g * P = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero, map_mul]
    by_cases hx : eval x P = 0
    · rw [hx, mul_zero]
    · change aeval (pt (Matrix.of fun i j => x (i, j))) P ≠ 0 at hx
      rw [map_prod, Finset.prod_ne_zero_iff] at hx
      change aeval (pt (Matrix.of fun i j => x (i, j))) g * _ = 0
      rw [aeval_eq_zero_of_minors g hgL hgR hgw hg0 n _ (fun i j hij hlt => by
        simp at hlt) (fun j => hx j (Finset.mem_univ j)), zero_mul]
  have hP : P ≠ 0 := by
    intro h
    have := congrArg (aeval (pt (1 : Matrix (Fin n) (Fin n) ℚ))) h
    rw [map_prod, map_zero, Finset.prod_eq_one fun j _ => aeval_one_lmin (by omega)] at this
    exact one_ne_zero this
  have : g = 0 := (mul_eq_zero.mp hgP).resolve_right hP
  rw [hg, sub_eq_zero] at this
  exact this

/-- **`det(∂)(v_μ · det X) = κ · v_μ`**, with `κ` its coefficient at `∏ x_{ii}^{μ_i}`. -/
theorem detD_hwv_mul_det {μ : Fin n → ℕ} (hμ : Antitone μ) :
    detD (hwv μ * (genMat n).det)
      = (detD (hwv μ * (genMat n).det)).coeff (diagExp μ) • hwv μ :=
  hwv_unique hμ _ (fun _ _ h => polar_cayley_of_lt h μ) (fun _ _ h => polarR_cayley_of_lt h μ)
    (polar_cayley_self hμ) (polarR_cayley_self hμ)

/-- **The column step**: adding a full column of height `n` to `μ` multiplies the Fock norm of
the highest-weight vector by `κ(μ)`, the coefficient of `∏ x_{ii}^{μ_i}` in `det(∂)(v_μ det X)`. -/
theorem fischer_hwv_mul_det {μ : Fin n → ℕ} (hμ : Antitone μ) :
    fischer (hwv μ * (genMat n).det) (hwv μ * (genMat n).det)
      = (detD (hwv μ * (genMat n).det)).coeff (diagExp μ) * fischer (hwv μ) (hwv μ) := by
  have h := detD_hwv_mul_det hμ
  conv_lhs => arg 1; rw [mul_comm]
  rw [fischer_det_mul]
  conv_lhs => rw [h]
  rw [fischer_smul_right]

/-- **The Cayley constant**: `κ(μ) = ∏_i (μ_i + n − i)`. Stated here, proved in
`HookRH.Fock.CayleyConst` (`HookRH.Fock.cayleyConst`). -/
def CayleyConst (n : ℕ) : Prop :=
  ∀ μ : Fin n → ℕ, Antitone μ →
    (detD (hwv μ * (genMat n).det)).coeff (diagExp μ) = ∏ i : Fin n, ((μ i + n - i : ℕ) : ℚ)

/-- **The column step with its constant**: given `CayleyConst`,
`‖v_μ · det X‖² = ∏_i (μ_i + n − i) · ‖v_μ‖²`. -/
theorem fischer_hwv_mul_det_of_const (hC : CayleyConst n) {μ : Fin n → ℕ} (hμ : Antitone μ) :
    fischer (hwv μ * (genMat n).det) (hwv μ * (genMat n).det)
      = (∏ i : Fin n, ((μ i + n - i : ℕ) : ℚ)) * fischer (hwv μ) (hwv μ) := by
  rw [fischer_hwv_mul_det hμ, hC μ hμ]

end HookRH.Fock
