import HookRH.Fock.Basic
import HookRH.SorryAnalysis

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
* A polynomial with these properties is a multiple of `v_μ` (`hwv_unique`). **This step is
  stated, not proved** (`sorry_analysis`): its classical proof is the density of the Gauss
  decomposition. It is checked exactly on all `56` weights with `|μ| ≤ 7`, `n ≤ 3`.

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
* `hwv_unique` (`sorry_analysis`): uniqueness of highest-weight vectors.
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

/-- **Uniqueness of highest-weight vectors** (stated, proof postponed: `sorry_analysis`). A
polynomial on `n × n` matrices of row and column weight `μ` that is killed by the raising
operators `L_{ab}`, `R_{ab}` (`a < b`) is its coefficient at `∏ x_{ii}^{μ_i}` times `v_μ`.

Classical proof: the raising operators integrate to invariance under the lower and upper
unitriangular groups, `f(u X v) = f(X)`. On the dense open set where the leading minors do not
vanish, `X = u D v` with `D = diag(Δ_1, Δ_2/Δ_1, …)` (Gauss decomposition), so
`f(X) = f(D) = c ∏ D_i^{μ_i} = c v_μ(X)`, the middle step by the weights. Checked exactly: the
joint kernel has dimension `1` on all `56` weights `|μ| ≤ 7`, `n ≤ 3`
(computer algebra; see the paper). -/
theorem hwv_unique {μ : Fin n → ℕ} (hμ : Antitone μ) (f : MvPolynomial (Fin n × Fin n) ℚ)
    (hL : ∀ a b : Fin n, a < b → polar a b f = 0) (hR : ∀ a b : Fin n, a < b → polarR a b f = 0)
    (hLw : ∀ a, polar a a f = (μ a : ℚ) • f) (hRw : ∀ a, polarR a a f = (μ a : ℚ) • f) :
    f = f.coeff (diagExp μ) • hwv μ := by
  revert hμ hL hR hLw hRw
  sorry_analysis "uniqueness of highest-weight vectors in ℚ[Mat_n] (Gauss decomposition)"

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
