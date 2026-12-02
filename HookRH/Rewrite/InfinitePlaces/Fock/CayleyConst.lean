/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.InfinitePlaces.Fock.Cayley
/-!
# The Cayley constant

For a partition `μ` with at most `n` rows, `Q = det(∂)(v_μ · det X)` is `κ(μ) · v_μ`
(`HookRH.Fock.detD_hwv_mul_det`). This file proves

  `κ(μ) = ∏_i (μ_i + n − i)`   (`cayleyConst`),

and so the column step `‖v_μ · det X‖² = ∏_i (μ_i + n − i) · ‖v_μ‖²` (`fischer_hwv_mul_det_eq`).

## The proof is a count

* `κ(μ) = Q(I)`, since every leading minor is `1` at the identity (`cayley_coeff_eq_evalI`).
* Translation by `I` commutes with `∂` (`shiftI_pderiv`), so `(det(∂) G)(I)` is the Fock pairing of
  `det X` with `G(I + X)`: `Ψ(G) = Σ_σ sgn σ · [x^{e_σ}] G(I + X)` (`evalI_detD`, `psi`). For
  `R ⊆ [0, n)`, `Ψ_R` uses the permutations fixing everything outside `R`, and the exponents
  `e_σ|R = Σ_{i ∈ R} [σ(i), i]`.
* `[x^{e_σ|A}] Δ_k(I + X)` is a signed count of the permutations agreeing with `σ` on `A` and
  fixing the rest, for `A ⊆ [0, k)` (`coeff_shiftI_lmin`). A squarefree coefficient of a product
  splits over subsets (`coeff_mul_sqfE`). Reindexing pairs of permutations (`sum_pairs`) gives the
  recursion `Ψ_R(Δ_k(I + X) · H) = Σ_{A ⊆ R ∩ [0, k)} |A|! · Ψ_{R∖A}(H)` (`psi_shiftI_lmin_mul`).
* Unrolled over the minors, the recursion is a sum over subsets that a counting identity collapses
  (`subset_identity`, by induction on the smallest element):
  `Ψ_R(∏_p Δ_{h_p}(I + X)) = ∏_{r ∈ R} (#{p : h_p > r} + #{j ∈ R : j > r})` (`psi_prod_lmin`).
* For `v_μ · det X`, row `r` meets `μ_r + 1` minors and `n − 1 − r` rows lie below it, so
  `Q(I) = ∏_r (μ_r + n − r)` (`evalI_detD_hwv_mul_det`).

The value at `I` is computed directly. Identifying it with the coefficient `κ(μ)` goes through
`HookRH.Fock.hwv_unique`.

## Main results

* `evalI_detD`: `(det(∂) G)(I)` as a signed sum of coefficients of `G(I + X)`.
* `coeff_mul_sqfE`, `coeff_shiftI_lmin`, `psi_shiftI_lmin_mul`: the recursion over the minors.
* `subset_identity`, `psi_prod_lmin`: the count.
* `evalI_detD_hwv_mul_det`: **`Q(I) = ∏_i (μ_i + n − i)`**.
* `cayleyConst`, `fischer_hwv_mul_det_eq`: **the Cayley constant and the column step.**
-/

open MvPolynomial Finset

namespace HookRH.Fock

variable {n : ℕ}

/-! ## Evaluation at the identity, and translation by it -/

/-- The entries of the identity matrix. -/
def kron (v : Fin n × Fin n) : ℚ := if v.1 = v.2 then 1 else 0

/-- Evaluation at the identity matrix. -/
noncomputable def evalI : MvPolynomial (Fin n × Fin n) ℚ →ₐ[ℚ] ℚ := aeval kron

/-- Translation by the identity matrix: `G(X) ↦ G(I + X)`. -/
noncomputable def shiftI :
    MvPolynomial (Fin n × Fin n) ℚ →ₐ[ℚ] MvPolynomial (Fin n × Fin n) ℚ :=
  aeval fun v => X v + C (kron v)

theorem shiftI_X (v : Fin n × Fin n) : shiftI (X v) = X v + C (kron v) := by
  simp [shiftI]

/-- Translation commutes with partial derivatives. -/
theorem shiftI_pderiv (v : Fin n × Fin n) (G : MvPolynomial (Fin n × Fin n) ℚ) :
    shiftI (pderiv v G) = pderiv v (shiftI G) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simp [shiftI]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p w hp =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp, map_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, shiftI_X, map_add (pderiv v), pderiv_C,
      add_zero, pderiv_X, Pi.single_apply]
    split_ifs <;> simp

theorem shiftI_pderivs (l : List (Fin n × Fin n)) (G : MvPolynomial (Fin n × Fin n) ℚ) :
    shiftI (pderivs l G) = pderivs l (shiftI G) := by
  induction l generalizing G with
  | nil => rfl
  | cons v l ih =>
    change shiftI (pderivs l (pderiv v G)) = pderivs l (pderiv v (shiftI G))
    rw [ih, shiftI_pderiv]

/-- The constant term of the translate is the value at the identity. -/
theorem constantCoeff_shiftI (G : MvPolynomial (Fin n × Fin n) ℚ) :
    constantCoeff (shiftI G) = evalI G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [shiftI, evalI]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p w hp => simp [shiftI_X, hp, evalI]

theorem fischer_one_left {σ : Type*} (G : MvPolynomial σ ℚ) : fischer 1 G = constantCoeff G := by
  classical
  rw [fischer_eq_sum_of_subset _ _ {0} (by simp [support_one]), sum_singleton]
  simp [constantCoeff_eq]

/-- The value at `I` of iterated derivatives is a Fock pairing with the translate. -/
theorem evalI_pderivs (l : List (Fin n × Fin n)) (G : MvPolynomial (Fin n × Fin n) ℚ) :
    evalI (pderivs l G) = fischer ((l.map X).prod) (shiftI G) := by
  rw [← constantCoeff_shiftI, shiftI_pderivs, ← fischer_one_left, ← fischer_prod_X_mul_left,
    mul_one]

/-! ## Squarefree permutation exponents -/

/-- The exponent `Σ_{i ∈ R} [σ(i), i]`: the variables `x_{σ(i), i}` for `i ∈ R`, each once. -/
noncomputable def sqfE (s : Equiv.Perm (Fin n)) (R : Finset (Fin n)) : Fin n × Fin n →₀ ℕ :=
  ∑ i ∈ R, Finsupp.single (s i, i) 1

theorem sqfE_apply (s : Equiv.Perm (Fin n)) (R : Finset (Fin n)) (a b : Fin n) :
    sqfE s R (a, b) = if b ∈ R ∧ s b = a then 1 else 0 := by
  classical
  simp only [sqfE, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, Prod.mk.injEq]
  by_cases hb : b ∈ R
  · rw [Finset.sum_eq_single b (fun i _ hi => by rw [ite_eq_right]; exact fun h => hi h.2)
      (fun h => absurd hb h)]
    by_cases h : s b = a <;> simp [h, hb]
  · rw [Finset.sum_eq_zero fun i hi => by
      rw [ite_eq_right]; exact fun h => hb (h.2 ▸ hi)]
    simp [hb]

theorem sqfE_le_one (s : Equiv.Perm (Fin n)) (R : Finset (Fin n)) (v : Fin n × Fin n) :
    sqfE s R v ≤ 1 := by
  obtain ⟨a, b⟩ := v
  rw [sqfE_apply]; split_ifs <;> omega

theorem prod_factorial_sqfE (s : Equiv.Perm (Fin n)) (R : Finset (Fin n)) :
    (∏ v ∈ (sqfE s R).support, (sqfE s R v).factorial : ℕ) = 1 :=
  prod_eq_one fun v _ => Nat.factorial_eq_one.mpr (sqfE_le_one s R v)

theorem prod_permVars (s : Equiv.Perm (Fin n)) :
    ((permVars s).map X).prod = monomial (sqfE s univ) (1 : ℚ) := by
  rw [permVars, List.map_ofFn, List.prod_ofFn, sqfE, monomial_sum_index]
  simp [X]

/-- **`(det(∂) G)(I) = Σ_σ sgn σ · [x^{e_σ}] G(I + X)`.** -/
theorem evalI_detD (G : MvPolynomial (Fin n × Fin n) ℚ) :
    evalI (detD G) = ∑ s : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign s : ℤ) : ℚ) * (shiftI G).coeff (sqfE s univ) := by
  rw [detD, map_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [map_smul, evalI_pderivs, prod_permVars, fischer_monomial_left, prod_factorial_sqfE, one_mul,
    Nat.cast_one, mul_one, smul_eq_mul]

/-! ## The value at `I` of the highest-weight vector -/

theorem evalI_lmin (k : ℕ) : evalI (lmin (n := n) k) = if k ≤ n then 1 else 0 := by
  unfold lmin
  split_ifs with hk
  · rw [AlgHom.map_det]
    have h1 : evalI.mapMatrix (Matrix.of fun s t : Fin k =>
        (X (Fin.castLE hk s, Fin.castLE hk t) : MvPolynomial (Fin n × Fin n) ℚ)) = 1 := by
      ext s t
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, evalI, aeval_X, kron,
        Matrix.one_apply, Fin.ext_iff, Fin.val_castLE]
    rw [h1, Matrix.det_one]
  · simp

theorem evalI_hwv (μ : Fin n → ℕ) : evalI (hwv μ) = 1 := by
  rw [hwv, map_prod]
  refine prod_eq_one fun i _ => ?_
  rw [map_pow, evalI_lmin, ite_eq_left (by omega), one_pow]

/-- **The Cayley constant is the value at `I`**: `κ(μ) = (det(∂)(v_μ det X))(I)`. -/
theorem cayley_coeff_eq_evalI {μ : Fin n → ℕ} (hμ : Antitone μ) :
    (detD (hwv μ * (genMat n).det)).coeff (diagExp μ)
      = evalI (detD (hwv μ * (genMat n).det)) := by
  conv_rhs => rw [detD_hwv_mul_det hμ]
  rw [map_smul, evalI_hwv, smul_eq_mul, mul_one]

/-! ## Squarefree coefficients of a product -/

theorem sqfE_add_sdiff (s : Equiv.Perm (Fin n)) {R T : Finset (Fin n)} (hT : T ⊆ R) :
    sqfE s T + sqfE s (R \ T) = sqfE s R := by
  rw [sqfE, sqfE, sqfE, add_comm, sum_sdiff hT]

/-- A summand of `x^{e_σ|R}` is `x^{e_σ|T}` for the indices `T` where it is nonzero. -/
theorem eq_sqfE_of_add {s : Equiv.Perm (Fin n)} {R : Finset (Fin n)} {a b : Fin n × Fin n →₀ ℕ}
    (h : a + b = sqfE s R) : a = sqfE s (R.filter fun i => a (s i, i) ≠ 0) := by
  classical
  ext ⟨x, y⟩
  have hle : a (x, y) ≤ sqfE s R (x, y) := by rw [← h, Finsupp.add_apply]; omega
  rw [sqfE_apply] at hle ⊢
  simp only [mem_filter]
  by_cases hy : y ∈ R ∧ s y = x
  · rw [ite_eq_left hy] at hle
    obtain ⟨hyR, rfl⟩ := hy
    by_cases h0 : a (s y, y) = 0
    · rw [h0, ite_eq_right (fun h' => h'.1.2 rfl)]
    · rw [ite_eq_left ⟨⟨hyR, h0⟩, rfl⟩]; omega
  · rw [ite_eq_right hy] at hle
    rw [ite_eq_right (fun h' => hy ⟨h'.1.1, h'.2⟩)]; omega

/-- **The coefficient of a product at a squarefree permutation exponent** splits over subsets. -/
theorem coeff_mul_sqfE (s : Equiv.Perm (Fin n)) (R : Finset (Fin n))
    (A B : MvPolynomial (Fin n × Fin n) ℚ) :
    (A * B).coeff (sqfE s R)
      = ∑ T ∈ R.powerset, A.coeff (sqfE s T) * B.coeff (sqfE s (R \ T)) := by
  classical
  have hinv : ∀ x ∈ antidiagonal (sqfE s R),
      (sqfE s (R.filter fun i => x.1 (s i, i) ≠ 0),
        sqfE s (R \ R.filter fun i => x.1 (s i, i) ≠ 0)) = x := by
    intro x hx
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    have h1 := eq_sqfE_of_add hx
    have h2 := sqfE_add_sdiff s (filter_subset (fun i => x.1 (s i, i) ≠ 0) R)
    refine Prod.ext h1.symm ?_
    rw [← h1, ← hx] at h2
    exact add_left_cancel h2
  rw [coeff_mul]
  refine Finset.sum_nbij' (fun x => R.filter fun i => x.1 (s i, i) ≠ 0)
    (fun T => (sqfE s T, sqfE s (R \ T))) ?_ ?_ hinv ?_ ?_
  · intro x _; simp
  · intro T hT
    rw [mem_powerset] at hT
    rw [HasAntidiagonal.mem_antidiagonal]
    exact sqfE_add_sdiff s hT
  · intro T hT
    rw [mem_powerset] at hT
    ext i
    simp only [mem_filter, sqfE_apply, and_true]
    constructor
    · rintro ⟨_, h⟩; by_contra hi; exact h (ite_eq_right fun h' => hi h')
    · intro hi; exact ⟨hT hi, by rw [ite_eq_left hi]; exact one_ne_zero⟩
  · intro x hx
    conv_lhs => rw [← hinv x hx]

/-! ## The translate of a leading minor -/

/-- `Δ_k` as an `n × n` determinant: the block `X_k ⊕ I_{n−k}`. -/
noncomputable def blockMat (k : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℚ) :=
  Matrix.of fun i j => if (i : ℕ) < k ∧ (j : ℕ) < k then X (i, j) else C (kron (i, j))

theorem lmin_eq_det_blockMat {k : ℕ} (hk : k ≤ n) : lmin (n := n) k = (blockMat k).det := by
  classical
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hk))
  have he1 : ∀ s : Fin k, e (Sum.inl s) = Fin.castLE hk s := fun s => Fin.ext (by simp [e])
  have he2 : ∀ t : Fin (n - k), ((e (Sum.inr t)) : ℕ) = k + t := fun t => by simp [e]
  rw [← Matrix.det_submatrix_equiv_self e]
  simp only [lmin, hk, ↓reduceDIte]
  have hb : (blockMat k).submatrix e e = Matrix.fromBlocks
      (Matrix.of fun s t : Fin k => (X (Fin.castLE hk s, Fin.castLE hk t) : MvPolynomial _ ℚ))
      0 0 1 := by
    ext (s | t) (s' | t')
    · simp [blockMat, he1]
    · simp only [blockMat, Matrix.submatrix_apply, Matrix.of_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, he1, kron]
      rw [ite_eq_right (by have := he2 t'; omega), ite_eq_right (by
        intro h; have h3 := congrArg Fin.val h; simp only [Fin.val_castLE, he2] at h3; omega), C_0]
    · simp only [blockMat, Matrix.submatrix_apply, Matrix.of_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, he1, kron]
      rw [ite_eq_right (by have := he2 t; omega), ite_eq_right (by
        intro h; have h3 := congrArg Fin.val h; simp only [Fin.val_castLE, he2] at h3; omega), C_0]
    · simp only [blockMat, Matrix.submatrix_apply, Matrix.of_apply, Matrix.fromBlocks_apply₂₂,
        kron, Matrix.one_apply]
      rw [ite_eq_right (by have := he2 t; omega)]
      by_cases h : t = t'
      · subst h; simp
      · rw [ite_eq_right (fun h' => h (Sum.inr_injective (e.injective h'))), ite_eq_right h, C_0]
  rw [hb, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

theorem shiftI_lmin {k : ℕ} (hk : k ≤ n) :
    shiftI (lmin (n := n) k) = (Matrix.of fun i j : Fin n =>
      (if (i : ℕ) < k ∧ (j : ℕ) < k then X (i, j) else 0) + C (kron (i, j))).det := by
  rw [lmin_eq_det_blockMat hk, AlgHom.map_det]
  congr 1
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, blockMat, Matrix.of_apply]
  split_ifs
  · rw [shiftI_X]
  · rw [zero_add, shiftI, aeval_C, algebraMap_eq]

/-- `x^{e_π|T} = x^{e_σ|A}` exactly when `T = A` and `π = σ` on `A`. -/
theorem sqfE_eq_iff {p s : Equiv.Perm (Fin n)} {T A : Finset (Fin n)} :
    sqfE p T = sqfE s A ↔ T = A ∧ ∀ j ∈ A, p j = s j := by
  constructor
  · intro h
    have h1 : ∀ j, sqfE p T (p j, j) = sqfE s A (p j, j) := fun j => by rw [h]
    have h2 : ∀ j, sqfE p T (s j, j) = sqfE s A (s j, j) := fun j => by rw [h]
    simp only [sqfE_apply, and_true] at h1 h2
    have hA : ∀ j ∈ A, j ∈ T ∧ p j = s j := by
      intro j hj
      have := h2 j; rw [ite_eq_left hj] at this
      by_contra hc; rw [ite_eq_right hc] at this; exact zero_ne_one this
    refine ⟨Finset.ext fun j => ⟨fun hj => ?_, fun hj => (hA j hj).1⟩, fun j hj => (hA j hj).2⟩
    have := h1 j; rw [ite_eq_left hj] at this
    by_contra hc; rw [ite_eq_right (fun h' => hc h'.1)] at this; exact one_ne_zero this
  · rintro ⟨rfl, h⟩
    ext ⟨a, b⟩
    rw [sqfE_apply, sqfE_apply]
    by_cases hb : b ∈ T
    · rw [h b hb]
    · simp [hb]

/-- **Coefficients of `Δ_k(I + X)` at squarefree permutation exponents**: a signed count of the
permutations `π` that agree with `σ` on `A` and fix everything outside `A`, for `A ⊆ [0, k)`. -/
theorem coeff_shiftI_lmin {k : ℕ} (hk : k ≤ n) (s : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    (shiftI (lmin (n := n) k)).coeff (sqfE s A) = ∑ p : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign p : ℤ) : ℚ) * (if (∀ j ∈ A, (j : ℕ) < k) ∧ (∀ j, j ∉ A → p j = j) ∧
        ∀ j ∈ A, p j = s j then 1 else 0) := by
  classical
  rw [shiftI_lmin hk, Matrix.det_apply, coeff_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ, smul_eq_C_mul, coeff_C_mul]
  congr 1
  simp only [Matrix.of_apply]
  rw [prod_add, coeff_sum, sum_eq_single A]
  · rw [prod_ite_zero, ← map_prod]
    have hX : ∏ j ∈ A, (X (p j, j) : MvPolynomial (Fin n × Fin n) ℚ) = monomial (sqfE p A) 1 := by
      rw [sqfE, monomial_sum_index]; simp [X]
    have hk' : ∏ j ∈ univ \ A, kron (p j, j) = if ∀ j ∈ univ \ A, p j = j then 1 else 0 := by
      simp only [kron, prod_boole]; congr
    rw [hk', hX, mul_comm, coeff_C_mul]
    by_cases h1 : ∀ j ∈ A, (j : ℕ) < k
    · by_cases h2 : ∀ j, j ∉ A → p j = j
      · have hP : ∀ j ∈ A, (p j : ℕ) < k ∧ (j : ℕ) < k := by
          intro j hj
          refine ⟨h1 _ ?_, h1 j hj⟩
          by_contra hpj
          exact hpj (by rw [p.injective (h2 _ hpj)]; exact hj)
        rw [ite_eq_left hP, ite_eq_left (show ∀ j ∈ univ \ A, p j = j by simpa using h2), one_mul,
          coeff_monomial]
        by_cases h3 : ∀ j ∈ A, p j = s j
        · rw [ite_eq_left (sqfE_eq_iff.mpr ⟨rfl, h3⟩), ite_eq_left ⟨h1, h2, h3⟩]
        · rw [ite_eq_right (fun h => h3 (sqfE_eq_iff.mp h).2), ite_eq_right (fun h => h3 h.2.2)]
      · rw [ite_eq_right (show ¬ ∀ j ∈ univ \ A, p j = j by simpa using h2), zero_mul,
          ite_eq_right (fun h => h2 h.2.1)]
    · obtain ⟨j, hj, hjk⟩ : ∃ j ∈ A, ¬ (j : ℕ) < k := by simpa using h1
      rw [ite_eq_right (show ¬ ∀ j ∈ A, (p j : ℕ) < k ∧ (j : ℕ) < k from
        fun h => hjk (h j hj).2), ite_eq_right (show ¬ ((∀ j ∈ A, (j : ℕ) < k) ∧
          (∀ j, j ∉ A → p j = j) ∧ ∀ j ∈ A, p j = s j) from fun h => h1 h.1)]
      simp
  · intro T _ hT
    rw [prod_ite_zero, ← map_prod, mul_comm, coeff_C_mul]
    split_ifs with h
    · have hX : ∏ j ∈ T, (X (p j, j) : MvPolynomial (Fin n × Fin n) ℚ)
          = monomial (sqfE p T) 1 := by
        rw [sqfE, monomial_sum_index]; simp [X]
      rw [hX, coeff_monomial, ite_eq_right (fun h' => hT (sqfE_eq_iff.mp h').1), mul_zero]
    · simp
  · intro h; exact absurd (mem_powerset.mpr (subset_univ A)) h

/-! ## Peeling one minor -/

/-- The permutations fixing every point outside `A`. -/
def permOn (A : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun p => ∀ j, j ∉ A → p j = j

theorem mem_permOn {A : Finset (Fin n)} {p : Equiv.Perm (Fin n)} :
    p ∈ permOn A ↔ ∀ j, j ∉ A → p j = j := by
  simp [permOn]

theorem permOn_mapsTo {A : Finset (Fin n)} {p : Equiv.Perm (Fin n)} (hp : p ∈ permOn A)
    {j : Fin n} (hj : j ∈ A) : p j ∈ A := by
  rw [mem_permOn] at hp
  by_contra h
  exact h (by rw [p.injective (hp _ h)]; exact hj)

theorem card_permOn (A : Finset (Fin n)) : (permOn A).card = A.card.factorial := by
  classical
  rw [permOn, ← Fintype.card_subtype, ← Fintype.card_congr
    (Equiv.Perm.subtypeEquivSubtypePerm (· ∈ A)), Fintype.card_perm, Fintype.card_coe]

/-- The sign of a permutation, in `ℚ`. -/
def sgnQ (p : Equiv.Perm (Fin n)) : ℚ := ((Equiv.Perm.sign p : ℤ) : ℚ)

theorem sgnQ_mul (p q : Equiv.Perm (Fin n)) : sgnQ (p * q) = sgnQ p * sgnQ q := by
  simp [sgnQ, Equiv.Perm.sign_mul]

theorem sgnQ_inv (p : Equiv.Perm (Fin n)) : sgnQ p⁻¹ = sgnQ p := by
  simp [sgnQ, Equiv.Perm.sign_inv]

theorem sgnQ_mul_self (p : Equiv.Perm (Fin n)) : sgnQ p * sgnQ p = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [sgnQ, h]

/-- `Ψ_R(G) = Σ_{σ fixing R^c} sgn σ · [x^{e_σ|R}] G`: the value at `0` of the principal `R`-minor
of `∂` applied to `G`. -/
noncomputable def psi (R : Finset (Fin n)) (G : MvPolynomial (Fin n × Fin n) ℚ) : ℚ :=
  ∑ s ∈ permOn R, sgnQ s * G.coeff (sqfE s R)

theorem evalI_detD_eq_psi (G : MvPolynomial (Fin n × Fin n) ℚ) :
    evalI (detD G) = psi univ (shiftI G) := by
  rw [evalI_detD, psi, show permOn (univ : Finset (Fin n)) = univ by ext; simp [permOn]]
  rfl

theorem psi_one (R : Finset (Fin n)) : psi R 1 = if R = ∅ then 1 else 0 := by
  classical
  split_ifs with hR
  · subst hR
    rw [psi, show permOn (∅ : Finset (Fin n)) = {1} by
      ext p; simp [permOn, Equiv.ext_iff], sum_singleton]
    simp [sgnQ, sqfE]
  · obtain ⟨j, hj⟩ := ne_empty_iff_nonempty.mp hR
    refine sum_eq_zero fun s _ => ?_
    rw [coeff_one, ite_eq_right, mul_zero]
    intro h
    have := congrArg (fun e => e (s j, j)) h
    simp only [Finsupp.coe_zero, Pi.zero_apply, sqfE_apply, hj, and_self, ite_true] at this
    exact one_ne_zero this.symm

/-- The terms of the reindexing in `psi_shiftI_lmin_mul`. -/
theorem sum_pairs (R A : Finset (Fin n)) (hA : A ⊆ R) (H : MvPolynomial (Fin n × Fin n) ℚ) :
    ∑ x ∈ (permOn R ×ˢ (univ : Finset (Equiv.Perm (Fin n)))).filter
        (fun x => x.2 ∈ permOn A ∧ ∀ j ∈ A, x.2 j = x.1 j),
      sgnQ x.1 * sgnQ x.2 * H.coeff (sqfE x.1 (R \ A))
      = (A.card.factorial : ℚ) * psi (R \ A) H := by
  classical
  have key : ∀ x ∈ (permOn R ×ˢ (univ : Finset (Equiv.Perm (Fin n)))).filter
      (fun x => x.2 ∈ permOn A ∧ ∀ j ∈ A, x.2 j = x.1 j), x.2⁻¹ * x.1 ∈ permOn (R \ A) := by
    intro x hx
    simp only [mem_filter, mem_product, mem_univ, and_true] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    rw [mem_permOn] at h1 h2 ⊢
    intro j hj
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
    by_cases hjA : j ∈ A
    · exact (h3 j hjA).symm
    · have hjR : j ∉ R := fun h => hj (mem_sdiff.mpr ⟨h, hjA⟩)
      rw [h1 j hjR, h2 j hjA]
  rw [← card_permOn, show ((permOn A).card : ℚ) * psi (R \ A) H = ∑ y ∈ permOn A ×ˢ permOn (R \ A),
      sgnQ y.2 * H.coeff (sqfE y.2 (R \ A)) by
      rw [sum_product]; simp only [sum_const, nsmul_eq_mul, psi]]
  refine Finset.sum_nbij' (fun x => (x.2, x.2⁻¹ * x.1)) (fun y => (y.1 * y.2, y.1)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hk := key x hx
    simp only [mem_filter, mem_product] at hx ⊢
    exact ⟨hx.2.1, hk⟩
  · intro y hy
    simp only [mem_product] at hy
    obtain ⟨h1, h2⟩ := hy
    have h1' := mem_permOn.mp h1
    have h2' := mem_permOn.mp h2
    simp only [mem_filter, mem_product, mem_univ, and_true, mem_permOn,
      Equiv.Perm.mul_apply]
    refine ⟨fun j hj => ?_, h1', fun j hj => ?_⟩
    · rw [h2' j (fun h => hj (mem_sdiff.mp h).1), h1' j (fun h => hj (hA h))]
    · rw [h2' j (fun h => (mem_sdiff.mp h).2 hj)]
  · intro x _; simp
  · intro y _; simp
  · intro x hx
    have hk := key x hx
    simp only [mem_filter, mem_product, mem_univ, and_true] at hx
    obtain ⟨_, h2, _⟩ := hx
    have hsq : sqfE x.1 (R \ A) = sqfE (x.2⁻¹ * x.1) (R \ A) := by
      refine sum_congr rfl fun j hj => ?_
      have hm := permOn_mapsTo hk hj
      have hfix : x.2 ((x.2⁻¹ * x.1) j) = (x.2⁻¹ * x.1) j :=
        mem_permOn.mp h2 _ (mem_sdiff.mp hm).2
      have hc : x.2 ((x.2⁻¹ * x.1) j) = x.1 j := by simp
      rw [hc] at hfix
      rw [hfix]
    rw [hsq, sgnQ_mul, sgnQ_inv]
    ring

/-- **Peeling one minor**: `Ψ_R(Δ_k(I + X) · H) = Σ_{A ⊆ R ∩ [0, k)} |A|! · Ψ_{R∖A}(H)`. -/
theorem psi_shiftI_lmin_mul {k : ℕ} (hk : k ≤ n) (R : Finset (Fin n))
    (H : MvPolynomial (Fin n × Fin n) ℚ) :
    psi R (shiftI (lmin (n := n) k) * H)
      = ∑ A ∈ R.powerset.filter (fun A : Finset (Fin n) => ∀ j ∈ A, (j : ℕ) < k),
          (A.card.factorial : ℚ) * psi (R \ A) H := by
  classical
  rw [sum_filter, psi]
  simp_rw [coeff_mul_sqfE, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun A hA => ?_
  rw [mem_powerset] at hA
  split_ifs with h1
  · rw [← sum_pairs R A hA H, sum_filter, sum_product]
    refine sum_congr rfl fun s _ => ?_
    rw [coeff_shiftI_lmin hk, sum_mul, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    simp only [mem_permOn]
    by_cases h : (∀ j, j ∉ A → p j = j) ∧ ∀ j ∈ A, p j = s j
    · rw [ite_eq_left ⟨h1, h⟩, ite_eq_left h, sgnQ, sgnQ]; ring
    · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right h]; ring
  · refine sum_eq_zero fun s _ => ?_
    rw [coeff_shiftI_lmin hk, sum_mul]
    rw [sum_eq_zero fun p _ => by rw [ite_eq_right (fun h' => h1 h'.1)]; ring]
    ring

/-! ## The count -/

/-- `#{j ∈ R : r < j}`. -/
def above (R : Finset (Fin n)) (r : Fin n) : ℕ := (R.filter (r < ·)).card

theorem prod_above (R : Finset (Fin n)) : ∏ r ∈ R, above R r = if R = ∅ then 1 else 0 := by
  split_ifs with hR
  · simp [hR]
  · have hne : R.Nonempty := ne_empty_iff_nonempty.mp hR
    refine prod_eq_zero (R.max'_mem hne) ?_
    rw [above, card_eq_zero, filter_eq_empty_iff]
    exact fun x hx => not_lt.mpr (R.le_max' x hx)

theorem above_insert_min {a : Fin n} {S : Finset (Fin n)} (ha : ∀ x ∈ S, a < x) :
    above (insert a S) a = S.card ∧ ∀ r ∈ S, above (insert a S) r = above S r := by
  refine ⟨?_, fun r hr => ?_⟩
  · rw [above, filter_insert, ite_eq_right (lt_irrefl a), filter_true_of_mem ha]
  · rw [above, above, filter_insert, ite_eq_right (not_lt.mpr (ha r hr).le)]

/-- **The counting identity**: for `c : Fin n → ℕ` and a height `k`,
`Σ_{A ⊆ R ∩ [0,k)} |A|! ∏_{r ∈ R∖A} (c r + #{j ∈ R∖A, j > r}) = ∏_{r ∈ R} (c r + [r < k] + #{j ∈ R, j > r})`.
By induction on the smallest element `a` of `R`: whether `a ∈ A` or not, its factor is
`c a + [a < k] + |R ∖ {a}|`. -/
theorem subset_identity (c : Fin n → ℕ) (k : ℕ) (R : Finset (Fin n)) :
    ∑ A ∈ R.powerset.filter (fun A : Finset (Fin n) => ∀ j ∈ A, (j : ℕ) < k),
      A.card.factorial * ∏ r ∈ R \ A, (c r + above (R \ A) r)
      = ∏ r ∈ R, (c r + (if (r : ℕ) < k then 1 else 0) + above R r) := by
  classical
  induction R using Finset.induction_on_min with
  | empty => rw [powerset_empty, filter_singleton, ite_eq_left (by simp)]; simp
  | insert a R' ha ih =>
    have haR' : a ∉ R' := fun h => lt_irrefl a (ha a h)
    obtain ⟨h1, h2⟩ := above_insert_min ha
    rw [prod_insert haR', h1, prod_congr rfl fun r hr => by rw [h2 r hr], ← ih, mul_sum,
      sum_filter, sum_filter, sum_powerset_insert haR', ← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_powerset] at ht
    have hat : a ∉ t := fun h => haR' (ht h)
    have hsub : ∀ x ∈ R' \ t, a < x := fun x hx => ha x (mem_sdiff.mp hx).1
    obtain ⟨h3, h4⟩ := above_insert_min hsub
    rw [insert_sdiff_of_notMem _ hat, prod_insert (fun h => haR' (mem_sdiff.mp h).1), h3,
      prod_congr rfl fun r hr => by rw [h4 r hr], insert_sdiff_insert,
      sdiff_insert_of_notMem haR', card_insert_of_notMem hat]
    have hc := card_sdiff_add_card_eq_card ht
    by_cases hP : ∀ j ∈ t, (j : ℕ) < k
    · by_cases hak : (a : ℕ) < k
      · rw [ite_eq_left hP, ite_eq_left (show ∀ j ∈ insert a t, ((j : Fin n) : ℕ) < k by
          intro j hj; rcases mem_insert.mp hj with rfl | hj; exacts [hak, hP j hj]),
          ite_eq_left hak, ite_eq_left hP, Nat.factorial_succ, ← hc]
        ring
      · have ht0 : t = ∅ := by
          refine eq_empty_of_forall_notMem fun j hj => ?_
          have := ha j (ht hj); have := hP j hj
          exact hak (lt_trans (Fin.lt_def.mp ‹a < j›) this)
        subst ht0
        simp [hak]
    · rw [ite_eq_right hP, ite_eq_right (show ¬ ∀ j ∈ insert a t, ((j : Fin n) : ℕ) < k from
        fun h => hP fun j hj => h j (mem_insert_of_mem hj)), ite_eq_right hP]
      simp

/-! ## The closed form, and the Cayley constant -/

/-- **`Ψ_R` of a product of translated leading minors**: the product over `r ∈ R` of the number of
minors of height `> r` plus `#{j ∈ R, j > r}`. -/
theorem psi_prod_lmin {ι : Type*} [DecidableEq ι] (h : ι → ℕ) (hh : ∀ p, h p ≤ n)
    (s : Finset ι) (R : Finset (Fin n)) :
    psi R (shiftI (∏ p ∈ s, lmin (n := n) (h p)))
      = ((∏ r ∈ R, ((s.filter fun p => (r : ℕ) < h p).card + above R r) : ℕ) : ℚ) := by
  classical
  induction s using Finset.induction_on generalizing R with
  | empty =>
    rw [prod_empty, map_one, psi_one]
    simp only [filter_empty, card_empty, zero_add, prod_above]
    split_ifs <;> simp
  | insert q s hq ih =>
    rw [prod_insert hq, map_mul, psi_shiftI_lmin_mul (hh q)]
    simp_rw [ih]
    have hid := subset_identity (fun r => (s.filter fun p => (r : ℕ) < h p).card) (h q) R
    have hc : ∀ r : Fin n, ((insert q s).filter fun p => (r : ℕ) < h p).card
        = (s.filter fun p => (r : ℕ) < h p).card + if (r : ℕ) < h q then 1 else 0 := by
      intro r
      rw [filter_insert]
      split_ifs with hr
      · rw [card_insert_of_notMem (fun h' => hq (mem_filter.mp h').1)]
      · rw [add_zero]
    simp_rw [hc]
    rw [← hid]
    push_cast
    rfl

/-- The heights of the minors of `v_μ · det X`: one per column of `μ`, and `n` for `det X`. -/
def facH (μ : Fin n → ℕ) : Option (Σ i : Fin n, Fin (colMult μ i)) → ℕ
  | none => n
  | some x => x.1 + 1

theorem facH_le (μ : Fin n → ℕ) (p : Option (Σ i : Fin n, Fin (colMult μ i))) : facH μ p ≤ n := by
  cases p with
  | none => exact le_rfl
  | some x => exact x.1.isLt

theorem hwv_mul_det_eq_prod (μ : Fin n → ℕ) :
    hwv μ * (genMat n).det = ∏ p, lmin (n := n) (facH μ p) := by
  rw [Fintype.prod_option, mul_comm, hwv, Fintype.prod_sigma]
  simp only [facH, lmin_self, prod_const, card_univ, Fintype.card_fin]

/-- Row `r` meets `μ_r + 1` of the minors of `v_μ · det X`. -/
theorem card_facH_gt {μ : Fin n → ℕ} (hμ : Antitone μ) (r : Fin n) :
    (univ.filter fun p => (r : ℕ) < facH μ p).card = μ r + 1 := by
  classical
  have hq : ((univ.filter fun p => (r : ℕ) < facH μ p).card : ℚ) = μ r + 1 := by
    rw [card_filter, Nat.cast_sum, Fintype.sum_option, Fintype.sum_sigma]
    simp only [facH, r.isLt, ite_true, Nat.cast_one]
    rw [add_comm]
    congr 1
    rw [← sum_colMult hμ r]
    refine sum_congr rfl fun i _ => ?_
    by_cases hri : (r : ℕ) < (i : ℕ) + 1 <;> simp [hri]
  exact_mod_cast hq

theorem above_univ (r : Fin n) : above univ r = n - 1 - r := by
  rw [above, show (univ.filter fun j : Fin n => r < j) = Ioi r by ext; simp, Fin.card_Ioi]

/-- **`(det(∂)(v_μ · det X))(I) = ∏_i (μ_i + n − i)`**, without `hwv_unique`. -/
theorem evalI_detD_hwv_mul_det {μ : Fin n → ℕ} (hμ : Antitone μ) :
    evalI (detD (hwv μ * (genMat n).det)) = ∏ i : Fin n, ((μ i + n - i : ℕ) : ℚ) := by
  rw [evalI_detD_eq_psi, hwv_mul_det_eq_prod, psi_prod_lmin (facH μ) (facH_le μ) univ univ,
    ← Nat.cast_prod]
  congr 1
  refine prod_congr rfl fun r _ => ?_
  rw [card_facH_gt hμ, above_univ]
  have := r.isLt
  omega

/-- **The Cayley constant**: `κ(μ) = ∏_i (μ_i + n − i)`. The coefficient is identified with the
value at `I` through `hwv_unique`; the value at `I` is `evalI_detD_hwv_mul_det`. -/
theorem cayleyConst : CayleyConst n := fun μ hμ => by
  rw [cayley_coeff_eq_evalI hμ, evalI_detD_hwv_mul_det hμ]

/-- **The column step**: `‖v_μ · det X‖² = ∏_i (μ_i + n − i) · ‖v_μ‖²`. -/
theorem fischer_hwv_mul_det_eq {μ : Fin n → ℕ} (hμ : Antitone μ) :
    fischer (hwv μ * (genMat n).det) (hwv μ * (genMat n).det)
      = (∏ i : Fin n, ((μ i + n - i : ℕ) : ℚ)) * fischer (hwv μ) (hwv μ) :=
  fischer_hwv_mul_det_of_const cayleyConst hμ

end HookRH.Fock
