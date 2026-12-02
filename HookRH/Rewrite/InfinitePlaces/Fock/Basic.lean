/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The Fischer pairing

The Fischer pairing `⟨p, q⟩ = Σ_α α! p_α q_α` on `ℚ[x_v]`, its adjunctions, the row operators
`L_{ab}`, and derivations of determinants.
-/

open MvPolynomial Finset

namespace HookRH.Fock

variable {σ : Type*}

/-- The Fischer (Bargmann–Fock) pairing on `ℚ[x_v]`, `⟨x^m, x^m⟩ = ∏ m_v!`. Over `ℤ` it is the GRH
formalisation's `New.fockPairing` (`HookRH.fockPairing_eq_fock`, `HookRH.fock_cast`). -/
noncomputable def fischer (f g : MvPolynomial σ ℚ) : ℚ :=
  ∑ m ∈ f.support, f.coeff m * g.coeff m * ((∏ k ∈ m.support, (m k).factorial : ℕ) : ℚ)

theorem fischer_eq_sum_of_subset (f g : MvPolynomial σ ℚ) (S : Finset (σ →₀ ℕ))
    (hS : f.support ⊆ S) :
    fischer f g = ∑ m ∈ S, f.coeff m * g.coeff m * ((∏ k ∈ m.support, (m k).factorial : ℕ) : ℚ) := by
  unfold fischer
  apply Finset.sum_subset hS
  intro m _ hm
  rw [notMem_support_iff.mp hm]
  ring

theorem fischer_comm (f g : MvPolynomial σ ℚ) : fischer f g = fischer g f := by
  classical
  rw [fischer_eq_sum_of_subset f g (f.support ∪ g.support) subset_union_left,
    fischer_eq_sum_of_subset g f (f.support ∪ g.support) subset_union_right]
  exact sum_congr rfl fun m _ => by ring

theorem fischer_add_right (f g₁ g₂ : MvPolynomial σ ℚ) :
    fischer f (g₁ + g₂) = fischer f g₁ + fischer f g₂ := by
  unfold fischer
  simp [mul_add, add_mul, sum_add_distrib]

theorem fischer_add_left (f₁ f₂ g : MvPolynomial σ ℚ) :
    fischer (f₁ + f₂) g = fischer f₁ g + fischer f₂ g := by
  rw [fischer_comm, fischer_add_right, fischer_comm g, fischer_comm g]

theorem fischer_sum_left {ι : Type*} (s : Finset ι) (F : ι → MvPolynomial σ ℚ)
    (g : MvPolynomial σ ℚ) : fischer (∑ i ∈ s, F i) g = ∑ i ∈ s, fischer (F i) g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [fischer]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, fischer_add_left, ih]

theorem fischer_C_mul_right (f g : MvPolynomial σ ℚ) (a : ℚ) :
    fischer f (C a * g) = a * fischer f g := by
  unfold fischer
  simp only [coeff_C_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem fischer_monomial_monomial [DecidableEq σ] (s t : σ →₀ ℕ) (a b : ℚ) :
    fischer (monomial s a) (monomial t b) =
      if s = t then a * b * ((∏ k ∈ s.support, (s k).factorial : ℕ) : ℚ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [fischer]
  · rw [fischer_eq_sum_of_subset _ _ {s} (by rw [support_monomial, ite_eq_right ha]), sum_singleton,
      coeff_monomial, coeff_monomial, ite_eq_left rfl]
    by_cases hst : s = t
    · subst hst; simp
    · rw [ite_eq_right (Ne.symm hst), ite_eq_right hst]; ring

theorem prod_factorial_single_add [DecidableEq σ] (s : σ →₀ ℕ) (v : σ) :
    (∏ k ∈ (Finsupp.single v 1 + s : σ →₀ ℕ).support, ((Finsupp.single v 1 + s : σ →₀ ℕ) k).factorial) =
      (s v + 1) * ∏ k ∈ s.support, (s k).factorial := by
  have key : ∀ (m : σ →₀ ℕ) (S : Finset σ), m.support ⊆ S →
      ∏ k ∈ m.support, (m k).factorial = ∏ k ∈ S, (m k).factorial := by
    intro m S hS
    apply prod_subset hS
    intro k _ hk
    rw [Finsupp.notMem_support_iff.mp hk, Nat.factorial_zero]
  have h1 : (Finsupp.single v 1 + s : σ →₀ ℕ).support ⊆ insert v s.support := by
    intro k hk
    rw [Finsupp.mem_support_iff] at hk
    rw [mem_insert, Finsupp.mem_support_iff]
    by_cases hkv : k = v
    · exact Or.inl hkv
    · right; simpa [Finsupp.add_apply, Finsupp.single_apply, Ne.symm hkv] using hk
  rw [key _ _ h1, key s _ (subset_insert _ _)]
  have hv : v ∈ insert v s.support := mem_insert_self _ _
  rw [← mul_prod_erase _ _ hv, ← mul_prod_erase _ (fun k => (s k).factorial) hv]
  have h3 : ∏ k ∈ (insert v s.support).erase v, ((Finsupp.single v 1 + s : σ →₀ ℕ) k).factorial =
      ∏ k ∈ (insert v s.support).erase v, (s k).factorial := by
    refine prod_congr rfl fun k hk => ?_
    have hkv : k ≠ v := ne_of_mem_erase hk
    simp [Ne.symm hkv]
  rw [h3, Finsupp.add_apply, Finsupp.single_eq_same, add_comm 1 (s v), Nat.factorial_succ, mul_assoc]

theorem fischer_X_mul_monomial [DecidableEq σ] (v : σ) (s t : σ →₀ ℕ) (a b : ℚ) :
    fischer (X v * monomial s a) (monomial t b) = fischer (monomial s a) (pderiv v (monomial t b)) := by
  rw [X, monomial_mul_monomial, one_mul, pderiv_monomial, fischer_monomial_monomial, fischer_monomial_monomial]
  by_cases h : Finsupp.single v 1 + s = t
  · subst h
    have hs : Finsupp.single v 1 + s - Finsupp.single v 1 = s := add_tsub_cancel_left _ _
    rw [ite_eq_left rfl, ite_eq_left hs.symm, prod_factorial_single_add, Finsupp.add_apply, Finsupp.single_eq_same]
    push_cast
    ring
  · rw [ite_eq_right h]
    by_cases h' : s = t - Finsupp.single v 1
    · rw [ite_eq_left h']
      have htv : t v = 0 := by
        by_contra hne
        apply h
        rw [h', add_comm]
        exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hne))
      rw [htv]
      simp
    · rw [ite_eq_right h']

/-- **Adjointness**: multiplication by `x_v` is adjoint to `∂/∂x_v` for the Fischer pairing. -/
theorem fischer_X_mul_left [DecidableEq σ] (v : σ) (P Q : MvPolynomial σ ℚ) :
    fischer (X v * P) Q = fischer P (pderiv v Q) := by
  induction P using MvPolynomial.induction_on' with
  | monomial s a =>
    induction Q using MvPolynomial.induction_on' with
    | monomial t b => exact fischer_X_mul_monomial v s t a b
    | add q₁ q₂ h₁ h₂ => rw [map_add, fischer_add_right, fischer_add_right, h₁, h₂]
  | add p₁ p₂ h₁ h₂ => rw [mul_add, fischer_add_left, fischer_add_left, h₁, h₂]

theorem fischer_one_one : fischer (1 : MvPolynomial σ ℚ) 1 = 1 := by
  classical
  rw [fischer_eq_sum_of_subset _ _ {0} (by rw [← C_1, support_C]; split_ifs <;> simp)]
  simp

/-! ### The trace -/

variable {N : ℕ}

/-- `tr X = Σ_a X_aa` on `N × N` matrices. -/
noncomputable def trX (N : ℕ) : MvPolynomial (Fin N × Fin N) ℚ := ∑ a, X (a, a)

theorem pderiv_trX (a : Fin N) : pderiv (a, a) (trX N) = 1 := by
  rw [trX, map_sum]
  rw [Fintype.sum_eq_single a fun b hb => by
    rw [pderiv_X, Pi.single_apply, ite_eq_right (by simpa using hb)]]
  rw [pderiv_X, Pi.single_eq_same]

/-- **`‖(tr X)^m‖²_Fock = m! · N^m`.** -/
theorem fischer_trX_pow (m : ℕ) :
    fischer (trX N ^ m) (trX N ^ m) = (m.factorial : ℚ) * (N : ℚ) ^ m := by
  induction m with
  | zero => simp [fischer_one_one]
  | succ m ih =>
    have hd : ∀ a : Fin N, pderiv (a, a) (trX N ^ (m + 1)) = C ((m + 1 : ℕ) : ℚ) * trX N ^ m := by
      intro a
      rw [Derivation.leibniz_pow, pderiv_trX, smul_eq_mul, mul_one, Nat.add_sub_cancel,
        nsmul_eq_mul, ← map_natCast C]
    calc fischer (trX N ^ (m + 1)) (trX N ^ (m + 1))
        = ∑ a : Fin N, fischer (X (a, a) * trX N ^ m) (trX N ^ (m + 1)) := by
          rw [pow_succ', trX, sum_mul, fischer_sum_left]
      _ = ∑ _a : Fin N, ((m + 1 : ℕ) : ℚ) * fischer (trX N ^ m) (trX N ^ m) :=
          sum_congr rfl fun a _ => by rw [fischer_X_mul_left, hd, fischer_C_mul_right]
      _ = ((m + 1).factorial : ℚ) * (N : ℚ) ^ (m + 1) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ih, Nat.factorial_succ]
          push_cast
          ring


/-! ## Further lemmas -/

section More

variable {σ : Type*}

theorem fischer_sum_right {ι : Type*} (s : Finset ι) (f : MvPolynomial σ ℚ)
    (F : ι → MvPolynomial σ ℚ) : fischer f (∑ i ∈ s, F i) = ∑ i ∈ s, fischer f (F i) := by
  rw [fischer_comm, fischer_sum_left]
  exact sum_congr rfl fun i _ => fischer_comm _ _

theorem fischer_monomial_left (t : σ →₀ ℕ) (c : ℚ) (g : MvPolynomial σ ℚ) :
    fischer (monomial t c) g = c * g.coeff t * ((∏ k ∈ t.support, (t k).factorial : ℕ) : ℚ) := by
  classical
  rw [fischer_eq_sum_of_subset _ _ {t} support_monomial_subset, sum_singleton, coeff_monomial,
    ite_eq_left rfl]

theorem fischer_C_mul_left {σ : Type*} (f g : MvPolynomial σ ℚ) (a : ℚ) :
    fischer (C a * f) g = a * fischer f g := by
  rw [fischer_comm, fischer_C_mul_right, fischer_comm]

theorem fischer_sub_left {σ : Type*} (f₁ f₂ g : MvPolynomial σ ℚ) :
    fischer (f₁ - f₂) g = fischer f₁ g - fischer f₂ g := by
  rw [sub_eq_add_neg, neg_eq_neg_one_mul, show (-1 : MvPolynomial σ ℚ) = C (-1) by simp,
    fischer_add_left, fischer_C_mul_left]
  ring

theorem fischer_sub_right {σ : Type*} (f g₁ g₂ : MvPolynomial σ ℚ) :
    fischer f (g₁ - g₂) = fischer f g₁ - fischer f g₂ := by
  rw [fischer_comm, fischer_sub_left, fischer_comm g₁, fischer_comm g₂]

end More

/-! ## A derivation of a determinant -/

section Det

variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem derivation_prod {ι : Type*} [DecidableEq ι] (D : Derivation ℚ A A) (s : Finset ι)
    (f : ι → A) : D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, D.leibniz, ih, sum_insert ha, erase_insert ha, smul_eq_mul, smul_eq_mul,
      mul_sum, add_comm]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    rw [erase_insert_of_ne (Ne.symm hia), prod_insert (fun h => ha (mem_of_mem_erase h)), mul_assoc]

/-- **A derivation of a determinant**: the sum over rows of the determinants with that row
differentiated. -/
theorem derivation_det {n : Type*} [Fintype n] [DecidableEq n] (D : Derivation ℚ A A)
    (M : Matrix n n A) :
    D M.det = ∑ i, (M.updateRow i fun j => D (M i j)).det := by
  simp_rw [Matrix.det_apply, map_sum, Units.smul_def]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [map_zsmul, derivation_prod, smul_sum]
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  congr 1
  rw [← mul_prod_erase univ _ (mem_univ i), Matrix.updateRow_self, mul_comm]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [Matrix.updateRow_ne fun h => ne_of_mem_erase hj (σ.injective h)]

end Det

section Generic

variable (N : ℕ)

/-- The generic `N × N` matrix `X = (x_{ij})`. -/
noncomputable def genMat : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) ℚ) :=
  Matrix.of fun i j => X (i, j)

end Generic

/-! ## The row operators `L_{ab}` -/

section Polar

variable {N : ℕ}

/-- The polarisation operator `L_{ab} = Σ_j x_{aj} ∂/∂x_{bj}`, the action of the elementary matrix
`E_{ab}` by left multiplication. -/
noncomputable def polar (a b : Fin N) (f : MvPolynomial (Fin N × Fin N) ℚ) :
    MvPolynomial (Fin N × Fin N) ℚ :=
  ∑ j, X (a, j) * pderiv (b, j) f

/-- **`L_{ab}` and `L_{ba}` are Fock adjoint.** -/
theorem fischer_polar (a b : Fin N) (f g : MvPolynomial (Fin N × Fin N) ℚ) :
    fischer (polar a b f) g = fischer f (polar b a g) := by
  classical
  rw [polar, fischer_sum_left, polar, fischer_sum_right]
  refine sum_congr rfl fun j _ => ?_
  rw [fischer_X_mul_left, fischer_comm f, fischer_X_mul_left, fischer_comm]

theorem polar_add (a b : Fin N) (f g : MvPolynomial (Fin N × Fin N) ℚ) :
    polar a b (f + g) = polar a b f + polar a b g := by
  simp only [polar, map_add, mul_add, sum_add_distrib]

/-- `L_{ab}` is a derivation. -/
theorem polar_mul (a b : Fin N) (f g : MvPolynomial (Fin N × Fin N) ℚ) :
    polar a b (f * g) = polar a b f * g + f * polar a b g := by
  simp only [polar, Derivation.leibniz, smul_eq_mul, mul_add, sum_add_distrib, sum_mul, mul_sum]
  rw [add_comm]
  congr 1 <;> exact sum_congr rfl fun j _ => by ring

theorem polar_C_mul (a b : Fin N) (r : ℚ) (f : MvPolynomial (Fin N × Fin N) ℚ) :
    polar a b (C r * f) = C r * polar a b f := by
  rw [polar_mul]
  simp [polar, mul_sum, mul_left_comm]

/-- `L_{ab} x_v = δ_{v₁ b} x_{a v₂}`. -/
theorem polar_X (a b : Fin N) (v : Fin N × Fin N) :
    polar a b (X v) = if v.1 = b then X (a, v.2) else 0 := by
  classical
  rw [polar, Fintype.sum_eq_single v.2 fun j hj => by
    rw [pderiv_X, Pi.single_apply, ite_eq_right (by simp [Prod.ext_iff]; tauto), mul_zero]]
  rw [pderiv_X, Pi.single_apply]
  by_cases h : v.1 = b
  · rw [ite_eq_left (by ext <;> simp [h]), ite_eq_left h, mul_one]
  · rw [ite_eq_right (by simp [Prod.ext_iff]; tauto), ite_eq_right h, mul_zero]

end Polar

end HookRH.Fock
