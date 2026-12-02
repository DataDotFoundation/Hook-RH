/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lib.LocalGL.Green.HallAlgebra
import TauCeti.LinearAlgebra.Submodule.CardFinrank
import TauCeti.RingTheory.Polynomial.GaussianBinomial

/-!
# The Hall product at the identity: the `q`-exponential specialisation

In the Hall algebra `New.Hall k` of class functions on all `GL_n(𝔽_q)`, with parabolic induction as
product, `(f * h)(g) = ∑_W f(g|_W) h(g|_{V/W})` over the `g`-stable subspaces `W`
(`New.Hall.mul_simClassOf`). At the identity every subspace is stable and the restrictions are
identities, so for `f` of degree `a` and `h` of degree `b`

  `(f * h)(1_{a+b}) = [a+b choose a]_q · f(1_a) · h(1_b)`   (`mul_apply_idClass`),

with the Gaussian binomial counting the `a`-dimensional subspaces of `𝔽_q^{a+b}`
(`TauCeti.card_submodule_finrank_eq_gaussianBinomial`). This is the finite-place counterpart of
`deg(Ind χ₁ ⊗ χ₂) = binom(a+b, a) χ₁(1) χ₂(1)` for symmetric groups: dividing by the orders makes
`f ↦ f(1_n) / |GL_n(𝔽_q)|_{p'}` multiplicative, a `q`-analogue of the exponential specialisation
`s_λ ↦ f^λ / n! = 1 / H(λ)` that turns Jacobi–Trudi and Giambelli identities into the determinantal
expressions of the hook numbers (`HookRH/Rewrite/InfinitePlaces/JacobiTrudi.lean`).
-/

open Module New New.Hall Finset Matrix

namespace HookRH.HallIdentity

variable {k : Type*} [Field k]

/-- The class of the identity of `𝔽_q^d`. -/
noncomputable def idClass (k : Type*) [Field k] (d : ℕ) : SimClass k :=
  simClassOf (1 : Module.End k (Fin d → k))

/-- The class of the identity of a space depends only on its dimension. -/
theorem simClassOf_one {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V] :
    simClassOf (1 : Module.End k V) = idClass k (finrank k V) :=
  simClassOf_eq_iff.2 ⟨LinearEquiv.ofFinrankEq _ _ (by simp), fun _ => rfl⟩

theorem dim_idClass (d : ℕ) : (idClass k d).dim = d := by
  simp [idClass, dim_simClassOf]

variable [Finite k]

/-- **The Hall product at the identity.** If `f` vanishes off degree `a`, then for every `h`
`(f * h)(1_{a+b}) = [a+b choose a]_q · f(1_a) · h(1_b)`, the Gaussian binomial counting the
`a`-dimensional subspaces of `𝔽_q^{a+b}`. -/
theorem mul_apply_idClass {f h : Hall k} {a b : ℕ} (hf : ∀ c : SimClass k, c.dim ≠ a → f c = 0) :
    (f * h) (idClass k (a + b)) =
      ((TauCeti.gaussianBinomial (Nat.card k) (a + b) a : ℕ) : ℂ) * f (idClass k a) * h (idClass k b) := by
  classical
  have := Fintype.ofFinite k
  set V := Fin (a + b) → k
  rw [idClass, mul_simClassOf]
  -- On a subspace and on the quotient the identity restricts to identities.
  have h_term (W : StableSubspace (1 : Module.End k V)) :
      f (simClassOf W.endOnSub) * h (simClassOf W.endOnQuot) =
        if finrank k W.val = a then f (idClass k a) * h (idClass k b) else 0 := by
    have h_sub : W.endOnSub = 1 := by ext x; rfl
    have h_quot : W.endOnQuot = 1 := by
      ext x
      simp [StableSubspace.endOnQuot]
    have h_rank : finrank k (V ⧸ W.val) + finrank k W.val = a + b := by
      rw [Submodule.finrank_quotient_add_finrank]; simp [V]
    rw [h_sub, h_quot, simClassOf_one, simClassOf_one]
    split_ifs with hW
    · have hq : finrank k (V ⧸ W.val) = b := by omega
      rw [hW, hq]
    · rw [hf _ (by rwa [dim_idClass]), zero_mul]
  rw [finsum_eq_sum_of_fintype]
  simp only [h_term]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  congr 1
  -- The `a`-dimensional stable subspaces of the identity are all `a`-dimensional subspaces.
  have h_card := TauCeti.card_submodule_finrank_eq_gaussianBinomial (K := k) (V := V) a
  rw [show finrank k V = a + b by simp [V]] at h_card
  rw [Fintype.card_eq_nat_card] at h_card
  rw [← h_card, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  refine congrArg _ (Fintype.card_congr ?_)
  exact Equiv.subtypeEquiv (Equiv.subtypeUnivEquiv fun W x hx => hx) fun _ => Iff.rfl

/-! ## The exactly multiplicative specialisation -/

/-- `(q;q)_n = ∏_{i<n} (1 - q^{i+1})`, with `q = |k|`: up to the sign `(-1)^n` the prime-to-`p` part
`∏_{j ≤ n} (q^j - 1)` of `|GL_n(𝔽_q)|`. -/
noncomputable def qFact (k : Type*) [Finite k] (n : ℕ) : ℂ :=
  TauCeti.qPochhammer (Nat.card k : ℂ) (Nat.card k : ℂ) n

theorem qFact_ne_zero (n : ℕ) : qFact k n ≠ 0 := by
  have hq : (1 : ℝ) < Nat.card k := by exact_mod_cast Finite.one_lt_card
  unfold qFact
  rw [TauCeti.qPochhammer_def, Finset.prod_ne_zero_iff]
  intro i _
  rw [← pow_succ', sub_ne_zero]
  intro h
  have h' : ((1 : ℝ) : ℂ) = (((Nat.card k : ℝ) ^ (i + 1) : ℝ) : ℂ) := by push_cast; exact h
  have := Complex.ofReal_injective h'
  have : (1 : ℝ) < (Nat.card k : ℝ) ^ (i + 1) := one_lt_pow₀ hq (Nat.succ_ne_zero i)
  linarith

/-- The specialisation `ψ_n(f) = f(1_n) / (q;q)_n` of a class function on `GL_n(𝔽_q)`. -/
noncomputable def specialize (n : ℕ) (f : Hall k) : ℂ := f (idClass k n) / qFact k n

/-- **The specialisation is multiplicative.** For `f` of degree `a` and any `h`,
`ψ_{a+b}(f * h) = ψ_a(f) ψ_b(h)`: the finite-place counterpart of the exponential specialisation
`s_λ ↦ f^λ / n!`. -/
theorem specialize_mul {f h : Hall k} {a b : ℕ} (hf : ∀ c : SimClass k, c.dim ≠ a → f c = 0) :
    specialize (a + b) (f * h) = specialize a f * specialize b h := by
  have h_binom := TauCeti.gaussianBinomial_mul_qPochhammer_mul_qPochhammer
    (Nat.card k : ℂ) (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h_binom
  have h_cast : ((TauCeti.gaussianBinomial (Nat.card k) (a + b) a : ℕ) : ℂ) =
      TauCeti.gaussianBinomial (Nat.card k : ℂ) (a + b) a := by
    exact TauCeti.map_gaussianBinomial (Nat.castRingHom ℂ) (Nat.card k) (a + b) a
  unfold specialize
  rw [mul_apply_idClass (b := b) hf, h_cast]
  have ha := qFact_ne_zero (k := k) a
  have hb := qFact_ne_zero (k := k) b
  have hab := qFact_ne_zero (k := k) (a + b)
  unfold qFact at ha hb hab ⊢
  have hg : TauCeti.gaussianBinomial (Nat.card k : ℂ) (a + b) a ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (h_binom ▸ hab))
  rw [← h_binom]
  field_simp

/-- The trivial character `h_n` of `GL_n(𝔽_q)`, the counterpart of the complete symmetric function
`h_n`. -/
noncomputable def triv (n : ℕ) : Hall k := Hall.rankPart n Hall.constOne

omit [Finite k] in
theorem triv_eq_zero {n : ℕ} (c : SimClass k) (hc : c.dim ≠ n) : triv n c = 0 := by
  simp [triv, Hall.rankPart, hc]

/-- `ψ_n(h_n) = 1 / (q;q)_n`, the `q`-analogue of `h_n ↦ 1 / n!`. -/
theorem specialize_triv (n : ℕ) : specialize n (triv (k := k) n) = 1 / qFact k n := by
  simp [specialize, triv, Hall.rankPart, Hall.constOne, dim_idClass]

/-- The specialisation of a product of trivial characters `h_a * h_b`, the character of the
permutation action on the `a`-dimensional subspaces, is `1 / ((q;q)_a (q;q)_b)`. -/
theorem specialize_triv_mul_triv (a b : ℕ) :
    specialize (a + b) (triv (k := k) a * triv b) = 1 / qFact k a * (1 / qFact k b) := by
  rw [specialize_mul (fun c hc => triv_eq_zero c hc),
    specialize_triv, specialize_triv]

/-! ## The Jacobi–Trudi determinant of trivial characters -/

/-- A class function is homogeneous of degree `m` if it vanishes off `GL_m`. -/
def IsHomog (m : ℕ) (f : Hall k) : Prop := ∀ c : SimClass k, c.dim ≠ m → f c = 0

omit [Finite k] in
theorem isHomog_triv (m : ℕ) : IsHomog m (triv (k := k) m) := fun c hc => triv_eq_zero c hc

theorem isHomog_one : IsHomog 0 (1 : Hall k) := fun c hc => by simp [Hall.one_apply, hc]

/-- The induction product of homogeneous functions of degrees `a` and `b` has degree `a + b`. -/
theorem isHomog_mul {f h : Hall k} {a b : ℕ} (hf : IsHomog a f) (hh : IsHomog b h) :
    IsHomog (a + b) (f * h) := by
  intro c hc
  rw [Hall.mul_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun W ↦ ?_
  have h_dims : finrank k ((Fin c.out.1 → k) ⧸ W.val) + finrank k W.val = c.dim := by
    rw [W.val.finrank_quotient_add_finrank, Module.finrank_fin_fun]
  by_cases hW : finrank k W.val = a
  · rw [hh _ (by rw [dim_simClassOf]; omega), mul_zero]
  · rw [hf _ (by rwa [dim_simClassOf]), zero_mul]

/-- `ψ(1) = 1`. -/
theorem specialize_one : specialize 0 (1 : Hall k) = 1 := by
  simp [specialize, Hall.one_apply, dim_idClass, qFact, TauCeti.qPochhammer_def]

/-- **The specialisation of a product.** For homogeneous `f_i` of degrees `m_i`,
`ψ_{∑ m_i}(∏ f_i) = ∏ ψ_{m_i}(f_i)`. -/
theorem specialize_prod {ι : Type*} (s : Finset ι) (f : ι → Hall k) (m : ι → ℕ)
    (hf : ∀ i, IsHomog (m i) (f i)) :
    IsHomog (∑ i ∈ s, m i) (∏ i ∈ s, f i) ∧
      specialize (∑ i ∈ s, m i) (∏ i ∈ s, f i) = ∏ i ∈ s, specialize (m i) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using isHomog_one, by simpa using specialize_one⟩
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha, prod_insert ha]
    exact ⟨isHomog_mul (hf a) ih.1, by rw [specialize_mul (hf a), ih.2]⟩

/-- The specialisation is additive and commutes with integer multiples. -/
theorem specialize_add (n : ℕ) (f h : Hall k) :
    specialize n (f + h) = specialize n f + specialize n h := by
  simp [specialize, add_div]

theorem specialize_sum {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → Hall k) :
    specialize n (∑ i ∈ s, f i) = ∑ i ∈ s, specialize n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [specialize]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, specialize_add, ih]

theorem specialize_zsmul (n : ℕ) (z : ℤ) (f : Hall k) :
    specialize n (z • f) = z • specialize n f := by
  change (z • f (idClass k n)) / qFact k n = z • (f (idClass k n) / qFact k n)
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_div_assoc]

/-- The Jacobi–Trudi matrix of trivial characters, `[h_{ℓ_i - c}]` (and `0` for `c > ℓ_i`). -/
noncomputable def jtMatrix {N : ℕ} (ℓ : Fin N → ℕ) : Matrix (Fin N) (Fin N) (Hall k) :=
  .of fun i c => if (c : ℕ) ≤ ℓ i then triv (ℓ i - c) else 0

/-- **The bridge from class functions to numbers.** The specialisation of the Jacobi–Trudi
determinant `det [h_{ℓ_i - c}]` of trivial characters, in degree `∑ ℓ_i - ∑ c`, is the numeric
determinant `det [1 / (q;q)_{ℓ_i - c}]`: the determinant whose `q`-analogue Jacobi–Trudi evaluation
is `HookRH.qHookProd_mul_det_qJacobiTrudi`. -/
theorem specialize_det_jtMatrix {N : ℕ} (ℓ : Fin N → ℕ) :
    specialize (∑ i, ℓ i - ∑ c : Fin N, (c : ℕ)) (jtMatrix (k := k) ℓ).det =
      (Matrix.of fun i c : Fin N => if (c : ℕ) ≤ ℓ i then 1 / qFact k (ℓ i - c) else 0).det := by
  rw [det_apply, det_apply, specialize_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, specialize_zsmul]
  congr 1
  by_cases hσ : ∀ i : Fin N, (i : ℕ) ≤ ℓ (σ i)
  · -- All factors are trivial characters, of total degree `∑ ℓ_i - ∑ c`.
    have h_entries : ∏ i, jtMatrix (k := k) ℓ (σ i) i = ∏ i, triv (k := k) (ℓ (σ i) - i) :=
      prod_congr rfl fun i _ => by simp only [jtMatrix, of_apply, if_pos (hσ i)]
    have h_deg : ∑ i : Fin N, (ℓ (σ i) - (i : ℕ)) = ∑ i, ℓ i - ∑ c : Fin N, (c : ℕ) := by
      have h_sum : ∑ i : Fin N, ℓ (σ i) = ∑ i, ℓ i := Equiv.sum_comp σ ℓ
      have h_le : ∑ i : Fin N, (i : ℕ) ≤ ∑ i : Fin N, ℓ (σ i) := sum_le_sum fun i _ => hσ i
      rw [← h_sum, eq_tsub_iff_add_eq_of_le h_le, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => Nat.sub_add_cancel (hσ i)
    rw [h_entries, ← h_deg, (specialize_prod univ _ _ fun i => isHomog_triv _).2]
    refine prod_congr rfl fun i _ => ?_
    simp only [of_apply, if_pos (hσ i), specialize_triv]
  · -- Some factor vanishes on both sides.
    obtain ⟨i, hi⟩ := not_forall.1 hσ
    have h0 : jtMatrix (k := k) ℓ (σ i) i = 0 := by simp only [jtMatrix, of_apply, if_neg hi]
    rw [prod_eq_zero (f := fun j => jtMatrix (k := k) ℓ (σ j) j) (mem_univ i) h0,
      prod_eq_zero (f := fun j => (Matrix.of fun i c : Fin N =>
        if (c : ℕ) ≤ ℓ i then 1 / qFact k (ℓ i - c) else 0) (σ j) j) (mem_univ i)
        (by simp only [of_apply, if_neg hi])]
    simp [specialize]

end HookRH.HallIdentity
