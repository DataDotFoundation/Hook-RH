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
expressions of the hook numbers (`HookRH/Tableaux/JacobiTrudi.lean`).
-/

open Module New New.Hall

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

end HookRH.HallIdentity
