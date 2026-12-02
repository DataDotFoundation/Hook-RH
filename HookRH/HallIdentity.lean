import Lib.LocalGL.Green.HallAlgebra
import TauCeti.LinearAlgebra.Submodule.CardFinrank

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

/-- **The Hall product at the identity.** If `f` vanishes off degree `a` and `h` off degree `b`, then
`(f * h)(1_{a+b}) = [a+b choose a]_q · f(1_a) · h(1_b)`, the Gaussian binomial counting the
`a`-dimensional subspaces of `𝔽_q^{a+b}`. -/
theorem mul_apply_idClass {f h : Hall k} {a b : ℕ} (hf : ∀ c : SimClass k, c.dim ≠ a → f c = 0)
    (hh : ∀ c : SimClass k, c.dim ≠ b → h c = 0) :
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

end HookRH.HallIdentity
