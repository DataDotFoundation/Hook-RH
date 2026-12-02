/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import New.Determinant.Chain.NormOfChain

/-!
# The chain determinant of the GRH proof, exactly

The lower bound of the GRH proof (Theorem C) runs through the ratio `Z(ϑ) / Z(1)` of the volumes
`Z(ϑ) = det (Θ_ϑ* Θ_ϑ)` of the chain of lifts (`New.Data.chainDeterminant`), whose height it bounds
place by place (`New.Data.heightLe_chainDeterminant_one_div`). The formalization proves exact
identities for the pieces of this ratio, and only then bounds them. This file assembles them into one
exact formula (`chainDeterminant_div_one_eq`):

  `Z(ϑ) / Z(1) = (Nm Q^{e/2} ∏_{1 ≤ i < j ≤ m} ρ_{ij}(ϑ))^d ·
      ∏_{j=1}^{m} (c_Q(ϑ^j, j) / c_Q(1, j))^d · det R_j(ϑ^j) / det R_j(1)`,

where `d` is the number of target forms (`targetDim`) and

* `ρ_{ij}(ϑ)` (`New.Data.quotientRatio`) is the product over `1 ≤ z ≤ t` of the ratios
  `|L^{MQ}(z, (ν ϑ^{j-i})⁻¹) / L^M(z, ν⁻¹)|` of Hecke `L`-values, `ν` the quotient of the `j`-th and
  `i`-th lift characters: the arithmetic factor;
* `c_Q(ϑ, j)` (`New.DescentPair.twistFactor`, made explicit in `twistFactor_eq`) is
  `(Nm Q)^{r t} ∏_{w ∈ Q} ∏_{i = t+1}^{t+r} (1 - q_w^{-i})`, a product of local Euler factors at the
  places of the twist, in Tate's normalisation `∏_w ∏_i ζ_w(i)⁻¹` up to the power of `Nm Q`;
* `R_j(ϑ)` (`New.Data.rallisOnGood`) is the series of Rallis' formula for the `j`-th lift, a
  spherical Hecke operator on the target forms;
* `e` is an integer independent of `ϑ`, the accumulated exponent of the norm of the modulus in the
  exchange identities.

The unknown positive constants of the formalization (normalisations of Haar measures, the constant
`A` of the Rallis inner product formula) cancel in the ratio. Nothing in the formula is bounded.
-/

open Finset New New.Data
open scoped ComplexOrder

namespace HookRH.ExactChain

variable {P : Parameters} (D : Data P)

/-- **One lift, exactly.** For `1 ≤ j ≤ m`, the ratio of the volumes of the `j`-th lift at `ϑ ^ j`
and at the trivial twist is the ratio of the local constants `c_Q` to the power `d`, times the ratio
of the determinants of the series of Rallis' formula. The constant `A` of the inner product formula
cancels. -/
theorem liftDeterminant_div_one (j : D.LiftIndex) (ϑ : D.MFoldTwist) :
    D.liftDeterminant ϑ j / D.liftDeterminant 1 j =
      ((D.descentPair (ϑ.pow j) j).twistFactor /
          (D.descentPair ((1 : D.MFoldTwist).pow j) j).twistFactor) ^ D.targetDim *
        ((D.rallisOnGood (D.spaceY 0) (ϑ.pow j) j).det /
          (D.rallisOnGood (D.spaceY 0) ((1 : D.MFoldTwist).pow j) j).det) := by
  obtain ⟨A, hA, h⟩ := D.exists_normDet_goodLift_sq_eq j
  have h1 : D.liftDeterminant 1 j ≠ 0 := (D.liftDeterminant_pos 1 j).ne'
  simp only [liftDeterminant] at h1 ⊢
  rw [h, h]
  rw [h] at h1
  rcases Nat.eq_zero_or_pos D.targetDim with hd | hd
  · simp [hd]
  · obtain ⟨hX, hdet⟩ := mul_ne_zero_iff.1 h1
    have hAc : A * (D.descentPair ((1 : D.MFoldTwist).pow j) j).twistFactor ≠ 0 :=
      (pow_ne_zero_iff hd.ne').1 hX
    have hc : (D.descentPair ((1 : D.MFoldTwist).pow j) j).twistFactor ≠ 0 :=
      right_ne_zero_of_mul hAc
    rw [mul_pow, mul_pow, div_pow]
    field_simp

/-- At the trivial twist the set `Q` is empty, so the local constant is an empty product: `c_Q = 1`. -/
theorem twistFactor_one (j : D.LiftIndex) :
    (D.descentPair ((1 : D.MFoldTwist).pow j) j).twistFactor = 1 := by
  have hQ : _root_.IsEmpty (D.descentPair ((1 : D.MFoldTwist).pow j) j).TwistIndex := by
    change _root_.IsEmpty (((1 : D.Twist).Q : Finset (FinPlace D.E)) : Set (FinPlace D.E))
    rw [Twist.Q_one]
    exact ⟨fun x ↦ absurd x.2 (by simp)⟩
  simp [DescentPair.twistFactor, Finset.univ_eq_empty]

/-- **The chain determinant of the GRH proof, exactly.** There is an integer `e` such that for every
`m`-fold twist `ϑ`,
`Z(ϑ) / Z(1) = (Nm Q^{e/2} ∏_{i<j} ρ_{ij}(ϑ))^d · ∏_{j=1}^{m} c_Q(ϑ^j, j)^d · det R_j(ϑ^j) / det R_j(1)`:
ratios of Hecke `L`-values (`quotientRatio`), the local Euler factors `c_Q` at the places of the
twist (`New.DescentPair.twistFactor`), and the determinants of the series of Rallis' formula
(`rallisOnGood`), with no bound and no unknown constant other than the integer `e`. -/
theorem chainDeterminant_div_one_eq :
    ∃ e : ℤ, ∀ ϑ : D.MFoldTwist,
      D.chainDeterminant ϑ / D.chainDeterminant 1 =
        (((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
            ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ : ℝ) : ℂ) ^ D.targetDim *
          ∏ j : D.LiftIndex, ((D.descentPair (ϑ.pow j) j).twistFactor ^ D.targetDim *
            ((D.rallisOnGood (D.spaceY 0) (ϑ.pow j) j).det /
              (D.rallisOnGood (D.spaceY 0) ((1 : D.MFoldTwist).pow j) j).det)) := by
  obtain ⟨e, he⟩ := D.exists_div_chainDeterminant_one_eq
  refine ⟨e, fun ϑ ↦ ?_⟩
  rw [he ϑ]
  congr 1
  rw [Finset.prod_subtype (Icc 1 D.m) (p := fun j ↦ j ∈ D.LiftIndex) (fun j ↦ by
    simp [LiftIndex])]
  refine Fintype.prod_congr _ _ fun j ↦ ?_
  rw [liftDeterminant_div_one D j ϑ, twistFactor_one D j, div_one]

end HookRH.ExactChain
