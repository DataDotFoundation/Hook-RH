/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.Skeleton.ExactE
import HookRH.Rewrite.Skeleton.ExactChain
/-!
# The chain determinant of the GRH proof, with no unknown exponent

Combining the exact formula for `Z(ϑ)/Z(1)` (`HookRH.ExactChain`) with the value
`e = -2 r t m` of its exponent (`HookRH.ExactE.eChain`): the constant `c_Q` of each lift is
`(Nm Q)^{r t}` times the local Euler factors `∏_{w ∈ Q} ∏_{i = t+1}^{t+r} (1 - q_w^{-i})`
(`twistFactor_eq`), and the `m` powers `(Nm Q)^{r t d}` cancel the factor `(Nm Q)^{e d / 2}`. So

  `Z(ϑ)/Z(1) = (∏_{1 ≤ i < j ≤ m} ρ_{ij}(ϑ))^d · ∏_{j=1}^{m} E_j(ϑ)^d · det R_j(ϑ^j) / det R_j(1)`

(`chainDeterminant_div_one_eq_euler`): ratios of Hecke `L`-values, local Euler factors at the places
of the twist, `∏_{w ∈ Q} ∏_{i=t+1}^{t+r} ζ_w(i)⁻¹` in Tate's normalisation, and the determinants of the
series of Rallis' formula. No power of the norm of the modulus remains.
-/

open Finset New New.Data Fintype

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace HookRH.ExactFinal

variable {P : Parameters} (D : Data P)

/-- The local Euler factors of the `j`-th lift at the places of the twist:
`∏_{w ∈ Q} ∏_{i = t+1}^{t+r} (1 - q_w^{-i})`. -/
def eulerFactor (ϑ : D.MFoldTwist) (j : D.LiftIndex) : ℂ :=
  ∏ w : (D.descentPair (ϑ.pow j) j).TwistIndex,
    ∏ i ∈ Icc ((D.descentPair (ϑ.pow j) j).rankDiff + 1)
        ((D.descentPair (ϑ.pow j) j).rankDiff + card D.RowIndex),
      (1 - (((D.descentPair (ϑ.pow j) j).twistPlace w).q : ℂ)⁻¹ ^ i)

theorem rankDiff_descentPair (ϑ : D.TameChar) (j : ℕ) : (D.descentPair ϑ j).rankDiff = D.t := by
  simp [DescentPair.rankDiff, Fintype.card_sum]

/-- `c_Q = (Nm Q)^{r t} · E_j(ϑ)`. -/
theorem twistFactor_eq (ϑ : D.MFoldTwist) (j : D.LiftIndex) :
    (D.descentPair (ϑ.pow j) j).twistFactor =
      ((ϑ.normQ : ℕ) : ℂ) ^ (card D.RowIndex * D.t) * eulerFactor D ϑ j := by
  rw [DescentPair.twistFactor, eulerFactor, rankDiff_descentPair]
  congr 2
  simp only [TameChar.normQ, Nat.cast_prod]
  exact Finset.prod_coe_sort ϑ.Q (fun w ↦ ((w.q : ℕ) : ℂ))

theorem card_liftIndex : card D.LiftIndex = D.m := by
  simp [LiftIndex]

/-- **The chain determinant, with no unknown exponent.**
`Z(ϑ)/Z(1) = (∏_{i<j} ρ_{ij}(ϑ))^d · ∏_j E_j(ϑ)^d · det R_j(ϑ^j) / det R_j(1)`. -/
theorem chainDeterminant_div_one_eq_euler (ϑ : D.MFoldTwist) :
    D.chainDeterminant ϑ / D.chainDeterminant 1 =
      ((∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ : ℝ) : ℂ) ^ D.targetDim *
        ∏ j : D.LiftIndex, (eulerFactor D ϑ j ^ D.targetDim *
          ((D.rallisOnGood (D.spaceY 0) (ϑ.pow j) j).det /
            (D.rallisOnGood (D.spaceY 0) ((1 : D.MFoldTwist).pow j) j).det)) := by
  rw [HookRH.ExactE.div_chainDeterminant_one_eq D ϑ,
    Finset.prod_subtype (Icc 1 D.m) (p := fun j ↦ j ∈ D.LiftIndex) (fun j ↦ by simp [LiftIndex])]
  have h_lift (j : D.LiftIndex) :
      D.liftDeterminant ϑ j / D.liftDeterminant 1 j =
        (((ϑ.normQ : ℕ) : ℂ) ^ (card D.RowIndex * D.t)) ^ D.targetDim *
          (eulerFactor D ϑ j ^ D.targetDim *
            ((D.rallisOnGood (D.spaceY 0) (ϑ.pow j) j).det /
              (D.rallisOnGood (D.spaceY 0) ((1 : D.MFoldTwist).pow j) j).det)) := by
    rw [HookRH.ExactChain.liftDeterminant_div_one D j ϑ, HookRH.ExactChain.twistFactor_one D j,
      div_one, twistFactor_eq, mul_pow, mul_assoc]
  rw [Fintype.prod_congr _ _ h_lift, prod_mul_distrib, prod_const]
  -- The powers of the norm cancel: `(Nm Q)^{e/2} · (Nm Q)^{r t m} = 1` with `e = -2 r t m`.
  have hN : (0 : ℝ) < ϑ.normQ := by
    have : ϑ.normQ ≠ 0 := by
      simp [TameChar.normQ, prod_eq_zero_iff, IsDedekindDomain.HeightOneSpectrum.ne_bot]
    exact_mod_cast Nat.pos_of_ne_zero this
  have h_cancel : ((ϑ.normQ : ℝ) ^ ((HookRH.ExactE.eChain D : ℝ) / 2)) *
      (ϑ.normQ : ℝ) ^ (card D.RowIndex * D.t * D.m) = 1 := by
    have he : ((HookRH.ExactE.eChain D : ℤ) : ℝ) / 2 = -((card D.RowIndex * D.t * D.m : ℕ) : ℝ) := by
      simp only [HookRH.ExactE.eChain]
      push_cast
      ring
    rw [he, Real.rpow_neg hN.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hN.ne')]
  set ρ : ℝ := ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ
  have hc : (((ϑ.normQ : ℝ) ^ ((HookRH.ExactE.eChain D : ℝ) / 2) : ℝ) : ℂ) *
      ((ϑ.normQ : ℕ) : ℂ) ^ (card D.RowIndex * D.t * D.m) = 1 := by
    exact_mod_cast h_cancel
  have key : ((((ϑ.normQ : ℝ) ^ ((HookRH.ExactE.eChain D : ℝ) / 2) * ρ : ℝ) : ℂ)) ^ D.targetDim *
      (((((ϑ.normQ : ℕ) : ℂ) ^ (card D.RowIndex * D.t)) ^ D.targetDim) ^ D.m) =
        ((ρ : ℝ) : ℂ) ^ D.targetDim := by
    calc _ = ((ρ : ℝ) : ℂ) ^ D.targetDim * ((((ϑ.normQ : ℝ) ^ ((HookRH.ExactE.eChain D : ℝ) / 2) : ℝ) : ℂ) *
          ((ϑ.normQ : ℕ) : ℂ) ^ (card D.RowIndex * D.t * D.m)) ^ D.targetDim := by
          push_cast
          ring
      _ = _ := by rw [hc, one_pow, mul_one]
  rw [card_univ, card_liftIndex, ← mul_assoc, key]

end HookRH.ExactFinal
