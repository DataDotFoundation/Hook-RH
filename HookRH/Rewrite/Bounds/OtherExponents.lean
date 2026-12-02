/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import New.Congruences.FitTwistsExist
import New.Congruences.FirstOrder.DenominatorBound

/-!
# The exponents `2000` and `4000`, made explicit

Besides the three uses of `x^999` (`HookRH.ExplicitExponents`), the condensed proof declares two
families of numbers negligible with large exponents, through `New.Data.le_of_hasLogBound`:

* the `l`-adic valuations of the bound `oddClassBound D` for odd Galois cohomology classes, with the
  exponent `2000` (`New.Selmer.isNegligible_padicValNat_oddClassBound`);
* the denominator errors `denominatorError D l`, with the exponent `4000`
  (`New.Selmer.isNegligible_denominatorError`).

The same proofs give `298` (`isNegligible_padicValNat_oddClassBound_298`) and `918`
(`isNegligible_denominatorError_918`); with the proof's own size estimates, `297` and `917` fail. The
constant of the denominator errors is driven by `halfGap ^ 22 ≈ x ^ 880`, not by the odd class bound.
Both families are compared with the denominator budget, of the size of `b`, and not with `x₁`.
-/

open New Selmer Data Finset Real

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

namespace HookRH.OtherExponents

/-- The odd class bound is negligible with the exponent `298`, against `2000` in the proof. -/
theorem isNegligible_padicValNat_oddClassBound_298 {P : Parameters} (D : Data P) :
    D.IsNegligible 298 fun l : ℕ ↦ padicValNat l (oddClassBound D) := by
  refine ⟨fun T hT ↦ ?_⟩
  calc ∑ l ∈ T, (padicValNat l (oddClassBound D) : ℝ) * log l
      ≤ log (2 ^ (4 * (D.cyclotomicConductor + D.t + 3) ^ 27) * NumberField.classNumber D.E : ℕ) :=
        sum_padicValNat_mul_log_le T hT (oddClassBound_le D)
    _ = 4 * (D.cyclotomicConductor + D.t + 3) ^ 27 * log 2 + log (NumberField.classNumber D.E) := by
        generalize D.cyclotomicConductor = c
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          log_mul (by positivity) (Nat.cast_ne_zero.mpr (NumberField.classNumber_ne_zero D.E)),
          log_pow]
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    _ ≤ 4 * (D.cyclotomicConductor + D.t + 3) ^ 27 * log 2 + D.x ^ 30 :=
      add_le_add_right D.log_classNumber_le _
    _ ≤ D.x ^ 298 := D.le_of_hasLogBound

/-- The denominator errors are negligible with the exponent `918`, against `4000` in the proof. -/
theorem isNegligible_denominatorError_918 {P : Parameters} (D : Data P) :
    D.IsNegligible 918 fun l : ℕ ↦ (denominatorError D l).toReal := by
  refine ⟨fun T hT ↦ ?_⟩
  let c : ℝ := 8 * D.f * D.t + 2 + ((4 * D.t + 1) * D.halfGap ^ 22 + D.halfGap)
  calc ∑ l ∈ T, (denominatorError D l).toReal * log l
      = D.t * ∑ l ∈ T, (padicValNat l (oddClassBound D) : ℝ) * log l +
          c * ∑ l ∈ T, (padicValNat l D.chosenGroupOrder : ℝ) * log l := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [denominatorError_eq_natCast, ENNReal.toReal_natCast]
        push_cast [c]
        ring
    _ ≤ D.t * D.x ^ 298 + c * log D.chosenGroupOrder := by
        grw [(isNegligible_padicValNat_oddClassBound_298 D).sum_mul_log_le T hT,
          sum_padicValNat_mul_log_le T hT le_rfl]
    _ ≤ D.x ^ 918 := D.le_of_hasLogBound

end HookRH.OtherExponents
