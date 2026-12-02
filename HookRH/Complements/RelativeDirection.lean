/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.InfinitePlaces.OneRowHooks
import HookRH.Layers.Places.CentredWeights
import HookRH.Complements.RelativeFock
/-!
# The archimedean local term in the relative Fock language

The archimedean local term of the direction amount (`HookRH.DirectionPlaces.localDirection`) is
`δ_∞ = ∑_τ jetSize(κ_τ)`, with `jetSize j = log j! + j log (M / Ω)`, and `j!` the hook number of the
one-row diagram `(j)` (`HookRH.jetSize_eq_log_hookProd`). The weights `κ_τ = D.weight τ` depend on the
infinite place `τ`. Split them, as in `HookRH/Layers/Places/CentredWeights.lean`, into their mean `κ̄` and a centred
part `κ̃_τ` with `∑_τ κ̃_τ = 0`. Then

  `δ_∞ = f (log Γ(κ̄ + 1) + κ̄ log (M / Ω)) + ∑_τ log (Γ(κ̄ + 1 + κ̃_τ) / Γ(κ̄ + 1))`

(`localDirection_none_eq_mean_add_relative`): a term for the mean weight, the same at every place,
plus the logarithm of a relative Mellin moment, in which all the dependence on the place sits. The
linear term `κ_τ log (M / Ω)` sees only the mean, as `∑_τ κ̃_τ = 0`.

The relative moment is the one-row (`q = 1`) case of the tower moments of the relative Fock space,
`RelativeFock.towerMellin` (`localDirection_none_eq_towerMellin`): numbering the places by `Fin f`,

  `δ_∞ = f (log Γ(κ̄ + 1) + κ̄ log (M / Ω)) + log towerMellin κ̄ Δ 1 κ`.

This is the first quantity used by the GRH proof that is written in the relative Fock language.
-/

open Finset Real New

namespace HookRH.RelativeDirection

variable {P : Parameters} (D : Data P)

/-- The weights `κ_τ` as real numbers. -/
noncomputable def weightR (τ : D.Φ) : ℝ := D.weight τ

/-- The mean weight `κ̄`. -/
noncomputable def meanWeight : ℝ := Centred.mean (weightR D)

/-- The centred weight `κ̃_τ = κ_τ - κ̄`. -/
noncomputable def centredWeight (τ : D.Φ) : ℝ := Centred.centre (weightR D) τ

theorem meanWeight_nonneg : 0 ≤ meanWeight D := by
  unfold meanWeight Centred.mean weightR
  positivity

/-- `jetSize j = log Γ(j + 1) + j log (M / Ω)`. -/
theorem jetSize_eq_log_Gamma (j : ℕ) :
    D.jetSize j = log (Real.Gamma (j + 1)) + j * log (D.M / P.bigOmega D.towerExp) := by
  rw [Real.Gamma_nat_eq_factorial]
  rfl

/-- **The archimedean local term, mean plus relative moment.** With `κ̄` the mean weight and
`κ̃_τ` the centred weights,
`δ_∞ = f (log Γ(κ̄ + 1) + κ̄ log (M / Ω)) + ∑_τ log (Γ(κ̄ + 1 + κ̃_τ) / Γ(κ̄ + 1))`, where `f` is the
number of infinite places. -/
theorem localDirection_none_eq_mean_add_relative :
    DirectionPlaces.localDirection D none =
      Fintype.card D.Φ * (log (Real.Gamma (meanWeight D + 1)) +
        meanWeight D * log (D.M / P.bigOmega D.towerExp)) +
      ∑ τ : D.Φ, log (Real.Gamma (meanWeight D + 1 + centredWeight D τ) /
        Real.Gamma (meanWeight D + 1)) := by
  have hΓ_pos (x : ℝ) (hx : 0 ≤ x) : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h_split (τ : D.Φ) : (D.weight τ : ℝ) = meanWeight D + centredWeight D τ :=
    (Centred.mean_add_centre (weightR D) τ).symm
  have h_sum_centre : ∑ τ : D.Φ, centredWeight D τ = 0 := Centred.sum_centre (weightR D)
  have h_term (τ : D.Φ) :
      D.jetSize (D.weight τ) =
        (log (Real.Gamma (meanWeight D + 1)) + meanWeight D * log (D.M / P.bigOmega D.towerExp)) +
        (log (Real.Gamma (meanWeight D + 1 + centredWeight D τ) / Real.Gamma (meanWeight D + 1)) +
          centredWeight D τ * log (D.M / P.bigOmega D.towerExp)) := by
    have h_pos : 0 < Real.Gamma (meanWeight D + 1 + centredWeight D τ) := by
      have := hΓ_pos (D.weight τ) (Nat.cast_nonneg _)
      rwa [h_split, add_right_comm] at this
    rw [jetSize_eq_log_Gamma, h_split, log_div h_pos.ne' (hΓ_pos _ (meanWeight_nonneg D)).ne',
      add_right_comm (meanWeight D) (centredWeight D τ) 1]
    ring
  simp only [DirectionPlaces.localDirection, h_term, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← sum_mul, h_sum_centre, zero_mul, add_zero]
  ring

/-- **The archimedean local term as a tower moment of the relative Fock space.** Numbering the
infinite places by `e : D.Φ ≃ Fin f`, `δ_∞ = f (log Γ(κ̄ + 1) + κ̄ log (M / Ω)) + log towerMellin κ̄ Δ 1 κ`:
the relative part is the one-row (`q = 1`) moment `RelativeFock.towerMellin`, at the weights read
through `e`, for any step `Δ`. -/
theorem localDirection_none_eq_towerMellin {f : ℕ} [NeZero f] (e : D.Φ ≃ Fin f) (Δ : ℝ) :
    DirectionPlaces.localDirection D none =
      f * (log (Real.Gamma (meanWeight D + 1)) +
        meanWeight D * log (D.M / P.bigOmega D.towerExp)) +
      log (RelativeFock.towerMellin (meanWeight D) Δ 1 (fun _ v => weightR D (e.symm v))) := by
  have h_card : Fintype.card D.Φ = f := by simpa using Fintype.card_congr e
  have hΓ (x : ℝ) (hx : 0 ≤ x) : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  -- The centring of `κ ∘ e⁻¹` on `Fin f` is the centred weight.
  have h_center (v : Fin f) :
      RelativeFock.center (fun v => weightR D (e.symm v)) v = centredWeight D (e.symm v) := by
    simp only [RelativeFock.center, centredWeight, Centred.centre, Centred.mean, h_card]
    congr 2
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have h_pos (τ : D.Φ) : 0 < Real.Gamma (meanWeight D + 1 + centredWeight D τ) := by
    have := hΓ (D.weight τ) (Nat.cast_nonneg _)
    rwa [show (D.weight τ : ℝ) = meanWeight D + centredWeight D τ from
      (Centred.mean_add_centre (weightR D) τ).symm, add_right_comm] at this
  rw [localDirection_none_eq_mean_add_relative, h_card]
  congr 1
  simp only [RelativeFock.towerMellin, range_one, prod_singleton, Nat.cast_zero, mul_zero,
    add_zero, RelativeFock.relativeMellin, h_center]
  rw [log_prod (fun v _ => (div_pos (h_pos _) (hΓ _ (meanWeight_nonneg D))).ne')]
  exact (Fintype.sum_equiv e _ _ (fun τ => by simp)).trans rfl

end HookRH.RelativeDirection
