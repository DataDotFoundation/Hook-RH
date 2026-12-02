/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.Skeleton.GramPlaces
import New.OneLift.LiftVolumeHeight

/-!
# The cost of one lift, place by place

The lower bound of the GRH proof needs the height of `Z_j(1) / Z_j(ξ_ι^j)`, the ratio of the Gram
determinants of the `j`-th single lift at the trivial twist and at the twist `ξ_ι^j`
(`New.Data.heightLe_liftDeterminant_ratio`). Its proof writes the ratio as
`det(pr U_{ξ_ι^j}) / det(pr U_1)` times a power of a ratio of Hecke values, where `pr U_ϑ` is the
compression of a comparison operator to the lifts (`New.Data.liftCompression`), and bounds the
comparison determinant `Δ(ϑ) = det(pr U_ϑ)`

* at the archimedean places, at the trivial twist: `‖σ Δ(1)‖ ≤ e^{3dA}`
  (`IsComparisonOperator.norm_map_det_liftCompression_le`);
* at `ι`, at the twist `ξ_ι^j`: `‖ι Δ(ξ_ι^j)‖ ≤ e^{d r β_ℓ}`
  (`IsComparisonOperator.norm_padic_det_liftCompression_le`).

This is the pattern of `HookRH.GramPlaces.LocalTwistedLe`, with the local twist `1` at the
archimedean places and `ξ_ι^j` at `ι`, the same as for the Gram determinant of the lifts in
Theorem C. This file states it so:

* `localTwistedLe_comparisonDet`: the comparison determinant has local bounds at every place, with
  budget `3dA + d r B`, `B` the denominator budget;
* `heightLe_comparisonDet_ratio`: hence, by `HookRH.GramPlaces.heightLe_twist_ratio`, the height of
  `Δ(ξ_ι^j) / Δ(1)`, the step `h_height` of `New.Data.heightLe_liftDeterminant_ratio`.

What remains is the ratio of Hecke values (`New.Data.heckeValueProd`), a global quantity whose height
is where the size of derivatives at the archimedean places and the prime sums at the finite places
meet (`New.Data.directionAmount`).
-/

open Real Module New New.Data HookRH.GramPlaces TauCeti

namespace HookRH.LiftCostPlaces

variable {P : Parameters} {D : Data P}

/-- **The comparison determinant, place by place.** For a regular family of twists `ξ_ι = θ ι` and a
lift index `j`, the comparison determinant `Δ(ϑ) = det(pr U_ϑ)` has, at every place, a local bound at
the local twist (`1` at an archimedean place, `ξ_ι^j` at `ι`), with budget `3dA` at the archimedean
places and `d r B` in total at the finite ones. Here `d` is the dimension of the good forms on
`W_j`, `A = f m b log² b`, `r = D.r` and `B = D.denominatorBudget`. -/
theorem localTwistedLe_comparisonDet {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.IsRegularFamily θ)
    (j : D.LiftIndex) :
    ∃ b : Place → ℝ,
      LocalTwistedLe (fun ι => (θ ι).powTwist j)
        (fun ϑ : D.Twist => (liftCompression (comparisonOp j) ϑ).det) b ∧
      BudgetLe b (finrank ℂ (D.goodForms (D.spaceW j)) * (3 * (D.f * D.m * D.b * D.logB ^ 2)))
        (finrank ℂ (D.goodForms (D.spaceW j)) * (D.r * D.denominatorBudget)) := by
  obtain ⟨β, hβ_sum, hβ_denom⟩ := hθ.exists_denominator_bound j
  have hU : IsComparisonOperator j (comparisonOp j) := isComparisonOperator_comparisonOp j
  set d : ℕ := finrank ℂ (D.goodForms (D.spaceW j))
  refine ⟨fun v => match v with
    | .inl _ => d * (3 * (D.f * D.m * D.b * D.logB ^ 2))
    | .inr ι => d * (D.r * β ι.prime), ?_, fun σ => le_rfl,
      fun l => d * (D.r * β l), fun ι => le_rfl, fun U hU' => ?_⟩
  · rintro (σ | ι)
    · exact hU.norm_map_det_liftCompression_le σ
    · exact hU.norm_padic_det_liftCompression_le ((θ ι).powTwist j) ι (hθ.coprime ι)
        (hβ_denom ι).clearsProjection
  · rw [← Finset.mul_sum, ← Finset.mul_sum]
    gcongr
    exact hβ_sum U hU'

/-- **The height of the comparison-determinant ratio**, from the local bounds by the product
pattern `HookRH.GramPlaces.heightLe_twist_ratio`: `Δ(ξ_ι^j) / Δ(1)` has height at most
`3dA + d r B`. -/
theorem heightLe_comparisonDet_ratio {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.IsRegularFamily θ)
    (j : D.LiftIndex) (h_one : (liftCompression (comparisonOp j) (1 : D.Twist)).det ≠ 0) :
    HeightLe (fun ι => (liftCompression (comparisonOp j) ((θ ι).powTwist j)).det /
        (liftCompression (comparisonOp j) (1 : D.Twist)).det)
      (finrank ℂ (D.goodForms (D.spaceW j)) * (3 * (D.f * D.m * D.b * D.logB ^ 2)) +
        finrank ℂ (D.goodForms (D.spaceW j)) * (D.r * D.denominatorBudget)) := by
  obtain ⟨b, hb, h_budget⟩ := localTwistedLe_comparisonDet hθ j
  exact heightLe_twist_ratio (θ := fun ι => (θ ι).powTwist j)
    (Δ := fun ϑ : D.Twist => (liftCompression (comparisonOp j) ϑ).det) hb h_budget h_one

end HookRH.LiftCostPlaces
