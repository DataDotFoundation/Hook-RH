/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic.FieldSimp
import New.Reduction.Data.AdmissibleData

/-!
# The lift weights along the tower: a common part and a centred part

In the GRH formalisation the `j`-th lift of the chain `Y₀ → Y_m` has weight

  `κ_j(σ) = κ(σ) + (j + 1/2) Δ`   (`New.Data.liftWeight`),

at the infinite place `σ`, with `κ = New.Data.weight` and `Δ = New.Data.gap`. Each step of the tower
adds the same `Δ` at every place. Split across the places into a mean and a centred part
(`centre`, additive, since weights are exponents):

* `mean_liftWeight`: the mean is `mean κ + (j + 1/2) Δ`; the tower moves only the common part.
* `centre_liftWeight`: the centred part is `centre κ`, the same at every stage `j`.
* `liftWeight_eq_mean_add_centre`: `κ_j(σ) = (mean κ + (j + 1/2) Δ) + centre κ (σ)`.

So the place-dependent part of the weights is a constant of the tower; this is the additive
counterpart of the relative scales `ρ_w` of `HookRH.CentredAdelicSum`, which do not depend on `j`
either.
-/

open Finset

namespace HookRH.Centred

variable {ι : Type*} [Fintype ι]

/-- The arithmetic mean over a finite index set. -/
noncomputable def mean (x : ι → ℝ) : ℝ := (∑ w, x w) / Fintype.card ι

/-- The centred part `x_w − mean x`. -/
noncomputable def centre (x : ι → ℝ) (w : ι) : ℝ := x w - mean x

theorem sum_centre [Nonempty ι] (x : ι → ℝ) : ∑ w, centre x w = 0 := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [centre, mean, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem mean_add_centre (x : ι → ℝ) (w : ι) : mean x + centre x w = x w := by
  simp [centre]

theorem mean_add_const [Nonempty ι] (x : ι → ℝ) (c : ℝ) :
    mean (fun w => x w + c) = mean x + c := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mean, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- **A common translation changes the mean only.** -/
theorem centre_add_const [Nonempty ι] (x : ι → ℝ) (c : ℝ) :
    centre (fun w => x w + c) = centre x := by
  funext w
  simp only [centre, mean_add_const]
  ring

end HookRH.Centred

namespace HookRH.TowerWeights

open HookRH.Centred New

variable {P : Parameters} (D : Data P)

/-- `κ_j(σ) = κ(σ) + (j + 1/2) Δ`, as real numbers (`(2j + 1) Δ/2`, with `Δ/2 = halfGap`). -/
theorem liftWeight_cast (j : ℕ) (σ : D.Φ) :
    (D.liftWeight j σ : ℝ) = D.weight σ + (2 * j + 1) * D.halfGap := by
  simp [Data.liftWeight, Data.shiftedWeight]

/-- **The tower moves the common part**: the mean of `κ_j` over the places is
`mean κ + (j + 1/2) Δ`. -/
theorem mean_liftWeight (j : ℕ) :
    mean (fun σ => (D.liftWeight j σ : ℝ)) =
      mean (fun σ => (D.weight σ : ℝ)) + (2 * j + 1) * D.halfGap := by
  simp only [liftWeight_cast]
  exact mean_add_const _ _

/-- **The centred part of the lift weights is the same at every stage of the tower.** -/
theorem centre_liftWeight (j : ℕ) :
    centre (fun σ => (D.liftWeight j σ : ℝ)) = centre (fun σ => (D.weight σ : ℝ)) := by
  simp only [liftWeight_cast]
  exact centre_add_const _ _

/-- **The splitting of the lift weights**: a common part, moved by the tower, plus a centred part,
fixed along it. -/
theorem liftWeight_eq_mean_add_centre (j : ℕ) (σ : D.Φ) :
    (D.liftWeight j σ : ℝ) =
      (mean (fun σ => (D.weight σ : ℝ)) + (2 * j + 1) * D.halfGap) +
        centre (fun σ => (D.weight σ : ℝ)) σ := by
  rw [← mean_liftWeight, ← centre_liftWeight, mean_add_centre]

/-- The centred part of the weights sums to zero over the places. -/
theorem sum_centre_weight : ∑ σ, centre (fun σ => (D.weight σ : ℝ)) σ = 0 :=
  sum_centre _

end HookRH.TowerWeights
