/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Layers.Places.CentredScaling
import Lib.Weil.Construction.AdelicRepresentation

/-!
# The centred scaling of `New.adelicSum`

In the GRH formalisation, `New.adelicSum E s` identifies the adelic Heisenberg datum on `𝔸^n`
with the product of the real data `New.Fock.realHeisenberg (New.realSigns E s)` and the finite one.
The real data are the same at every infinite place: `New.realSigns` ignores the place. The
identification is `y ↦ κ · y`, with `κ = New.WeilData.scaleIdele E`, whose component at the
infinite place `w` is

  `κ_w = (2π Im Φ_w(ȷ))^{-1/2}`,

`ȷ` the element of the Weil data and `Φ_w` the embedding of the CM type at `w`. The numbers
`Im Φ_w(ȷ)` differ from place to place, so `κ` is where the identification depends on the place.

This file splits `κ` into a common scale and a part of product one (`HookRH.Centred`):

  `κ_w = κ̄ · ρ_w`,   `κ̄ = (∏_w κ_w)^{1/f}`,   `∏_w ρ_w = 1`,

and rewrites `New.adelicSum` accordingly (`adelicSum_equiv_fst`): at every infinite place the
identification is the relative scaling by `ρ_w` followed by the scaling by `κ̄`, the same at every
place. The relative part depends only on the ratios of the `Im Φ_w(ȷ)` (`relScale_eq`), so it
does not change when `ȷ` is multiplied by a positive scalar, and it is trivial exactly when all
`Im Φ_w(ȷ)` are equal (`relScale_eq_one_iff`).

Nothing in the GRH formalisation is changed; everything here is about its own definitions.
-/

open NumberField Real New WeilData

namespace HookRH.CentredAdelicSum

variable (E : Type*) [Field E] [CMType E] [WeilData E]

/-- `Im Φ_w(ȷ) > 0`, one number per infinite place. -/
noncomputable def imJ (w : InfinitePlace E) : ℝ := (Φ w j).im

theorem imJ_pos (w : InfinitePlace E) : 0 < imJ E w := im_pos w

/-- `κ_w = (2π Im Φ_w(ȷ))^{-1/2}`, the infinite components of `New.WeilData.scaleIdele`. -/
noncomputable def kappa (w : InfinitePlace E) : ℝ := (√(2 * π * imJ E w))⁻¹

theorem kappa_pos (w : InfinitePlace E) : 0 < kappa E w :=
  inv_pos.mpr (sqrt_pos.mpr (by have := imJ_pos E w; positivity))

theorem kappa_eq_rpow (w : InfinitePlace E) : kappa E w = (2 * π * imJ E w) ^ (-(1 / 2 : ℝ)) := by
  rw [kappa, sqrt_eq_rpow, rpow_neg (by have := imJ_pos E w; positivity)]

/-- The infinite components of the scaling idele are the `κ_w`. -/
theorem scaleIdele_fst (w : InfinitePlace E) :
    (scaleIdele E).val.1 w = (kappa E w : ℂ) := by
  rw [val_scaleIdele_fst, kappa, imJ, Complex.ofReal_inv]

/-- The common scale `κ̄`, the geometric mean of the `κ_w`. -/
noncomputable def commonScale : ℝ := Centred.geomMean (kappa E)

/-- The relative scale `ρ_w = κ_w / κ̄`. -/
noncomputable def relScale (w : InfinitePlace E) : ℝ := Centred.rel (kappa E) w

theorem commonScale_pos : 0 < commonScale E := Centred.geomMean_pos _

theorem relScale_pos (w : InfinitePlace E) : 0 < relScale E w := Centred.rel_pos _ _

/-- **The splitting**: `κ_w = κ̄ · ρ_w`. -/
theorem kappa_eq (w : InfinitePlace E) : kappa E w = commonScale E * relScale E w :=
  (Centred.geomMean_mul_rel (kappa_pos E) w).symm

/-- **Product one**: `∏_w ρ_w = 1`. -/
theorem prod_relScale : ∏ w, relScale E w = 1 := Centred.prod_rel _

/-- The relative scale depends only on the ratios of the `Im Φ_w(ȷ)`:
`ρ_w = rel(Im Φ(ȷ))_w^{-1/2}`. -/
theorem relScale_eq (w : InfinitePlace E) :
    relScale E w = Centred.rel (imJ E) w ^ (-(1 / 2 : ℝ)) := by
  have hk : kappa E = fun w => ((2 * π) • imJ E) w ^ (-(1 / 2 : ℝ)) := by
    funext w; rw [kappa_eq_rpow, Pi.smul_apply, smul_eq_mul]
  have hpos : ∀ w, 0 < ((2 * π) • imJ E) w := fun w => by
    rw [Pi.smul_apply, smul_eq_mul]; have := imJ_pos E w; positivity
  rw [relScale, hk, Centred.rel_rpow hpos, Centred.rel_smul (imJ_pos E) (by positivity)]

/-- Multiplying the numbers `Im Φ_w(ȷ)` by a common positive factor (as replacing `ȷ` by `tȷ`,
`t > 0` rational, does) leaves the relative scale unchanged. -/
theorem relScale_eq_of_smul {c : ℝ} (hc : 0 < c) (w : InfinitePlace E) :
    Centred.rel (c • imJ E) w ^ (-(1 / 2 : ℝ)) = relScale E w := by
  rw [Centred.rel_smul (imJ_pos E) hc, relScale_eq]

/-- **Homogeneity criterion**: the relative scale is trivial exactly when `Im Φ_w(ȷ)` is the same
at every infinite place. -/
theorem relScale_eq_one_iff :
    (∀ w, relScale E w = 1) ↔ ∀ w w', imJ E w = imJ E w' := by
  rw [← Centred.rel_eq_one_iff (imJ_pos E)]
  refine forall_congr' fun w => ?_
  rw [relScale_eq]
  constructor
  · intro h
    have h' := congrArg (· ^ (-2 : ℝ)) h
    simp only [one_rpow] at h'
    rwa [← rpow_mul (Centred.rel_pos _ _).le, show (-(1 / 2 : ℝ)) * -2 = 1 by norm_num,
      rpow_one] at h'
  · intro h
    rw [h, one_rpow]

variable {E} {n : Type*} [Fintype n] [DecidableEq n] (s : n → ℤˣ)

/-- **`New.adelicSum` in centred form.** At the infinite place `w`, the coordinate `y_{(w,i)}` is
scaled by the relative scale `ρ_w` (product one over the places) and then by the common scale
`κ̄` (the same at every place). -/
theorem adelicSum_equiv_fst (y : (InfinitePlace E × n → ℂ) × (n → 𝔸f E))
    (i : n) (w : InfinitePlace E) :
    ((adelicSum E s).equiv y i).1 w = (commonScale E : ℂ) * ((relScale E w : ℂ) * y.1 (w, i)) := by
  have h : ((adelicSum E s).equiv y i).1 w = (scaleIdele E).val.1 w * y.1 (w, i) := rfl
  rw [h, scaleIdele_fst, kappa_eq, Complex.ofReal_mul, mul_assoc]

/-- At the finite places `New.adelicSum` is multiplication by the finite idele `α`. -/
theorem adelicSum_equiv_snd (y : (InfinitePlace E × n → ℂ) × (n → 𝔸f E))
    (i : n) : ((adelicSum E s).equiv y i).2 = (scaleIdele E).val.2 * y.2 i := rfl

end HookRH.CentredAdelicSum
