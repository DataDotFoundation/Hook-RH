/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Complements.CentredThetaSum
import New.Derivatives.Field.WeilData

/-!
# For the fields of the GRH proof the scales are already homogeneous

The centred coordinates of `HookRH.CentredAdelicSum` factor the infinite components
`κ_w = (2π Im Φ_w(ȷ))^{-1/2}` of the scaling idele as `κ̄ ρ_w`, a common scale times relative
scales of product one. For the fields `E = P.E s` of the GRH formalisation, with the Weil data
`New.Parameters.instWeilDataE`, every embedding of the CM type sends `ȷ` to `i / √d`
(`New.Parameters.phi_weilData_j`). So `Im Φ_w(ȷ) = 1 / √d` at every place:

* `imJ_eq`: `Im Φ_w(ȷ) = 1/√d` for every infinite place `w`;
* `relScale_eq_one`: every relative scale is `1` (`relScale_eq_one_iff`);
* `kappa_eq_commonScale`: `κ_w = κ̄` at every place, so `centredSum = adelicSum`
  (`centredSum_eq_adelicSum`) and `centredCoord = realCoord` (`centredCoord_eq_realCoord`);
* `commonScale_inv_eq`: the homogeneous threshold `κ̄⁻¹ λ` is the per-place threshold
  `√(2π Im Φ_w(ȷ)) λ` of `New.Rows.exists_norm_modKernel_sub_fockInner_le`, and `R = 1` bounds the
  relative scales, so `exists_norm_modKernel_sub_fockInner_le_centred` is that theorem for these
  fields.

The place dependence of the archimedean scales is therefore an artefact of the general setting,
which the GRH proof's choice of `ȷ = -1/√(-d)` in the imaginary quadratic subfield already removes.
What remains place-dependent in the proof is the weights `γ_w` of the characters
(`HookRH/Layers/Places/CentredTwists.lean`).
-/

open NumberField New WeilData Real

namespace HookRH.CentredAdelicSum

variable {P : Parameters} {s : ℕ}

/-- `Im Φ_w(ȷ) = 1/√d` at every infinite place of `P.E s`. -/
theorem imJ_eq (w : InfinitePlace (P.E s)) : imJ (P.E s) w = 1 / √P.d := by
  rw [imJ, Parameters.phi_weilData_j]
  simp [Complex.div_ofReal_im]

/-- **The relative scales of the fields of the GRH proof are trivial.** -/
theorem relScale_eq_one (w : InfinitePlace (P.E s)) : relScale (P.E s) w = 1 :=
  (relScale_eq_one_iff (P.E s)).2 (fun w w' => by rw [imJ_eq, imJ_eq]) w

/-- `κ_w = κ̄` at every infinite place of `P.E s`. -/
theorem kappa_eq_commonScale (w : InfinitePlace (P.E s)) :
    kappa (P.E s) w = commonScale (P.E s) := by
  rw [kappa_eq, relScale_eq_one, mul_one]

variable {n : Type} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- The relative scaling `D` is the identity. -/
theorem relInv_eq_id (y : InfinitePlace (P.E s) × n → ℂ) : relInv (P.E s) n y = y := by
  funext p
  rw [relInv_apply, relScale_eq_one, Complex.ofReal_one, inv_one, one_mul]

/-- The homogeneous coordinate is the GRH formalisation's own: `centredCoord = realCoord`. -/
theorem centredCoord_eq_realCoord (y : n → 𝔸 (P.E s)) :
    centredCoord (P.E s) n y = realCoord y := by
  rw [← relInv_centredCoord, relInv_eq_id]

/-- The homogeneous identification is `New.adelicSum` itself. -/
theorem centredSum_eq_adelicSum (t : n → ℤˣ) (y : (InfinitePlace (P.E s) × n → ℂ) × (n → 𝔸f (P.E s))) :
    (centredSum (P.E s) n t).equiv y = (adelicSum (P.E s) t).equiv y := by
  rw [centredSum_equiv, relInv_eq_id]

/-- The homogeneous threshold is the per-place one: `κ̄⁻¹ = √(2π Im Φ_w(ȷ))` at every place. -/
theorem commonScale_inv_eq (w : InfinitePlace (P.E s)) :
    (commonScale (P.E s))⁻¹ = √(2 * π * (Φ w (WeilData.j : P.E s)).im) := by
  rw [← kappa_eq_commonScale w, kappa, inv_inv]
  rfl

end HookRH.CentredAdelicSum
