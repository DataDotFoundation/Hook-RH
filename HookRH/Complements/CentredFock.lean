/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Complements.CentredAdelicSum
/-!
# A place-homogeneous identification of the adelic Fock model

`New.adelicSum E s` identifies the adelic Heisenberg datum on `𝔸^n` with the product of the
standard real datum `New.Fock.realHeisenberg` (the same at every infinite place) and the finite
one, by `y ↦ κ · y`. Its infinite components split as `κ_w = κ̄ · ρ_w`, a common scale times a
relative scale of product one (`HookRH.CentredAdelicSum`).

This file moves the relative scale out of the identification and into the real datum.

1. **The homogeneous identification** (`centredSum`). Pull the standard real datum back along
   `D : y_{(w,i)} ↦ ρ_w⁻¹ y_{(w,i)}` (`relInv`), giving the datum `relHeisenberg` with vacuum
   `relVac`: at place `w` its Gaussian has width `ρ_w` (`relVac_apply`). Then
   `centredSum = adelicSum ∘ (D × id)` is again an orthogonal sum for the adelic datum, and at
   every infinite place it is the multiplication by the common scale `κ̄` alone
   (`centredSum_equiv_fst`): the identification no longer depends on the place.
2. **The comparison** (`modelEquiv`). Transport along `D` is an isomorphism between the model of
   the standard real datum (the GRH formalisation's archimedean Fock space) and the model of
   `relHeisenberg`, `v ↦ v ∘ D`. `D` has product one in each coordinate `i`
   (`HookRH.CentredAdelicSum.prod_relScale`), and it carries the Lebesgue-type measure of the
   standard model to that of the new one.

The pull-back of a Heisenberg datum and its vacuum along an isomorphism (`Heisenberg.comap`,
`isVacuum_comap`) is proved in general first. Nothing in the GRH formalisation is changed.
-/

open MeasureTheory MeasureTheory.Measure New New.Heisenberg New.Heisenberg.IsVacuum

namespace HookRH

/-! ## Pulling a Heisenberg datum back along an isomorphism -/

section Comap

variable {W W' : Type*} [AddCommGroup W] [TopologicalSpace W] [AddCommGroup W']
  [TopologicalSpace W']

/-- The pull-back `β'(x, y) = β(φ x, φ y)` of a Heisenberg datum along `φ : W' ≃ W`. -/
def _root_.New.Heisenberg.comap (H : Heisenberg W) (φ : W' ≃ₜ+ W) : Heisenberg W' where
  β x y := H.β (φ x) (φ y)
  add_left x x' y := by rw [map_add, H.add_left]
  add_right x y y' := by rw [map_add, H.add_right]
  self_eq_one x := H.self_eq_one _
  norm_eq_one x y := H.norm_eq_one _ _
  cont := H.cont.comp ((φ.continuous.comp continuous_fst).prodMk (φ.continuous.comp continuous_snd))

@[simp]
theorem _root_.New.Heisenberg.comap_β (H : Heisenberg W) (φ : W' ≃ₜ+ W) (x y : W') :
    (H.comap φ).β x y = H.β (φ x) (φ y) := rfl

variable [MeasurableSpace W] [BorelSpace W] [MeasurableSpace W'] [BorelSpace W']

/-- **The pulled-back vacuum.** If `e` is a vacuum for `H` and `μ`, then `e ∘ φ` is a vacuum for
the pulled-back datum and the image of `μ` under `φ⁻¹`. -/
theorem isVacuum_comap (H : Heisenberg W) (φ : W' ≃ₜ+ W) {μ : Measure W} {e : W → ℂ}
    [he : H.IsVacuum μ e] : (H.comap φ).IsVacuum (μ.map φ.symm) (e ∘ φ) where
  cont := he.cont.comp φ.continuous
  apply_zero := by simp [he.apply_zero]
  apply_neg x := by simp [he.apply_neg]
  conj_apply x := he.conj_apply _
  twisted_conv y x := by
    have hφ : MeasurableEmbedding φ.symm := φ.symm.toHomeomorph.measurableEmbedding
    rw [hφ.integral_map]
    simpa [map_add, map_sub] using he.twisted_conv (φ y) (φ x)
  integrable := by
    have hφ : MeasurableEmbedding φ.symm := φ.symm.toHomeomorph.measurableEmbedding
    rw [hφ.integrable_map_iff]
    have : (e ∘ φ) ∘ φ.symm = e := by funext z; simp
    rw [this]
    exact he.integrable

end Comap

namespace CentredAdelicSum

open NumberField Fock

variable (E : Type*) [Field E] [CMType E] [WeilData E]
  (n : Type*) [Fintype n] [DecidableEq n] (s : n → ℤˣ)

/-! ## The relative scaling `D` -/

theorem relScale_ne_zero (w : InfinitePlace E) : (relScale E w : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (relScale_pos E w).ne'

/-- `D : y_{(w,i)} ↦ ρ_w⁻¹ y_{(w,i)}`, the relative scaling of the complex coordinates. -/
noncomputable def relInv : (InfinitePlace E × n → ℂ) ≃ₜ+ (InfinitePlace E × n → ℂ) where
  toFun y p := (relScale E p.1 : ℂ)⁻¹ * y p
  invFun y p := (relScale E p.1 : ℂ) * y p
  left_inv y := by funext p; simp [relScale_ne_zero E p.1]
  right_inv y := by funext p; simp [relScale_ne_zero E p.1]
  map_add' x y := by funext p; simp [mul_add]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

omit [Fintype n] [DecidableEq n] in
@[simp]
theorem relInv_apply (y : InfinitePlace E × n → ℂ) (p : InfinitePlace E × n) :
    relInv E n y p = (relScale E p.1 : ℂ)⁻¹ * y p := rfl

omit [Fintype n] [DecidableEq n] in
@[simp]
theorem relInv_symm_apply (y : InfinitePlace E × n → ℂ) (p : InfinitePlace E × n) :
    (relInv E n).symm y p = (relScale E p.1 : ℂ) * y p := rfl

/-! ## Step 1: the homogeneous identification -/

/-- The real Heisenberg datum with the relative scale built in: the standard one pulled back
along `D`. -/
noncomputable def relHeisenberg : Heisenberg (InfinitePlace E × n → ℂ) :=
  (realHeisenberg (realSigns E s)).comap (relInv E n)

/-- Its vacuum, the standard Gaussian pulled back along `D`. -/
noncomputable def relVac : (InfinitePlace E × n → ℂ) → ℂ := realVac ∘ relInv E n

/-- Its measure, the image of the standard one under `D⁻¹`. -/
noncomputable def relVolume : Measure (InfinitePlace E × n → ℂ) :=
  (normalizedVolume (InfinitePlace E × n)).map (relInv E n).symm

instance isVacuum_relVac : (relHeisenberg E n s).IsVacuum (relVolume E n) (relVac E n) :=
  isVacuum_comap _ _

instance : IsAddHaarMeasure (relVolume E n) := by
  unfold relVolume; infer_instance

omit [DecidableEq n] in
/-- At place `w` the Gaussian of the new datum has width `ρ_w`:
`relVac y = exp(−∑_{(w,i)} ρ_w⁻² |y_{(w,i)}|² / 2)`. -/
theorem relVac_apply (y : InfinitePlace E × n → ℂ) :
    relVac E n y = Complex.exp (-(∑ p, ((relScale E p.1 : ℂ)⁻¹ ^ 2) * (star (y p) * y p)) / 2) := by
  simp only [relVac, Function.comp_apply, realVac, dotProduct, Pi.star_apply, relInv_apply,
    star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal]
  congr 3
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- `D × id`, as an isomorphism of topological groups. -/
noncomputable def relInvProd :
    (InfinitePlace E × n → ℂ) × (n → 𝔸f E) ≃ₜ+ (InfinitePlace E × n → ℂ) × (n → 𝔸f E) where
  toFun y := (relInv E n y.1, y.2)
  invFun y := ((relInv E n).symm y.1, y.2)
  left_inv y := by simp
  right_inv y := by simp
  map_add' x y := by simp
  continuous_toFun := by
    exact ((relInv E n).continuous.comp continuous_fst).prodMk continuous_snd
  continuous_invFun := by
    exact ((relInv E n).symm.continuous.comp continuous_fst).prodMk continuous_snd

/-- **The homogeneous identification**: `adelicSum ∘ (D × id)`, an orthogonal sum of the relative
real datum and the finite one. -/
noncomputable def centredSum :
    (adelicHeisenberg E s).OrthogonalSum (relHeisenberg E n s) (stdLattice.finHeisenberg E n)
      vacuumFn where
  equiv := (relInvProd E n).trans (adelicSum E s).equiv
  beta_equiv x y := (adelicSum E s).beta_equiv (relInvProd E n x) (relInvProd E n y)
  vac_equiv x := (adelicSum E s).vac_equiv (relInvProd E n x)

/-- `centredSum` is `adelicSum` after `D × id`. -/
theorem centredSum_equiv (y : (InfinitePlace E × n → ℂ) × (n → 𝔸f E)) :
    (centredSum E n s).equiv y = (adelicSum E s).equiv (relInv E n y.1, y.2) := rfl

/-- **At every infinite place, `centredSum` is the multiplication by the common scale `κ̄`.** -/
theorem centredSum_equiv_fst (y : (InfinitePlace E × n → ℂ) × (n → 𝔸f E)) (i : n)
    (w : InfinitePlace E) :
    ((centredSum E n s).equiv y i).1 w = (commonScale E : ℂ) * y.1 (w, i) := by
  rw [centredSum_equiv, adelicSum_equiv_fst]
  show (commonScale E : ℂ) * ((relScale E w : ℂ) * ((relScale E w : ℂ)⁻¹ * y.1 (w, i))) = _
  rw [← mul_assoc (relScale E w : ℂ), mul_inv_cancel₀ (relScale_ne_zero E w), one_mul]

/-- At the finite places nothing changes. -/
theorem centredSum_equiv_snd (y : (InfinitePlace E × n → ℂ) × (n → 𝔸f E)) (i : n) :
    ((centredSum E n s).equiv y i).2 = ((adelicSum E s).equiv y i).2 := by
  rw [centredSum_equiv, adelicSum_equiv_snd, adelicSum_equiv_snd]

/-! ## Step 2: the comparison of the archimedean models -/

/-- The model of the standard real datum to the model of the relative one: `v ↦ v ∘ D`. -/
noncomputable def toRel :
    Model (realHeisenberg (realSigns E s)) →L[ℂ] Model (relHeisenberg E n s) :=
  IsVacuum.transport (φ := relInv E n) (σ := RingHom.id ℂ) (fun _ _ => rfl) (fun _ => rfl)

/-- The model of the relative datum to the model of the standard one: `v ↦ v ∘ D⁻¹`. -/
noncomputable def ofRel :
    Model (relHeisenberg E n s) →L[ℂ] Model (realHeisenberg (realSigns E s)) :=
  IsVacuum.transport (φ := (relInv E n).symm) (σ := RingHom.id ℂ)
    (fun x y => by simp [relHeisenberg]) (fun x => by simp [relVac])

theorem toRel_apply (v : Model (realHeisenberg (realSigns E s))) (x : InfinitePlace E × n → ℂ) :
    toRel E n s v x = v (relInv E n x) := rfl

theorem ofRel_apply (v : Model (relHeisenberg E n s)) (x : InfinitePlace E × n → ℂ) :
    ofRel E n s v x = v ((relInv E n).symm x) := rfl

/-- **The comparison**: transport along `D` is an isomorphism between the archimedean Fock model
of the GRH formalisation and the model of the relative datum. -/
noncomputable def modelEquiv :
    Model (realHeisenberg (realSigns E s)) ≃L[ℂ] Model (relHeisenberg E n s) where
  toLinearMap := (toRel E n s).toLinearMap
  invFun := ofRel E n s
  left_inv v := by
    apply Subtype.ext; funext x
    show ofRel E n s (toRel E n s v) x = v x
    rw [ofRel_apply, toRel_apply, ContinuousAddEquiv.apply_symm_apply]
  right_inv v := by
    apply Subtype.ext; funext x
    show toRel E n s (ofRel E n s v) x = v x
    rw [toRel_apply, ofRel_apply, ContinuousAddEquiv.symm_apply_apply]
  continuous_toFun := (toRel E n s).continuous
  continuous_invFun := (ofRel E n s).continuous

theorem modelEquiv_apply (v : Model (realHeisenberg (realSigns E s)))
    (x : InfinitePlace E × n → ℂ) : modelEquiv E n s v x = v (relInv E n x) := rfl

include s in
/-- `D` carries the measure of the relative model to that of the standard one. -/
theorem measurePreserving_relInv :
    MeasurePreserving (relInv E n) (relVolume E n) (normalizedVolume (InfinitePlace E × n)) :=
  IsVacuum.measurePreserving_equiv (realHeisenberg (realSigns E s)) (relHeisenberg E n s)
    (μ := normalizedVolume (InfinitePlace E × n)) (μ' := relVolume E n) (e := realVac)
    (e' := relVac E n) (φ := relInv E n) (fun _ => rfl)

end CentredAdelicSum

end HookRH
