/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Complements.CentredWeil
import Lib.Weil.Construction.ThetaJets

/-!
# Rational vectors in the homogeneous coordinates (`New.vecAtPoint_eq_adelicSum`, centred)

In `Lib.Weil.Construction.ThetaJets`, for a standard space `V` (signs `+1`, point `1`), the adelic
vector of a rational `γ ∈ Eⁿ` is split by `New.adelicSum` into its finite image and its real image

  `New.realImage γ (τ, i) = √(2π Im τ(ȷ)) · τ(γ_i) = κ_τ⁻¹ · τ(γ_i)`   (`realImage_eq`),

a different scale at each infinite place `τ`. The file's results on theta functions and
semicharacters (`New.entireTheta_translate_finiteImage`, `New.semichar_finiteImage`) are proved
through this splitting (`New.vecAtPoint_eq_adelicSum`).

In the homogeneous coordinates `HookRH.CentredAdelicSum.centredSum` the real image is

  `centredImage γ (τ, i) = κ̄⁻¹ · τ(γ_i)`,

the Minkowski embedding of `γ` with the same scale `κ̄⁻¹` at every place:

* `vecAtPoint_eq_centredSum`: the centred form of `New.vecAtPoint_eq_adelicSum`.
* `relInv_centredImage`: the two real images differ by the relative scaling `D`.
* `centredImage_smul_apply`: multiplication by `c ∈ E` acts at `τ` by `τ(c)`, as before.
* `beta_centredImage_mul_finite_eq_one`: the product formula for the Heisenberg cocycle on
  rational vectors, behind `New.semichar_finiteImage`, read in the homogeneous coordinates. The
  real factor is now the cocycle of `relHeisenberg`, the one that carries the relative scales
  `ρ_τ`.
* `centredTheta_translate_finiteImage`: the centred form of `New.entireTheta_translate_finiteImage`.
  With `centredTheta f z = entireTheta f (D z)`, the theta function in coordinates scaled by `κ̄`
  at every place, translation by the finite image of `γ` is the twisted translation by
  `−centredImage γ` for the pulled-back form `B_D(l, z) = B(Dl, Dz)`, which is
  `∑ ρ_τ⁻² l̄ z` for the standard `B` (`pullForm_relInvCLM_apply`). The translation vector is now
  homogeneous across the places; the relative scales sit in the form.
-/

open New NumberField Fock Heisenberg

namespace HookRH.CentredAdelicSum

variable {E n : Type} [Field E] [CMType E] [WeilData E]

/-- The real image of a rational vector in the homogeneous coordinates:
`κ̄⁻¹ · τ(γ_i)` at `(τ, i)`, with the same scale at every place. -/
noncomputable def centredImage (γ : n → E) (p : InfinitePlace E × n) : ℂ :=
  (commonScale E : ℂ)⁻¹ * Φ p.1 (γ p.2)

omit [WeilData E] in
theorem toAdele_fst_apply (c : E) (τ : InfinitePlace E) : (toAdele c).1 τ = Φ τ c := by
  simp [toAdele]

/-- The real image of `New.ThetaJets`: `κ_τ⁻¹ · τ(γ_i)` at `(τ, i)`. -/
theorem realImage_eq (γ : n → E) (p : InfinitePlace E × n) :
    realImage γ p = (kappa E p.1 : ℂ)⁻¹ * Φ p.1 (γ p.2) := by
  rw [realImage, realCoord, Function.comp_apply, toAdele_fst_apply, scaleIdele_fst, div_eq_inv_mul]

/-- The two real images differ by the relative scaling `D`: `D (centredImage γ) = realImage γ`. -/
theorem relInv_centredImage (γ : n → E) : relInv E n (centredImage γ) = realImage γ := by
  funext p
  rw [relInv_apply, centredImage, realImage_eq, kappa_eq, Complex.ofReal_mul, mul_inv, ← mul_assoc,
    mul_comm (relScale E p.1 : ℂ)⁻¹]

theorem centredImage_apply (γ : n → E) (p : InfinitePlace E × n) :
    centredImage γ p = (commonScale E : ℂ)⁻¹ * Φ p.1 (γ p.2) := rfl

/-- Multiplication by `c ∈ E` acts on the centred image at `τ` by `τ(c)`, as on the real image
(`New.realImage_smul_apply`). -/
theorem centredImage_smul_apply (c : E) (γ : n → E) (p : InfinitePlace E × n) :
    centredImage (c • γ) p = Φ p.1 c * centredImage γ p := by
  simp only [centredImage, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

variable [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-- **`New.vecAtPoint_eq_adelicSum` in the homogeneous coordinates.** For a standard space, the
adelic vector of a rational `γ` is `centredSum (centredImage γ, finiteImage γ)`: its real part is
the Minkowski embedding of `γ` scaled by `κ̄⁻¹`, the same at every infinite place. -/
theorem vecAtPoint_eq_centredSum (γ : n → E) (V : Space E n ε) [V.IsStd] :
    V.vecAtPoint γ = (centredSum E n ε).equiv (centredImage γ, finiteImage γ) := by
  rw [centredSum_equiv, relInv_centredImage]
  exact vecAtPoint_eq_adelicSum γ V

/-- **The product formula on rational vectors, in the homogeneous coordinates.** For rational
`x, y`, the cocycle of the relative real datum at their centred images times the finite cocycle at
their finite images is `1`. -/
theorem beta_centredImage_mul_finite_eq_one (V : Space E n ε) [V.IsStd] (x y : n → E) :
    (relHeisenberg E n ε).β (centredImage x) (centredImage y) *
      (stdLattice.finHeisenberg E n).β (finiteImage x) (finiteImage y) = 1 := by
  have h := Space.beta_vecAtPoint_eq_one V x y
  rwa [vecAtPoint_eq_centredSum x V, vecAtPoint_eq_centredSum y V,
    OrthogonalSum.beta_equiv] at h

/-! ## Theta functions in the homogeneous coordinates -/

variable (E n) in
/-- `D` as a continuous complex-linear map. -/
noncomputable def relInvCLM : (InfinitePlace E × n → ℂ) →L[ℂ] (InfinitePlace E × n → ℂ) where
  toFun := relInv E n
  map_add' := map_add _
  map_smul' c y := by
    funext p
    simp only [relInv_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact mul_left_comm _ _ _
  cont := (relInv E n).continuous

omit [Fintype n] [DecidableEq n] in
@[simp]
theorem relInvCLM_apply (y : InfinitePlace E × n → ℂ) : relInvCLM E n y = relInv E n y := rfl

/-- The theta function of `f` in the homogeneous coordinates: `entireTheta f (D z)`. At every place
its argument is the real coordinate divided by the common scale `κ̄`. -/
noncomputable def centredTheta {V : Space E n ε} (f : 𝒮 V) (z : InfinitePlace E × n → ℂ) : ℂ :=
  Space.entireTheta f (relInv E n z)

omit [DecidableEq n] in
/-- The pulled-back form: for the standard `B l z = l* z`, `B_D l z = ∑_{(τ,i)} ρ_τ⁻² l̄ z`. The
relative scales of the places appear here. -/
theorem pullForm_relInvCLM_apply {B : RealComplexForm (InfinitePlace E × n → ℂ)}
    (hB : ∀ l z : InfinitePlace E × n → ℂ, B l z = star l ⬝ᵥ z) (l z : InfinitePlace E × n → ℂ) :
    B.pullForm (relInvCLM E n) l z =
      ∑ p, ((relScale E p.1 : ℂ)⁻¹ ^ 2) * (star (l p) * z p) := by
  rw [RealComplexForm.pullForm_apply_apply, relInvCLM_apply, relInvCLM_apply, hB, dotProduct]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Pi.star_apply, relInv_apply, star_mul', Complex.star_def, map_inv₀,
    Complex.conj_ofReal]
  ring

/-- **`New.entireTheta_translate_finiteImage` in the homogeneous coordinates.** For a standard space
and the standard form `B`, translating `f` by the finite image of `γ` acts on its centred theta
function as the twisted translation by `−centredImage γ` (the Minkowski embedding of `γ` scaled by
`κ̄⁻¹` at every place) for the pulled-back form `B_D`. -/
theorem centredTheta_translate_finiteImage (γ : n → E) (V : Space E n ε)
    {B : RealComplexForm (InfinitePlace E × n → ℂ)}
    (hB : ∀ l z : InfinitePlace E × n → ℂ, B l z = star l ⬝ᵥ z) [V.IsStd] (f : 𝒮 V) :
    centredTheta (V.ϱ (finVec (finiteImage γ)) f) =
      thetaShift (B.pullForm (relInvCLM E n)) (-centredImage γ) (centredTheta f) := by
  funext z
  have h := congrFun (entireTheta_translate_finiteImage γ V hB f) (relInv E n z)
  rw [centredTheta, h, thetaShift_apply, thetaShift_apply]
  simp only [centredTheta, RealComplexForm.pullForm_apply_apply,
    relInvCLM_apply, map_neg, map_add, relInv_centredImage, neg_apply]

end HookRH.CentredAdelicSum
