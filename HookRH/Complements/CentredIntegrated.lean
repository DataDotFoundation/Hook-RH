/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Complements.CentredWeil
import Lib.Weil.Construction.VacuumProjections

/-!
# The integrated action `v ⊗ f` in the homogeneous coordinates

The GRH formalisation builds vectors of `𝒮 V` from an archimedean Fock vector `v` and a vector `f`
by the integrated action `New.Space.integrated`,

  `v ⊗ f = ∫ v(x) ϱ(adelicSum (x, 0)) f dx`,

over real vectors `x` in the coordinates of `New.adelicSum`, which scale the coordinate at the
infinite place `w` by `κ_w`. Its real coordinates `New.realCoord y = y_∞ / κ_w` therefore carry a
different scale at every place. This file restates it through `centredSum`, which scales every
infinite place by the same `κ̄`.

* `centredIntegrated`: the integrated action over `centredSum`, on the relative Fock model.
* `centredIntegrated_modelEquiv`: it agrees with `New.Space.integrated` along `modelEquiv`, so every
  vector `v ⊗ f` of the proof is a `centredIntegrated` vector, and conversely.
* `centredCoord`: the homogeneous real coordinate `y_∞ / κ̄`, one scale for all places, with
  `relInv (centredCoord y) = realCoord y` (`relInv_centredCoord`).
* `rho_centredIntegrated`: the Heisenberg operator of an adelic vector `y` acts on `v ⊗ f` through
  `centredCoord y` on the relative Fock vector and through the finite part of `y` on `f`, the
  homogeneous form of `New.Space.rho_integrated_realCoord`.
* `omega_centredIntegrated`: the Weil representation acts on `v ⊗ f` by the transported real Weil
  operator `relWeil` on `v` and the finite one on `f`, the homogeneous form of
  `New.Space.omega_integrated`.
* `centredIntegrated_centredIntegrated`: `v ⊗ (w ⊗ f) = w(0) · (v ⊗ f)`.
-/

open MeasureTheory New New.Heisenberg New.Heisenberg.IsVacuum NumberField Fock

namespace HookRH.CentredAdelicSum

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

/-! ## The integrated action over `centredSum` -/

/-- The integrated action `v ⊗ f = ∫ v(z) ϱ(centredSum (z, 0)) f dz` of a vector of the relative
Fock model on `𝒮 V`. -/
noncomputable def centredIntegrated (V : Space E n s) :
    Model (relHeisenberg E n s) →L[ℂ] 𝒮 V →L[ℂ] 𝒮 V :=
  (V.heisenbergRep.left (centredSum E n s)).integrated

theorem centredIntegrated_apply (V : Space E n s) (v : Model (relHeisenberg E n s)) (f : 𝒮 V) :
    centredIntegrated V v f =
      ∫ z, v z • V.ϱ ((centredSum E n s).equiv (z, 0)) f ∂relVolume E n := rfl

/-- **The integrated action is unchanged**: `v ⊗ f` in the old coordinates is `modelEquiv v ⊗ f`
in the homogeneous ones. -/
theorem centredIntegrated_modelEquiv (V : Space E n s)
    (v : Model (realHeisenberg (realSigns E s))) (f : 𝒮 V) :
    centredIntegrated V (modelEquiv E n s v) f = V.integrated v f := by
  rw [centredIntegrated_apply]
  simp_rw [modelEquiv_apply, centredSum_equiv]
  exact (measurePreserving_relInv E n s).integral_comp (relInv E n).measurableEmbedding
    (fun x => v x • V.ϱ ((adelicSum E s).equiv (x, 0)) f)

/-- The converse reading: every `centredIntegrated` vector is an `integrated` vector. -/
theorem centredIntegrated_eq (V : Space E n s) (v : Model (relHeisenberg E n s)) (f : 𝒮 V) :
    centredIntegrated V v f = V.integrated ((modelEquiv E n s).symm v) f := by
  rw [← centredIntegrated_modelEquiv, ContinuousLinearEquiv.apply_symm_apply]

/-! ## The homogeneous real coordinate -/

variable (E n) in
/-- The archimedean part of an adelic vector in homogeneous coordinates: `y_{i,w} / κ̄`, with the
same common scale `κ̄` at every infinite place `w`. -/
noncomputable def centredCoord (y : n → 𝔸 E) (p : InfinitePlace E × n) : ℂ :=
  (y p.2).1 p.1 / (commonScale E : ℂ)

omit [Fintype n] [DecidableEq n] in
/-- **The two real coordinates differ by the relative scaling `D`**: `realCoord y = D (centredCoord
y)`, `y_∞ / κ_w = ρ_w⁻¹ · (y_∞ / κ̄)`. -/
theorem relInv_centredCoord (y : n → 𝔸 E) : relInv E n (centredCoord E n y) = realCoord y := by
  funext p
  rw [relInv_apply, centredCoord, realCoord, scaleIdele_fst, kappa_eq, Complex.ofReal_mul]
  have h₁ : (commonScale E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (commonScale_pos E).ne'
  have h₂ : (relScale E p.1 : ℂ) ≠ 0 := relScale_ne_zero E p.1
  field_simp

/-! ## The Heisenberg action on `v ⊗ f` -/

/-- **The Heisenberg action in homogeneous coordinates**: `ϱ(y)` acts on `v ⊗ f` by the relative
Heisenberg operator at `centredCoord y = y_∞ / κ̄` on `v`, and by the finite part of `y` on `f`. -/
theorem rho_centredIntegrated (V : Space E n s) (y : n → 𝔸 E) (v : Model (relHeisenberg E n s))
    (f : 𝒮 V) :
    V.ϱ y (centredIntegrated V v f) =
      centredIntegrated V (heisenbergOp (centredCoord E n y) v)
        (V.ϱ (fun i : n ↦ (0, (y i).snd)) f) := by
  obtain ⟨u, rfl⟩ := (modelEquiv E n s).surjective v
  rw [centredIntegrated_modelEquiv, ← modelEquiv_heisenbergOp, relInv_centredCoord,
    centredIntegrated_modelEquiv]
  exact V.rho_integrated_realCoord y u f

/-! ## The Weil representation and iterated integration -/

/-- **The Weil action on `v ⊗ f` in homogeneous coordinates**: for `g = (g_∞, g_f)`,
`ω(g)(v ⊗ f) = relWeil(blockU g_∞) v ⊗ ω(g_f) f`, the homogeneous form of
`New.Space.omega_integrated`. -/
theorem omega_centredIntegrated (V : Space E n s) (g : G E s) (v : Model (relHeisenberg E n s))
    (f : 𝒮 V) :
    V.ω g (centredIntegrated V v f) =
      centredIntegrated V (relWeil E n s (blockU g.fst) v) (V.ω g.snd f) := by
  obtain ⟨u, rfl⟩ := (modelEquiv E n s).surjective v
  rw [centredIntegrated_modelEquiv, relWeil_modelEquiv, centredIntegrated_modelEquiv]
  exact V.omega_integrated g u f

/-- Integrating against two relative data in turn: `v ⊗ (w ⊗ f) = w(0) · (v ⊗ f)`. -/
theorem centredIntegrated_centredIntegrated (V : Space E n s) (v w : Model (relHeisenberg E n s))
    (f : 𝒮 V) :
    centredIntegrated V v (centredIntegrated V w f) = w 0 • centredIntegrated V v f := by
  obtain ⟨u, rfl⟩ := (modelEquiv E n s).surjective v
  obtain ⟨u', rfl⟩ := (modelEquiv E n s).surjective w
  rw [centredIntegrated_modelEquiv, centredIntegrated_modelEquiv, centredIntegrated_modelEquiv,
    V.integrated_integrated, modelEquiv_apply, map_zero]

end HookRH.CentredAdelicSum
