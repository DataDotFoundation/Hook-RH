/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Complements.CentredFock
/-!
# The Weil action and the theta functional in the homogeneous coordinates

`HookRH.CentredAdelicSum.centredSum` identifies the adelic datum with the product of the relative
real datum `relHeisenberg` and the finite one, by multiplication by the common scale `κ̄` at every
infinite place, and `modelEquiv` identifies the GRH formalisation's archimedean Fock model with the
model of `relHeisenberg` (`v ↦ v ∘ D`). This file shows that, through these identifications,
nothing of the adelic Weil representation changes.

* `tmul_modelEquiv`: tensor products agree, `centredSum.tmul (modelEquiv v) w = adelicSum.tmul v w`.
  Every model vector of `𝒮 V` built in the old coordinates is built the same way in the new ones.
* `modelEquiv_heisenbergOp`: `modelEquiv` intertwines the Heisenberg operators, `ρ(Dz)` with
  `ρ_rel(z)`.
* `adeleMatrix_mulVec_centredSum`: the adelic unitary group acts in the new coordinates by the same
  block-diagonal matrices as in the old ones. `D` is a scalar on the block of each place, so it
  commutes with them (`relInv_blockU_mulVec`).
* `omega_tmul`: the Weil representation `ω` of `𝒮 V` splits, in the new coordinates, as the
  transported real Weil representation `relWeil` tensored with the finite one.
* `theta_tmul_modelEquiv`: the theta functional takes the same values.
-/

open MeasureTheory New New.Heisenberg New.Heisenberg.IsVacuum NumberField Fock Matrix

namespace HookRH.CentredAdelicSum

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

variable (E n s) in
theorem centredSum_equiv_symm (x : n → 𝔸 E) :
    (centredSum E n s).equiv.symm x =
      ((relInv E n).symm ((adelicSum E s).equiv.symm x).1, ((adelicSum E s).equiv.symm x).2) := by
  apply (centredSum E n s).equiv.injective
  rw [ContinuousAddEquiv.apply_symm_apply, centredSum_equiv]
  simp

/-! ## Tensor products and Heisenberg operators -/

/-- **Tensor products agree**: a product vector of `𝒮 V` in the old coordinates is the product
vector of the transported factors in the new ones. -/
theorem tmul_modelEquiv (v : Model (realHeisenberg (realSigns E s)))
    (w : Model (stdLattice.finHeisenberg E n)) :
    (centredSum E n s).tmul (modelEquiv E n s v) w = (adelicSum E s).tmul v w := by
  ext x
  rw [OrthogonalSum.tmul_apply, OrthogonalSum.tmul_apply, centredSum_equiv_symm, modelEquiv_apply,
    ContinuousAddEquiv.apply_symm_apply]

/-- **`modelEquiv` intertwines the Heisenberg operators**: `ρ(D z)` on the standard model with
`ρ(z)` on the relative one. -/
theorem modelEquiv_heisenbergOp (z : InfinitePlace E × n → ℂ)
    (v : Model (realHeisenberg (realSigns E s))) :
    modelEquiv E n s (heisenbergOp (relInv E n z) v) = heisenbergOp z (modelEquiv E n s v) := by
  ext x
  rw [modelEquiv_apply, heisenbergOp_apply, heisenbergOp_apply, modelEquiv_apply, map_sub]
  rfl

/-! ## The action of the adelic unitary group -/

/-- `D` commutes with block-diagonal matrices: it is the scalar `ρ_w⁻¹` on the block of `w`. -/
theorem relInv_blockU_mulVec (g : GInf E s) (z : InfinitePlace E × n → ℂ) :
    relInv E n ((blockU g).val.val *ᵥ z) = (blockU g).val.val *ᵥ relInv E n z := by
  funext ⟨w, i⟩
  simp only [relInv_apply, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨w', j⟩ _ => ?_
  by_cases h : w = w'
  · subst h; ring
  · have h0 : (blockU g).val.val (w, i) (w', j) = 0 := by
      simp [val_blockU_apply_coe, blockDiagonal_apply_ne _ _ _ h]
    rw [h0]; ring

/-- **The adelic unitary group acts in the new coordinates by the same matrices**: `blockU g_∞`
on the real coordinates and `g_f` on the finite ones, exactly as for `New.adelicSum`
(`New.adeleMatrix_mulVec_adelicSum`). -/
theorem adeleMatrix_mulVec_centredSum (g : G E s) (y : (InfinitePlace E × n → ℂ) × (n → 𝔸f E)) :
    g.adeleMatrix *ᵥ (centredSum E n s).equiv y =
      (centredSum E n s).equiv ((blockU g.1).val.val *ᵥ y.1, g.2.val.val *ᵥ y.2) := by
  rw [centredSum_equiv, adeleMatrix_mulVec_adelicSum, centredSum_equiv, relInv_blockU_mulVec]

/-! ## The Weil representation -/

variable (E n s) in
/-- The real Weil representation transported to the relative model:
`u ↦ modelEquiv ∘ realWeil u ∘ modelEquiv⁻¹`. -/
noncomputable def relWeil :
    USign (realSigns E s) →* Model (relHeisenberg E n s) →L[ℂ] Model (relHeisenberg E n s) where
  toFun u := (modelEquiv E n s : _ →L[ℂ] _) ∘L realWeil u ∘L
    ((modelEquiv E n s).symm : _ →L[ℂ] _)
  map_one' := by ext v; simp
  map_mul' u u' := by ext v; simp

theorem relWeil_modelEquiv (u : USign (realSigns E s))
    (v : Model (realHeisenberg (realSigns E s))) :
    relWeil E n s u (modelEquiv E n s v) = modelEquiv E n s (realWeil u v) := by
  simp [relWeil]

/-- **The Weil representation in the new coordinates.** For `g = (g_∞, g_f)`, `ω(g)` acts on a
product vector factor by factor: by the transported real Weil operator of `blockU g_∞` and by the
finite Weil operator of `g_f`. -/
theorem omega_tmul (V : Space E n s) (g : G E s) (a : Model (relHeisenberg E n s))
    (b : Model (stdLattice.finHeisenberg E n)) :
    V.ω g ((centredSum E n s).tmul a b) =
      (centredSum E n s).tmul (relWeil E n s (blockU g.1) a) (weilRep finAction g.2 b) := by
  obtain ⟨v, rfl⟩ := (modelEquiv E n s).surjective a
  rw [relWeil_modelEquiv, tmul_modelEquiv, tmul_modelEquiv]
  exact OrthogonalSum.weilRep_tmul _ adelicAction (realAction _) finAction
    (show weilMultiplier g = realMultiplier (blockU g.1) * finMultiplier g.2 by
      rw [realMultiplier_blockU, weilMultiplier])
    (adeleMatrix_mulVec_adelicSum g) v b

/-- **The theta functional takes the same values** on product vectors in the two coordinates. -/
theorem theta_tmul_modelEquiv (V : Space E n s) (v : Model (realHeisenberg (realSigns E s)))
    (w : Model (stdLattice.finHeisenberg E n)) :
    V.θ ((centredSum E n s).tmul (modelEquiv E n s v) w) = V.θ ((adelicSum E s).tmul v w) := by
  rw [tmul_modelEquiv]

end HookRH.CentredAdelicSum
