/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lib.Weil.DualPair.WeilAction
import New.Reduction.Data.AdmissibleData
import HookRH.Rewrite.InfinitePlaces.StaircaseColumns
import Lib.Weil.MixedModel.Slices

/-!
# The determinant twists of the real Weil representations: a common part

The real Weil representation `New.realPairWeil γ γ'` of a pair is twisted, at every infinite
place `w`, by `(det y_w)^{γ_w} (det x_w)^{-γ'_w}`. The weights `γ_w` are integers and the
determinants have modulus one, so the weights cannot be centred across the places as the scales
`κ_w` are (`HookRH.CentredAdelicSum`): their mean is in general not an integer, and fractional
powers of `det` have no canonical branch. What does carry over is the common part.

* `realPairWeil_add_const`: shifting every weight by the same integer multiplies the action by a
  power of one global character, `∏_w det(·_w)`, the same at every place.
* `realPairWeil_targetWeight`: the slice weight `⌊#n/2⌋ − μ` is `−μ` up to that character.
* `realPairWeil_detExp_descentPair`: the descent pair's determinant exponent is the same at every
  place (`detExp_descentPair_indep`, from `HookRH.Staircase.colsMinus_indep`), so its twist is a
  power of the global character, with no place-dependent part at all.
* `liftWeight_eq_add_mul_gap`: along the tower the lift weights move by the integer `j Δ` at every
  place.
* `realPairWeil_neg_liftWeight`: so the twist at stage `j` is the twist at stage `0` times the
  global character to the power `-j Δ`; the place-dependent part of the twist is a constant of the
  tower (the multiplicative counterpart of `HookRH.Centred.centre_liftWeight`).
-/

open NumberField New

namespace HookRH.CentredTwists

variable {E : Type} [Field E] [NumberField E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ}

/-- The global determinant `∏_w det x_w` of a real point, the product over the infinite places. -/
noncomputable def globalDet (x : GInf E s) : ℂ := ∏ w : InfinitePlace E, (x w).val.val.det

omit [NumberField E] in
theorem det_ne_zero (x : GInf E s) (w : InfinitePlace E) : (x w).val.val.det ≠ 0 :=
  ((x w).val.isUnit.map (Matrix.detMonoidHom (n := n) (R := ℂ))).ne_zero

theorem globalDet_ne_zero (x : GInf E s) : globalDet x ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun w _ => det_ne_zero x w

/-- **A common shift of the weights is a global character.** Shifting every weight `γ_w` by the
same integer `c`, and every `γ'_w` by `c'`, multiplies the real Weil action of `(x, y)` by
`(∏_w det y_w)^c (∏_w det x_w)^{-c'}`. -/
theorem realPairWeil_add_const (γ γ' : InfinitePlace E → ℤ) (c c' : ℤ)
    (p : GInf E s × GInf E s') :
    realPairWeil (fun w => γ w + c) (fun w => γ' w + c') p =
      (globalDet p.2 ^ c * globalDet p.1 ^ (-c')) • realPairWeil γ γ' p := by
  have key : (∏ w : InfinitePlace E, (p.2 w).val.val.det ^ (γ w + c) *
      ((p.1 w).val.val.det ^ (γ' w + c'))⁻¹) =
      (globalDet p.2 ^ c * globalDet p.1 ^ (-c')) *
        ∏ w : InfinitePlace E, (p.2 w).val.val.det ^ γ w * ((p.1 w).val.val.det ^ γ' w)⁻¹ := by
    simp only [← zpow_neg]
    rw [globalDet, globalDet, ← Finset.prod_zpow, ← Finset.prod_zpow, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [neg_add, zpow_add₀ (det_ne_zero p.2 w), zpow_add₀ (det_ne_zero p.1 w)]
    ring
  ext v : 1
  rw [smul_apply, realPairWeil_apply_apply, realPairWeil_apply_apply, smul_smul, key]

/-- The one-sided form: shifting the weights `γ` by `c` multiplies the action by
`(∏_w det y_w)^c`. -/
theorem realPairWeil_add_const_left (γ γ' : InfinitePlace E → ℤ) (c : ℤ)
    (p : GInf E s × GInf E s') :
    realPairWeil (fun w => γ w + c) γ' p = globalDet p.2 ^ c • realPairWeil γ γ' p := by
  simpa using realPairWeil_add_const γ γ' c 0 p

/-- **A constant weight is a global character**: `realPairWeil (c, c')` is
`(∏_w det y_w)^c (∏_w det x_w)^{-c'}` times the untwisted action. -/
theorem realPairWeil_const (c c' : ℤ) (p : GInf E s × GInf E s') :
    realPairWeil (fun _ => c) (fun _ => c') p =
      (globalDet p.2 ^ c * globalDet p.1 ^ (-c')) • realPairWeil 0 0 p := by
  simpa using realPairWeil_add_const (s := s) (s' := s') 0 0 c c' p

end HookRH.CentredTwists

/-! ## The weights of the GRH data -/

namespace HookRH.CentredTwists

open New

variable {P : Parameters} (D : Data P)

/-- **Along the tower the lift weights move by `j Δ` at every place**: `κ_j(σ) = κ_0(σ) + j Δ`, with
the integer gap `Δ`. -/
theorem liftWeight_eq_add_mul_gap (j : ℕ) (σ : D.Φ) :
    (D.liftWeight j σ : ℤ) = D.liftWeight 0 σ + j * D.gap := by
  simp only [Data.liftWeight, Data.shiftedWeight, Data.gap]
  push_cast
  ring

/-- **The tower changes the twist by a global character only**: the real Weil action twisted by the
lift weight of stage `j` is the one of stage `0` times `(∏_w det y_w)^{-j Δ}`. -/
theorem realPairWeil_neg_liftWeight {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (j : ℕ) (γ' : D.Φ → ℤ)
    (p : GInf D.E s × GInf D.E s') :
    realPairWeil (fun σ => -(D.liftWeight j σ : ℤ)) γ' p =
      globalDet p.2 ^ (-((j : ℤ) * D.gap)) •
        realPairWeil (fun σ => -(D.liftWeight 0 σ : ℤ)) γ' p := by
  rw [← realPairWeil_add_const_left]
  congr 2
  funext σ
  rw [liftWeight_eq_add_mul_gap D j σ]
  ring

/-- The weight `targetWeight n μ = ⌊#n/2⌋ − μ` of the slices is `−μ` shifted by a constant, so its
twist is the twist of `−μ` times a power of the global character. -/
theorem realPairWeil_targetWeight {E : Type} [Field E] [CMType E] [WeilData E]
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {s' : n' → ℤˣ} (m : Type) [Fintype m] (μ γ' : InfinitePlace E → ℤ)
    (p : GInf E s × GInf E s') :
    realPairWeil (Exchange.targetWeight m μ) γ' p =
      globalDet p.2 ^ ((Fintype.card m / 2 : ℕ) : ℤ) • realPairWeil (-μ) γ' p := by
  rw [← realPairWeil_add_const_left]
  congr 2
  funext w
  simp [Exchange.targetWeight, add_comm]

variable (ϑ : D.TameChar)

/-- **The determinant exponent of the descent pair is the same at every place**, since its column
counts are (`HookRH.Staircase.colsMinus_indep`). -/
theorem detExp_descentPair_indep (j : ℕ) (hj : j < D.m) (τ τ' : D.Φ) :
    (D.descentPair ϑ j).detExp τ = (D.descentPair ϑ j).detExp τ' := by
  simp only [DescentPair.detExp]
  rw [mixedDetExp.eq_1, mixedDetExp.eq_1]
  congr 3
  funext h
  exact Staircase.colsMinus_indep D ϑ j hj.le τ τ' h

/-- **The descent twist is a global character**: twisting by the descent pair's determinant
exponent is multiplying by a power of `∏_w det y_w`, with no place-dependent part. -/
theorem realPairWeil_detExp_descentPair {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (j : ℕ) (hj : j < D.m) (τ₀ : D.Φ)
    (γ' : D.Φ → ℤ) (p : GInf D.E s × GInf D.E s') :
    realPairWeil (D.descentPair ϑ j).detExp γ' p =
      globalDet p.2 ^ (D.descentPair ϑ j).detExp τ₀ • realPairWeil 0 γ' p := by
  rw [← realPairWeil_add_const_left]
  congr 2
  funext τ
  simp [detExp_descentPair_indep D ϑ j hj τ τ₀]

end HookRH.CentredTwists
