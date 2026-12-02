import HookRH.Bridge
import HookRH.StaircaseColumns
import New.OneLift.ComparisonOperator.GluingMaps

/-!
# The frame constant of the comparison operator, place by place

The comparison operator of one lift is `U_ϑ = n_Aut hk² glue_ϑ glue_ϑ*`
(`New.Data.comparisonOp`), where `hk = hookNumberMinus j` is the hook number of the diagram `μ⁻_j`,
and `hk²` is the constant of a tight frame of integral tuples of forms
(`New.Data.exists_tight_frame_formTuples`): `∑_a ⟨f_a, ζ⟩ f_a = hk² ζ`. The GRH formalisation only
uses `hk ≤ e^{x^999}` (`New.Data.hookNumberMinus_le`), from the general bound `hk ≤ (L^L)³`.

By the Fock hook identity, `hk` is a product of hook products, one per infinite place
(`HookRH.hookNumber_eq_prod_hookProd`), and by `HookRH.Staircase.colsMinus_indep` the diagram
`μ⁻_j` is the same staircase at every place. So the frame constant is a pure power of one local
factor (`hookNumberMinus_eq_pow`):

  `hk(μ⁻_j) = H(λ)^f`,

with `H(λ)` the hook product of the rows `λ` of the staircase at any one place and `f` the number
of infinite places: the same local recipe at every place.

In the archimedean bound for the comparison determinant, `‖σ det (pr U_1)‖ ≤ e^{3dA}` with
`A = f m b log² b`, the frame constant enters only through `hk ≤ e^{x^999}`, which is negligible
against `A`; the budget `3A` is made of counts of classes and of denominators. This bound is
therefore not a moment of the relative Fock space; the hook numbers enter it through the frame
constant, exactly, but only as an error term.
-/

open Finset New New.Data New.Rows

namespace HookRH.FrameConstant

variable {P : Parameters} {D : Data P}

/-- **The frame constant is a pure power.** For `j < m`, the hook number of the diagram `μ⁻_j` of
the forms on `V°` is the `f`-th power of the hook product of its rows at any one infinite place
`τ₀`. -/
theorem hookNumberMinus_eq_pow (j : D.LiftIndex) (hj : (j : ℕ) < D.m) (τ₀ : D.Φ) :
    hookNumberMinus j =
      (HookRH.hookProd (HookRH.rowLen ((untwistedDescentPair j).colsMinus τ₀)
        (Fintype.card D.SecondFactorIndex)) : ℤ) ^ Fintype.card D.Φ := by
  rw [hookNumberMinus, HookRH.hookNumber_eq_prod_hookProd]
  have h_same (τ : D.Φ) : (untwistedDescentPair j).colsMinus τ =
      (untwistedDescentPair j).colsMinus τ₀ := by
    funext h
    exact Staircase.colsMinus_indep D TameChar.one j hj τ τ₀ h
  simp only [h_same, rankAt, prod_const, card_univ]

/-- The frame constant is positive and every local factor divides it: `H(λ) ∣ hk`. -/
theorem hookProd_dvd_hookNumberMinus (j : D.LiftIndex) (hj : (j : ℕ) < D.m) (τ₀ : D.Φ) :
    (HookRH.hookProd (HookRH.rowLen ((untwistedDescentPair j).colsMinus τ₀)
        (Fintype.card D.SecondFactorIndex)) : ℤ) ∣ hookNumberMinus j := by
  rw [hookNumberMinus_eq_pow j hj τ₀]
  exact dvd_pow_self _ (Fintype.card_ne_zero)

end HookRH.FrameConstant
