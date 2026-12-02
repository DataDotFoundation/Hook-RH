/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.InfinitePlaces.Bridge
import HookRH.Rewrite.InfinitePlaces.StaircaseColumns
import HookRH.Rewrite.InfinitePlaces.HookBounds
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
theorem hookNumberMinus_eq_pow (j : D.LiftIndex) (hj : (j : ℕ) ≤ D.m) (τ₀ : D.Φ) :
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
theorem hookProd_dvd_hookNumberMinus (j : D.LiftIndex) (hj : (j : ℕ) ≤ D.m) (τ₀ : D.Φ) :
    (HookRH.hookProd (HookRH.rowLen ((untwistedDescentPair j).colsMinus τ₀)
        (Fintype.card D.SecondFactorIndex)) : ℤ) ∣ hookNumberMinus j := by
  rw [hookNumberMinus_eq_pow j hj τ₀]
  exact dvd_pow_self _ (Fintype.card_ne_zero)

/-- **GRH's bound for the frame constant, from its exact value.** For `j < m`,
`hk(μ⁻_j) = H(λ)^f ≤ L^L` with `L = f t (t Δ)`, by `H(λ) ≤ (M Δ + M)^{M (M Δ)}` for the rank `M ≤ t`
of `V°` (`HookRH.hookProd_rowLen_le`), and so `hk ≤ e^{x^999}`, the bound
`New.Rows.hookNumberMinus_le` that the GRH proof uses (there from the general `hk ≤ (L^L)^3`). -/
theorem hookNumberMinus_le_exp_of_exact (j : D.LiftIndex) (hj : (j : ℕ) ≤ D.m) :
    (hookNumberMinus j : ℝ) ≤ Real.exp (D.x ^ 999) := by
  obtain ⟨τ₀⟩ : Nonempty D.Φ := inferInstance
  set M := Fintype.card D.SecondFactorIndex
  set f := Fintype.card D.Φ
  set L : ℕ := f * (D.t * (D.t * D.gap)) with hL
  have hH := HookRH.hookProd_rowLen_le ((untwistedDescentPair j).colsMinus τ₀) M D.gap
    (fun h => colsMinus_le j τ₀ h)
  have hM : M ≤ D.t := card_secondFactorIndex_le D
  have ht : 2 ≤ D.t := by have := D.r_add_six_le_t; omega
  have hG : 1 ≤ D.gap := by
    have := D.k_add_t_add_one_le_halfGap
    simp only [Data.gap]; omega
  have hf : 1 ≤ f := Fintype.card_pos
  -- The base and the exponent are at most `L`.
  have h_base : M * D.gap + M ≤ L := by
    have h1 : M * D.gap + M ≤ D.t * D.gap + D.t := by gcongr
    have h2 : D.t * D.gap + D.t ≤ D.t * (D.t * D.gap) := by
      have h4 : D.gap + 1 ≤ D.t * D.gap := by nlinarith
      calc D.t * D.gap + D.t = D.t * (D.gap + 1) := by ring
        _ ≤ D.t * (D.t * D.gap) := Nat.mul_le_mul_left _ h4
    have h3 : D.t * (D.t * D.gap) ≤ L := Nat.le_mul_of_pos_left _ hf
    omega
  have h_exp : M * (M * D.gap) * f ≤ L := by
    rw [hL, mul_comm f]
    gcongr
  have hL1 : 1 ≤ L := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega)
    (by omega)))
  -- `hk = H^f ≤ ((M Δ + M)^{M (M Δ)})^f ≤ L^L`.
  have h_nat : (HookRH.hookProd (HookRH.rowLen ((untwistedDescentPair j).colsMinus τ₀) M)) ^ f ≤
      L ^ L := by
    calc _ ≤ ((M * D.gap + M) ^ (M * (M * D.gap))) ^ f := Nat.pow_le_pow_left hH f
      _ = (M * D.gap + M) ^ (M * (M * D.gap) * f) := by rw [← pow_mul]
      _ ≤ L ^ (M * (M * D.gap) * f) := Nat.pow_le_pow_left h_base _
      _ ≤ L ^ L := Nat.pow_le_pow_right hL1 h_exp
  have h_size : (3 : ℝ) * (L * L) ≤ D.x ^ 999 := by simpa [hL] using D.le_of_hasLogBound
  rw [hookNumberMinus_eq_pow j hj τ₀]
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  have h_real : ((((HookRH.hookProd (HookRH.rowLen ((untwistedDescentPair j).colsMinus τ₀) M) : ℕ)
      : ℤ) ^ f : ℤ) : ℝ) ≤ (L : ℝ) ^ L := by exact_mod_cast h_nat
  refine h_real.trans ?_
  calc (L : ℝ) ^ L = Real.exp (L * Real.log L) := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
    _ ≤ Real.exp (D.x ^ 999) := by
        rw [Real.exp_le_exp]
        have h_log : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL0).trans (by linarith)
        have h_sq := mul_pos hL0 hL0
        calc (L : ℝ) * Real.log L ≤ L * L := mul_le_mul_of_nonneg_left h_log hL0.le
          _ ≤ 3 * (L * L) := by linarith
          _ ≤ D.x ^ 999 := h_size

end HookRH.FrameConstant
