/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.Bounds.ExactBoxes
import New.OneLift.LiftVolumeHeight
import New.Congruences.FitTwistsExist

/-!
# The three uses of `x^999`, with explicit exponents

The GRH proof uses the exponent `999` three times, each time through `New.Data.le_of_hasLogBound`,
which proves any inequality between sizes of the data whose exponents compare:

* `New.Data.Rows.hookNumberMinus_le`: the hook number `hk(μ⁻_j) ≤ e^{x^999}`, from
  `hk ≤ (L^L)^3`, `L = f t² Δ`;
* `New.Data.Rows.card_columnFilling_colsMinus_le`: the number of column fillings of `μ⁻_j` with
  entries in `V°` is at most `e^{x^999}`, from `(t+1)^L`;
* `New.Selmer.isNegligible_twistError`: the twist errors `(4f+3) r v_l(n_Aut) + 2^{-l}` sum, with
  weights `log l`, to at most `x^999`.

The sizes are `f ≈ x¹¹`, `r, t ≈ x⁵`, `Δ ≈ x⁴⁰`, `m ≈ x^{1/2}` (`New.Reduction.Data.Sizes`).

* With the crude bounds of the proof the exponents needed are `123` and `67`
  (`three_mul_L_sq_le`, `L_mul_t_succ_le`).
* With the staircase (`HookRH.ExactBoxes`: `μ⁻_j` has at most `(Δ/2) q²` boxes at each place,
  `q = m − j`) both are at most `e^{x^54}` (`hookNumberMinus_le_exp_x54`,
  `card_columnFilling_le_exp_x54`), for every lift `1 ≤ j ≤ m`.
* The twist errors are negligible with the exponent `49` (`isNegligible_twistError_49`), from
  `log n_Aut ≤ x³²`.

Downstream:

* the archimedean bound of one lift closes with `6 x^54 ≤ A/2`, `A = f m b log² b`, in place of
  `6 x^999 ≤ A/2` (`card_prod_mul_card_tightFrameIndex_mul_sq_le_54`);
* the height budget of the twist ratios is `x^49 ≤ x₁` in place of `x^999 ≤ x₁`
  (`sum_twistError_mul_log_le_x₁`): this is the one place where the exponent meets the hierarchy of
  scales, `x^1000 ≤ x₁`.

So `999` can be replaced by `54` in all three places.
-/

open Finset New New.Data New.Rows Real

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace HookRH.ExplicitExponents

variable {P : Parameters} (D : Data P)

/-! ### The crude bounds of the proof, with their exponents -/

/-- The bound used for the hook number: `3 L² ≤ x^123`, `L = f t (t Δ)`. -/
theorem three_mul_L_sq_le :
    (3 : ℝ) * ((Fintype.card D.Φ * (D.t * (D.t * D.gap)) : ℕ) *
      (Fintype.card D.Φ * (D.t * (D.t * D.gap)) : ℕ)) ≤ D.x ^ 123 := by
  simpa using D.le_of_hasLogBound

/-- The bound used for the column fillings: `L (t + 1) ≤ x^67`. -/
theorem L_mul_t_succ_le :
    ((Fintype.card D.Φ * (D.t * (D.t * D.gap)) : ℕ) : ℝ) * (D.t + 1 : ℕ) ≤ D.x ^ 67 := by
  simpa using D.le_of_hasLogBound

/-! ### The staircase bounds -/

/-- The bases `q Δ + t` and `t + 1` are at most `x^41`. -/
theorem base_le : ((D.m * D.gap + D.t : ℕ) : ℝ) ≤ exp (41 * D.logX) := by
  simpa using D.le_of_hasLogBound

theorem t_succ_le : ((D.t + 1 : ℕ) : ℝ) ≤ exp (41 * D.logX) := by
  simpa using D.le_of_hasLogBound

/-- The size `f (Δ/2) m²` of the staircase over all places, times `41 log x`, is at most `x^54`. -/
theorem size_le :
    ((Fintype.card D.Φ * (D.halfGap * D.m ^ 2) : ℕ) : ℝ) * (41 * D.logX₁) ≤ D.x ^ 54 := by
  simpa using D.le_of_hasLogBound

theorem logX_le_logX₁ : D.logX ≤ D.logX₁ := by
  have h := D.scale_inequalities
  have h64 := (Data.le_constantBound (P := P)).1
  linarith [h.1, h.2.1, h.2.2.1]

/-- `N^E ≤ e^{x^54}` when `N ≤ x^41` and `E ≤ f (Δ/2) m²`. -/
theorem pow_le_exp_x54 {N E : ℕ} (hN1 : 1 ≤ N) (hN : (N : ℝ) ≤ exp (41 * D.logX))
    (hE : E ≤ Fintype.card D.Φ * (D.halfGap * D.m ^ 2)) :
    ((N ^ E : ℕ) : ℝ) ≤ exp (D.x ^ 54) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have h_log : Real.log N ≤ 41 * D.logX₁ := by
    have := (Real.log_le_iff_le_exp hN0).2 hN
    linarith [logX_le_logX₁ D]
  have h_log0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  rw [Nat.cast_pow, ← Real.exp_log (pow_pos hN0 E), Real.exp_le_exp, Real.log_pow]
  calc (E : ℝ) * Real.log N
      ≤ ((Fintype.card D.Φ * (D.halfGap * D.m ^ 2) : ℕ) : ℝ) * (41 * D.logX₁) :=
        mul_le_mul (by exact_mod_cast hE) h_log h_log0 (Nat.cast_nonneg _)
    _ ≤ D.x ^ 54 := size_le D

variable {D}

/-- **The hook number of `μ⁻_j` is at most `e^{x^54}`**, for every lift `j`. -/
theorem hookNumberMinus_le_exp_x54 (j : D.LiftIndex) :
    (hookNumberMinus j : ℝ) ≤ exp (D.x ^ 54) := by
  have hj : (j : ℕ) ≤ D.m := (show 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ D.m from j.prop).2
  have h := HookRH.ExactBoxes.hookNumberMinus_le_staircase j hj
  have h1 : 1 ≤ (D.m - j) * D.gap + D.t := by
    have := D.r_add_six_le_t; omega
  have hle : (D.m - j) * D.gap + D.t ≤ D.m * D.gap + D.t := by
    gcongr; omega
  calc (hookNumberMinus j : ℝ)
      ≤ ((((D.m - j) * D.gap + D.t) ^ (Fintype.card D.Φ * (D.halfGap * (D.m - j) ^ 2)) : ℕ) : ℝ) := by
        exact_mod_cast h
    _ ≤ exp (D.x ^ 54) := pow_le_exp_x54 D h1
        ((Nat.cast_le.2 hle).trans (base_le D))
        (by gcongr; omega)

/-- The staircase has at most `f (Δ/2) m²` boxes over all places. -/
theorem sum_boxes_le (j : D.LiftIndex) :
    ∑ τ : D.Φ, ∑ h ∈ range (Fintype.card D.SecondFactorIndex),
        h * (untwistedDescentPair j).colsMinus τ h ≤
      Fintype.card D.Φ * (D.halfGap * D.m ^ 2) := by
  have hj : (j : ℕ) ≤ D.m := (show 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ D.m from j.prop).2
  calc _ ≤ ∑ _τ : D.Φ, D.halfGap * D.m ^ 2 := sum_le_sum fun τ _ =>
        (HookRH.ExactBoxes.boxes_colsMinus_le j hj τ).trans (by gcongr; omega)
    _ = _ := by simp

/-- **The column fillings of `μ⁻_j` number at most `e^{x^54}`**, for every lift `j`: at most
`(t+1)^{boxes}` by `New.GL.card_columnFilling_le`, with the staircase count of boxes. -/
theorem card_columnFilling_le_exp_x54 (j : D.LiftIndex) :
    (Nat.card (ColumnFilling (fun _ : NumberField.InfinitePlace D.E ↦ D.SecondFactorIndex)
      (untwistedDescentPair j).colsMinus) : ℝ) ≤ exp (D.x ^ 54) := by
  have h_card := GL.card_columnFilling_le (t := D.t + 1) (by omega)
      (fun _ ↦ (card_secondFactorIndex_le D).trans D.t.le_succ) (sum_boxes_le j)
  calc (Nat.card (ColumnFilling _ _) : ℝ)
      ≤ (((D.t + 1) ^ (Fintype.card D.Φ * (D.halfGap * D.m ^ 2)) : ℕ) : ℝ) := by
        exact_mod_cast h_card
    _ ≤ exp (D.x ^ 54) := pow_le_exp_x54 D (by omega) (t_succ_le D) le_rfl

/-- **The archimedean bound of one lift, with the exponent `54`.** The same statement as
`New.Data.card_prod_mul_card_tightFrameIndex_mul_sq_le`, closed by `6 x^54 ≤ A/2` in place of
`6 x^999 ≤ A/2`. -/
theorem card_prod_mul_card_tightFrameIndex_mul_sq_le_54 (j : D.LiftIndex) :
    Fintype.card (ChoiceIndex j × D.SecondFactorClasses) *
        (Fintype.card (TightFrameIndex j) * (D.chosenGroupOrder * hookNumberMinus j ^ 2) : ℝ) ^ 2 ≤
      exp (2 * (D.f * D.m * D.b * D.logB ^ 2)) := by
  set A : ℝ := D.f * D.m * D.b * D.logB ^ 2 with hA
  set N : ℝ := Nat.cast (Fintype.card (ChoiceIndex j × D.SecondFactorClasses))
  have h_aut : (1 : ℝ) ≤ D.chosenGroupOrder := mod_cast NeZero.one_le
  have h_hook : (0 : ℝ) < hookNumberMinus j := Int.cast_pos.2 hookNumber_pos
  have h_classes : (N * D.chosenGroupOrder) ^ 2 ≤ exp A := by
    have hM : (1 : ℝ) ≤ D.M := mod_cast NeZero.one_le
    have hb : 1 ≤ exp D.b := one_le_exp (exp_pos _).le
    calc (N * D.chosenGroupOrder) ^ 2
      _ = (1 ^ (splittingV j 1).denominatorExponent) ^ 2 *
        (1 * (N * (1 * D.chosenGroupOrder)) ^ 2) := by simp
      _ ≤ (D.M ^ (splittingV j 1).denominatorExponent) ^ 2 *
          (exp D.b * (N * (exp D.b * D.chosenGroupOrder)) ^ 2) := by gcongr
      _ ≤ exp A := M_pow_denominatorExponent_sq_mul_le_exp j
  have h_root : N * D.chosenGroupOrder ≤ exp (A / 2) := by
    refine le_of_sq_le_sq ?_ (exp_pos _).le
    rwa [← exp_natCast_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero]
  have h_card : N ≤ exp (A / 2) := (le_mul_of_one_le_right (Nat.cast_nonneg _) h_aut).trans h_root
  have h_pow_x_le : 6 * D.x ^ 54 ≤ A / 2 := by simpa [hA] using D.le_of_hasLogBound
  calc
    _ = N * (N * D.chosenGroupOrder) ^ 2 * (Nat.card (ColumnFilling (fun _ ↦ D.SecondFactorIndex)
        (untwistedDescentPair j).colsMinus) * hookNumberMinus j ^ 2) ^ 2 := by
      rw [Fintype.card_prod _ (ColumnFilling _ _), Nat.card_eq_fintype_card, Nat.cast_mul]
      ring
    _ ≤ exp (A / 2) * exp A * (exp (D.x ^ 54) * exp (D.x ^ 54) ^ 2) ^ 2 := by
      grw [h_classes, h_card, card_columnFilling_le_exp_x54, hookNumberMinus_le_exp_x54]
    _ = exp (A / 2 + A + 6 * D.x ^ 54) := by
      simp only [← exp_natCast_mul, ← exp_add]
      ring_nf
    _ ≤ exp (2 * A) := exp_le_exp.2 (by linarith)

variable (D)

/-- **The twist errors are negligible with the exponent `49`**, against `999` in
`New.Selmer.isNegligible_twistError`: `(4f + 3) r log n_Aut + 2 ≤ x^49`, from `log n_Aut ≤ x³²`. -/
theorem isNegligible_twistError_49 :
    D.IsNegligible 49 fun l : ℕ ↦ Selmer.twistError l D := by
  refine ⟨fun T hT ↦ ?_⟩
  calc ∑ l ∈ T, (Selmer.twistError l D : ℝ) * log l
      = (4 * D.f + 3) * D.r * ∑ l ∈ T, (padicValNat l D.chosenGroupOrder : ℝ) * log l +
          ∑ l ∈ T, (1 / 2 : ℝ) ^ l * log l := by
        simp [Selmer.twistError, add_mul, sum_add_distrib, mul_sum, mul_assoc]
    _ ≤ (4 * D.f + 3) * D.r * log D.chosenGroupOrder + 2 := by
        grw [Selmer.sum_padicValNat_mul_log_le T hT le_rfl, Selmer.sum_half_pow_mul_log_le T]
    _ ≤ D.x ^ 49 := D.le_of_hasLogBound

/-- **The height budget of the twist ratios**, through `x^49 ≤ x₁`: the step of
`New.exists_isRegularFamily` that compares the exponent of the twist errors with the scale `x₁`. -/
theorem sum_twistError_mul_log_le_x₁ (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime) :
    ∑ l ∈ T, Selmer.twistError l D * log l ≤ D.x₁ :=
  ((isNegligible_twistError_49 D).sum_mul_log_le T hT).trans D.le_of_hasLogBound

/-- The only comparison with `x₁` needs `x^49 ≤ x₁`. -/
theorem x_pow_49_le_x₁ : D.x ^ 49 ≤ D.x₁ := D.le_of_hasLogBound

end HookRH.ExplicitExponents
