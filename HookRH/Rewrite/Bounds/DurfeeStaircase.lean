/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.Bounds.ExplicitExponents
import HookRH.Rewrite.Bounds.DurfeeBounds
/-!
# The hook number of `μ⁻_j` by its Durfee rank and its first arm and leg

`HookRH.hookProd_le_durfee` bounds a hook product by the Durfee rank `d`, the first arm
`a_1 = ν_0 − 1` and the first leg `b_1 = ℓ − 1`:

  `H(ν) ≤ (a_1 + b_1 + 1)^{d (a_1 + b_1 + 2 − d)}`.

For the staircase `μ⁻_j`, `q = m − j`: it has `ℓ ≤ q` rows (`len_le`), so `d ≤ q`, and its first row
has `ν_0 ≤ q Δ` boxes (`HookRH.ExactBoxes.rowLen_zero_le`). So (`hookNumberMinus_le_durfee`)

  `hk(μ⁻_j) = H(μ⁻_j)^f ≤ (q Δ + q)^{f q² Δ}`,

against `(L^L)^3`, `L = f t² Δ`, in the proof: the base drops from `L ≈ x⁶¹` to `q Δ + q ≈ x^{40.5}`
and the exponent from `3 L ≈ x⁶¹` to `f q² Δ ≈ x⁵²`. The Durfee bound loses a factor `2` in the
exponent against the exact size `(Δ/2) q²` of the staircase (`HookRH.ExactBoxes`), since a staircase
is not a fat hook, and still gives `hk ≤ e^{x^54}` (`hookNumberMinus_le_exp_x54_durfee`).
-/

open Finset New New.Data New.Rows Real

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace HookRH.DurfeeStaircase

open HookRH.ExactBoxes

variable {P : Parameters} {D : Data P}

/-- The rows of the staircase below the `q`-th are empty: `ℓ ≤ q`. -/
theorem len_le (j : D.LiftIndex) (N : ℕ) (hN : D.m - j < N + 1) :
    HookRH.len (HookRH.rowLen (stairCols D j) (N + 1)) ≤ D.m - j := by
  have h_empty : HookRH.rowLen (stairCols D j) (N + 1) ⟨D.m - j, hN⟩ ≤ 0 := by
    simp only [HookRH.rowLen]
    rw [sum_eq_zero fun h hh => stairCols_eq_zero (by simp only [mem_Ioo] at hh; omega)]
  exact HookRH.tr_le_of_le (HookRH.rowLen_antitone _ _) h_empty

/-- **The local factor by the Durfee rank.** `H(μ⁻_j) ≤ (q Δ + q)^{q² Δ}` at each place. -/
theorem hookProd_le_durfee (j : D.LiftIndex) (N : ℕ) (hN : D.m - j < N + 1) :
    HookRH.hookProd (HookRH.rowLen (stairCols D j) (N + 1)) ≤
      ((D.m - j) * D.gap + (D.m - j)) ^ ((D.m - j) * ((D.m - j) * D.gap)) := by
  have h_len := len_le j N hN
  have h_zero := rowLen_zero_le j N hN
  set ν := HookRH.rowLen (stairCols D j) (N + 1)
  have hν : Antitone ν := HookRH.rowLen_antitone _ _
  have h_H := HookRH.hookProd_le_durfee hν
  have h_exp : HookRH.durfee ν * (ν 0 + HookRH.len ν - HookRH.durfee ν) ≤
      (D.m - j) * ((D.m - j) * D.gap) :=
    (HookRH.durfee_mul_le_len_mul hν).trans (Nat.mul_le_mul h_len h_zero)
  have h_base : ν 0 + HookRH.len ν - 1 ≤ (D.m - j) * D.gap + (D.m - j) := by omega
  rcases Nat.eq_zero_or_pos (D.m - j) with hq | hq
  · -- `q = 0`: the diagram is empty
    have : HookRH.durfee ν * (ν 0 + HookRH.len ν - HookRH.durfee ν) = 0 := by
      rw [hq, zero_mul] at h_exp; omega
    rw [this, pow_zero] at h_H
    exact h_H.trans (Nat.one_le_iff_ne_zero.2 (by rw [hq]; simp))
  · calc _ ≤ _ := h_H
      _ ≤ ((D.m - j) * D.gap + (D.m - j)) ^ (HookRH.durfee ν * (ν 0 + HookRH.len ν - HookRH.durfee ν)) :=
          Nat.pow_le_pow_left h_base _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) h_exp

/-- **The hook number of `μ⁻_j` by the Durfee rank.** `hk(μ⁻_j) ≤ (q Δ + q)^{f q² Δ}`. -/
theorem hookNumberMinus_le_durfee (j : D.LiftIndex) :
    hookNumberMinus j ≤
      (((D.m - j) * D.gap + (D.m - j) : ℕ) : ℤ) ^
        (Fintype.card D.Φ * ((D.m - j) * ((D.m - j) * D.gap))) := by
  have hj : (j : ℕ) ≤ D.m := (show 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ D.m from j.prop).2
  obtain ⟨τ₀⟩ : Nonempty D.Φ := inferInstance
  rw [HookRH.FrameConstant.hookNumberMinus_eq_pow j hj τ₀, colsMinus_eq_stairCols j hj τ₀]
  have hq := sub_lt_card_secondFactorIndex (D := D) j
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card D.SecondFactorIndex = N + 1 :=
    ⟨Fintype.card D.SecondFactorIndex - 1, by omega⟩
  rw [hN] at hq ⊢
  have h_nat := Nat.pow_le_pow_left (hookProd_le_durfee j N hq) (Fintype.card D.Φ)
  rw [← pow_mul, mul_comm ((D.m - j) * _)] at h_nat
  exact_mod_cast h_nat

variable (D) in
/-- The exponent `f m² Δ`, times `41 log x`, is at most `x^54`. -/
theorem size_le_durfee :
    ((Fintype.card D.Φ * (D.m * (D.m * D.gap)) : ℕ) : ℝ) * (41 * D.logX₁) ≤ D.x ^ 54 := by
  simpa using D.le_of_hasLogBound

variable (D) in
theorem base_le_durfee : ((D.m * D.gap + D.m : ℕ) : ℝ) ≤ exp (41 * D.logX) := by
  simpa using D.le_of_hasLogBound

/-- **`hk ≤ e^{x^54}` from the Durfee bound**, for every lift `j`. -/
theorem hookNumberMinus_le_exp_x54_durfee (j : D.LiftIndex) :
    (hookNumberMinus j : ℝ) ≤ exp (D.x ^ 54) := by
  have hj : (j : ℕ) ≤ D.m := (show 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ D.m from j.prop).2
  have h := hookNumberMinus_le_durfee j
  set q := D.m - (j : ℕ)
  set E := Fintype.card D.Φ * (q * (q * D.gap))
  set N := q * D.gap + q
  have hqm : q ≤ D.m := by omega
  have hE : E ≤ Fintype.card D.Φ * (D.m * (D.m * D.gap)) := by
    simp only [E]; gcongr
  have hNle : N ≤ D.m * D.gap + D.m := by simp only [N]; gcongr
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · -- `q = 0`: `hk ≤ 1`
    have hq0 : q = 0 := by simp only [N] at hN0; omega
    have hE0 : E = 0 := by simp [E, hq0]
    have : (hookNumberMinus j : ℝ) ≤ 1 := by
      have h' := h; rw [hE0, pow_zero] at h'; exact_mod_cast h'
    exact this.trans (one_le_exp (by positivity))
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  have h_log : Real.log N ≤ 41 * D.logX₁ := by
    have := (Real.log_le_iff_le_exp hN0').2 ((Nat.cast_le.2 hNle).trans (base_le_durfee D))
    linarith [HookRH.ExplicitExponents.logX_le_logX₁ D]
  have h_log0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN0)
  calc (hookNumberMinus j : ℝ) ≤ ((N ^ E : ℕ) : ℝ) := by exact_mod_cast h
    _ = exp (E * Real.log N) := by
        rw [Nat.cast_pow, ← Real.log_pow, Real.exp_log (pow_pos hN0' E)]
    _ ≤ exp (D.x ^ 54) := by
        rw [Real.exp_le_exp]
        calc (E : ℝ) * Real.log N
            ≤ ((Fintype.card D.Φ * (D.m * (D.m * D.gap)) : ℕ) : ℝ) * (41 * D.logX₁) :=
              mul_le_mul (by exact_mod_cast hE) h_log h_log0 (Nat.cast_nonneg _)
          _ ≤ D.x ^ 54 := size_le_durfee D

end HookRH.DurfeeStaircase
