/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.InfinitePlaces.FrameConstant
/-!
# The size of the diagram `μ⁻_j`, exactly

The GRH proof bounds the hook number of the diagram `μ⁻_j` of the forms on `V°` through a crude
bound on its size (`New.Rows.sum_mul_colsMinus_le`): at most `t` rows and at most `Δ` columns of
each height, so at most

  `L = f · t · (t · Δ) = 50 f r¹⁰`

boxes over the `f` infinite places, and then `hk ≤ (L^L)³ ≤ e^{x^999}` (`New.Rows.hookNumberMinus_le`).

By `HookRH.Staircase.colsMinus_eq`, `μ⁻_j` is the staircase with `q = m − j` rows: `Δ − 1` columns of
each height `< q` and `B = Δ/2 − t/2 − 1` of height `q`. So, at each place
(`boxes_colsMinus_eq`),

  `|μ⁻_j| = q B + (Δ − 1) · q(q−1)/2 ≤ (Δ/2) q²`   (`boxes_colsMinus_le`),

and `2 t² · f |μ⁻_j| ≤ q² · L` (`two_mul_sq_t_mul_boxes_le`): the true size is smaller than `L` by a
factor of at least `2 t² / q² = 50 r² / q²`, and `q < m < r / 100`. The hook number is accordingly
(`hookNumberMinus_le_staircase`)

  `hk(μ⁻_j) ≤ (q Δ + t)^{f (Δ/2) q²}`,

against `(L^L)³` in the proof.
-/

open Finset New New.Data New.Rows

namespace HookRH.ExactBoxes

variable {P : Parameters} {D : Data P}

/-- The staircase column counts of `μ⁻_j`, as a function of the height. -/
def stairCols (D : Data P) (j h : ℕ) : ℕ :=
  if h = D.m - j then D.halfGap - D.t / 2 - 1 else if h < D.m - j then D.gap - 1 else 0

theorem colsMinus_eq_stairCols (j : D.LiftIndex) (hj : (j : ℕ) ≤ D.m) (τ : D.Φ) :
    (untwistedDescentPair j).colsMinus τ = stairCols D j := by
  funext h
  exact HookRH.Staircase.colsMinus_eq D TameChar.one j hj τ h

/-- The rank of `V°` is larger than the height `m − j` of the staircase. -/
theorem sub_lt_card_secondFactorIndex (j : ℕ) :
    D.m - j < Fintype.card D.SecondFactorIndex := by
  have h1 : D.r ≤ Fintype.card D.SecondFactorIndex := by
    rw [Fintype.card_sum, D.card_rowIndex]
    omega
  have := D.hundred_mul_m_le_k
  have := D.k_le_r
  have := D.k_pos
  omega

theorem stairCols_eq_zero {j h : ℕ} (hh : D.m - j < h) : stairCols D j h = 0 := by
  simp only [stairCols]
  split_ifs <;> omega

theorem stairCols_le_gap (j h : ℕ) : stairCols D j h ≤ D.gap := by
  simp only [stairCols, Data.gap]
  split_ifs <;> omega

/-- **The size of `μ⁻_j` at one place.** `∑_h h κ_h = q B + (Δ − 1) · q(q−1)/2` with `q = m − j`,
`B = Δ/2 − t/2 − 1`. -/
theorem boxes_colsMinus_eq (j : D.LiftIndex) (hj : (j : ℕ) ≤ D.m) (τ : D.Φ) :
    ∑ h ∈ range (Fintype.card D.SecondFactorIndex), h * (untwistedDescentPair j).colsMinus τ h =
      (D.m - j) * (D.halfGap - D.t / 2 - 1) + (D.gap - 1) * (D.m - j).choose 2 := by
  rw [colsMinus_eq_stairCols j hj τ]
  set q := D.m - (j : ℕ)
  have hq := sub_lt_card_secondFactorIndex (D := D) j
  rw [← sum_subset (s₁ := range (q + 1)) (range_subset_range.2 (by omega)) (fun h _ hh => by
    simp only [mem_range, not_lt] at hh
    rw [stairCols_eq_zero (by omega), mul_zero])]
  have h_top : stairCols D j q = D.halfGap - D.t / 2 - 1 := by simp [stairCols, q]
  rw [sum_range_succ, h_top]
  have h_lt : ∀ h ∈ range q, h * stairCols D j h = h * (D.gap - 1) := fun h hh => by
    simp only [mem_range] at hh
    simp only [stairCols]
    rw [ite_eq_right (show ¬ h = q by omega), ite_eq_left hh]
  rw [sum_congr rfl h_lt, ← sum_mul, sum_range_id, ← Nat.choose_two_right]
  ring

/-- `|μ⁻_j| ≤ (Δ/2) q²` at each place. -/
theorem boxes_colsMinus_le (j : D.LiftIndex) (hj : (j : ℕ) ≤ D.m) (τ : D.Φ) :
    ∑ h ∈ range (Fintype.card D.SecondFactorIndex), h * (untwistedDescentPair j).colsMinus τ h ≤
      D.halfGap * (D.m - j) ^ 2 := by
  rw [boxes_colsMinus_eq j hj τ]
  generalize D.m - (j : ℕ) = q
  have hc : (q.choose 2) * 2 = q * (q - 1) := by
    rw [Nat.choose_two_right, Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self q)]
  have hB : q * (D.halfGap - D.t / 2 - 1) ≤ q * D.halfGap := Nat.mul_le_mul_left _ (by omega)
  have hG : (D.gap - 1) * q.choose 2 ≤ D.halfGap * (q * (q - 1)) := by
    rw [← hc, Data.gap]
    calc (2 * D.halfGap - 1) * q.choose 2 ≤ (2 * D.halfGap) * q.choose 2 :=
          Nat.mul_le_mul_right _ (by omega)
      _ = D.halfGap * (q.choose 2 * 2) := by ring
  rcases Nat.eq_zero_or_pos q with h0 | hpos
  · simp [h0]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hG
    nlinarith

/-- **The true size against `L`.** `2 t² · f |μ⁻_j| ≤ q² · L` with `L = f t (t Δ)` the size used
by the GRH proof: the size of `μ⁻_j` over all places is at most `q² / (2 t²)` times `L`. -/
theorem two_mul_sq_t_mul_boxes_le (j : D.LiftIndex) (hj : (j : ℕ) ≤ D.m) (τ : D.Φ) :
    2 * D.t ^ 2 * (Fintype.card D.Φ *
        ∑ h ∈ range (Fintype.card D.SecondFactorIndex), h * (untwistedDescentPair j).colsMinus τ h) ≤
      (D.m - j) ^ 2 * (Fintype.card D.Φ * (D.t * (D.t * D.gap))) := by
  have := boxes_colsMinus_le j hj τ
  calc 2 * D.t ^ 2 * (Fintype.card D.Φ * _)
      ≤ 2 * D.t ^ 2 * (Fintype.card D.Φ * (D.halfGap * (D.m - j) ^ 2)) := by gcongr
    _ = _ := by rw [Data.gap]; ring

/-- The first row of the staircase has at most `q Δ` boxes. -/
theorem rowLen_zero_le (j : D.LiftIndex) (N : ℕ) (hN : D.m - j < N + 1) :
    HookRH.rowLen (stairCols D j) (N + 1) 0 ≤ (D.m - j) * D.gap := by
  simp only [HookRH.rowLen, Fin.val_zero]
  have h_sub : Ioc 0 (D.m - j) ⊆ Ioo 0 (N + 1) := by
    intro h hh
    rw [mem_Ioc] at hh
    rw [mem_Ioo]
    omega
  rw [← sum_subset h_sub (fun h _ hh => by
      rw [mem_Ioc, not_and, not_le] at hh
      exact stairCols_eq_zero (hh (by simp_all)))]
  calc ∑ h ∈ Ioc 0 (D.m - j), stairCols D j h ≤ ∑ _h ∈ Ioc 0 (D.m - j), D.gap :=
        sum_le_sum fun h _ => stairCols_le_gap j h
    _ = (D.m - j) * D.gap := by simp

/-- **The hook number from the size of the staircase.**
`hk(μ⁻_j) ≤ (q Δ + t)^{f (Δ/2) q²}`, with `q = m − j`; the GRH proof uses `(L^L)³` with
`L = 50 f r¹⁰`. -/
theorem hookNumberMinus_le_staircase (j : D.LiftIndex) (hj : (j : ℕ) ≤ D.m) :
    hookNumberMinus j ≤
      (((D.m - j) * D.gap + D.t : ℕ) : ℤ) ^ (Fintype.card D.Φ * (D.halfGap * (D.m - j) ^ 2)) := by
  obtain ⟨τ₀⟩ : Nonempty D.Φ := inferInstance
  rw [HookRH.FrameConstant.hookNumberMinus_eq_pow j hj τ₀, colsMinus_eq_stairCols j hj τ₀]
  have hq := sub_lt_card_secondFactorIndex (D := D) j
  set M := Fintype.card D.SecondFactorIndex with hM_def
  have hMt : M ≤ D.t := card_secondFactorIndex_le D
  obtain ⟨N, hN⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
  have h_boxes : ∑ i, HookRH.rowLen (stairCols D j) M i ≤ D.halfGap * (D.m - j) ^ 2 := by
    rw [HookRH.sum_rowLen, ← colsMinus_eq_stairCols j hj τ₀]
    exact boxes_colsMinus_le j hj τ₀
  have h_H : HookRH.hookProd (HookRH.rowLen (stairCols D j) M) ≤
      ((D.m - j) * D.gap + D.t) ^ (D.halfGap * (D.m - j) ^ 2) := by
    rw [hN] at h_boxes ⊢
    have h0 := rowLen_zero_le j N (hN ▸ hq)
    calc HookRH.hookProd (HookRH.rowLen (stairCols D j) (N + 1))
        ≤ (HookRH.rowLen (stairCols D j) (N + 1) 0 + (N + 1)) ^
            ∑ i, HookRH.rowLen (stairCols D j) (N + 1) i :=
          HookRH.hookProd_le_pow _ (HookRH.rowLen_antitone _ _)
      _ ≤ ((D.m - j) * D.gap + D.t) ^ ∑ i, HookRH.rowLen (stairCols D j) (N + 1) i :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) h_boxes
  have h_nat := Nat.pow_le_pow_left h_H (Fintype.card D.Φ)
  rw [← pow_mul, mul_comm (D.halfGap * _)] at h_nat
  exact_mod_cast h_nat

end HookRH.ExactBoxes
