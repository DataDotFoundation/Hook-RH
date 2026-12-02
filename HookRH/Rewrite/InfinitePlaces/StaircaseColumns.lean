/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import New.UpperBound.Objects.Rows

/-!
# The diagram `μ⁻_j` is the same staircase at every place

The hook number used by the GRH proof (`hookNumberMinus j`, through `hookNumber_pos` and
`hookNumber_le`) is that of the column counts `(D.descentPair ϑ j).colsMinus`
(`New.Data.descentPair`). At height `h` and place `τ` the count is

  `(min(ς_τ(r−h−1), −κ_j(τ) − t/2) − ς_τ(r−h) − 1)₊`,   `ς_τ = New.Data.targetParameter τ`.

On its tail `ς_τ(i) = −κ(τ) − (i+1−k) Δ`: the place weight `κ(τ)` is a common translate of the
tail and of `−κ_j(τ)`, so it cancels in the differences. For `j < m` (`colsMinus_eq`):

* height `m − j`: `B = Δ/2 − t/2 − 1` columns;
* heights below `m − j`: `Δ − 1` columns;
* heights above: none.

So `μ⁻_j` is the staircase `P_q = Δ_q^B ∏_{h<q} Δ_h^{Δ−1}`, `q = m − j`, of `HookRH.RelativeFockBridge`
and `HookRH.Radial` (beta-numbers `B + Δ u`), read off the GRH data, and it is the same at every
place (`colsMinus_indep`). (Height `0` also gets `Δ − 1`; the corresponding minor `Δ_0` is `1`.)
-/

namespace HookRH.Staircase

open New

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar)

/-- **The diagram `μ⁻_j`**: `B = Δ/2 − t/2 − 1` columns of height `m − j`, `Δ − 1` columns of each
smaller height, none above, at every place `τ`. -/
theorem colsMinus_eq (j : ℕ) (hj : j ≤ D.m) (τ : D.Φ) (h : ℕ) :
    (D.descentPair ϑ j).colsMinus τ h =
      if h = D.m - j then D.halfGap - D.t / 2 - 1
      else if h < D.m - j then D.gap - 1 else 0 := by
  have hk := D.k_pos
  have hkm := D.hundred_mul_m_le_k
  have hkr := D.k_le_r
  have hH := D.k_add_t_add_one_le_halfGap
  have hkdef : D.k = D.r + 1 - D.m := rfl
  have hgap : D.gap = 2 * D.halfGap := rfl
  have hkev := D.k_even
  simp only [Data.descentPair, Data.targetParameter_eq, Data.liftWeight_eq]
  have hJ : (0 : ℤ) ≤ (j : ℤ) * D.gap := by positivity
  rcases lt_or_ge h D.m with hlt | hge
  · -- the tail: `u = m − h ≥ 1`
    have e1 : D.r - h - 1 + 2 - D.k = D.m - h := by omega
    have e2 : D.r - h + 2 - D.k = D.m - h + 1 := by omega
    rw [ite_eq_right (show ¬ (D.r - h - 1 + 1 < D.k) by omega),
      ite_eq_right (show ¬ (D.r - h + 1 < D.k) by omega), e1, e2]
    push_cast
    simp only [add_mul, one_mul]
    clear e1 e2
    rcases lt_trichotomy j (D.m - h) with hu | hu | hu
    · rw [ite_eq_right (show ¬ h = D.m - j by omega), ite_eq_left (show h < D.m - j by omega)]
      have hU : ((D.m - h : ℕ) : ℤ) * D.gap ≥ (j : ℤ) * D.gap + D.gap := by
        have : ((j : ℤ) + 1) ≤ ((D.m - h : ℕ) : ℤ) := by omega
        nlinarith
      generalize ((D.m - h : ℕ) : ℤ) * D.gap = U at *
      generalize (j : ℤ) * D.gap = J at *
      omega
    · rw [ite_eq_left (show h = D.m - j by omega), ← hu]
      generalize (j : ℤ) * D.gap = J at *
      omega
    · rw [ite_eq_right (show ¬ h = D.m - j by omega), ite_eq_right (show ¬ h < D.m - j by omega)]
      have hU : ((D.m - h : ℕ) : ℤ) * D.gap + D.gap ≤ (j : ℤ) * D.gap := by
        have : ((D.m - h : ℕ) : ℤ) + 1 ≤ (j : ℤ) := by omega
        nlinarith
      generalize ((D.m - h : ℕ) : ℤ) * D.gap = U at *
      generalize (j : ℤ) * D.gap = J at *
      omega
  · rcases eq_or_lt_of_le hge with heq | hgt
    · -- `h = m`: one entry of the head, one of the tail
      subst heq
      have e2 : D.r - D.m + 2 - D.k = 1 := by omega
      rw [ite_eq_left (show D.r - D.m - 1 + 1 < D.k by omega),
        ite_eq_right (show ¬ (D.r - D.m + 1 < D.k) by omega), e2]
      push_cast
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [ite_eq_left (show D.m = D.m - 0 by omega)]
        omega
      · rw [ite_eq_right (show ¬ D.m = D.m - j by omega), ite_eq_right (show ¬ D.m < D.m - j by omega)]
        have : (D.gap : ℤ) ≤ (j : ℤ) * D.gap := by nlinarith
        generalize (j : ℤ) * D.gap = J at *
        omega
    · -- `h > m`: both entries in the head, far above the weight term
      rw [ite_eq_right (show ¬ h = D.m - j by omega), ite_eq_right (show ¬ h < D.m - j by omega),
        ite_eq_left (show D.r - h - 1 + 1 < D.k by omega), ite_eq_left (show D.r - h + 1 < D.k by omega)]
      generalize (j : ℤ) * D.gap = J at *
      omega

/-- **The diagram does not depend on the place.** -/
theorem colsMinus_indep (j : ℕ) (hj : j ≤ D.m) (τ τ' : D.Φ) (h : ℕ) :
    (D.descentPair ϑ j).colsMinus τ h = (D.descentPair ϑ j).colsMinus τ' h := by
  rw [colsMinus_eq D ϑ j hj τ h, colsMinus_eq D ϑ j hj τ' h]

end HookRH.Staircase
