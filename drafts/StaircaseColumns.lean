import New.UpperBound.Objects.Rows

/-!
# DRAFT, not yet compiled: the diagram `μ⁻_j` is the same staircase at every place

The hook number used by the GRH proof is that of `(D.descentPair ϑ j).colsMinus`
(`New.Data.descentPair`; `hookNumberMinus j` uses `ϑ = 1`). Its column count at height `h` and
place `τ` is

  `(min(ς_τ(r−h−1), −κ_j(τ) − t/2) − ς_τ(r−h) − 1)₊`,   `ς_τ = New.Data.targetParameter τ`.

On its tail `ς_τ(i) = −κ(τ) − (i+1−k) Δ`, so the place weight `κ(τ)` is a common translate and
cancels in the differences. Expected result, for `j < m` and `1 ≤ h`:

* `h = m − j`: `B = Δ/2 − t/2 − 1` columns;
* `1 ≤ h < m − j`: `Δ − 1` columns;
* `h > m − j`: none.

This is the staircase `P_q = Δ_q^B ∏_{h<q} Δ_h^{Δ−1}`, `q = m − j`, assumed in
`HookRH.RelativeFockBridge` and in `HookRH.Radial` (beta-numbers `B + Δ u`), now read off the GRH
data, and it does not depend on the place `τ`.

Status: statement written; the proof below is a first attempt and has not been checked by Lean.
This file is not imported by `HookRH.lean`.
-/

namespace HookRH.Staircase

open New

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar)

/-- **The diagram `μ⁻_j`**: `B` columns of height `m − j`, `Δ − 1` columns of each smaller
height, none above, at every place. -/
theorem colsMinus_eq (j : ℕ) (hj : j < D.m) (τ : D.Φ) (h : ℕ) (hh : 1 ≤ h) :
    (D.descentPair ϑ j).colsMinus τ h =
      if h = D.m - j then D.halfGap - D.t / 2 - 1
      else if h < D.m - j then D.gap - 1 else 0 := by
  simp only [Data.descentPair, Data.targetParameter_eq, Data.liftWeight_eq]
  split_ifs <;> grind [Data.k, Data.gap]

/-- **The diagram does not depend on the place.** -/
theorem colsMinus_indep (j : ℕ) (hj : j < D.m) (τ τ' : D.Φ) (h : ℕ) :
    (D.descentPair ϑ j).colsMinus τ h = (D.descentPair ϑ j).colsMinus τ' h := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp only [Data.descentPair, Data.targetParameter_eq, Data.liftWeight_eq]
    split_ifs <;> grind [Data.k, Data.gap]
  · rw [colsMinus_eq D ϑ j hj τ h hh, colsMinus_eq D ϑ j hj τ' h hh]

end HookRH.Staircase
