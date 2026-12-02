/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import New.UpperBound.Kernels.DefiniteKernelSize
import New.OneLift.ComparisonOperator.FirstFactors

/-!
# The size of the definite theta kernels, by the short side

`New.Rows.M_pow_mul_card_mul_exp_le` bounds the constants of a definite theta kernel on `Hom(L, N)`
by `exp x₁`, under the uniform hypothesis `|L|, |N| ≤ Δ = D.gap = 2 r⁸`. This is a bound by the long
side of the diagrams of the proof, the number `Δ` of columns of each height; it needs roughly
`x^185 ≤ x₁`, and it is one of the two steps of the condensed proof that constrain the scale `x₁`
directly (`scripts/scale_audit.sh`: it fails for `x^175 ≤ x₁`).

The index sets at which the lemma is used are small: their product has at most `20 r m` elements
(`card_carrier_le`, `card_firstFactor_le`, `card_added_le`, `card_two_le` for the four call sites of
`New.Rows.exists_ne_zero_isModKernelScale`, in `New.OneLift.ComparisonOperator.FirstFactors` and
`New.Congruences.Selmer.ClassSums`), a bound by the short side, the rank. With it the same constants are
at most `exp (x^40)` (`M_pow_mul_card_mul_exp_le_x40`), so this step needs only `x^40 ≤ x₁`.
-/

open Real Fintype New New.Data

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

namespace HookRH.KernelSize

variable {E L N : Type} [Fintype L] [DecidableEq L] [Fintype N] [DecidableEq N]

/-- The size condition: with `|N| |L| ≤ 20 r m` in place of `|N|, |L| ≤ Δ`, `x^40` suffices. -/
theorem size_x40 {P : Parameters} (D : Data P) :
    (2 * D.f * (20 * D.r * D.m) : ℝ) * (2 * log D.M) * 2 + (P.constantBound * (P.q₁ D.towerExp *
      (20 * D.r * D.m) + 1) ^ 2 + D.f * (20 * D.r * D.m) * log (2 * D.M + 2)) ≤ D.x ^ 40 :=
  D.le_of_hasLogBound

/-- **The constants of a definite theta kernel, by the short side.** If `|N| |L| ≤ 20 r m`, the
three factors of `New.Rows.M_pow_mul_card_mul_exp_le` are at most `exp (x^40)`. -/
theorem M_pow_mul_card_mul_exp_le_x40 {P : Parameters} {D : Data P} {d : ℕ} {𝔪 : Modulus D.E}
    (hNL : card N * card L ≤ 20 * D.r * D.m) (hd : d ≤ D.M) (h𝔪 : ↑(D.M ^ 2) ∈ 𝔪.ideal) :
    ((D.M : ℝ) ^ 2) ^ (2 * Core.numInfPlaces D.E * card (N × L)) * card (N × L → 𝔪.ResidueRing) *
        exp (P.constantBound * (P.q₁ D.towerExp * card (N × L) + 1) ^ 2 +
          card (P.Φ D.towerExp × N × L) * log (2 * d + 2)) ≤
      exp (D.x ^ 40) := by
  let k : ℕ := 2 * Core.numInfPlaces D.E * card (N × L)
  let e : ℝ := P.constantBound * (P.q₁ D.towerExp * card (N × L) + 1) ^ 2 +
    card (P.Φ D.towerExp × N × L) * log (2 * d + 2)
  have h_card : (card (N × L → 𝔪.ResidueRing) : ℝ) ≤ (D.M ^ 2) ^ k := by
    rw [card_fun, card_eq_nat_card (α := 𝔪.ResidueRing), pow_mul]
    exact_mod_cast Nat.pow_le_pow_left (𝔪.card_residueRing_le h𝔪 NeZero.one_le) _
  have h_pow : ((D.M : ℝ) ^ 2) ^ k = exp (k * (2 * log D.M)) := by
    simp [exp_natCast_mul, two_mul, sq, exp_add, exp_log, NeZero.pos]
  set c : ℝ := (card N : ℝ) * card L with hc_def
  have hc : c ≤ 20 * D.r * D.m := by simp only [hc_def]; exact_mod_cast hNL
  have hc0 : 0 ≤ c := by positivity
  have hM : (1 : ℝ) ≤ D.M := mod_cast NeZero.one_le
  have hlogM : 0 ≤ log D.M := log_nonneg hM
  have hcB : 0 ≤ P.constantBound := by linarith [(Data.le_constantBound (P := P)).1]
  have hdM : (d : ℝ) ≤ D.M := by exact_mod_cast hd
  have hd0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have hd' : log (2 * d + 2) ≤ log (2 * D.M + 2) := log_le_log (by linarith) (by linarith)
  have hlogd : 0 ≤ log (2 * (d : ℝ) + 2) := log_nonneg (by linarith)
  have hf : (card (P.Φ D.towerExp) : ℝ) = D.f := rfl
  have h_form : (k : ℝ) * (2 * log D.M) + k * (2 * log D.M) + e =
      (2 * D.f * c) * (2 * log D.M) * 2 +
        (P.constantBound * (P.q₁ D.towerExp * c + 1) ^ 2 + D.f * c * log (2 * d + 2)) := by
    simp only [k, e, card_prod, hc_def]
    push_cast
    rw [hf]
    ring
  have h_log : (k : ℝ) * (2 * log D.M) + k * (2 * log D.M) + e ≤ D.x ^ 40 := by
    rw [h_form]
    refine le_trans ?_ (size_x40 D)
    gcongr
  grw [h_card, h_pow, ← exp_add, ← exp_add, h_log]

/-! ### The call sites: the index sets have at most `20 r m` pairs -/

variable {P : Parameters} (D : Data P)

theorem r_ge (_ : True := trivial) : 100 * D.m ≤ D.r := by
  have := D.hundred_mul_m_le_k
  have := D.k_le_r
  omega

/-- `Fin m × CarrierIndex`, the first kernel in `FirstFactors`. -/
theorem card_carrier_le : D.m * card D.CarrierIndex ≤ 20 * D.r * D.m := by
  have := r_ge D
  simp only [CarrierIndex, card_sum, card_fin]
  nlinarith

/-- `Fin j × FirstFactorIndex j`. -/
theorem card_firstFactor_le (j : D.LiftIndex) : (j : ℕ) * card (FirstFactorIndex j) ≤ 20 * D.r * D.m := by
  have := r_ge D
  have hj : (j : ℕ) ≤ D.m := (show 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ D.m from j.prop).2
  rw [card_firstFactorIndex]
  have h1 : (j : ℕ) * (D.r + 9 * D.m + 1) ≤ D.m * (D.r + 9 * D.m + 1) := Nat.mul_le_mul_right _ hj
  have hm : 1 ≤ D.m := by have := D.ten_thousand_le_m; omega
  have h2 : D.m * (9 * D.m + 1) ≤ D.m * D.r := Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-- `AddedIndex j × FirstFactorIndex j`. -/
theorem card_added_le (j : D.LiftIndex) :
    card (AddedIndex j) * card (FirstFactorIndex j) ≤ 20 * D.r * D.m := by
  have := r_ge D
  have hm : 1 ≤ D.m := by have := D.ten_thousand_le_m; omega
  have hj : (j : ℕ) ≤ D.m := (show 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ D.m from j.prop).2
  have hA : card (AddedIndex j) ≤ 12 * D.m + 1 := by
    simp only [AddedIndex, FlatIndex, CarrierIndex, card_sum, card_fin]
    omega
  rw [card_firstFactorIndex]
  calc card (AddedIndex j) * (D.r + 9 * D.m + 1) ≤ (12 * D.m + 1) * (D.r + 9 * D.m + 1) :=
        Nat.mul_le_mul_right _ hA
    _ ≤ 20 * D.r * D.m := by nlinarith

/-- `Fin 2 × Fin 2`, the kernel of the class sums in `New.Congruences.Selmer.ClassSums`. -/
theorem card_two_le : 2 * 2 ≤ 20 * D.r * D.m := by
  have := r_ge D
  have hm : 1 ≤ D.m := by have := D.ten_thousand_le_m; omega
  nlinarith

end HookRH.KernelSize
