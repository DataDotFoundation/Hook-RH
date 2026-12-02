/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-!
# Centred scalings: a common scale times a part of product one

A positive vector `x : ι → ℝ` over a finite nonempty index set (in the application, one positive
number per infinite place) splits as

  `x_w = geomMean x · rel x w`,   `∏_w rel x w = 1`,

where `geomMean x = exp (mean_w log x_w)` is the common scale and `rel x` the relative part, whose
logarithm is centred (`∑_w log (rel x w) = 0`). Rescaling `x` by a common factor changes only the
common scale (`rel_smul`, `geomMean_smul`), and the relative part is trivial exactly when `x` is
constant (`rel_eq_one_iff`). This is the multiplicative form of `RelativeFock.center`.

`HookRH.CentredAdelicSum` applies it to the scaling idele of the Weil representation.
-/

open Finset Real

namespace HookRH.Centred

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The mean of the logarithms. -/
noncomputable def meanLog (x : ι → ℝ) : ℝ := (∑ w, log (x w)) / Fintype.card ι

/-- The common scale: the geometric mean `exp (mean_w log x_w)`. -/
noncomputable def geomMean (x : ι → ℝ) : ℝ := exp (meanLog x)

/-- The relative part: `exp (log x_w − mean log x)`. -/
noncomputable def rel (x : ι → ℝ) (w : ι) : ℝ := exp (log (x w) - meanLog x)

theorem card_ne_zero : (Fintype.card ι : ℝ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

omit [Nonempty ι] in
theorem geomMean_pos (x : ι → ℝ) : 0 < geomMean x := exp_pos _

omit [Nonempty ι] in
theorem rel_pos (x : ι → ℝ) (w : ι) : 0 < rel x w := exp_pos _

/-- The logarithm of the relative part is centred. -/
theorem sum_log_rel (x : ι → ℝ) : ∑ w, log (rel x w) = 0 := by
  simp only [rel, log_exp, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, meanLog]
  field_simp [card_ne_zero (ι := ι)]
  ring

/-- **Product one.** -/
theorem prod_rel (x : ι → ℝ) : ∏ w, rel x w = 1 := by
  rw [← exp_log (prod_pos fun w _ => rel_pos x w), log_prod fun w _ => (rel_pos x w).ne',
    sum_log_rel, exp_zero]

omit [Nonempty ι] in
/-- **The splitting**: a positive vector is its common scale times its relative part. -/
theorem geomMean_mul_rel {x : ι → ℝ} (hx : ∀ w, 0 < x w) (w : ι) :
    geomMean x * rel x w = x w := by
  rw [geomMean, rel, ← exp_add, add_sub_cancel, exp_log (hx w)]

theorem meanLog_smul {x : ι → ℝ} (hx : ∀ w, 0 < x w) {c : ℝ} (hc : 0 < c) :
    meanLog (c • x) = log c + meanLog x := by
  simp only [meanLog, Pi.smul_apply, smul_eq_mul, log_mul hc.ne' (hx _).ne', sum_add_distrib,
    sum_const, card_univ, nsmul_eq_mul]
  field_simp [card_ne_zero (ι := ι)]

/-- A common rescaling changes the common scale only. -/
theorem geomMean_smul {x : ι → ℝ} (hx : ∀ w, 0 < x w) {c : ℝ} (hc : 0 < c) :
    geomMean (c • x) = c * geomMean x := by
  rw [geomMean, meanLog_smul hx hc, exp_add, exp_log hc, geomMean]

/-- **A common rescaling leaves the relative part unchanged.** -/
theorem rel_smul {x : ι → ℝ} (hx : ∀ w, 0 < x w) {c : ℝ} (hc : 0 < c) :
    rel (c • x) = rel x := by
  funext w
  simp only [rel, meanLog_smul hx hc, Pi.smul_apply, smul_eq_mul, log_mul hc.ne' (hx w).ne']
  congr 1
  ring

/-- **Homogeneity criterion**: the relative part is trivial exactly when `x` is constant. -/
theorem rel_eq_one_iff {x : ι → ℝ} (hx : ∀ w, 0 < x w) :
    (∀ w, rel x w = 1) ↔ ∀ w w', x w = x w' := by
  constructor
  · intro h w w'
    rw [← geomMean_mul_rel hx w, ← geomMean_mul_rel hx w', h w, h w']
  · intro h w
    obtain ⟨w₀⟩ := ‹Nonempty ι›
    have hconst : x = (x w₀) • fun _ : ι => (1 : ℝ) := by
      funext w'; simp [h w' w₀]
    have h1 : ∀ w' : ι, rel (fun _ : ι => (1 : ℝ)) w' = 1 := fun w' => by
      simp [rel, meanLog]
    rw [hconst, rel_smul (fun _ => one_pos) (hx w₀), h1]

omit [Nonempty ι] in
/-- The common scale of `x^p` (`p` real, `x` positive) is the `p`-th power of the common scale;
used for `κ_w = (2π Im τ_w ȷ)^{-1/2}`. -/
theorem rel_rpow {x : ι → ℝ} (hx : ∀ w, 0 < x w) (p : ℝ) (w : ι) :
    rel (fun w => x w ^ p) w = rel x w ^ p := by
  have hm : meanLog (fun w => x w ^ p) = p * meanLog x := by
    simp only [meanLog, log_rpow (hx _), ← mul_sum]
    ring
  rw [rel, hm, log_rpow (hx w), rel, ← exp_mul]
  congr 1
  ring

omit [Nonempty ι] in
theorem geomMean_rpow {x : ι → ℝ} (hx : ∀ w, 0 < x w) (p : ℝ) :
    geomMean (fun w => x w ^ p) = geomMean x ^ p := by
  have hm : meanLog (fun w => x w ^ p) = p * meanLog x := by
    simp only [meanLog, log_rpow (hx _), ← mul_sum]
    ring
  rw [geomMean, hm, geomMean, ← exp_mul, mul_comm]

end HookRH.Centred
