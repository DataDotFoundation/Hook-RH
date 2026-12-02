/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.Skeleton.GramPlaces
import New.Reduction.MainInequality

/-!
# The upper bound, place by place

The main inequality of the GRH proof (`New.star_inequality`) bounds the Gram determinant of the
lifts of one family of target forms from both sides. `HookRH/Rewrite/Skeleton/GramPlaces.lean` presents the lower
bound (Theorem C) as the product formula for that determinant, with local bounds at every place.
This file does the same for the upper bound (Theorems A and B).

**Trading divisibility for size.** The target forms of Theorem A are `y = c_B · e₀ s c_ss⁻¹ 𝒫 φ`,
with the positive rational number `c_B = ∏_l l^{-g_l}` (`New.Data.invGainFactor`), `g_l` the gain at
`l`. Multiplying by `c_B` adds `2 log c_B` to the log squared size at every archimedean place
(`New.Data.normSqAt_normalizedPoincare`) and removes the gain `g_l` at `l`, where `|c_B|_l = l^{g_l}`
(`New.Data.norm_invGainFactor`). As `c_B` is rational, the product formula says these shifts
cancel: `log c_B + ∑_l g_l log l = 0` (`log_invGainFactor_add_sum_eq_zero`). The normalisation moves
budget between the places without changing the total.

**The upper bound as local bounds.** Theorems A and B give a family `y` of `n ≥ (1 - 4/b²) d_T`
independent target forms. Its Gram determinant has, for any family of twists allowed at their
primes, local bounds at every place (`exists_family_localGramLe`): at the archimedean places
`n (main - m rem + f a log⁴ b)` (Theorem A (a) and Hadamard), at the finite places a total of
`2 d_T · indexBudget` (Theorem A (b) and Theorem B). Theorem C, in
`HookRH.GramPlaces.covolume_add_index_nonneg_places`, bounds the same local budgets from below.
-/

open Finset Real Module Submodule New New.Data HookRH.GramPlaces TauCeti

namespace HookRH.UpperBoundPlaces

variable {P : Parameters} (D : Data P)

/-- `log c_B = -∑_l g_l log l`, the sum over the non-split primes below `x₁` and the level `N`. -/
theorem log_invGainFactor_eq :
    log (D.invGainFactor : ℝ) =
      -∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, (D.gainExponent l : ℝ) * log l := by
  rw [invGainFactor, Rat.cast_prod, log_prod (fun l hl => by
    have := (D.prime_of_mem_smallNonsplitPrimes_union hl).pos
    positivity), ← sum_neg_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [Rat.cast_zpow, Rat.cast_natCast, Real.log_zpow, Int.cast_neg, neg_mul]

/-- At a prime `l`, `log |c_B|_l = g_l log l`: the normalisation removes the gain `g_l`. -/
theorem log_norm_invGainFactor (l : ℕ) [hl : Fact l.Prime] :
    log ‖(D.invGainFactor : ℂ_[l])‖ = (D.gainExponent l : ℝ) * log l := by
  have h_p : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
    have h := PadicComplex.norm_extends (p := l) ((l : ℚ_[l]) : PadicAlgCl l)
    rw [PadicAlgCl.norm_extends, Padic.norm_p] at h
    simpa using h
  rw [norm_invGainFactor, h_p, Real.log_zpow, Real.log_inv]
  push_cast
  ring

/-- **The product formula for the normalising factor.** `log c_B + ∑_l g_l log l = 0`: the size
`2 log c_B` added at the archimedean places is the divisibility `2 ∑_l g_l log l` removed at the
finite places. -/
theorem log_invGainFactor_add_sum_eq_zero :
    log (D.invGainFactor : ℝ) +
      ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, (D.gainExponent l : ℝ) * log l = 0 := by
  rw [log_invGainFactor_eq, neg_add_cancel]

/-- **The main inequality, place by place.** Theorems A and B give `n ≥ (1 - 4/b²) d_T` independent
target forms whose Gram determinant has, for every family of twists allowed at their primes, local
bounds at every place with budget `c = n (main - m rem + f a log⁴ b)` at the archimedean places and
`d = 2 d_T · 10 log(1 + 2 b²) · f a log³ b` in total at the finite places (the upper bound). Theorem
C bounds the same budget from below: `d_T (main - 3 f a log⁴ b) ≤ c + d`. The main amount `main`
then cancels between the two sides (`New.star_inequality`). -/
theorem exists_family_localGramLe :
    ∃ (n : ℕ) (y : Fin n → D.targetForms), LinearIndependent ℂ y ∧
      (1 - 4 / D.b ^ 2) * D.targetDim ≤ n ∧
      (∀ θ : PrimePadicIso → D.MFoldTwist, (∀ ι : PrimePadicIso, ι.prime.Coprime (θ ι).normQ) →
        ∃ b : Place → ℝ, LocalGramLe D.targetLattice θ y b ∧
          BudgetLe b (n * (D.mainAmount - D.m * D.totalRemainder + D.f * D.a * D.logB ^ 4))
            (2 * (D.targetDim * (10 * log (1 + 2 * D.b ^ 2) * D.errorUnit)))) ∧
      D.targetDim * (D.mainAmount - 3 * (D.f * D.a * D.logB ^ 4)) ≤
        n * (D.mainAmount - D.m * D.totalRemainder + D.f * D.a * D.logB ^ 4) +
          2 * (D.targetDim * (10 * log (1 + 2 * D.b ^ 2) * D.errorUnit)) := by
  obtain ⟨-, t, h_translate_budget, h_span_dimension⟩ := D.enough_forms
  let logNormBound : ℝ := D.mainAmount - D.m * D.totalRemainder + D.f * D.a * D.logB ^ 4
  let indexBudgetPerDim : ℝ := 10 * log (1 + 2 * D.b ^ 2) * D.errorUnit
  let short : Set D.ramifiedSourceForms :=
    {φ ∈ D.integralRamified | ∀ (g : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.normalizedPoincare g φ)).normSqAt σ ≤ exp logNormBound}
  have h_short_span : span ℂ short = ⊤ := D.span_short_integralRamified_eq_top
  -- A + B: a basis from the images of short source forms under the chosen translates.
  obtain ⟨n, y, h_indep, h_near_full_rank, h_image_short⟩ : ∃ (n : ℕ) (y : Fin n → D.targetForms),
      LinearIndependent ℂ y ∧ (1 - 4 / D.b ^ 2) * D.targetDim ≤ n ∧
      ∀ i : Fin n, ∃ g ∈ t, y i ∈ D.normalizedPoincare g '' short := by
    let images : Set D.targetForms := ⋃ g ∈ t, D.normalizedPoincare g '' short
    have span_eq : span ℂ images = ⨆ g ∈ t, (D.normalizedPoincare g).range := by
      simp only [images, span_iUnion₂, span_image, h_short_span, Submodule.map_top]
    obtain ⟨y, hy_mem, -, h_indep⟩ := exists_fun_fin_finrank_span_eq ℂ images
    refine ⟨finrank ℂ (span ℂ images), y, h_indep, by rwa [span_eq], fun i ↦ ?_⟩
    simpa only [images, Set.mem_iUnion, exists_prop] using hy_mem i
  -- The archimedean places: each form is short, and Hadamard's inequality.
  have h_covolume_upper : D.targetLattice.CovolumeLe y (n * logNormBound) := by
    refine TwistedLattice.covolumeLe_of_normSqAt_le fun i σ ↦ ?_
    obtain ⟨g, -, φ, ⟨-, hφ_short⟩, hφ_eq⟩ := h_image_short i
    rw [normSqAt_targetLattice, ← hφ_eq]
    exact hφ_short g σ
  -- The finite places: the index of Theorem A (b), with the translates of Theorem B.
  have h_index_upper : D.targetLattice.IndexLe y (D.targetDim * indexBudgetPerDim) := by
    have h_errorUnit_nonneg : 0 ≤ D.errorUnit := (HasLogBound.pos D).le
    have hy_int (i : Fin n) : ∃ g ∈ t, y i ∈ D.normalizedPoincare g '' D.integralRamified := by
      obtain ⟨g, hg, φ, ⟨hφ_int, -⟩, hφ_eq⟩ := h_image_short i
      exact ⟨g, hg, φ, hφ_int, hφ_eq⟩
    refine (D.indexLe_normalizedPoincare t hy_int).mono ?_
    calc #t * finrank ℂ D.ramifiedSourceForms * (2 * D.errorUnit)
        ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) * (2 * D.errorUnit) := by grw [h_translate_budget]
      _ = D.targetDim * indexBudgetPerDim := by ring
  -- Theorem C bounds the same archimedean and finite budgets from below.
  have h_lower := integral_forms_long h_indep h_near_full_rank h_index_upper h_covolume_upper
  exact ⟨n, y, h_indep, h_near_full_rank,
    fun θ hθ => localGramLe_of_covolumeLe_of_indexLe h_covolume_upper h_index_upper hθ, h_lower⟩

end HookRH.UpperBoundPlaces
