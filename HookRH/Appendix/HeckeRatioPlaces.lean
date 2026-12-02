/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Appendix.DirectionPlaces
import New.OneLift.HeckeValues.TwistedValueHeights

/-!
# The ratio of Hecke values, place by place

What remains of the cost of one lift, after the comparison determinant
(`HookRH/Rewrite/Skeleton/LiftCostPlaces.lean`), is a ratio of Hecke values. Its height is bounded in
`New.Data.heightLe_inv_ratio`: for a main pair `p` the inverse ratio `|L(z, ν⁻¹)| / |L(z, (νϑ)⁻¹)|`
at the twists `ϑ = ξ_ι^j` has height at most `6 B - directionAmount`, `B` the denominator budget.
The proof writes the inverse ratio as a product of factors whose bounds come from the two kinds of
places:

* at `∞`, the squared norm `‖φ₁‖²` of the untwisted lift, of height at most `B - ∑_τ jetSize(κ_τ)`
  (`New.Data.heightLe_norm_trivialLift_sq`): the sizes of derivatives at the infinite places of `E`;
* at each prime `l`, the pairings `⟪Ξ, φ⟫` of the twisted lift with test forms, of valuation at
  most that of `c₀ ρ` plus `F(l) = localPrimeSumTotal l`
  (`New.Data.exists_isTestForm_le_norm_inner_trivialLift`): the divisibility of derivatives at `l`.

With `HookRH.DirectionPlaces.localDirection` (the local term of the direction amount at a place of
`ℚ`, `∑_τ jetSize(κ_τ)` at `∞` and `-2 log l · F(l)` at `l`) these are one statement each:

* `heightLe_norm_trivialLift_sq_places`: `‖φ₁‖²` has height at most `B - localDirection ∞`;
* `exists_isTestForm_le_norm_inner_places`: at `l`, `|c₀ ρ|_l · e^{localDirection l / 2} ≤ |⟪Ξ, φ⟫|_l`;
* `heightLe_inv_ratio_places`: the inverse ratio has height at most
  `6 B - ∑_v localDirection v`, the sum over `∞` and the primes `l < ⌈x₁⌉` (the local terms vanish
  above). The proof is that of `New.Data.heightLe_inv_ratio` with the factor of the pairings bounded
  place by place, so that the final tally is a ledger over the places of `ℚ`:
  `B - localDirection ∞` from `‖φ₁‖²`, `B` from the denominators of the projections, `2 x₁` from the
  auxiliary ratio, and `2 B - ∑_l localDirection l` from the pairings. The direction amount itself
  is never formed.
-/

open Finset Real New New.Data CriticalPair HookRH.DirectionPlaces Matrix Fintype
  IsUltrametricDist Rows LValueData Submodule Exchange AutChar

namespace HookRH.HeckeRatioPlaces

variable {P : Parameters} {D : Data P}

/-- **The archimedean factor.** The squared norm of the untwisted lift of a main pair has height at
most `B - localDirection ∞`, `B` the denominator budget. -/
theorem heightLe_norm_trivialLift_sq_places {j : ℕ} {p : D.CriticalPair} (hp : p.IsMainPair j) :
    HeightLe (fun _ : PrimePadicIso ↦ ‖trivialLift hp.hasLiftRank TameChar.one‖ ^ 2)
      (D.denominatorBudget - localDirection D none) :=
  heightLe_norm_trivialLift_sq hp

/-- `l ^ (-F(l)) = e^{localDirection l / 2}`: the local term of the direction amount at `l` is the
logarithm of the divisibility forced at `l`, twice. -/
theorem rpow_neg_localPrimeSumTotal (l : ℕ) [hl : Fact l.Prime] :
    (l : ℝ) ^ (-D.localPrimeSumTotal l) = exp (localDirection D (some l) / 2) := by
  rw [rpow_def_of_pos (mod_cast hl.out.pos), localDirection]
  congr 1
  ring

/-- **The finite factors.** For a main pair `p` and a pair `q₂` with empty row there is `c₀ ≠ 0`,
with conjugates at most `e^{fmb/k + 3x³⁴}`, such that at every prime `l`, every `l`-adic place and
every twist `ϑ` prime to `l`, some test form `Ξ` has
`|c₀ ρ(ϑ)|_l · e^{localDirection l / 2} ≤ |⟪Ξ, φ_ϑ⟫|_l`: the pairing loses at most the local term
of the direction amount at `l`. -/
theorem exists_isTestForm_le_norm_inner_places {j : D.LiftIndex} {p q₂ : D.CriticalPair}
    (hp : p.IsMainPair j) (hq₂ : q₂.HasEmptyRow (Fin 4)) :
    ∃ c₀ : ℂ, c₀ ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ c₀‖ ≤ exp (D.f * D.m / D.k * D.b + 3 * D.x ^ 34)) ∧
      ∀ (l : ℕ) [Fact l.Prime] [PadicPlace l] (ϑ : D.Twist), l.Coprime ϑ.normQ →
        ∃ Ξ : (lValueData hp.hasLiftRank ϑ).descentPair.FormV,
          (lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm l Ξ ∧
          ‖ιₚ (c₀ * q₂.ratio ϑ)‖ * exp (localDirection D (some l) / 2) ≤
            ‖ιₚ (inner ℂ Ξ (CriticalPair.trivialLift hp.hasLiftRank ϑ))‖ := by
  obtain ⟨c₀, hc₀, h_arch, h_fin⟩ := exists_isTestForm_le_norm_inner_trivialLift hp hq₂
  refine ⟨c₀, hc₀, h_arch, fun l _ _ ϑ hϑ => ?_⟩
  obtain ⟨Ξ, hΞ, h⟩ := h_fin l ϑ hϑ
  exact ⟨Ξ, hΞ, by rwa [← rpow_neg_localPrimeSumTotal]⟩

/-- **The inverse ratio of Hecke values, place by place.** For a regular family of twists and a main
pair `p` for `j`, the inverse ratios at `ξ_ι^j` have height at most `6 B - ∑_v localDirection v`,
summed over `∞` and the primes below `⌈x₁⌉`. The proof is that of `New.Data.heightLe_inv_ratio`,
with the pairing factor bounded place by place: at `ι ∣ l` it loses `-localDirection l`, and the
final tally is a sum over the places of `ℚ`; the direction amount is never formed. -/
theorem heightLe_inv_ratio_places {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.IsRegularFamily θ)
    (j : D.LiftIndex) (p : D.CriticalPair) (hp : p.IsMainPair j) :
    HeightLe (fun ι : PrimePadicIso ↦ (p.ratio ((θ ι).powTwist j))⁻¹)
      (6 * D.denominatorBudget -
        (localDirection D none +
          ∑ l ∈ range ⌈D.x₁⌉₊ with l.Prime, localDirection D (some l))) := by
  -- Up to a power of `N(Q)`, the inverse ratio is `‖φ₁‖² / ‖φ‖²` for the untwisted lift `φ₁` and
  -- the twisted lift `φ`. With test forms `Ξ`, `Ξ'` at `ι` and at its conjugate it is the product
  -- of four factors: `‖φ₁‖²`, `⟪pr Ξ, pr Ξ'⟫`, `1 / ρ²` and `ρ² / (⟪Ξ, φ⟫ ⟪φ, Ξ'⟫)`, where `pr`
  -- projects to the line of `φ` and `ρ = q₂.ratio`. Their heights add.
  have h_large : 10000 ≤ D.m := D.ten_thousand_le_m
  have h_rank : p.HasLiftRank (RankOneIndex p.z) := hp.hasLiftRank
  -- The pair `q₂` with empty row over `D.chiM` is ramified and gives the ratio `ρ`.
  have h_tame (w : FinPlace D.E) (hw : w ∉ D.finite_isChosen.toFinset) : D.chiMLocal w = 1 :=
    D.chiMLocal_eq_one_of_not_isChosen (by simpa using hw)
  have h_four_le : card (Fin 4) ≤ D.t := (Fintype.card_fin 4).trans_le D.nat_le_of_hasLogBound
  obtain ⟨q₂, hχ₂, hq₂⟩ := D.exists_hasEmptyRow (Fin 4) (by simp)
    (h_four_le.trans (Nat.le_mul_of_pos_left _ (by decide))) (by simp)
    ⟨(D.chiM, D.chiMLocal), D.chiM_hasWeight, h_tame⟩
  have h_ram : q₂.IsRamified := by
    simpa [CriticalPair.IsRamified, hχ₂] using
      D.chiMLocal_zpow_ne_one_iff_isChosen 1 one_ne_zero (by omega)
  obtain ⟨c₀, hc₀_ne, hc₀_small, h_test⟩ := exists_isTestForm_le_norm_inner_trivialLift hp hq₂
  have h_budget : D.f * D.m / D.k * D.b + 3 * D.x ^ 34 ≤ D.denominatorBudget := D.le_of_hasLogBound
  have hc₀_le (σ : ℂ ≃+* ℂ) : ‖σ c₀‖ ≤ exp D.denominatorBudget :=
    (hc₀_small σ).trans (exp_le_exp.2 h_budget)
  let φ (ι : PrimePadicIso) := CriticalPair.trivialLift h_rank ((θ ι).powTwist j)
  let ρ (ι : PrimePadicIso) : ℂ := q₂.ratio ((θ ι).powTwist j)
  -- Multiply the bounds at `ι` and at its conjugate; `ρ` is real.
  have exists_tests (ι : PrimePadicIso) :
      ∃ Ξ Ξ', (lValueData h_rank ((θ ι).powTwist j)).descentPair.IsTestForm ι.prime Ξ ∧
        (lValueData h_rank ((θ ι).powTwist j)).descentPair.IsTestForm ι.prime Ξ' ∧
        ‖ι.iso (c₀ * star c₀ * ρ ι ^ 2)‖ * ((ι.prime : ℝ) ^ (-D.localPrimeSumTotal ι.prime)) ^ 2 ≤
          ‖ι.iso (inner ℂ Ξ (φ ι) * inner ℂ (φ ι) Ξ')‖ := by
    obtain ⟨Ξ, hΞ, h_le⟩ := @h_test ι.prime _ ⟨complexToCp ι.iso⟩ ((θ ι).powTwist j) (hθ.coprime ι)
    obtain ⟨Ξ', hΞ', h_le'⟩ := @h_test ι.prime _ ⟨(complexToCp ι.iso).comp starRingAut.toRingHom⟩
      ((θ ι).powTwist j) (hθ.coprime ι)
    refine ⟨Ξ, Ξ', hΞ, hΞ', ?_⟩
    have h_mul : ‖ι.iso (c₀ * ρ ι)‖ * ι.prime ^ (-D.localPrimeSumTotal ι.prime) *
        (‖ι.iso (star c₀ * ρ ι)‖ * ι.prime ^ (-D.localPrimeSumTotal ι.prime)) ≤
        ‖ι.iso (inner ℂ Ξ (φ ι))‖ * ‖ι.iso (inner ℂ (φ ι) Ξ')‖ := by
      simpa [φ, ρ, star_ratio] using
        mul_le_mul h_le h_le' (by positivity) (norm_nonneg _)
    simp only [map_mul, map_pow, norm_mul, norm_pow] at h_mul ⊢
    exact le_trans (le_of_eq (by ring)) h_mul
  choose Ξ Ξ' hΞ hΞ' h_both using exists_tests
  have hρ (ι : PrimePadicIso) : ρ ι ≠ 0 := q₂.ratio_ne_zero ((θ ι).powTwist j) 1
  have h_pos (ι : PrimePadicIso) : 0 < ‖ι.iso (inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι))‖ := by
    have h_ne : ι.iso (c₀ * star c₀ * ρ ι ^ 2) ≠ 0 := by simp [hc₀_ne, hρ]
    exact lt_of_lt_of_le (by have := ι.fact_prime.out.pos; positivity) (h_both ι)
  -- The second factor: few congruences.
  obtain ⟨γ, hγ⟩ := hθ.exists_denominator_bound j
  have h_proj : HeightLe (fun ι ↦
      inner ℂ ((ℂ ∙ φ ι).starProjection (Ξ ι)) ((ℂ ∙ φ ι).starProjection (Ξ' ι)))
      D.denominatorBudget := by
    refine .of_le hγ.sum_le fun ι ↦ ?_
    have h_line : (ℂ ∙ (lValueData h_rank ((θ ι).powTwist j)).trivialLift) = ℂ ∙ φ ι :=
      (span_singleton_smul_eq
        (left_ne_zero_of_smul (trivialLift_ne_zero h_rank .one)).isUnit _).symm
    have h_proj_eq :
        (ℂ ∙ (lValueData h_rank ((θ ι).powTwist j)).trivialLift).starProjection =
          (ℂ ∙ φ ι).starProjection := by
      have h_aux : ∀ {K₁ K₂ : Submodule ℂ (lValueData h_rank ((θ ι).powTwist j)).descentPair.FormV}
          [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection],
          K₁ = K₂ → K₁.starProjection = K₂.starProjection := by
        rintro K _ _ _ rfl
        rfl
      exact h_aux h_line
    rw [← h_proj_eq]
    exact (hγ.hasDenominatorsLe ι).mainPair p hp (hΞ ι) (hΞ' ι)
  -- The fourth factor: small pairings, with the multiplier `c₀ * star c₀`.
  -- The fourth factor, place by place: at the archimedean places the multiplier `c₀ * star c₀`
  -- costs `2 B`; at `ι ∣ l` the pairings lose at most `-localDirection l = 2 F(l) log l`, the local
  -- term of the direction amount at `l`, which vanishes for `l ≥ x₁`.
  set U : ℕ := ⌈D.x₁⌉₊
  have h_local (l : ℕ) : -localDirection D (some l) = 2 • (D.localPrimeSumTotal l * log l) := by
    simp only [localDirection, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have h_local_nonneg (l : ℕ) : 0 ≤ -localDirection D (some l) := by
    rw [h_local]
    have := D.localPrimeSumTotal_nonneg l
    have : 0 ≤ log (l : ℝ) := log_natCast_nonneg l
    positivity
  have h_sum_le (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime) :
      ∑ l ∈ T, -localDirection D (some l) ≤
        ∑ l ∈ range U with l.Prime, -localDirection D (some l) := by
    calc ∑ l ∈ T, -localDirection D (some l)
        = ∑ l ∈ T with l < U, -localDirection D (some l) := by
          refine (sum_filter_of_ne fun l _ h => ?_).symm
          by_contra h_ge
          exact h (by rw [localDirection_eq_zero D (Nat.ceil_le.1 (not_lt.1 h_ge)), neg_zero])
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
          (fun l hl => by
            simp only [mem_filter, mem_range] at hl ⊢
            exact ⟨hl.2, hT l hl.1⟩)
          (fun l _ _ => h_local_nonneg l)
  have h_pair : HeightLe (fun ι ↦ ρ ι ^ 2 / (inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι)))
      (2 * D.denominatorBudget + ∑ l ∈ range U with l.Prime, -localDirection D (some l)) := by
    refine .of_mul_le (H := c₀ * star c₀) (α := D.denominatorBudget + D.denominatorBudget)
      (e := fun l ↦ -localDirection D (some l))
        (mul_ne_zero hc₀_ne (star_ne_zero.2 hc₀_ne))
      (fun σ ↦ ?_) (fun ι ↦ ?_) fun T hT ↦ ?_
    · rw [exp_add, map_mul]
      exact norm_mul_le_of_le (hc₀_le σ) (hc₀_le (.trans starRingAut σ))
    · have h_exp : ((ι.prime : ℝ) ^ (-D.localPrimeSumTotal ι.prime)) ^ 2 =
          (exp (-localDirection D (some ι.prime)))⁻¹ := by
        rw [h_local, rpow_def_of_pos (mod_cast ι.fact_prime.out.pos), Real.exp_nsmul, ← inv_pow,
          ← Real.exp_neg, mul_neg, mul_comm]
      rw [← mul_div_assoc, map_div₀, norm_div, div_le_iff₀' (h_pos ι), ← div_le_iff₀ (exp_pos _),
        div_eq_mul_inv, ← h_exp]
      exact h_both ι
    · linarith only [h_sum_le T hT]
  -- The ledger: `B - localDirection ∞` (the archimedean factor `‖φ₁‖²`), `B` (denominators of
  -- projections), `2 x₁ ≤ 2 B` (the auxiliary ratio `ρ`) and `2 B - ∑_l localDirection l` (the
  -- pairings at the primes) add up to at most `6 B - ∑_v localDirection v`.
  refine ((((heightLe_norm_trivialLift_sq_places hp).mul h_proj).mul
    ((hθ.height_le j q₂ 1 h_ram).pow 2)).mul h_pair).mono ?_ fun ι ↦ ?_
  · rw [sum_neg_distrib] at *
    push_cast
    linarith only [(D.le_of_hasLogBound : D.x₁ ≤ D.denominatorBudget)]
  -- `‖φ‖²` is the product of the two pairings over the pairing of the projections.
  have h_ne : inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι) ≠ 0 := fun h ↦ by simpa [h] using h_pos ι
  have h_norm : inner ℂ ((ℂ ∙ φ ι).starProjection (Ξ ι)) ((ℂ ∙ φ ι).starProjection (Ξ' ι)) =
      inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι) / (‖φ ι‖ : ℂ) ^ 2 := by
    rw [inner_starProjection_left_eq_right,
      starProjection_eq_self_iff.2 (starProjection_apply_mem ..), starProjection_singleton,
      inner_smul_right]
    simp [field]
  have h_four : (p.ratio ((θ ι).powTwist j))⁻¹ =
      (((θ ι).powTwist j).normQ ^ (card (RankOneIndex p.z) - 1) : ℕ) *
        ((‖CriticalPair.trivialLift h_rank .one‖ : ℂ) ^ 2 *
          inner ℂ ((ℂ ∙ φ ι).starProjection (Ξ ι)) ((ℂ ∙ φ ι).starProjection (Ξ' ι)) *
          (ρ ι)⁻¹ ^ 2 * (ρ ι ^ 2 / (inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι)))) := by
    have h_value : (p.ratio ((θ ι).powTwist j))⁻¹ =
        (((θ ι).powTwist j).normQ ^ (card (RankOneIndex p.z) - 1) : ℕ) *
          ((‖CriticalPair.trivialLift h_rank .one‖ : ℂ) ^ 2 / (‖φ ι‖ : ℂ) ^ 2) := by
      have h_one : (TameChar.one : D.TameChar).normQ = 1 := by
        simp [TameChar.normQ, toAutChar_one_and_toTwist_one_and_Q_one]
      rw [ratio_eq_algPart_div h_rank, inv_div, algPart, algPart, h_one, Nat.cast_one, one_pow,
        div_one, div_div_eq_mul_div, Nat.cast_pow, mul_comm, mul_div_assoc]
    set pairings := inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι)
    have h_cancel (a b : ℂ) : a * (pairings / b) * (ρ ι)⁻¹ ^ 2 * (ρ ι ^ 2 / pairings) = a / b := by
      rw [inv_pow, div_eq_mul_inv (ρ ι ^ 2), mul_assoc _ (ρ ι ^ 2)⁻¹,
        inv_mul_cancel_left₀ (pow_ne_zero 2 (hρ ι)),
        ← mul_div_assoc, div_mul_eq_mul_div, mul_inv_cancel_right₀ h_ne]
    rw [h_value, h_norm, h_cancel]
  -- The power of `N(Q)` is an integer, so it has norm at most one.
  refine (congrArg (‖ι.iso ·‖) h_four).trans_le ?_
  rw [map_mul, norm_mul, map_natCast]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one ..)

end HookRH.HeckeRatioPlaces
