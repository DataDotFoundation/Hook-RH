import HookRH.DirectionPlaces
import New.OneLift.HeckeValues.TwistedValueHeights

/-!
# The ratio of Hecke values, place by place

What remains of the cost of one lift, after the comparison determinant
(`HookRH/LiftCostPlaces.lean`), is a ratio of Hecke values. Its height is bounded in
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
  above).
-/

open Finset Real New New.Data CriticalPair HookRH.DirectionPlaces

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
summed over `∞` and the primes below `⌈x₁⌉`. -/
theorem heightLe_inv_ratio_places {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.IsRegularFamily θ)
    (j : D.LiftIndex) (p : D.CriticalPair) (hp : p.IsMainPair j) :
    HeightLe (fun ι : PrimePadicIso ↦ (p.ratio ((θ ι).powTwist j))⁻¹)
      (6 * D.denominatorBudget -
        (localDirection D none +
          ∑ l ∈ range ⌈D.x₁⌉₊ with l.Prime, localDirection D (some l))) := by
  rw [← directionAmount_eq_sum_places D le_rfl]
  exact heightLe_inv_ratio hθ j p hp

end HookRH.HeckeRatioPlaces
