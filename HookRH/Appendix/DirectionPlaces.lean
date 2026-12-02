/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import New.UpperBound.Size.Estimates

/-!
# The direction amount as a sum over the places of `ℚ`

The cost of one lift in the lower bound of the GRH proof is governed by the direction amount
(`New.Data.directionAmount`)

  `∑_σ (s_∞(κ(σ)) - s_fin(κ(σ), σ))`,

summed over the infinite places `σ` of `E`, with `s_∞ = New.Data.jetSize` the size of a derivative
of order `κ(σ)` and `s_fin = New.Data.primeSum` the prime sum that measures its guaranteed
divisibility. In the proof the two parts enter at different places: the sizes `s_∞` through the
archimedean size of the squared norm of an untwisted lift
(`New.Data.heightLe_norm_trivialLift_sq`), the prime sums through the valuations at each `ι ∣ ℓ` of
pairings with test forms, prime by prime (`New.Data.localPrimeSumTotal`).

This file writes the direction amount as a sum over the places of `ℚ`, one local term at each:

* `localDirection D ∞ = ∑_τ s_∞(κ(τ))`, the archimedean term, summed over the infinite places of `E`
  (the places of `E` above `∞`);
* `localDirection D p = -2 log p · F(p)`, with `F(p) = ∑_σ s_p(κ(σ), σ)` the local prime sum at `p`
  (`New.Data.localPrimeSumTotal`).

* `directionAmount_eq_sum_places`: `directionAmount = localDirection ∞ + ∑_{p < U} localDirection p`
  for every bound `U ≥ x₁`;
* `localDirection_eq_zero`: the local term vanishes at the primes `p ≥ x₁`, so the sum is finite,
  as in a product formula.
-/

open Finset Real New

namespace HookRH.DirectionPlaces

variable {P : Parameters} (D : Data P)

/-- The places of `ℚ`: `none` is the archimedean place, `some p` the place of `p` (meaningful for
primes `p`). -/
abbrev PlaceQ : Type := Option ℕ

/-- The local term of the direction amount at a place of `ℚ`: at `∞` the sizes of the derivatives
at the infinite places of `E`, at `p` minus `2 log p` times the local prime sum. -/
noncomputable def localDirection : PlaceQ → ℝ
  | none => ∑ τ : D.Φ, D.jetSize (D.weight τ)
  | some p => -(2 * D.localPrimeSumTotal p * log p)

/-- **The direction amount, place by place.** For every `U ≥ x₁`,
`directionAmount = localDirection ∞ + ∑_{p < U prime} localDirection p`. -/
theorem directionAmount_eq_sum_places {U : ℕ} (hU : ⌈D.x₁⌉₊ ≤ U) :
    D.directionAmount =
      localDirection D none + ∑ p ∈ range U with p.Prime, localDirection D (some p) := by
  have h_weight (σ : D.Φ) : (D.weight σ : ℝ) ≤ D.a := D.le_of_hasLogBound
  have h_prime (σ : D.Φ) := D.primeSum_eq_sum_localPrimeSum hU σ (h_weight σ)
  simp only [Data.directionAmount, localDirection, h_prime, sub_eq_add_neg, ← sum_neg_distrib,
    Data.localPrimeSumTotal]
  rw [sum_add_distrib, sum_comm]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum, sum_mul, ← sum_neg_distrib]

/-- At the primes `p ≥ x₁` the local term vanishes: the direction amount has finitely many nonzero
local terms. -/
theorem localDirection_eq_zero {p : ℕ} (hp : D.x₁ ≤ p) : localDirection D (some p) = 0 := by
  have h (σ : D.Φ) : D.localPrimeSum p (D.weight σ) σ = 0 :=
    D.localPrimeSum_eq_zero hp D.le_of_hasLogBound σ
  simp [localDirection, Data.localPrimeSumTotal, h]

end HookRH.DirectionPlaces
