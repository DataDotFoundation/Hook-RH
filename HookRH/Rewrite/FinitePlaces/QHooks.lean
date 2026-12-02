/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.InfinitePlaces.Hooks
/-!
# Weighted hook identities: the `q`-analogue of Frobenius's identity

`HookRH.row_partition` says that the hook lengths of row `i` of a diagram `ν` and the gaps
`ℓ_i - ℓ_j`, `j > i`, list `{1, …, ℓ_i}` exactly once, where `ℓ_i = ν_i + N - 1 - i`. That is a
statement about sets of integers, so it holds after applying any function `g` to each element:

  `∏_□ g(h(□)) · ∏_{i<j} g(ℓ_i - ℓ_j) = ∏_i ∏_{1 ≤ k ≤ ℓ_i} g(k)`   (`hookProdWith_mul_prod`).

With `g(k) = k` this is Frobenius's identity (`HookRH.frobenius`). With `g(k) = 1 - q^k` it is its
`q`-analogue (`qHookProd_mul_prod`), with `q`-factorials `∏_{k ≤ ℓ} (1 - q^k)` in place of `ℓ!`.

These are the local factors expected at a finite place with the self-dual normalisation, by
analogy with the moments side: there the stable limit of the normalised Schur functions is
`1 / H(λ)`, while the principal specialisation `s_λ(1, q, q², …)` is `q^{n(λ)} / ∏_□ (1 - q^{h(□)})`,
the `q`-hook product. At a place of norm `q_v`, `q = q_v⁻¹`, and at an inert place of a unitary
group Ennola duality replaces `q` by `-q`, which the identity covers as well.
-/

open Finset

namespace HookRH

variable {N : ℕ}

/-- **Frobenius's identity, weighted by any `g`.**
`∏_□ g(h(□)) · ∏_{i<j} g(ℓ_i − ℓ_j) = ∏_i ∏_{1 ≤ k ≤ ℓ_i} g(k)`. -/
theorem hookProdWith_mul_prod {M : Type*} [CommMonoid M] (g : ℕ → M) (ν : Fin N → ℕ)
    (hν : Antitone ν) :
    hookProdWith g ν * ∏ i, ∏ j ∈ Ioi i, g (ell ν i - ell ν j) =
      ∏ i, ∏ k ∈ Ico 1 (ell ν i + 1), g k := by
  rw [hookProdWith, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => row_identity_with g ν hν i

/-- With `g = id` the weighted hook product is the hook product. -/
theorem hookProdWith_id (ν : Fin N → ℕ) : hookProdWith id ν = hookProd ν := rfl

/-- The `q`-hook product `∏_□ (1 - q^{h(□)})`. -/
def qHookProd {R : Type*} [CommRing R] (q : R) (ν : Fin N → ℕ) : R :=
  hookProdWith (fun k => 1 - q ^ k) ν

/-- **The `q`-analogue of Frobenius's identity.**
`∏_□ (1 - q^{h(□)}) · ∏_{i<j} (1 - q^{ℓ_i − ℓ_j}) = ∏_i ∏_{1 ≤ k ≤ ℓ_i} (1 - q^k)`. -/
theorem qHookProd_mul_prod {R : Type*} [CommRing R] (q : R) (ν : Fin N → ℕ) (hν : Antitone ν) :
    qHookProd q ν * ∏ i, ∏ j ∈ Ioi i, (1 - q ^ (ell ν i - ell ν j)) =
      ∏ i, ∏ k ∈ Ico 1 (ell ν i + 1), (1 - q ^ k) :=
  hookProdWith_mul_prod (fun k => 1 - q ^ k) ν hν

/-- Ennola duality: the unitary `q`-hook product at an inert place is the `q`-hook product at `-q`;
the identity holds there too. -/
theorem qHookProd_neg_mul_prod {R : Type*} [CommRing R] (q : R) (ν : Fin N → ℕ) (hν : Antitone ν) :
    qHookProd (-q) ν * ∏ i, ∏ j ∈ Ioi i, (1 - (-q) ^ (ell ν i - ell ν j)) =
      ∏ i, ∏ k ∈ Ico 1 (ell ν i + 1), (1 - (-q) ^ k) :=
  qHookProd_mul_prod (-q) ν hν

end HookRH
