/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Layers.Places.Places
import HookRH.Complements.RelativeFock
/-!
# The radial/angular split of the Fock norm, and the relative Mellin moments

At one place, with `N` rows and beta-numbers `β_i = λ_i + N − 1 − i` of the diagram, the Fock norm
of the highest-weight polynomial splits as

  `‖P‖²_F = radial / angular`,   `radial = ∏_i β_i!`,   `angular = ∏_{i<j} (β_i − β_j)`

(`hookNumber_eq_prod_radial_div_angular`). In the Gaussian (Bargmann–Fock) picture, with `Z = QR`,
`radial` comes from the radial coordinates `r_{ii}²` (one Gamma factor `Γ(β_i + 1)` each) and
`angular` from the average over the unitary factor `Q`; this is the split behind
`RelativeFock.towerMellin`. `HookRH.fockHookStatement` is this identity cleared of denominators.

Over the places the split is multiplicative (`HookRH.hookNumber_eq_prod_places`). Shifting the
diagrams place by place, the ratio of hook numbers is a ratio of radial parts times a ratio of
angular parts (`hookNumber_ratio`). For the staircase `β_u = B + Δ u` (`u = N − 1 − i`, so `u = 0`
is the bottom row) and integer shifts `η u v` that are centred across the places,
`Σ_v η u v = 0`, the radial ratio is exactly the relative Mellin moment (`radial_ratio_eq_towerMellin`):

  `∏_v radial(λ + η_{·,v}) / radial(λ) = towerMellin B Δ N η`.

So, at integer points, the relative Mellin moments of `RelativeFock` are ratios of Fock norms of
place-dependent diagrams, corrected by their angular parts (`hookNumber_ratio_eq_towerMellin`).
Centring across places means moving radial weight between places with the total kept: the
product-one normalisation, in combinatorial form. Everything here is algebraic; the measure-theoretic
statement `RelativeFock.ArchimedeanMellinBridge` is not used.
-/

open Finset

namespace HookRH

/-! ## One place -/

/-- The beta-numbers `β_i = λ_i + N − 1 − i` of the diagram with `κ h` columns of height `h < N`. -/
def beta (κ : ℕ → ℕ) (N : ℕ) (i : Fin N) : ℕ := rowLen κ N i + (N - 1 - i)

/-- The radial part `∏_i β_i!` (`= betaFact`). -/
def radial (κ : ℕ → ℕ) (N : ℕ) : ℕ := ∏ i : Fin N, (beta κ N i).factorial

/-- The angular part `∏_{i<j} (β_i − β_j)` (`= betaVand`). -/
def angular (κ : ℕ → ℕ) (N : ℕ) : ℕ := betaVand κ N

theorem radial_eq_betaFact (κ : ℕ → ℕ) (N : ℕ) : radial κ N = betaFact κ N := rfl

theorem angular_pos (κ : ℕ → ℕ) (N : ℕ) : 0 < angular κ N := by
  unfold angular betaVand
  refine prod_pos fun i _ => prod_pos fun j hj => ?_
  have h1 : i < j := mem_Ioi.mp hj
  have h2 : (i : ℕ) < j := h1
  omega

/-! ## All places -/

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ]

/-- **The radial/angular split**: the hook number is the product over places of
`radial / angular`. -/
theorem hookNumber_eq_prod_radial_div_angular {K : Type*} [Field K] [CharZero K]
    (κ : Φ → ℕ → ℕ) (N : Φ → ℕ) :
    (New.hookNumber κ N : K) = ∏ τ, (radial (κ τ) (N τ) : K) / angular (κ τ) (N τ) := by
  have h := fockHookStatement Φ κ N
  have hang : ((∏ τ, betaVand (κ τ) (N τ) : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact (prod_pos fun τ _ => angular_pos (κ τ) (N τ)).ne'
  have h' : (New.hookNumber κ N : K) * ((∏ τ, betaVand (κ τ) (N τ) : ℕ) : K)
      = ((∏ τ, betaFact (κ τ) (N τ) : ℕ) : K) := by exact_mod_cast h
  rw [prod_div_distrib, eq_div_iff (by exact_mod_cast hang)]
  simpa [radial_eq_betaFact, angular] using h'

/-- **Ratios of hook numbers**: radial ratio times angular ratio, place by place. -/
theorem hookNumber_ratio {K : Type*} [Field K] [CharZero K] (κ κ' : Φ → ℕ → ℕ) (N : Φ → ℕ) :
    (New.hookNumber κ' N : K) / New.hookNumber κ N
      = (∏ τ, (radial (κ' τ) (N τ) : K) / radial (κ τ) (N τ))
        * ∏ τ, (angular (κ τ) (N τ) : K) / angular (κ' τ) (N τ) := by
  rw [hookNumber_eq_prod_radial_div_angular, hookNumber_eq_prod_radial_div_angular,
    ← prod_div_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun τ _ => ?_
  have h1 : (angular (κ τ) (N τ) : K) ≠ 0 := by exact_mod_cast (angular_pos _ _).ne'
  have h2 : (angular (κ' τ) (N τ) : K) ≠ 0 := by exact_mod_cast (angular_pos _ _).ne'
  have h3 : (radial (κ τ) (N τ) : K) ≠ 0 := by
    exact_mod_cast (prod_pos fun i _ => Nat.factorial_pos _).ne'
  field_simp

/-! ## The relative Mellin moments at integer points -/

/-- A centred family has centre equal to itself. -/
theorem center_eq_self {f : ℕ} [NeZero f] {x : Fin f → ℝ} (hx : ∑ v, x v = 0) :
    RelativeFock.center x = x := by
  funext v
  simp [RelativeFock.center, hx]

/-- **The radial ratio is the relative Mellin moment.** For the staircase `β_u = B + Δ u` at every
place and place-dependent shifts `η u v`, centred across the places, the product over places of the
ratios of radial parts is `towerMellin`. -/
theorem radial_ratio_eq_towerMellin {f : ℕ} [NeZero f] (κ κ' : Fin f → ℕ → ℕ) (q B Δ : ℕ)
    (η : ℕ → Fin f → ℝ) (hη : ∀ u, ∑ v, η u v = 0)
    (hκ : ∀ v (i : Fin q), beta (κ v) q i = B + Δ * (q - 1 - i))
    (hκ' : ∀ v (i : Fin q),
      (beta (κ' v) q i : ℝ) = (B + Δ * (q - 1 - i : ℕ) : ℕ) + η (q - 1 - i) v) :
    ∏ v, ((radial (κ' v) q : ℝ) / radial (κ v) q) = RelativeFock.towerMellin B Δ q η := by
  -- the per-place factor, indexed by `u = q − 1 − i`
  set g : Fin f → ℕ → ℝ := fun v u =>
    Real.Gamma ((B : ℝ) + 1 + Δ * u + η u v) / Real.Gamma ((B : ℝ) + 1 + Δ * u) with hg
  have hrad : ∀ v, ((radial (κ' v) q : ℝ) / radial (κ v) q) = ∏ u ∈ range q, g v u := by
    intro v
    rw [radial, radial, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
    have hi : ∀ i : Fin q, ((beta (κ' v) q i).factorial : ℝ) / ((beta (κ v) q i).factorial : ℝ)
        = g v (q - 1 - i) := by
      intro i
      rw [← Real.Gamma_nat_eq_factorial, ← Real.Gamma_nat_eq_factorial, hκ' v i, hκ v i, hg]
      push_cast
      ring_nf
    rw [prod_congr rfl fun i _ => hi i,
      Fin.prod_univ_eq_prod_range (fun i => g v (q - 1 - i)) q, prod_range_reflect (g v) q]
  rw [prod_congr rfl fun v _ => hrad v, prod_comm, RelativeFock.towerMellin]
  refine prod_congr rfl fun u _ => ?_
  rw [RelativeFock.relativeMellin, center_eq_self (hη u)]

/-- **At integer points, the relative Mellin moments are ratios of hook numbers**, corrected by
the angular parts: for place-dependent shifts of the staircase, centred across the places,
`hk(κ') / hk(κ) = towerMellin B Δ q η · ∏_v angular(κ v) / angular(κ' v)`. -/
theorem hookNumber_ratio_eq_towerMellin {f : ℕ} [NeZero f] (κ κ' : Fin f → ℕ → ℕ)
    (q B Δ : ℕ) (η : ℕ → Fin f → ℝ) (hη : ∀ u, ∑ v, η u v = 0)
    (hκ : ∀ v (i : Fin q), beta (κ v) q i = B + Δ * (q - 1 - i))
    (hκ' : ∀ v (i : Fin q),
      (beta (κ' v) q i : ℝ) = (B + Δ * (q - 1 - i : ℕ) : ℕ) + η (q - 1 - i) v) :
    (New.hookNumber κ' (fun _ => q) : ℝ) / New.hookNumber κ (fun _ => q)
      = RelativeFock.towerMellin B Δ q η
        * ∏ v, (angular (κ v) q : ℝ) / angular (κ' v) q := by
  rw [hookNumber_ratio (K := ℝ) κ κ' (fun _ => q),
    radial_ratio_eq_towerMellin κ κ' q B Δ η hη hκ hκ']

end HookRH
