/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Tate's Gaussian on `ℂ`: moments and local zeta integral

Tate's thesis normalises the additive measure at a complex place as `2 dx dy`, self-dual for the
character `e^{-2πi Tr(zw)}`, and takes the Gaussian `e^{-2π|z|²}`, its own Fourier transform. With
Mathlib's Lebesgue measure `volume` on `ℂ` (the unit square has volume `1`), this file computes:

* `tateGaussian_mass`: `∫ 2 e^{-2π|z|²} = 1`, so `dμ_T = 2 e^{-2π|z|²} dz` is a probability measure;
* `tateGaussian_moment`: `∫ |z|^{2a} dμ_T = a! / (2π)^a`;
* `tateGaussian_mellin`: Tate's local zeta integral `∫ |z|_ℂ^s 2 e^{-2π|z|²} d^×z = (2π)^{1-s} Γ(s)`
  for `s > 0`, with `|z|_ℂ = |z|²` and `d^×z = 2 dz / |z|²`;
* `tateGaussian_moment_eq_zetaC`: the moment of order `a` is `ζ_ℂ(a + 1)`, `ζ_ℂ(s) = (2π)^{1-s} Γ(s)`;
* `tateGaussian_monomial`: for a monomial `z^α` in `d` variables,
  `∫ |z^α|² dμ_T^{⊗d} = α! / (2π)^{|α|}`, the Fischer norm `α!` of `z^α` times `(2π)^{-deg}`.

These are the archimedean constants of the main text of the paper in Tate's normalisation; the
formalization of the GRH proof uses Mathlib's `haar`, whose normalisation is not computable, so its
constants (`New.Exchange.exists_zetaIntegral`) are only known to be positive.
-/

open MeasureTheory Real

namespace HookRH.TateGaussian

/-- Tate's archimedean local factor `ζ_ℂ(s) = (2π)^{1-s} Γ(s)`. -/
noncomputable def zetaC (s : ℝ) : ℝ := (2 * π) ^ (1 - s) * Gamma s

/-- The radial integral behind everything: `∫ |z|^q e^{-2π|z|²} dz = π (2π)^{-(q+2)/2} Γ((q+2)/2)`. -/
theorem integral_norm_rpow_mul_tateGaussian {q : ℝ} (hq : -2 < q) :
    ∫ z : ℂ, ‖z‖ ^ q * rexp (-(2 * π) * ‖z‖ ^ (2 : ℝ)) =
      π * (2 * π) ^ (-(q + 2) / 2) * Gamma ((q + 2) / 2) := by
  rw [Complex.integral_rpow_mul_exp_neg_mul_rpow (by norm_num) hq (by positivity)]
  ring

/-- **Tate's local zeta integral at a complex place.** For `s > 0`,
`∫ |z|_ℂ^s · 2 e^{-2π|z|²} · d^×z = (2π)^{1-s} Γ(s)`, written with `|z|_ℂ^s d^×z = 2 |z|^{2s-2} dz`. -/
theorem tateGaussian_mellin {s : ℝ} (hs : 0 < s) :
    ∫ z : ℂ, 2 * (‖z‖ ^ (2 * s - 2) * rexp (-(2 * π) * ‖z‖ ^ (2 : ℝ))) = zetaC s := by
  rw [integral_const_mul, integral_norm_rpow_mul_tateGaussian (by linarith), zetaC,
    show (2 * s - 2 + 2) / 2 = s by ring, show -(2 * s - 2 + 2) / 2 = -s by ring,
    show (1 : ℝ) - s = 1 + -s by ring, rpow_add (by positivity), rpow_one]
  ring

/-- **The moments of Tate's Gaussian.** `∫ |z|^{2a} · 2 e^{-2π|z|²} dz = a! / (2π)^a`. -/
theorem tateGaussian_moment (a : ℕ) :
    ∫ z : ℂ, ‖z‖ ^ (2 * a : ℝ) * (2 * rexp (-(2 * π) * ‖z‖ ^ (2 : ℝ))) =
      (a.factorial : ℝ) / (2 * π) ^ a := by
  have h := integral_norm_rpow_mul_tateGaussian (q := 2 * a)
    (by have : (0 : ℝ) ≤ a := Nat.cast_nonneg a; linarith)
  simp_rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc]
  rw [integral_const_mul, h, show ((2 * a : ℝ) + 2) / 2 = (a : ℝ) + 1 by ring,
    show -((2 * a : ℝ) + 2) / 2 = -((a : ℝ) + 1) by ring, Gamma_nat_eq_factorial,
    rpow_neg (by positivity), rpow_add (by positivity), rpow_one, rpow_natCast]
  field_simp

/-- **Tate's Gaussian is a probability measure.** -/
theorem tateGaussian_mass : ∫ z : ℂ, 2 * rexp (-(2 * π) * ‖z‖ ^ (2 : ℝ)) = 1 := by
  have h := tateGaussian_moment 0
  simpa using h

/-- The moment of order `a` is Tate's local factor at `a + 1`: `a! / (2π)^a = ζ_ℂ(a + 1)`. -/
theorem tateGaussian_moment_eq_zetaC (a : ℕ) :
    ∫ z : ℂ, ‖z‖ ^ (2 * a : ℝ) * (2 * rexp (-(2 * π) * ‖z‖ ^ (2 : ℝ))) = zetaC (a + 1) := by
  rw [tateGaussian_moment, zetaC, show (1 : ℝ) - (a + 1) = -(a : ℝ) by ring, Gamma_nat_eq_factorial,
    rpow_neg (by positivity), rpow_natCast]
  field_simp

/-- **Monomials.** For `α : Fin d → ℕ`, under the product of Tate's Gaussians,
`∫ ∏_v |z_v|^{2α_v} = ∏_v α_v! / (2π)^{α_v} = α! / (2π)^{|α|}`: the Fischer norm `α!` of `z^α`
times `(2π)^{-deg z^α}`. -/
theorem tateGaussian_monomial {d : ℕ} (α : Fin d → ℕ) :
    ∫ z : Fin d → ℂ, ∏ v, ‖z v‖ ^ (2 * α v : ℝ) * (2 * rexp (-(2 * π) * ‖z v‖ ^ (2 : ℝ))) =
      (∏ v, ((α v).factorial : ℝ)) / (2 * π) ^ (∑ v, α v) := by
  rw [volume_pi, integral_fintype_prod_eq_prod (f := fun v (x : ℂ) =>
    ‖x‖ ^ (2 * α v : ℝ) * (2 * rexp (-(2 * π) * ‖x‖ ^ (2 : ℝ))))]
  simp_rw [tateGaussian_moment]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]

end HookRH.TateGaussian
