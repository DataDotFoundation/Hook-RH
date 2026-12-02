/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import New.Determinant.Chain.ChainNorms

/-!
# Absolute values up to a norm power, with the exponent

The formalization of the GRH proof tracks constants `c` of the twist `ϑ` through
`New.Data.HasAbsUpToNormPower c f`: `‖c ϑ‖² = C (Nm Q)^k (f ϑ)²` for some `C` and some integer `k`.
The exponent `k` is existential, and so is the integer `e` in the exact formula for the ratio of
chain determinants (`HookRH.ExactChain.chainDeterminant_div_one_eq`). This file is the same toolkit
with the exponent as a parameter, `HasNormPow D k c f`, so that the exponents can be followed through
the chain.
-/

open Finset Fintype New New.Data New.Exchange

namespace HookRH

variable {P : Parameters} (D : Data P)

/-- `‖c ϑ‖² = C (Nm Q)^k (f ϑ)²` for all `m`-fold twists `ϑ`, with `C` independent of `ϑ` and the
exponent `k` given. -/
def HasNormPow (k : ℤ) (c : D.MFoldTwist → ℂ) (f : D.MFoldTwist → ℝ) : Prop :=
  ∃ C : ℝ, ∀ ϑ : D.MFoldTwist, ‖c ϑ‖ ^ 2 = C * (ϑ.normQ : ℝ) ^ k * f ϑ ^ 2

namespace HasNormPow

variable {D} {k k' : ℤ} {c c' : D.MFoldTwist → ℂ} {f f' : D.MFoldTwist → ℝ}

theorem toHasAbsUpToNormPower (h : HasNormPow D k c f) : D.HasAbsUpToNormPower c f :=
  let ⟨C, hC⟩ := h; ⟨C, k, hC⟩

theorem normQ_ne_zero (ϑ : D.MFoldTwist) : (ϑ.normQ : ℝ) ≠ 0 := by
  simp [prod_eq_zero_iff, IsDedekindDomain.HeightOneSpectrum.ne_bot]

theorem mul (h : HasNormPow D k c f) (h' : HasNormPow D k' c' f') :
    HasNormPow D (k + k') (c * c') (f * f') := by
  obtain ⟨C, hc⟩ := h
  obtain ⟨C', hc'⟩ := h'
  refine ⟨C * C', fun ϑ ↦ ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, norm_mul, mul_pow, hc, hc', zpow_add₀ (normQ_ne_zero ϑ)]
  ring

theorem one : HasNormPow D 0 1 1 := ⟨1, by simp⟩

theorem const (a : ℂ) : HasNormPow D 0 (fun _ : D.MFoldTwist ↦ a) 1 := ⟨‖a‖ ^ 2, by simp⟩

theorem inv (h : HasNormPow D k c f) : HasNormPow D (-k) c⁻¹ f⁻¹ := by
  obtain ⟨C, hc⟩ := h
  exact ⟨C⁻¹, fun ϑ ↦ by simp [hc, zpow_neg, mul_comm]⟩

theorem conj (h : HasNormPow D k c f) : HasNormPow D k (fun ϑ ↦ starRingEnd ℂ (c ϑ)) f := by
  obtain ⟨C, hc⟩ := h
  exact ⟨C, fun ϑ ↦ by simp [hc]⟩

theorem congr_exp (h : HasNormPow D k c f) (hk : k = k') : HasNormPow D k' c f := hk ▸ h

theorem congr_fun (h : HasNormPow D k c f) (hc : c = c') (hf : f = f') : HasNormPow D k c' f' :=
  hc ▸ hf ▸ h

/-- A constant times a power of the norm of `𝔪 = ϖᵉ Q`: exponent `k`. -/
theorem of_norm_sq_eq_mul_card_zpow (e : ℕ) (C : ℝ) (k : ℤ)
    (hc : ∀ ϑ : D.MFoldTwist, ‖c ϑ‖ ^ 2 = C * card (D.twistModulus ϑ e).ResidueRing ^ k) :
    HasNormPow D k c 1 := by
  refine ⟨C * (((∏ i, (D.chosenPlace i).q) ^ e : ℕ) : ℝ) ^ k, fun ϑ ↦ ?_⟩
  simp [hc, card_residueRing_twistModulus, mul_zpow, mul_assoc]

/-- `‖c ϑ‖² · #(O/𝔪)^k = 1` for the modulus of the twisted triangle: exponent `-k`. -/
theorem of_norm_sq_mul_card_pow_eq_one {k : ℕ}
    (hc : ∀ ϑ : D.MFoldTwist, ‖c ϑ‖ ^ 2 * card (triangleModulus false ϑ).ResidueRing ^ k = 1) :
    HasNormPow D (-(k : ℤ)) c 1 := by
  refine of_norm_sq_eq_mul_card_zpow 1 1 (-k) fun ϑ ↦ ?_
  rw [one_mul, _root_.zpow_neg, _root_.zpow_natCast]
  exact eq_inv_of_mul_eq_one_left (hc ϑ)

/-- Ratios of Hecke values of a critical pair: exponent `z²`. -/
theorem of_norm_sq_eq_lValueProd (p : D.CriticalPair) (e : ℕ) [NeZero e] (n : ℕ) {C : ℝ}
    (hc : ∀ ϑ : D.MFoldTwist, ‖c ϑ‖ ^ 2 =
      C * lValueProd (D.twistModulus ϑ e).places (p.character * ϑ.toAutChar ^ n)⁻¹ p.z) :
    HasNormPow D ((p.z ^ 2 : ℕ) : ℤ) c fun ϑ : D.MFoldTwist ↦ D.lRatioProd p.character p.z (ϑ.pow n) := by
  refine ⟨C * lValueProd {w | D.IsChosen w} p.character p.z, fun ϑ ↦ ?_⟩
  have h_prod : lValueProd ({w | D.IsChosen w} ∪ ϑ.Q) (p.character * ϑ.toAutChar ^ n)⁻¹ p.z =
      lValueProd {w | D.IsChosen w} p.character p.z * (ϑ.normQ : ℝ) ^ p.z ^ 2 *
        D.lRatioProd p.character p.z (ϑ.pow n) ^ 2 :=
    p.lValueProd_mul_inv_eq (ϑ.pow n)
  rw [hc, places_twistModulus, h_prod, zpow_natCast]
  ring

/-- With the exponent known: if `‖c ϑ‖² = C (Nm Q)^k (f ϑ)²`, `f 1 = 1`, `f ≥ 0` and `c 1 ≠ 0`, then
`‖c ϑ / c 1‖ = (Nm Q)^{k/2} f ϑ`. -/
theorem norm_div_eq (h_abs : HasNormPow D k c f) (hf_one : f 1 = 1) (hf : ∀ ϑ, 0 ≤ f ϑ)
    (hc : c 1 ≠ 0) (ϑ : D.MFoldTwist) :
    ‖c ϑ / c 1‖ = (ϑ.normQ : ℝ) ^ (k / 2 : ℝ) * f ϑ := by
  obtain ⟨C, h_norm⟩ := h_abs
  have hC : ‖c 1‖ ^ 2 = C := by simp [h_norm, hf_one, toAutChar_one_and_toTwist_one_and_Q_one]
  have h_sq : ((ϑ.normQ : ℝ) ^ (k / 2 : ℝ)) ^ 2 = (ϑ.normQ : ℝ) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_ofNat,
      div_mul_cancel₀ _ two_ne_zero, Real.rpow_intCast]
  refine (pow_left_inj₀ (norm_nonneg _) (mul_nonneg (by positivity) (hf ϑ)) two_ne_zero).1 ?_
  rw [norm_div, div_pow, div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.2 hc)), h_norm ϑ, mul_pow,
    h_sq, hC]
  ring

end HasNormPow

end HookRH
