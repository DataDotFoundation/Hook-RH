/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Complements.RelativeDirection
import New.OneLift.HeckeValues.AlgebraicPartSize

/-!
# Conjugates of the squared norm of a lift, in the relative Fock language

The archimedean inputs of the lower bound are bounds at every conjugate `σ` of a quantity. For the
squared norm `‖φ₁‖²` of the untwisted lift of a critical pair `p = (ν, z)`, the GRH formalisation
computes all conjugates under `Aut(ℂ/K)` at once
(`New.Data.CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize`):

  `log |σ ‖φ₁‖²| = c + r + ∑_τ jetSize(ℓ_τ)`,

with `|r| ≤ 4f`, a constant `c` depending only on `σ`, and the row lengths `ℓ_τ = c(τ) - z`. A
conjugate `σ` permutes the infinite places (`New.Parameters.placePerm`), which is why the sum over
the places does not depend on `σ`.

* `sum_jetSize_eq_mean_add_relative`: for any weights `w`, `∑_τ jetSize(w_τ)` is `f` times a term for
  the mean weight plus the relative moment `relPart w = ∑_τ log (Γ(w̄ + 1 + w̃_τ) / Γ(w̄ + 1))`;
* `meanR_comp_equiv`, `relPart_comp_equiv`: the mean and the relative moment do not change when the
  places are permuted, as a conjugate `σ` does;
* `exists_log_norm_map_norm_sq_trivialLift_relative`: every conjugate of `‖φ₁‖²` is, up to `c + r`,
  `f (log Γ(ℓ̄ + 1) + ℓ̄ log (M / Ω))` plus the relative moment of the row lengths.
-/

open Finset Real New

namespace HookRH.RelativeLift

section General

variable {ι : Type*} [Fintype ι]

/-- The mean of natural weights, as a real number. -/
noncomputable def meanR (w : ι → ℕ) : ℝ := Centred.mean (fun τ => (w τ : ℝ))

/-- The relative moment `∑_τ log (Γ(w̄ + 1 + w̃_τ) / Γ(w̄ + 1))` of the weights `w`. -/
noncomputable def relPart (w : ι → ℕ) : ℝ :=
  ∑ τ, log (Real.Gamma (meanR w + 1 + Centred.centre (fun τ => (w τ : ℝ)) τ) /
    Real.Gamma (meanR w + 1))

theorem meanR_nonneg (w : ι → ℕ) : 0 ≤ meanR w := by
  unfold meanR Centred.mean
  positivity

/-- Permuting the places does not change the mean weight. -/
theorem meanR_comp_equiv (w : ι → ℕ) (e : ι ≃ ι) : meanR (w ∘ e) = meanR w := by
  unfold meanR Centred.mean
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- Permuting the places permutes the centred weights. -/
theorem centre_comp_equiv (w : ι → ℕ) (e : ι ≃ ι) (τ : ι) :
    Centred.centre (fun τ => ((w ∘ e) τ : ℝ)) τ = Centred.centre (fun τ => (w τ : ℝ)) (e τ) := by
  have h : Centred.mean (fun τ => (w (e τ) : ℝ)) = Centred.mean (fun τ => (w τ : ℝ)) :=
    meanR_comp_equiv w e
  simp only [Centred.centre, Function.comp_apply, h]

/-- **The relative moment does not depend on the numbering of the places.** -/
theorem relPart_comp_equiv (w : ι → ℕ) (e : ι ≃ ι) : relPart (w ∘ e) = relPart w := by
  unfold relPart
  simp only [meanR_comp_equiv, centre_comp_equiv]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

end General

variable {P : Parameters} (D : Data P)

/-- **Sizes of derivatives, mean plus relative moment.** For any weights `w` on the infinite
places, `∑_τ jetSize(w_τ) = f (log Γ(w̄ + 1) + w̄ log (M / Ω)) + relPart w`. -/
theorem sum_jetSize_eq_mean_add_relative (w : D.Φ → ℕ) :
    ∑ τ : D.Φ, D.jetSize (w τ) =
      Fintype.card D.Φ * (log (Real.Gamma (meanR w + 1)) +
        meanR w * log (D.M / P.bigOmega D.towerExp)) + relPart w := by
  have hΓ (x : ℝ) (hx : 0 ≤ x) : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  set wR : D.Φ → ℝ := fun τ => (w τ : ℝ)
  have h_split (τ : D.Φ) : (w τ : ℝ) = meanR w + Centred.centre wR τ :=
    (Centred.mean_add_centre wR τ).symm
  have h_sum_centre : ∑ τ : D.Φ, Centred.centre wR τ = 0 := Centred.sum_centre wR
  have h_term (τ : D.Φ) :
      D.jetSize (w τ) =
        (log (Real.Gamma (meanR w + 1)) + meanR w * log (D.M / P.bigOmega D.towerExp)) +
        (log (Real.Gamma (meanR w + 1 + Centred.centre wR τ) / Real.Gamma (meanR w + 1)) +
          Centred.centre wR τ * log (D.M / P.bigOmega D.towerExp)) := by
    have h_pos : 0 < Real.Gamma (meanR w + 1 + Centred.centre wR τ) := by
      have := hΓ (w τ) (Nat.cast_nonneg _)
      rwa [h_split, add_right_comm] at this
    rw [RelativeDirection.jetSize_eq_log_Gamma, h_split,
      log_div h_pos.ne' (hΓ _ (meanR_nonneg w)).ne', add_right_comm (meanR w) _ 1]
    ring
  simp only [h_term, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul,
    h_sum_centre, zero_mul, add_zero, relPart]
  ring

/-- **Every conjugate of `‖φ₁‖²`, in the relative Fock language.** For `σ ∈ Aut(ℂ/K)` there is a
constant `c` such that for every critical pair `p = (ν, z)` of lift rank `n` there is `r` with
`-4f ≤ r` (and `r ≤ 4f` for a pair with an empty row) and
`log |σ ‖φ₁‖²| = c + r + f (log Γ(ℓ̄ + 1) + ℓ̄ log (M / Ω)) + relPart ℓ`, where `ℓ_τ = c(τ) - z` are
the row lengths, `ℓ̄` their mean and `relPart ℓ` their relative moment. -/
theorem exists_log_norm_map_norm_sq_trivialLift_relative (n : Type) [Fintype n] [DecidableEq n]
    (σ : Gal(ℂ/Parameters.K P)) :
    ∃ c : ℝ, ∀ (p : D.CriticalPair) (H : p.HasLiftRank n), ∃ r : ℝ,
      -(4 * D.f) ≤ r ∧
      (p.HasEmptyRow n → r ≤ 4 * D.f) ∧
      log ‖σ (‖New.Data.CriticalPair.trivialLift H New.Data.TameChar.one‖ ^ 2)‖ = c + r +
        (Fintype.card D.Φ * (log (Real.Gamma (meanR (fun τ => p.negWeight τ - p.z) + 1)) +
          meanR (fun τ => p.negWeight τ - p.z) * log (D.M / P.bigOmega D.towerExp)) +
        relPart (fun τ => p.negWeight τ - p.z)) := by
  obtain ⟨c, hc⟩ := New.Data.CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize D n σ
  refine ⟨c, fun p H => ?_⟩
  obtain ⟨r, hr_ge, hr_le, h_eq⟩ := hc p H
  refine ⟨r, hr_ge, hr_le, ?_⟩
  rw [h_eq, sum_jetSize_eq_mean_add_relative D (fun τ => p.negWeight τ - p.z)]

end HookRH.RelativeLift
