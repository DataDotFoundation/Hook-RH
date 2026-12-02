/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Relative coordinates across the infinite places

The logarithmic sizes `x_v` at the `f` infinite places, with their common scale removed
(`center`, `∑_v center x v = 0`), and the norm-one coordinates `relativeNorm`, whose product
over the places is `1`. Centering forgets a common translation (`center_add_const`), and so do
the relative Mellin moments `relativeMellin a η = ∏_v Γ(a + η̃_v)/Γ(a)`. The stage-`q` moment
`towerMellin` is a truncation of one family of radial modes (`towerMellin_succ`).

See the Context section of `paper/fock_hook_identity.tex`; `HookRH.RelativeFockBridge` states the
proposed link to the archimedean Fock construction.
-/

open scoped BigOperators

noncomputable section

namespace RelativeFock

variable {f : ℕ} [NeZero f]

/-- Remove the common logarithmic scale across the infinite places. -/
def center (x : Fin f → ℝ) : Fin f → ℝ :=
  fun v ↦ x v - (∑ w, x w) / (f : ℝ)

/-- Norm-one coordinates, with the common radial scale separated. -/
def relativeNorm (x : Fin f → ℝ) : Fin f → ℝ :=
  fun v ↦ Real.exp (center x v)

theorem center_sum_zero (x : Fin f → ℝ) :
    ∑ v, center x v = 0 := by
  have hf : (f : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne f)
  simp only [center, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem relativeNorm_prod_one (x : Fin f → ℝ) :
    ∏ v, relativeNorm x v = 1 := by
  simp only [relativeNorm, ← Real.exp_sum, center_sum_zero, Real.exp_zero]

/-- Centering forgets a common translation. -/
theorem center_add_const (x : Fin f → ℝ) (c : ℝ) :
    center (fun v ↦ x v + c) = center x := by
  have hf : (f : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne f)
  funext v
  simp only [center, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- On the Mellin convergence domain all Gamma arguments are positive. -/
def relativeMellin (a : ℝ) (η : Fin f → ℝ) : ℝ :=
  ∏ v, Real.Gamma (a + center η v) / Real.Gamma a

theorem relativeMellin_translation
    (a c : ℝ) (η : Fin f → ℝ) :
    relativeMellin a (fun v ↦ η v + c) =
      relativeMellin a η := by
  simp only [relativeMellin, center_add_const]

/-- Stage q is a truncation of one common family of radial modes. -/
def towerMellin (B Δ : ℝ) (q : ℕ)
    (η : ℕ → Fin f → ℝ) : ℝ :=
  ∏ u ∈ Finset.range q,
    relativeMellin (B + 1 + Δ * u) (η u)

omit [NeZero f] in
theorem towerMellin_succ
    (B Δ : ℝ) (q : ℕ)
    (η : ℕ → Fin f → ℝ) :
    towerMellin B Δ (q + 1) η =
      towerMellin B Δ q η *
      relativeMellin (B + 1 + Δ * q) (η q) := by
  simp only [towerMellin, Finset.prod_range_succ]

end RelativeFock
