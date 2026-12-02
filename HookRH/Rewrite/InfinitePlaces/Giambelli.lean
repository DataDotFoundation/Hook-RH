/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.InfinitePlaces.Durfee
import HookRH.Rewrite.InfinitePlaces.Cauchy
import HookRH.Rewrite.InfinitePlaces.JacobiTrudi
/-!
# The Giambelli expression of the hook number

For a diagram `ν` whose Durfee square has side `d`, the Frobenius coordinates are
`s_i = ν_i - i - 1` and `t_j = ν'_j - j - 1`, `i, j < d`; they are the shifted parts of the arm and
leg diagrams of `HookRH/Rewrite/InfinitePlaces/Durfee.lean` (`ell_armDiagram`, `ell_legDiagram`). Then

  `H(ν) · det [1 / (s_i! t_j! (1 + s_i + t_j))]_{i, j < d} = 1`   (`hookProd_mul_det_giambelli`),

the Giambelli identity at `R = ∞`: on the moments side (Dehaye, *Joint moments of derivatives of
characteristic polynomials*, §8.1, Proposition 17) the normalised moments are governed by
`s̃^{(R)}_λ = det [Γ(R - t_j) / (Γ(R + s_i + 1) s_i! t_j! (1 + s_i + t_j))]`, which after the
normalisation `R^{|λ|}` tends to this determinant. Unlike the hook product, which is a product over
boxes, this is a determinant of a full `d × d` matrix in which the arm `s_i` and the leg `t_j`
interact through the Cauchy kernel `1 / (1 + s_i + t_j)`.

The proof: the Durfee decomposition `H(ν) = ∏_{i,j} (1 + s_i + t_j) · H(arm) · H(leg)`, Frobenius's
identity for the arm and leg diagrams, and the Cauchy determinant.
-/

open Finset Matrix

namespace HookRH

variable {d e : ℕ} {ν : Fin (d + e) → ℕ}

theorem armDiagram_antitone (hν : Antitone ν) : Antitone (armDiagram ν) := by
  intro i j hij
  have h : Fin.castAdd e i ≤ Fin.castAdd e j := Fin.le_iff_val_le_val.2 (by
    rw [Fin.val_castAdd, Fin.val_castAdd]
    exact Fin.le_iff_val_le_val.1 hij)
  exact Nat.sub_le_sub_right (hν h) d

theorem legDiagram_antitone : Antitone (legDiagram ν) := by
  intro i j hij
  exact Nat.sub_le_sub_right (tr_antitone ν (Fin.le_iff_val_le_val.1 hij)) d

/-- The shifted parts of the arm diagram are the Frobenius coordinates `s_i = ν_i - i - 1`. -/
theorem ell_armDiagram (hν : Antitone ν) (hD : IsDurfee ν) (i : Fin d) :
    ell (armDiagram ν) i = ν (Fin.castAdd e i) - i - 1 := by
  have := le_of_isDurfee hν hD i
  have := i.isLt
  simp only [ell, armDiagram]
  omega

/-- The shifted parts of the leg diagram are the Frobenius coordinates `t_j = ν'_j - j - 1`. -/
theorem ell_legDiagram (hν : Antitone ν) (hD : IsDurfee ν) (j : Fin d) :
    ell (legDiagram ν) j = tr ν j - j - 1 := by
  have := le_tr_of_isDurfee hν hD j
  have := j.isLt
  simp only [ell, legDiagram]
  omega

/-- The hooks of the Durfee square are `1 + s_i + t_j`. -/
theorem hook_square (hν : Antitone ν) (hD : IsDurfee ν) (i j : Fin d) :
    hook ν (Fin.castAdd e i) j = ell (armDiagram ν) i + ell (legDiagram ν) j + 1 := by
  rw [ell_armDiagram hν hD, ell_legDiagram hν hD]
  have := le_of_isDurfee hν hD i
  have := le_tr_of_isDurfee hν hD j
  have := i.isLt
  have := j.isLt
  simp only [hook, Fin.val_castAdd]
  omega

/-- **The Giambelli identity at `R = ∞`.** With `s` and `t` the Frobenius coordinates,
`H(ν) · det [1 / (s_i! t_j! (1 + s_i + t_j))] = 1`. -/
theorem hookProd_mul_det_giambelli (hν : Antitone ν) (hD : IsDurfee ν) :
    (hookProd ν : ℚ) * (Matrix.of fun i j : Fin d =>
      (((ell (armDiagram ν) i).factorial : ℚ) * (ell (legDiagram ν) j).factorial *
        (1 + ell (armDiagram ν) i + ell (legDiagram ν) j))⁻¹).det = 1 := by
  set s : Fin d → ℕ := ell (armDiagram ν)
  set t : Fin d → ℕ := ell (legDiagram ν)
  -- The determinant is a scaled Cauchy determinant with `x_i = s_i + 1`, `y_j = t_j`.
  set x : Fin d → ℚ := fun i => (s i : ℚ) + 1
  set y : Fin d → ℚ := fun j => (t j : ℚ)
  have hxy : ∀ i j, x i + y j ≠ 0 := fun i j => by positivity
  have h_det : (Matrix.of fun i j : Fin d =>
      (((s i).factorial : ℚ) * (t j).factorial * (1 + s i + t j))⁻¹).det =
      (∏ i, ((s i).factorial : ℚ)⁻¹) * ((∏ j, ((t j).factorial : ℚ)⁻¹) * (cauchy x y).det) := by
    rw [← det_mul_row, ← det_mul_column]
    congr 1
    ext i j
    simp only [of_apply, cauchy, x, y, mul_inv]
    ring
  have h_cauchy := det_cauchy_mul x y hxy
  -- The hook product: the square, the arm and the leg.
  have h_hook : (hookProd ν : ℚ) =
      (∏ i : Fin d, ∏ j : Fin d, (x i + y j)) * hookProd (armDiagram ν) * hookProd (legDiagram ν) := by
    rw [hookProd_eq_durfee hν hD]
    push_cast
    congr 2
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    rw [hook_square hν hD]
    push_cast
    simp only [x, y, s, t]
    ring
  -- Frobenius's identity for the arm and the leg.
  have h_arm := hookProd_mul_prod_ell_sub (armDiagram ν) (armDiagram_antitone hν)
  have h_leg := hookProd_mul_prod_ell_sub (legDiagram ν) legDiagram_antitone
  have h_cast (f : Fin d → ℕ) (hf : Antitone f) : ∏ i, ∏ j ∈ Ioi i, ((ell f i - ell f j : ℕ) : ℚ) =
      ∏ i, ∏ j ∈ Ioi i, ((ell f i : ℚ) - ell f j) :=
    prod_congr rfl fun i _ => prod_congr rfl fun j hj => by
      rw [Nat.cast_sub (ell_lt_ell f hf (mem_Ioi.1 hj)).le]
  -- The Cauchy product, with the signs of the two Vandermonde factors cancelling.
  have h_vdm : ∏ i, ∏ j ∈ Ioi i, ((x j - x i) * (y j - y i)) =
      (∏ i, ∏ j ∈ Ioi i, ((s i : ℚ) - s j)) * ∏ i, ∏ j ∈ Ioi i, ((t i : ℚ) - t j) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    simp only [x, y]
    ring
  have h_arm' : (hookProd (armDiagram ν) : ℚ) * ∏ i, ∏ j ∈ Ioi i, ((s i : ℚ) - s j) =
      ∏ i, ((s i).factorial : ℚ) := by
    rw [← h_cast _ (armDiagram_antitone hν)]
    exact_mod_cast h_arm
  have h_leg' : (hookProd (legDiagram ν) : ℚ) * ∏ i, ∏ j ∈ Ioi i, ((t i : ℚ) - t j) =
      ∏ i, ((t i).factorial : ℚ) := by
    rw [← h_cast _ legDiagram_antitone]
    exact_mod_cast h_leg
  have h_sq : ∏ i : Fin d, ∏ j : Fin d, (x i + y j) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j _ => hxy i j
  have h_fs : ∏ i, ((s i).factorial : ℚ) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h_ft : ∏ i, ((t i).factorial : ℚ) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h_cauchy' : (cauchy x y).det =
      (∏ i, ∏ j ∈ Ioi i, ((s i : ℚ) - s j)) * (∏ i, ∏ j ∈ Ioi i, ((t i : ℚ) - t j)) /
        ∏ i : Fin d, ∏ j : Fin d, (x i + y j) := by
    rw [eq_div_iff h_sq, h_cauchy, h_vdm]
  rw [h_det, h_hook, h_cauchy', prod_inv_distrib, prod_inv_distrib]
  field_simp
  rw [← h_arm', ← h_leg']
  ring

end HookRH
