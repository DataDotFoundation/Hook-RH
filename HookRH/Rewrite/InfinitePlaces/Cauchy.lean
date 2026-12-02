/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The Cauchy determinant

`det [1 / (x_i + y_j)] · ∏_{i,j} (x_i + y_j) = ∏_{i<j} (x_j - x_i)(y_j - y_i)`.

This is the kernel of the Giambelli expression of the hook number: in Frobenius coordinates
`λ = (s | t)` the hook lengths of the Durfee square are `1 + s_i + t_j`, and
`1 / H(λ) = det [1 / (s_i! t_j! (1 + s_i + t_j))]`.

The proof is the classical induction: subtract the first row from the others, take out the
factors `x_0 - x_i` and `1 / (x_0 + y_j)`, subtract the first column from the others, take out
`y_0 - y_j` and `1 / (x_i + y_0)`, and expand along the first row.
-/

open Finset Matrix

namespace HookRH

variable {K : Type*} [Field K]

/-- The Cauchy matrix `[1 / (x_i + y_j)]`. -/
def cauchy {n : ℕ} (x y : Fin n → K) : Matrix (Fin n) (Fin n) K := .of fun i j => (x i + y j)⁻¹

/-- **The Cauchy determinant.** -/
theorem det_cauchy_mul {n : ℕ} (x y : Fin n → K) (h : ∀ i j, x i + y j ≠ 0) :
    (cauchy x y).det * ∏ i, ∏ j, (x i + y j) =
      ∏ i, ∏ j ∈ Ioi i, ((x j - x i) * (y j - y i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    set x' : Fin n → K := fun i => x i.succ
    set y' : Fin n → K := fun j => y j.succ
    have h' : ∀ i j, x' i + y' j ≠ 0 := fun i j => h _ _
    -- Subtract row `0` from the other rows.
    have h_rows : (cauchy x y).det = (Matrix.of fun i j =>
        if i = 0 then (x 0 + y j)⁻¹ else (x 0 - x i) * ((x i + y j)⁻¹ * (x 0 + y j)⁻¹)).det := by
      refine (det_eq_of_forall_row_eq_smul_add_const (fun i => if i = 0 then 0 else 1) 0
        (by simp) fun i j => ?_)
      by_cases hi : i = 0
      · simp [hi, cauchy]
      · simp only [cauchy, of_apply, hi, ↓reduceIte]
        field_simp [h i j, h 0 j]
        ring
    -- Take out `x_0 - x_i` from row `i ≠ 0` and `1 / (x_0 + y_j)` from column `j`.
    have h_scale : (Matrix.of fun i j : Fin (n + 1) =>
        if i = 0 then (x 0 + y j)⁻¹ else (x 0 - x i) * ((x i + y j)⁻¹ * (x 0 + y j)⁻¹)).det =
        (∏ i : Fin (n + 1), (if i = 0 then 1 else x 0 - x i)) *
          ((∏ j : Fin (n + 1), (x 0 + y j)⁻¹) *
          (Matrix.of fun i j : Fin (n + 1) => if i = 0 then 1 else (x i + y j)⁻¹).det) := by
      rw [← det_mul_row, ← det_mul_column]
      congr 1
      ext i j
      by_cases hi : i = 0
      · simp [hi]
      · simp only [of_apply, hi, ite_false]
        ring
    -- Subtract column `0` from the other columns (row operations on the transpose).
    have h_cols : (Matrix.of fun i j : Fin (n + 1) => if i = 0 then 1 else (x i + y j)⁻¹).det =
        (Matrix.of fun i j : Fin (n + 1) =>
          if i = 0 then (if j = 0 then 1 else 0) else
            if j = 0 then (x i + y 0)⁻¹ else (y 0 - y j) * ((x i + y j)⁻¹ * (x i + y 0)⁻¹)).det := by
      rw [← det_transpose (Matrix.of fun i j : Fin (n + 1) => if i = 0 then 1 else (x i + y j)⁻¹),
        ← det_transpose (Matrix.of fun i j : Fin (n + 1) =>
          if i = 0 then (if j = 0 then 1 else 0) else
            if j = 0 then (x i + y 0)⁻¹ else (y 0 - y j) * ((x i + y j)⁻¹ * (x i + y 0)⁻¹))]
      refine (det_eq_of_forall_row_eq_smul_add_const (fun j => if j = 0 then 0 else -1) 0
        (by simp) fun j i => ?_).symm
      simp only [transpose_apply, of_apply]
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
      · simp only [hi, hj, ↓reduceIte]
        field_simp [h i j, h i 0]
        ring
    -- Expand along row `0`: only the entry `1` at `(0, 0)` survives.
    have h_expand : (Matrix.of fun i j : Fin (n + 1) =>
          if i = 0 then (if j = 0 then 1 else 0) else
            if j = 0 then (x i + y 0)⁻¹ else (y 0 - y j) * ((x i + y j)⁻¹ * (x i + y 0)⁻¹)).det =
        (Matrix.of fun i j : Fin n =>
          (y 0 - y j.succ) * ((x i.succ + y j.succ)⁻¹ * (x i.succ + y 0)⁻¹)).det := by
      rw [det_succ_row_zero, Fin.sum_univ_succ]
      simp only [of_apply, ite_true, Fin.succ_ne_zero, ite_false, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul]
      congr 1
    -- Take out `1 / (x_i + y_0)` from the rows and `y_0 - y_j` from the columns of the minor.
    have h_minor : (Matrix.of fun i j : Fin n =>
          (y 0 - y j.succ) * ((x i.succ + y j.succ)⁻¹ * (x i.succ + y 0)⁻¹)).det =
        (∏ i : Fin n, (x i.succ + y 0)⁻¹) * ((∏ j : Fin n, (y 0 - y j.succ)) *
          (cauchy x' y').det) := by
      rw [← det_mul_row, ← det_mul_column]
      congr 1
      ext i j
      simp only [of_apply, cauchy, x', y']
      ring
    have h_ih := ih x' y' h'
    -- Assemble: products over `Fin (n + 1)` split off the index `0`.
    have hA : ∏ i, ∏ j, (x i + y j) = (∏ j, (x 0 + y j)) *
        ((∏ i : Fin n, (x i.succ + y 0)) * ∏ i, ∏ j, (x' i + y' j)) := by
      rw [Fin.prod_univ_succ, ← prod_mul_distrib]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      rw [Fin.prod_univ_succ]
    have hR : ∏ i, ∏ j ∈ Ioi i, ((x j - x i) * (y j - y i)) =
        ((∏ j : Fin n, (x 0 - x j.succ)) * ∏ j : Fin n, (y 0 - y j.succ)) *
          ∏ i, ∏ j ∈ Ioi i, ((x' j - x' i) * (y' j - y' i)) := by
      rw [Fin.prod_univ_succ, Fin.prod_Ioi_zero]
      simp only [Fin.prod_Ioi_succ]
      congr 1
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun j _ => by ring
    have hr : ∏ i : Fin (n + 1), (if i = 0 then (1 : K) else x 0 - x i) =
        ∏ i : Fin n, (x 0 - x i.succ) := by
      rw [Fin.prod_univ_succ]
      simp [Fin.succ_ne_zero]
    have h0 : ∏ j, (x 0 + y j) ≠ 0 := prod_ne_zero_iff.2 fun j _ => h _ _
    have h1 : ∏ i : Fin n, (x i.succ + y 0) ≠ 0 := prod_ne_zero_iff.2 fun i _ => h _ _
    rw [h_rows, h_scale, h_cols, h_expand, h_minor, hA, hR, hr, ← h_ih, prod_inv_distrib,
      prod_inv_distrib]
    field_simp

end HookRH
