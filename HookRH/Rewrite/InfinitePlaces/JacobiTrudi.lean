/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.InfinitePlaces.Hooks
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# The hook product as a determinant (Jacobi–Trudi form)

On the moments side (Dehaye, *Joint moments of derivatives of characteristic polynomials*, §8.1),
the normalised moments are governed by a variation `s̃^{(R)}_λ = 1 / (H(λ) ∏_□ (R + c(□)))` of the
Schur functions, which has determinantal (Jacobi–Trudi and Giambelli) expressions; after the
normalisation `R^{|λ|}` and `R → ∞` it tends to `1 / H(λ)`. This file proves the limit `R = ∞` of
the Jacobi–Trudi form for the hook products of this repository:

  `H(ν) · det [ 1 / (ℓ'_i - k)! ]_{i, k < N} = 1`,

with `ℓ'` the shifted parts `ℓ_i = ν_i + N - 1 - i` read from the bottom row up, and `1 / m! = 0`
for `m < 0` (entry `ℓ'_i ↓ k / ℓ'_i!`, a falling factorial over a factorial). Up to reversing both
rows and columns this is `det [1 / (ν_i - i + j)!]`, the classical form.

The proof: the matrix is the Vandermonde matrix of the `ℓ'_i` in the basis of falling factorials,
divided row by row by `ℓ'_i!` (`Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde`), and
Frobenius's identity (`HookRH.frobenius`, in the form `hookProd_mul_prod_ell_sub`) is
`H(ν) ∏_{i<j} (ℓ_i - ℓ_j) = ∏ ℓ_i!`.
-/

open Finset Matrix Polynomial

namespace HookRH

variable {N : ℕ}

/-- Frobenius's identity in the shifted parts: `H(ν) ∏_{i<j} (ℓ_i - ℓ_j) = ∏ ℓ_i!`. -/
theorem hookProd_mul_prod_ell_sub (ν : Fin N → ℕ) (hν : Antitone ν) :
    hookProd ν * ∏ i, ∏ j ∈ Ioi i, (ell ν i - ell ν j) = ∏ i, (ell ν i).factorial := by
  rw [hookProd, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => row_identity ν hν i

/-- The shifted parts strictly decrease. -/
theorem ell_lt_ell (ν : Fin N → ℕ) (hν : Antitone ν) {i j : Fin N} (h : i < j) :
    ell ν j < ell ν i := by
  have := hν h.le
  have hij : (i : ℕ) < j := h
  have := j.isLt
  simp only [ell]
  omega

/-- The Jacobi–Trudi matrix at `R = ∞`: entry `ℓ'_i ↓ k / ℓ'_i!` (that is `1 / (ℓ'_i - k)!`, and `0`
for `k > ℓ'_i`), with `ℓ'_i = ℓ_{N-1-i}`. -/
noncomputable def jacobiTrudi (ν : Fin N → ℕ) : Matrix (Fin N) (Fin N) ℚ :=
  .of fun i k => ((ell ν i.rev).descFactorial k : ℚ) / (ell ν i.rev).factorial

/-- The Vandermonde product of the shifted parts read from the bottom up is the product of the
gaps `ℓ_i - ℓ_j`, `i < j`. -/
theorem prod_vandermonde_rev (ν : Fin N → ℕ) (hν : Antitone ν) :
    ∏ i : Fin N, ∏ j ∈ Ioi i, ((ell ν j.rev : ℚ) - ell ν i.rev) =
      ∏ i : Fin N, ∏ j ∈ Ioi i, ((ell ν i - ell ν j : ℕ) : ℚ) := by
  -- Write both sides as products over all pairs with an indicator, and swap via `rev`.
  rw [show ∏ i : Fin N, ∏ j ∈ Ioi i, ((ell ν j.rev : ℚ) - ell ν i.rev) =
      ∏ i : Fin N, ∏ j : Fin N, (if i < j then ((ell ν j.rev : ℚ) - ell ν i.rev) else 1) by
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_filter]; congr 1; ext j; simp]
  rw [show ∏ i : Fin N, ∏ j ∈ Ioi i, ((ell ν i - ell ν j : ℕ) : ℚ) =
      ∏ i : Fin N, ∏ j : Fin N, (if i < j then ((ell ν i - ell ν j : ℕ) : ℚ) else 1) by
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_filter]; congr 1; ext j; simp]
  rw [prod_comm]
  refine Fintype.prod_equiv Fin.revPerm _ _ (fun j => ?_)
  refine Fintype.prod_equiv Fin.revPerm _ _ (fun i => ?_)
  simp only [Fin.revPerm_apply, Fin.rev_lt_rev]
  split_ifs with h
  · have := ell_lt_ell ν hν (Fin.rev_lt_rev.2 h)
    rw [Nat.cast_sub this.le]
  · rfl

/-- **The hook product as a determinant (Jacobi–Trudi form, `R = ∞`).**
`H(ν) · det [1 / (ℓ'_i - k)!] = 1`. -/
theorem hookProd_mul_det_jacobiTrudi (ν : Fin N → ℕ) (hν : Antitone ν) :
    (hookProd ν : ℚ) * (jacobiTrudi ν).det = 1 := by
  set v : Fin N → ℚ := fun i => (ell ν i.rev : ℚ)
  -- The matrix of falling factorials is the Vandermonde matrix in another basis.
  have h_vdm := det_eval_matrixOfPolynomials_eq_det_vandermonde v (fun k => descPochhammer ℚ k)
    (fun k => descPochhammer_natDegree ℚ k) (fun k => monic_descPochhammer ℚ k)
  have h_eval (i k : Fin N) : (descPochhammer ℚ k).eval (v i) = (ell ν i.rev).descFactorial k := by
    simp only [v]
    exact descPochhammer_eval_eq_descFactorial ℚ _ _
  simp only [h_eval] at h_vdm
  -- Divide row `i` by `ℓ'_i!`.
  have h_rows : (jacobiTrudi ν).det =
      (∏ i : Fin N, ((ell ν i.rev).factorial : ℚ)⁻¹) *
        (of fun i k : Fin N => ((ell ν i.rev).descFactorial k : ℚ)).det := by
    rw [← det_mul_column]
    congr 1
    ext i k
    simp [jacobiTrudi, div_eq_inv_mul]
  rw [h_rows, ← h_vdm, det_vandermonde, prod_vandermonde_rev ν hν]
  have h_frob := hookProd_mul_prod_ell_sub ν hν
  have h_fact : ∏ i : Fin N, ((ell ν i.rev).factorial : ℚ) = ∏ i : Fin N, ((ell ν i).factorial : ℚ) :=
    Fintype.prod_equiv Fin.revPerm _ _ (fun _ => rfl)
  have h_ne : ∏ i : Fin N, ((ell ν i.rev).factorial : ℚ) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [prod_inv_distrib]
  field_simp
  rw [h_fact]
  exact_mod_cast h_frob

end HookRH
