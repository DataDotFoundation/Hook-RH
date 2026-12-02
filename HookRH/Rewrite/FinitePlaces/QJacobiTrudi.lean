/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.FinitePlaces.QHooks
import HookRH.Rewrite.InfinitePlaces.JacobiTrudi
/-!
# The `q`-analogue of the Jacobi–Trudi determinant of the hook product

`HookRH/Rewrite/InfinitePlaces/JacobiTrudi.lean` proves `H(ν) · det [ℓ'_i ↓ k / ℓ'_i!] = 1`, the `R = ∞` limit of
the Jacobi–Trudi expression on the moments side, from Frobenius's identity and the falling-factorial
Vandermonde determinant. This file proves its `q`-analogue, the finite-place counterpart: with
`g(m) = q^m - 1` and `H_q(ν) = ∏_□ (q^{h(□)} - 1)` (`hookProdWith g ν`),

  `H_q(ν) · det [ ∏_{j<k} (q^{ℓ'_i} - q^j) / ∏_{1 ≤ m ≤ ℓ'_i} (q^m - 1) ]_{i,k < N} = q^E`,

with `E = ∑_{i<j} ℓ'_i` (`qHookProd_mul_det_qJacobiTrudi`). The entries are the `q`-analogues of
`ℓ ↓ k / ℓ! = 1 / (ℓ - k)!`: `∏_{j<k} (q^ℓ - q^j) / ∏_{m ≤ ℓ} (q^m - 1) = q^{k(k-1)/2} / ∏_{m ≤ ℓ-k} (q^m - 1)`.
Under the specialisation `f ↦ f(1_n) / |GL_n(𝔽_q)|_{p'}` of the Hall algebra
(`HookRH/Rewrite/FinitePlaces/HallIdentity.lean`), the trivial characters `h_n` go to `1 / ∏_{m ≤ n} (q^m - 1)` up to sign,
so this is the shape a Jacobi–Trudi determinant of class functions at the chosen places takes.

The proof is that of the classical case: the entries are the values at `x_i = q^{ℓ'_i}` of the
monic polynomials `∏_{j<k} (X - q^j)`, so the matrix is the Vandermonde matrix in another basis; the
Vandermonde product is `q^E ∏_{i<j} (q^{ℓ_i - ℓ_j} - 1)`; and the `q`-Frobenius identity
(`HookRH.hookProdWith_mul_prod` with `g(m) = q^m - 1`) is `H_q(ν) ∏_{i<j} (q^{ℓ_i - ℓ_j} - 1) =
∏_i ∏_{m ≤ ℓ_i} (q^m - 1)`.
-/

open Finset Matrix Polynomial

namespace HookRH

variable {K : Type*} [Field K] {N : ℕ}

/-- The `q`-Jacobi–Trudi matrix: entry `∏_{j<k} (q^{ℓ'_i} - q^j) / ∏_{1 ≤ m ≤ ℓ'_i} (q^m - 1)`, with
`ℓ'_i = ℓ_{N-1-i}`. -/
noncomputable def qJacobiTrudi (q : K) (ν : Fin N → ℕ) : Matrix (Fin N) (Fin N) K :=
  .of fun i k => (∏ j ∈ range k, (q ^ ell ν i.rev - q ^ j)) /
    ∏ m ∈ Ico 1 (ell ν i.rev + 1), (q ^ m - 1)

/-- The Vandermonde product of `q^{ℓ'_i}` is `q^E` times the product of `q^{gap} - 1` over the gaps
`ℓ_i - ℓ_j`, `i < j`. -/
theorem prod_qVandermonde_rev (q : K) (ν : Fin N → ℕ) (hν : Antitone ν) :
    ∏ i : Fin N, ∏ j ∈ Ioi i, (q ^ ell ν j.rev - q ^ ell ν i.rev) =
      q ^ (∑ i : Fin N, ∑ j ∈ Ioi i, ell ν i.rev) *
        ∏ i : Fin N, ∏ j ∈ Ioi i, (q ^ (ell ν i - ell ν j) - 1) := by
  -- Each factor is `q^{ℓ'_i} (q^{ℓ'_j - ℓ'_i} - 1)`.
  have h_factor : ∏ i : Fin N, ∏ j ∈ Ioi i, (q ^ ell ν j.rev - q ^ ell ν i.rev) =
      ∏ i : Fin N, ∏ j ∈ Ioi i, (q ^ ell ν i.rev * (q ^ (ell ν j.rev - ell ν i.rev) - 1)) := by
    refine prod_congr rfl fun i _ => prod_congr rfl fun j hj => ?_
    have h := ell_lt_ell ν hν (Fin.rev_lt_rev.2 (mem_Ioi.1 hj))
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' h.le]
  rw [h_factor]
  simp only [prod_mul_distrib, prod_pow_eq_pow_sum]
  congr 1
  -- Reindex the gaps by `rev`, as for the classical Vandermonde product.
  rw [show ∏ i : Fin N, ∏ j ∈ Ioi i, (q ^ (ell ν j.rev - ell ν i.rev) - 1) =
      ∏ i : Fin N, ∏ j : Fin N, (if i < j then q ^ (ell ν j.rev - ell ν i.rev) - 1 else 1) by
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_filter]; congr 1; ext j; simp]
  rw [show ∏ i : Fin N, ∏ j ∈ Ioi i, (q ^ (ell ν i - ell ν j) - 1) =
      ∏ i : Fin N, ∏ j : Fin N, (if i < j then q ^ (ell ν i - ell ν j) - 1 else 1) by
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_filter]; congr 1; ext j; simp]
  rw [prod_comm]
  refine Fintype.prod_equiv Fin.revPerm _ _ (fun j => ?_)
  refine Fintype.prod_equiv Fin.revPerm _ _ (fun i => ?_)
  simp only [Fin.revPerm_apply, Fin.rev_lt_rev]

/-- **The `q`-Jacobi–Trudi determinant of the hook product.** If no positive power of `q` is `1`,
then `H_q(ν) · det [∏_{j<k} (q^{ℓ'_i} - q^j) / ∏_{m ≤ ℓ'_i} (q^m - 1)] = q^E`, with
`H_q(ν) = ∏_□ (q^{h(□)} - 1)` and `E = ∑_{i<j} ℓ'_i`. -/
theorem qHookProd_mul_det_qJacobiTrudi (q : K) (hq : ∀ m : ℕ, 1 ≤ m → q ^ m ≠ 1)
    (ν : Fin N → ℕ) (hν : Antitone ν) :
    hookProdWith (fun m => q ^ m - 1) ν * (qJacobiTrudi q ν).det =
      q ^ (∑ i : Fin N, ∑ j ∈ Ioi i, ell ν i.rev) := by
  set v : Fin N → K := fun i => q ^ ell ν i.rev
  -- The monic polynomials `∏_{j<k} (X - q^j)`.
  set p : Fin N → K[X] := fun k => ∏ j ∈ range k, (X - C (q ^ j))
  have h_monic (k : Fin N) : (p k).Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have h_deg (k : Fin N) : (p k).natDegree = k := by
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]
  have h_vdm := det_eval_matrixOfPolynomials_eq_det_vandermonde v p h_deg h_monic
  have h_eval (i k : Fin N) : (p k).eval (v i) = ∏ j ∈ range k, (q ^ ell ν i.rev - q ^ j) := by
    simp [p, v, eval_prod]
  simp only [h_eval] at h_vdm
  -- Divide row `i` by `∏_{m ≤ ℓ'_i} (q^m - 1)`.
  have h_rows : (qJacobiTrudi q ν).det =
      (∏ i : Fin N, (∏ m ∈ Ico 1 (ell ν i.rev + 1), (q ^ m - 1))⁻¹) *
        (of fun i k : Fin N => ∏ j ∈ range k, (q ^ ell ν i.rev - q ^ j)).det := by
    rw [← det_mul_column]
    congr 1
    ext i k
    simp [qJacobiTrudi, div_eq_inv_mul]
  rw [h_rows, ← h_vdm, det_vandermonde]
  simp only [v]
  rw [prod_qVandermonde_rev q ν hν]
  have h_frob := hookProdWith_mul_prod (fun m => q ^ m - 1) ν hν
  have h_ne (i : Fin N) : ∏ m ∈ Ico 1 (ell ν i + 1), (q ^ m - 1) ≠ 0 :=
    prod_ne_zero_iff.2 fun m hm => sub_ne_zero.2 (hq m (mem_Ico.1 hm).1)
  have h_fact : ∏ i : Fin N, ∏ m ∈ Ico 1 (ell ν i.rev + 1), (q ^ m - 1) =
      ∏ i : Fin N, ∏ m ∈ Ico 1 (ell ν i + 1), (q ^ m - 1) :=
    Fintype.prod_equiv Fin.revPerm _ _ (fun _ => rfl)
  rw [prod_inv_distrib, h_fact]
  have h_all : ∏ i : Fin N, ∏ m ∈ Ico 1 (ell ν i + 1), (q ^ m - 1) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => h_ne i
  field_simp
  rw [← h_frob]
  ring

end HookRH
