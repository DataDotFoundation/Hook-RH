/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.InfinitePlaces.Giambelli
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Jacobi–Trudi to Giambelli over any commutative ring

Let `h : ℕ → R` be a sequence in a commutative ring with `h 0 = 1`, playing the role of the complete
symmetric functions, and `ε` the dual sequence, `∑_{m ≤ K} h_m ε_{K-m} = δ_{K,0}` (`dualSeq`; in the
ring of symmetric functions `ε_m = (-1)^m e_m`). For a diagram `ν` with `N = d + e` rows and Durfee
square of side `d`, multiply the Jacobi–Trudi matrix `J = [h_{ℓ_i - c}]` (`jtR`) on the right by the
(row-reversed) unitriangular Toeplitz matrix of `ε` (`dualMat`). Row `i ≥ d` of the product becomes
the unit vector at `i - ν_i`, because there row `i` of `J` is a row of the Toeplitz matrix of `h`
(`jtR_mul_dualMat_bottom`), and row `i < d` has entries

  `G(s_i + 1, k) = ∑_{m ≤ k} h_{s_i + 1 + m} ε_{k - m}`   (`jtR_mul_dualMat_top`).

The columns `i - ν_i`, `i ≥ d`, and the leg coordinates `t_j = ν'_j - j - 1`, `j < d`, partition
`{0, …, N - 1}` (`frobeniusPerm`), so expanding along the unit rows,

  `sign(rev) · det J = sign(π) · det [G(s_i + 1, t_j)]_{i, j < d}`   (`det_jtR_eq`).

For the hook `(a | b)` this reads `det J = ± G(a + 1, b)` with a sign depending only on `b`
(`frobeniusPerm_hookShape`), so `G(s_i + 1, t_j)` is, up to a sign depending only on `t_j`, the
Jacobi–Trudi determinant of the hook `(s_i | t_j)`: this is Giambelli's identity up to a global sign.
-/

open Finset Matrix

namespace HookRH

variable {R : Type*} [CommRing R]

/-! ## The dual sequence -/

/-- The dual sequence: `ε_0 = 1`, `ε_{K+1} = -∑_{m ≤ K} h_{m+1} ε_{K-m}`. -/
def dualSeq (h : ℕ → R) : ℕ → R
  | 0 => 1
  | K + 1 => -∑ m ∈ range (K + 1), h (m + 1) * dualSeq h (K - m)
decreasing_by omega

/-- `∑_{m ≤ K} h_m ε_{K-m} = δ_{K,0}`. -/
theorem dualSeq_conv (h : ℕ → R) (h0 : h 0 = 1) (K : ℕ) :
    ∑ m ∈ range (K + 1), h m * dualSeq h (K - m) = if K = 0 then 1 else 0 := by
  rcases K with _ | K
  · simp [dualSeq, h0]
  · rw [sum_range_succ', h0, one_mul, Nat.sub_zero, dualSeq]
    simp only [Nat.add_sub_add_right, add_neg_cancel, Nat.add_one_ne_zero, if_false]

/-- The convolution in matrix form: `∑_j [c ≤ j] h_{j-c} [j ≤ k] ε_{k-j} = δ_{c,k}`. -/
theorem sum_conv_fin (h : ℕ → R) (h0 : h 0 = 1) {N : ℕ} (c k : Fin N) :
    ∑ j : Fin N, (if (c : ℕ) ≤ j then h (j - c) else 0) *
        (if (j : ℕ) ≤ k then dualSeq h (k - j) else 0) = if c = k then 1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (if (c : ℕ) ≤ j then h (j - c) else 0) *
    (if j ≤ (k : ℕ) then dualSeq h (k - j) else 0))]
  by_cases hck : (c : ℕ) ≤ k
  · rw [← sum_subset (s₁ := Ico (c : ℕ) (k + 1)) (fun x hx => by
        simp only [mem_Ico] at hx; simp only [mem_range]; have := k.isLt; omega)
      (fun x _ hx => by
        simp only [mem_Ico, not_and_or, not_le, not_lt] at hx
        rcases hx with hx | hx
        · rw [if_neg (by omega), zero_mul]
        · rw [if_neg (by omega : ¬ x ≤ (k : ℕ)), mul_zero])]
    rw [sum_Ico_eq_sum_range, show (k : ℕ) + 1 - c = (k - c) + 1 by omega]
    have h_eq : ∀ m ∈ range ((k : ℕ) - c + 1),
        (if (c : ℕ) ≤ c + m then h (c + m - c) else 0) *
          (if (c : ℕ) + m ≤ k then dualSeq h (k - (c + m)) else 0) =
        h m * dualSeq h ((k - c) - m) := by
      intro m hm
      simp only [mem_range] at hm
      rw [if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel_left,
        show (k : ℕ) - (c + m) = k - c - m by omega]
    rw [sum_congr rfl h_eq, dualSeq_conv h h0]
    simp only [Fin.ext_iff]
    congr 1
    exact propext (by omega)
  · rw [if_neg (fun h' => hck (by rw [h']))]
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : (c : ℕ) ≤ j
    · rw [if_neg (by omega : ¬ j ≤ (k : ℕ)), mul_zero]
    · rw [if_neg hj, zero_mul]

/-! ## The matrices -/

/-- The Jacobi–Trudi matrix `[h_{ℓ_i - c}]` (and `0` for `c > ℓ_i`). -/
def jtR (h : ℕ → R) {N : ℕ} (ℓ : Fin N → ℕ) : Matrix (Fin N) (Fin N) R :=
  .of fun i c => if (c : ℕ) ≤ ℓ i then h (ℓ i - c) else 0

/-- The upper unitriangular Toeplitz matrix `[ε_{k - j}]` of the dual sequence. -/
def dualToeplitz (h : ℕ → R) (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  .of fun j k => if (j : ℕ) ≤ k then dualSeq h (k - j) else 0

/-- The same with its rows reversed. -/
def dualMat (h : ℕ → R) (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  (dualToeplitz h N).submatrix Fin.rev id

theorem det_dualMat (h : ℕ → R) (N : ℕ) :
    (dualMat h N).det = Equiv.Perm.sign (Fin.revPerm (n := N)) := by
  have h_tri : (dualToeplitz h N).det = 1 := by
    rw [det_of_isUpperTriangular]
    · simp [dualToeplitz, dualSeq]
    · intro i j hij
      simp only [dualToeplitz, of_apply]
      rw [if_neg (by simp only [id] at hij; exact not_le.2 hij)]
  rw [dualMat, show (Fin.rev : Fin N → Fin N) = Fin.revPerm from rfl, det_permute, h_tri, mul_one]

variable {d e : ℕ} {ν : Fin (d + e) → ℕ}

/-- The product `J · ε'`, entry by entry: `∑_j [ℓ_i ≥ N - 1 - j] h_{ℓ_i - (N-1-j)} [j ≤ k] ε_{k-j}`. -/
theorem jtR_mul_dualMat_apply (h : ℕ → R) {N : ℕ} (ℓ : Fin N → ℕ) (i k : Fin N) :
    (jtR h ℓ * dualMat h N) i k = ∑ j : Fin N,
      (if (j.rev : ℕ) ≤ ℓ i then h (ℓ i - j.rev) else 0) *
        (if (j : ℕ) ≤ k then dualSeq h (k - j) else 0) := by
  rw [Matrix.mul_apply]
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun j => ?_)
  simp only [jtR, dualMat, dualToeplitz, of_apply, submatrix_apply, id, Fin.revPerm_apply,
    Fin.rev_rev, Fin.val_rev]

/-- **The rows below the Durfee square become unit vectors**, at `c_r = (d + r) - ν_{d+r}`. -/
theorem jtR_mul_dualMat_bottom (h : ℕ → R) (h0 : h 0 = 1) (hν : Antitone ν) (hD : IsDurfee ν)
    (r : Fin e) (k : Fin (d + e)) :
    (jtR h (ell ν) * dualMat h (d + e)) (Fin.natAdd d r) k =
      if (k : ℕ) = d + r - ν (Fin.natAdd d r) then 1 else 0 := by
  have hle := le_d_of_isDurfee hν hD r
  have hr := r.isLt
  set c : Fin (d + e) := ⟨d + r - ν (Fin.natAdd d r), by omega⟩
  rw [jtR_mul_dualMat_apply, show (if (k : ℕ) = d + r - ν (Fin.natAdd d r) then (1 : R) else 0) =
    if c = k then 1 else 0 by simp only [Fin.ext_iff, c]; congr 1; exact propext eq_comm]
  rw [← sum_conv_fin h h0 c k]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  have hj := j.isLt
  by_cases hc : (j.rev : ℕ) ≤ ell ν (Fin.natAdd d r)
  · have hc' : (c : ℕ) ≤ j := by
      simp only [ell, Fin.val_rev, Fin.val_natAdd, c] at hc ⊢; omega
    simp only [hc, hc', if_true]
    congr 1
    simp only [ell, Fin.val_rev, Fin.val_natAdd, c]
    omega
  · have hc' : ¬ (c : ℕ) ≤ j := by
      simp only [ell, Fin.val_rev, Fin.val_natAdd, c] at hc ⊢; omega
    simp only [hc, hc', if_false]

/-- `∑_{j < N} h_{a+j} [j ≤ k] ε_{k-j} = ∑_{m ≤ k} h_{a+m} ε_{k-m}` for `k < N`. -/
theorem sum_fin_eq_giambelliEntry (h : ℕ → R) {N : ℕ} (a : ℕ) (k : Fin N) :
    ∑ j : Fin N, h (a + j) * (if (j : ℕ) ≤ k then dualSeq h (k - j) else 0) =
      ∑ m ∈ range ((k : ℕ) + 1), h (a + m) * dualSeq h (k - m) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => h (a + j) * (if j ≤ (k : ℕ) then dualSeq h (k - j) else 0))]
  rw [← sum_subset (s₁ := range ((k : ℕ) + 1)) (fun x hx => by
      simp only [mem_range] at hx ⊢; have := k.isLt; omega)
    (fun x _ hx => by simp only [mem_range] at hx; rw [if_neg (by omega), mul_zero])]
  refine sum_congr rfl fun m hm => ?_
  simp only [mem_range] at hm
  rw [if_pos (by omega)]

/-- The entry `G(a, k) = ∑_{m ≤ k} h_{a+m} ε_{k-m}`: the hook class `s_{(a-1 | k)}` up to sign. -/
def giambelliEntry (h : ℕ → R) (a k : ℕ) : R := ∑ m ∈ range (k + 1), h (a + m) * dualSeq h (k - m)

/-- **The rows of the Durfee square**: `(J ε')_{i,k} = G(s_i + 1, k)`. -/
theorem jtR_mul_dualMat_top (h : ℕ → R) (hν : Antitone ν) (hD : IsDurfee ν) (i : Fin d)
    (k : Fin (d + e)) :
    (jtR h (ell ν) * dualMat h (d + e)) (Fin.castAdd e i) k =
      giambelliEntry h (ell (armDiagram ν) i + 1) k := by
  have hi := le_of_isDurfee hν hD i
  have hii := i.isLt
  rw [jtR_mul_dualMat_apply, giambelliEntry, ← sum_fin_eq_giambelliEntry, ell_armDiagram hν hD]
  refine sum_congr rfl fun j _ => ?_
  have hj := j.isLt
  congr 1
  have hc : (j.rev : ℕ) ≤ ell ν (Fin.castAdd e i) := by
    simp only [ell, Fin.val_rev, Fin.val_castAdd]; omega
  simp only [hc, if_true]
  congr 1
  simp only [ell, Fin.val_rev, Fin.val_castAdd]
  omega

/-! ## The Frobenius partition of the columns -/

/-- The columns of the unit rows and the leg coordinates: `castAdd j ↦ t_j`, `natAdd r ↦ c_r`. -/
def frobeniusFun (ν : Fin (d + e) → ℕ) (x : Fin (d + e)) : Fin (d + e) :=
  Sum.elim (fun j : Fin d => (⟨tr ν j - j - 1, by have := tr_le ν j; have := j.isLt; omega⟩ :
      Fin (d + e)))
    (fun r : Fin e => (⟨d + r - ν (Fin.natAdd d r), by have := r.isLt; omega⟩ : Fin (d + e)))
    (finSumFinEquiv.symm x)

theorem frobeniusFun_injective (hν : Antitone ν) (hD : IsDurfee ν) :
    Function.Injective (frobeniusFun ν) := by
  intro x y hxy
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
  congr 1
  simp only [frobeniusFun, Equiv.symm_apply_apply] at hxy
  rcases x with j | r <;> rcases y with j' | r' <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Fin.ext_iff] at hxy
  · -- two leg coordinates
    have h1 := le_tr_of_isDurfee hν hD j
    have h2 := le_tr_of_isDurfee hν hD j'
    have hjj := j.isLt
    have hjj' := j'.isLt
    congr 1
    rcases lt_trichotomy (j : ℕ) j' with h | h | h
    · have := tr_antitone ν h.le; omega
    · exact Fin.ext h
    · have := tr_antitone ν h.le; omega
  · -- a leg coordinate and a unit row
    exfalso
    have h1 := le_d_of_isDurfee hν hD r'
    have h2 := lt_iff_lt_tr hν (Fin.natAdd d r') j
    have h3 := le_tr_of_isDurfee hν hD j
    have hjj := j.isLt
    simp only [Fin.val_natAdd] at h2
    by_cases hc : (j : ℕ) < ν (Fin.natAdd d r') <;> [have := h2.1 hc; have := mt h2.2 hc] <;> omega
  · exfalso
    have h1 := le_d_of_isDurfee hν hD r
    have h2 := lt_iff_lt_tr hν (Fin.natAdd d r) j'
    have h3 := le_tr_of_isDurfee hν hD j'
    have hjj := j'.isLt
    simp only [Fin.val_natAdd] at h2
    by_cases hc : (j' : ℕ) < ν (Fin.natAdd d r) <;> [have := h2.1 hc; have := mt h2.2 hc] <;> omega
  · -- two unit rows
    have h1 := le_d_of_isDurfee hν hD r
    have h2 := le_d_of_isDurfee hν hD r'
    congr 1
    rcases lt_trichotomy (r : ℕ) r' with h | h | h
    · have := hν (show Fin.natAdd d r ≤ Fin.natAdd d r' by
        rw [Fin.le_iff_val_le_val]; simp; omega)
      omega
    · exact Fin.ext h
    · have := hν (show Fin.natAdd d r' ≤ Fin.natAdd d r by
        rw [Fin.le_iff_val_le_val]; simp; omega)
      omega

/-- The permutation of the columns given by the Frobenius partition. -/
noncomputable def frobeniusPerm (hν : Antitone ν) (hD : IsDurfee ν) : Equiv.Perm (Fin (d + e)) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (frobeniusFun_injective hν hD))

/-! ## Expanding along the unit rows -/

/-- If the last `e` rows of `B` are the unit vectors at `π(natAdd r)`, then
`det B = sign π · det [B_{i, π(castAdd j)}]_{i,j<d}`. -/
theorem det_of_unit_rows (B : Matrix (Fin (d + e)) (Fin (d + e)) R) (π : Equiv.Perm (Fin (d + e)))
    (hB : ∀ (r : Fin e) k, B (Fin.natAdd d r) k = if k = π (Fin.natAdd d r) then 1 else 0) :
    B.det = (Equiv.Perm.sign π : ℤ) *
      (Matrix.of fun i j : Fin d => B (Fin.castAdd e i) (π (Fin.castAdd e j))).det := by
  have h_perm := det_permute' π B
  set M := B.submatrix id π
  have h_blocks : reindex finSumFinEquiv.symm finSumFinEquiv.symm M =
      fromBlocks (Matrix.of fun i j : Fin d => B (Fin.castAdd e i) (π (Fin.castAdd e j)))
        (Matrix.of fun i r => B (Fin.castAdd e i) (π (Fin.natAdd d r))) 0 1 := by
    ext (i | i) (j | j)
    · simp [M, fromBlocks]
    · simp [M, fromBlocks]
    · rw [fromBlocks_apply₂₁, Matrix.zero_apply]
      simp only [M, reindex_apply, submatrix_apply, Equiv.symm_symm, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, id]
      rw [hB, if_neg]
      intro h
      have := congrArg Fin.val (π.injective h)
      simp at this
      have := j.isLt
      omega
    · rw [fromBlocks_apply₂₂]
      simp only [M, reindex_apply, submatrix_apply, Equiv.symm_symm, finSumFinEquiv_apply_right, id]
      rw [hB]
      simp [Matrix.one_apply, eq_comm, Fin.ext_iff]
  have h_det : M.det = (Matrix.of fun i j : Fin d => B (Fin.castAdd e i) (π (Fin.castAdd e j))).det :=
    by rw [← det_reindex_self finSumFinEquiv.symm M, h_blocks, det_fromBlocks_zero₂₁, det_one,
      mul_one]
  rw [h_det] at h_perm
  rw [h_perm, ← mul_assoc]
  have := Int.units_mul_self (Equiv.Perm.sign π)
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]

/-- **Jacobi–Trudi to Giambelli, up to sign.** For a diagram `ν` with Durfee square of side `d`,
`sign(rev) · det [h_{ℓ_i - c}] = sign(π) · det [G(s_i + 1, t_j)]_{i,j<d}`. -/
theorem det_jtR_eq (h : ℕ → R) (h0 : h 0 = 1) (hν : Antitone ν) (hD : IsDurfee ν) :
    (Equiv.Perm.sign (Fin.revPerm (n := d + e)) : ℤ) * (jtR h (ell ν)).det =
      (Equiv.Perm.sign (frobeniusPerm hν hD) : ℤ) *
        (Matrix.of fun i j : Fin d =>
          giambelliEntry h (ell (armDiagram ν) i + 1) (ell (legDiagram ν) j)).det := by
  have h_det := det_mul (jtR h (ell ν)) (dualMat h (d + e))
  rw [det_dualMat, mul_comm] at h_det
  rw [← h_det, det_of_unit_rows _ (frobeniusPerm hν hD)]
  · congr 2
    ext i j
    simp only [of_apply]
    rw [jtR_mul_dualMat_top h hν hD]
    simp [frobeniusPerm, frobeniusFun, ell_legDiagram hν hD]
  · intro r k
    rw [jtR_mul_dualMat_bottom h h0 hν hD]
    simp [frobeniusPerm, frobeniusFun, Fin.ext_iff]

end HookRH
