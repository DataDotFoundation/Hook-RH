/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.FinitePlaces.HallIdentity
import HookRH.Rewrite.FinitePlaces.QJacobiTrudi
/-!
# The Jacobi–Trudi determinant of class functions, evaluated

`HookRH.HallIdentity.specialize_det_jtMatrix` sends the Jacobi–Trudi determinant `det [h_{ℓ_i - c}]`
of trivial characters in the Hall algebra of `GL_n(𝔽_q)` to the numeric determinant
`det [1 / (q;q)_{ℓ_i - c}]`, and `HookRH.qHookProd_mul_det_qJacobiTrudi` evaluates a determinant of
`q`-products. This file joins them: the two matrices differ by reversing the rows, by the sign
`(-1)^{ℓ}` on each row and by `(-1)^k q^{k(k-1)/2}` on column `k` (`qJacobiTrudi_entry`), so for the
shifted parts `ℓ` of a diagram `ν`, with `H'_q(ν) = ∏_□ (q^{h(□)} - 1)` and `n = ∑ ℓ_i - ∑ c`,

  `ψ_n(det [h_{ℓ_i - c}]) · H'_q(ν) · (-1)^{∑ ℓ_i} · ∏_k (-1)^k q^{k(k-1)/2} · sign(rev) = q^E`

(`specialize_det_jtMatrix_mul`), with `E = ∑_{i<j} ℓ'_i` as in `QJacobiTrudi.lean`. The value at the
identity of the class function `det [h_{ℓ_i - c}]` (the unipotent character attached to `ν`, by
Green's theory, which is not formalised here) is thus `(q;q)_n` times an explicit monomial over the
`q`-hook product. Here `sign(rev)` is the sign of the reversal of `Fin N`, which is `(-1)^{∑_c c}`
(`sign_revPerm`, from the Vandermonde determinant) and cancels against `∏_k (-1)^k`:
`ψ_n(det [h_{ℓ_i - c}]) · H'_q(ν) · (-1)^{∑ ℓ_i} · q^{∑_c c(c-1)/2} = q^E`
(`specialize_det_jtMatrix_mul'`).
-/

open Finset Matrix New New.Hall

namespace HookRH

variable {K : Type*} [Field K]

/-- `∏_{m=1}^{a} (q^m - 1) = (-1)^a (q;q)_a`. -/
theorem prod_Ico_pow_sub_one (q : K) (a : ℕ) :
    ∏ m ∈ Ico 1 (a + 1), (q ^ m - 1) = (-1) ^ a * TauCeti.qPochhammer q q a := by
  rw [TauCeti.qPochhammer_def, prod_Ico_eq_prod_range, Nat.add_sub_cancel,
    show ((-1 : K)) ^ a = ∏ _i ∈ range a, (-1 : K) by simp, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  ring

/-- **The entries.** `∏_{j<k} (q^L - q^j) / ∏_{m ≤ L} (q^m - 1) = (-1)^L (-1)^k q^{k(k-1)/2} / (q;q)_{L-k}`
for `k ≤ L`, and `0` for `k > L`. -/
theorem qJacobiTrudi_entry (q : K) (hq : ∀ m : ℕ, 1 ≤ m → q ^ m ≠ 1) (L k : ℕ) :
    (∏ j ∈ range k, (q ^ L - q ^ j)) / ∏ m ∈ Ico 1 (L + 1), (q ^ m - 1) =
      (-1) ^ L * ((-1) ^ k * q ^ k.choose 2) *
        (if k ≤ L then (TauCeti.qPochhammer q q (L - k))⁻¹ else 0) := by
  have hne (m : ℕ) (hm : 1 ≤ m) : q ^ m - 1 ≠ 0 := sub_ne_zero.2 (hq m hm)
  by_cases hk : k ≤ L
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [ite_eq_left_iff.mpr (fun h => absurd hk h), Nat.add_sub_cancel_left]
    -- Numerator: `∏_{j<k} q^j (q^{k+a-j} - 1)`.
    have h_num : ∏ j ∈ range k, (q ^ (k + a) - q ^ j) =
        q ^ k.choose 2 * ∏ j ∈ range k, (q ^ (k + a - j) - 1) := by
      rw [Nat.choose_two_right, ← Finset.sum_range_id, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      refine prod_congr rfl fun j hj => ?_
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' (by simp at hj; omega)]
    -- Denominator: `∏_{m ≤ a} (q^m - 1) · ∏_{j<k} (q^{k+a-j} - 1)`.
    have h_den : ∏ m ∈ Ico 1 (k + a + 1), (q ^ m - 1) =
        (∏ m ∈ Ico 1 (a + 1), (q ^ m - 1)) * ∏ j ∈ range k, (q ^ (k + a - j) - 1) := by
      rw [← prod_Ico_consecutive _ (by omega : 1 ≤ a + 1) (by omega : a + 1 ≤ k + a + 1)]
      congr 1
      rw [prod_Ico_eq_prod_range, show k + a + 1 - (a + 1) = k by omega, ← prod_range_reflect]
      refine prod_congr rfl fun j hj => ?_
      simp at hj
      congr 2
      omega
    have h_tail : ∏ j ∈ range k, (q ^ (k + a - j) - 1) ≠ 0 :=
      prod_ne_zero_iff.2 fun j hj => hne _ (by simp at hj; omega)
    have h_poch : TauCeti.qPochhammer q q a ≠ 0 := by
      have h := prod_Ico_pow_sub_one q a
      intro h0
      rw [h0, mul_zero] at h
      exact (prod_ne_zero_iff.2 fun m hm => hne m (mem_Ico.1 hm).1) h
    rw [h_num, h_den, prod_Ico_pow_sub_one, pow_add]
    field_simp
    ring_nf
    simp [← pow_mul, pow_mul_comm]
  · -- The factor `j = L` of the numerator vanishes.
    rw [ite_eq_right_iff.mpr (fun h => absurd h hk), mul_zero]
    rw [prod_eq_zero (i := L) (by simp; omega) (sub_self _), zero_div]

/-- **The Jacobi–Trudi determinant of trivial characters, evaluated.** For a diagram `ν` with
shifted parts `ℓ`, `q = |k|` and `n = ∑ ℓ_i - ∑ c`:
`ψ_n(det [h_{ℓ_i - c}]) · H'_q(ν) · (-1)^{∑ ℓ_i} · ∏_c (-1)^c q^{c(c-1)/2} · sign(rev) = q^E`, where
`H'_q(ν) = ∏_□ (q^{h(□)} - 1)` and `E = ∑_{i<j} ℓ'_i`. -/
theorem specialize_det_jtMatrix_mul {k : Type*} [Field k] [Finite k] {N : ℕ} (ν : Fin N → ℕ)
    (hν : Antitone ν) :
    HallIdentity.specialize (∑ i, ell ν i - ∑ c : Fin N, (c : ℕ))
        (HallIdentity.jtMatrix (k := k) (ell ν)).det *
      hookProdWith (fun m => (Nat.card k : ℂ) ^ m - 1) ν *
      ((-1) ^ (∑ i, ell ν i) * ∏ c : Fin N, ((-1) ^ (c : ℕ) * (Nat.card k : ℂ) ^ (c : ℕ).choose 2)) *
      ((Equiv.Perm.sign (Fin.revPerm (n := N)) : ℤ) : ℂ) =
      (Nat.card k : ℂ) ^ (∑ i : Fin N, ∑ j ∈ Ioi i, ell ν i.rev) := by
  set q : ℂ := (Nat.card k : ℂ)
  have hq2 : (2 : ℝ) ≤ Nat.card k := by exact_mod_cast Finite.one_lt_card
  have hq : ∀ m : ℕ, 1 ≤ m → q ^ m ≠ 1 := by
    intro m hm h
    have h' : ((Nat.card k : ℝ) ^ m : ℝ) = 1 := by simp only [q] at h; exact_mod_cast h
    have : (1 : ℝ) < (Nat.card k : ℝ) ^ m := one_lt_pow₀ (by linarith) (by omega)
    linarith
  set R : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i c : Fin N =>
    if (c : ℕ) ≤ ell ν i then 1 / HallIdentity.qFact k (ell ν i - c) else 0
  rw [HallIdentity.specialize_det_jtMatrix]
  -- The `q`-Jacobi–Trudi matrix is `R` with reversed rows, scaled on rows and columns.
  have h_entries : qJacobiTrudi q ν = Matrix.of fun i c : Fin N =>
      (-1) ^ ell ν i.rev * (((-1) ^ (c : ℕ) * q ^ (c : ℕ).choose 2) * R.submatrix Fin.rev id i c) := by
    ext i c
    simp only [qJacobiTrudi, of_apply, submatrix_apply, id, R]
    rw [qJacobiTrudi_entry q hq]
    simp only [HallIdentity.qFact, one_div]
    ring
  have h_det : (qJacobiTrudi q ν).det = (∏ i : Fin N, (-1 : ℂ) ^ ell ν i.rev) *
      ((∏ c : Fin N, ((-1) ^ (c : ℕ) * q ^ (c : ℕ).choose 2)) *
        (((Equiv.Perm.sign (Fin.revPerm (n := N)) : ℤ) : ℂ) * R.det)) := by
    rw [h_entries, ← det_permute, ← det_mul_row, ← det_mul_column]
    rfl
  have h_signs : ∏ i : Fin N, (-1 : ℂ) ^ ell ν i.rev = (-1) ^ ∑ i, ell ν i := by
    rw [prod_pow_eq_pow_sum]
    congr 1
    exact Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)
  have h_jt := qHookProd_mul_det_qJacobiTrudi q hq ν hν
  rw [h_det, h_signs] at h_jt
  rw [← h_jt]
  ring

/-- **The sign of the reversal of `Fin N`** is `(-1)^{∑_c c} = (-1)^{N(N-1)/2}`: reversing the
rows of the Vandermonde matrix of `0, 1, …, N-1` reverses each of the `∑_c c` pairwise factors. -/
theorem sign_revPerm (N : ℕ) :
    ((Equiv.Perm.sign (Fin.revPerm (n := N)) : ℤ) : ℚ) = (-1) ^ (∑ c : Fin N, (c : ℕ)) := by
  set v : Fin N → ℚ := fun i => (i : ℚ)
  have hv : Function.Injective v := fun i j h => Fin.ext (by simpa [v] using h)
  have h_det_ne : (vandermonde v).det ≠ 0 := by
    rw [det_vandermonde_ne_zero_iff]; exact hv
  have h_perm : ((vandermonde v).submatrix Fin.revPerm id).det =
      ((Equiv.Perm.sign (Fin.revPerm (n := N)) : ℤ) : ℚ) * (vandermonde v).det := by
    rw [det_permute]
  -- The reversed Vandermonde determinant: the pairwise factors are reversed.
  have h_rev : ((vandermonde v).submatrix Fin.revPerm id).det =
      ∏ i : Fin N, ∏ j ∈ Ioi i, (v i - v j) := by
    have h_eq : (vandermonde v).submatrix Fin.revPerm id = vandermonde (v ∘ Fin.rev) := by
      ext i j; simp [vandermonde]
    rw [h_eq, det_vandermonde]
    rw [show ∏ i : Fin N, ∏ j ∈ Ioi i, ((v ∘ Fin.rev) j - (v ∘ Fin.rev) i) =
        ∏ i : Fin N, ∏ j : Fin N, (if i < j then v j.rev - v i.rev else 1) by
      refine prod_congr rfl fun i _ => ?_
      rw [← prod_filter]; congr 1; ext j; simp]
    rw [show ∏ i : Fin N, ∏ j ∈ Ioi i, (v i - v j) =
        ∏ i : Fin N, ∏ j : Fin N, (if i < j then v i - v j else 1) by
      refine prod_congr rfl fun i _ => ?_
      rw [← prod_filter]; congr 1; ext j; simp]
    rw [prod_comm]
    refine Fintype.prod_equiv Fin.revPerm _ _ (fun j => ?_)
    refine Fintype.prod_equiv Fin.revPerm _ _ (fun i => ?_)
    simp only [Fin.revPerm_apply, Fin.rev_lt_rev, Fin.rev_rev]
  have h_flip : ∏ i : Fin N, ∏ j ∈ Ioi i, (v i - v j) =
      (-1) ^ (∑ c : Fin N, (c : ℕ)) * (vandermonde v).det := by
    rw [det_vandermonde]
    have h_count : ∑ c : Fin N, (c : ℕ) = ∑ i : Fin N, #(Ioi i) := by
      rw [show ∑ c : Fin N, (c : ℕ) = ∑ i : Fin N, (i.rev : ℕ) from
        (Fintype.sum_equiv Fin.revPerm _ _ (fun x => by simp))]
      refine sum_congr rfl fun i _ => ?_
      rw [Fin.card_Ioi, Fin.val_rev]
      omega
    rw [h_count, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by ring
  rw [h_rev, h_flip] at h_perm
  exact (mul_right_cancel₀ h_det_ne h_perm).symm

/-- **The evaluation without the reversal sign.** `ψ_n(det [h_{ℓ_i - c}]) · H'_q(ν) · (-1)^{∑ ℓ_i} ·
q^{∑_c c(c-1)/2} = q^E`. -/
theorem specialize_det_jtMatrix_mul' {k : Type*} [Field k] [Finite k] {N : ℕ} (ν : Fin N → ℕ)
    (hν : Antitone ν) :
    HallIdentity.specialize (∑ i, ell ν i - ∑ c : Fin N, (c : ℕ))
        (HallIdentity.jtMatrix (k := k) (ell ν)).det *
      hookProdWith (fun m => (Nat.card k : ℂ) ^ m - 1) ν *
      ((-1) ^ (∑ i, ell ν i) * ∏ c : Fin N, (Nat.card k : ℂ) ^ (c : ℕ).choose 2) =
      (Nat.card k : ℂ) ^ (∑ i : Fin N, ∑ j ∈ Ioi i, ell ν i.rev) := by
  rw [← specialize_det_jtMatrix_mul ν hν]
  have h_sign : ((Equiv.Perm.sign (Fin.revPerm (n := N)) : ℤ) : ℂ) = (-1) ^ (∑ c : Fin N, (c : ℕ)) := by
    have h := sign_revPerm N
    have := congrArg (fun x : ℚ => (x : ℂ)) h
    push_cast at this
    exact this
  rw [h_sign]
  simp only [prod_mul_distrib, prod_pow_eq_pow_sum]
  have h_one : ((-1 : ℂ) ^ (∑ c : Fin N, (c : ℕ))) * (-1) ^ (∑ c : Fin N, (c : ℕ)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  generalize HallIdentity.specialize (k := k) _ _ = X
  generalize hookProdWith (fun m => (Nat.card k : ℂ) ^ m - 1) ν = Hq
  generalize ((-1 : ℂ) ^ (∑ c : Fin N, (c : ℕ))) = u at h_one ⊢
  linear_combination (-(X * Hq * ((-1) ^ (∑ i, ell ν i) *
    (Nat.card k : ℂ) ^ (∑ c : Fin N, (c : ℕ).choose 2)))) * h_one

end HookRH
