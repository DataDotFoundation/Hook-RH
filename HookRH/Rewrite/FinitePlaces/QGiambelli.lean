/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.InfinitePlaces.Giambelli
import HookRH.Rewrite.FinitePlaces.QHooks
import Mathlib.Tactic.LinearCombination

/-!
# The `q`-analogue of the Giambelli expression

The finite-place counterpart of `HookRH/Rewrite/InfinitePlaces/Giambelli.lean`. With the `q`-hook product
`H_q(ν) = ∏_□ (1 - q^{h(□)})` (`hookProdWith (fun m => 1 - q ^ m)`), the `q`-factorials
`(q;q)_n = ∏_{1 ≤ m ≤ n} (1 - q^m)` and the Frobenius coordinates `(s | t)` of rank `d`,

  `H_q(ν) · det [1 / ((q;q)_{s_i} (q;q)_{t_j} (1 - q^{1 + s_i + t_j}))]_{i,j<d} = q^E`,

with `E = ∑_{i<j} (s_j + t_j + 1)` (`qHookProd_mul_det_qGiambelli`), if no positive power of `q` is
`1`. The kernel `1 / (1 - q^{1+s_i+t_j})` is the multiplicative Cauchy kernel `1 / (1 - x_i y_j)` at
`x_i = q^{1+s_i}`, `y_j = q^{t_j}`.

The proof is that of the classical case: the weighted Durfee decomposition
(`HookRH.hookProdWith_eq_durfee`), the `q`-analogue of Frobenius's identity for the arm and leg
diagrams (`HookRH.hookProdWith_mul_prod`), and the multiplicative Cauchy determinant
`det [1 / (1 - x_i y_j)] · ∏ (1 - x_i y_j) = ∏_{i<j} (x_i - x_j)(y_i - y_j)` (`det_cauchyMul_mul`),
derived from the additive one.
-/

open Finset Matrix

namespace HookRH

variable {K : Type*} [Field K]

/-- The multiplicative Cauchy matrix `[1 / (1 - x_i y_j)]`. -/
def cauchyMul {n : ℕ} (x y : Fin n → K) : Matrix (Fin n) (Fin n) K := .of fun i j => (1 - x i * y j)⁻¹

/-- Each index appears in `n - 1` pairs: `∏_{i<j} a_i a_j = (∏_i a_i)^{n-1}`. -/
theorem prod_pairs_mul {n : ℕ} (a : Fin n → K) :
    ∏ i, ∏ j ∈ Ioi i, (a i * a j) = (∏ i, a i) ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_Ioi_zero]
    simp only [Fin.prod_Ioi_succ]
    rw [ih (fun i => a i.succ), Fin.prod_univ_succ, prod_mul_distrib, prod_const, card_univ,
      Fintype.card_fin]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]
      ring

/-- **The multiplicative Cauchy determinant.**
`det [1 / (1 - x_i y_j)] · ∏ (1 - x_i y_j) = ∏_{i<j} (x_i - x_j)(y_i - y_j)`. -/
theorem det_cauchyMul_mul {n : ℕ} (x y : Fin n → K) (hy : ∀ j, y j ≠ 0)
    (h : ∀ i j, 1 - x i * y j ≠ 0) :
    (cauchyMul x y).det * ∏ i, ∏ j, (1 - x i * y j) =
      ∏ i, ∏ j ∈ Ioi i, ((x i - x j) * (y i - y j)) := by
  rcases n with _ | m
  · simp
  -- `1 - x_i y_j = y_j (u_i + v_j)` with `u = -x`, `v = y⁻¹`.
  set u : Fin (m + 1) → K := fun i => -x i
  set v : Fin (m + 1) → K := fun j => (y j)⁻¹
  have h_fac (i j : Fin (m + 1)) : 1 - x i * y j = y j * (u i + v j) := by
    have := hy j
    simp only [u, v]
    field_simp
    ring
  have huv : ∀ i j, u i + v j ≠ 0 := fun i j h0 => h i j (by rw [h_fac, h0, mul_zero])
  set Y := ∏ j, y j
  have hY : Y ≠ 0 := prod_ne_zero_iff.2 fun j _ => hy j
  have h_scale : (cauchyMul x y).det = Y⁻¹ * (cauchy u v).det := by
    rw [show Y⁻¹ = ∏ j, (y j)⁻¹ by simp [Y, prod_inv_distrib], ← det_mul_row]
    congr 1
    ext i j
    simp only [cauchyMul, cauchy, of_apply, h_fac, mul_inv]
  have h_den : ∏ i, ∏ j, (1 - x i * y j) = Y ^ (m + 1) * ∏ i, ∏ j, (u i + v j) := by
    simp only [h_fac, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Y]
  have h_num : ∏ i, ∏ j ∈ Ioi i, ((u j - u i) * (v j - v i)) =
      (∏ i, ∏ j ∈ Ioi i, ((x i - x j) * (y i - y j))) * (Y ^ m)⁻¹ := by
    rw [← show ∏ i, ∏ j ∈ Ioi i, (y i * y j) = Y ^ m from prod_pairs_mul y, ← prod_inv_distrib,
      ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_inv_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    have := hy i
    have := hy j
    simp only [u, v]
    field_simp
    ring
  have h_add := det_cauchy_mul u v huv
  rw [h_scale, h_den]
  have h1 : Y⁻¹ * (cauchy u v).det * (Y ^ (m + 1) * ∏ i, ∏ j, (u i + v j)) =
      Y ^ m * ((cauchy u v).det * ∏ i, ∏ j, (u i + v j)) := by
    rw [pow_succ]
    field_simp
  rw [h1, h_add, h_num]
  field_simp

variable {d e : ℕ} {ν : Fin (d + e) → ℕ}

/-- `(q;q)_n = ∏_{1 ≤ m ≤ n} (1 - q^m)`. -/
def qFactorial (q : K) (n : ℕ) : K := ∏ m ∈ Ico 1 (n + 1), (1 - q ^ m)

/-- `q^a - q^b = -q^b (1 - q^{a-b})` for `b ≤ a`. -/
theorem pow_sub_pow_eq (q : K) {a b : ℕ} (hab : b ≤ a) :
    q ^ a - q ^ b = -(q ^ b * (1 - q ^ (a - b))) := by
  rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hab]
  ring

/-- **The `q`-Giambelli identity.** If `q ≠ 0` and no positive power of `q` is `1`, then with the
Frobenius coordinates `s`, `t` of rank `d`,
`H_q(ν) · det [1 / ((q;q)_{s_i} (q;q)_{t_j} (1 - q^{1 + s_i + t_j}))] = q^{∑_{i<j} (s_j + t_j + 1)}`,
where `H_q(ν) = ∏_□ (1 - q^{h(□)})`. -/
theorem qHookProd_mul_det_qGiambelli (q : K) (hq0 : q ≠ 0) (hq : ∀ m : ℕ, 1 ≤ m → q ^ m ≠ 1)
    (hν : Antitone ν) (hD : IsDurfee ν) :
    hookProdWith (fun m => 1 - q ^ m) ν * (Matrix.of fun i j : Fin d =>
      (qFactorial q (ell (armDiagram ν) i) * qFactorial q (ell (legDiagram ν) j) *
        (1 - q ^ (1 + ell (armDiagram ν) i + ell (legDiagram ν) j)))⁻¹).det =
      q ^ (∑ i : Fin d, ∑ j ∈ Ioi i, (ell (armDiagram ν) j + ell (legDiagram ν) j + 1)) := by
  set s : Fin d → ℕ := ell (armDiagram ν)
  set t : Fin d → ℕ := ell (legDiagram ν)
  set g : ℕ → K := fun m => 1 - q ^ m
  have hg (m : ℕ) (hm : 1 ≤ m) : g m ≠ 0 := sub_ne_zero.2 (hq m hm).symm
  set x : Fin d → K := fun i => q ^ (s i + 1)
  set y : Fin d → K := fun j => q ^ t j
  have hxy (i j : Fin d) : x i * y j = q ^ (1 + s i + t j) := by
    simp only [x, y, ← pow_add]; congr 1; ring
  have hy : ∀ j, y j ≠ 0 := fun j => pow_ne_zero _ hq0
  have h1xy : ∀ i j, 1 - x i * y j ≠ 0 := fun i j => by rw [hxy]; exact hg _ (by omega)
  have hqf (n : ℕ) : qFactorial q n ≠ 0 :=
    prod_ne_zero_iff.2 fun m hm => hg m (mem_Ico.1 hm).1
  -- The determinant is a scaled multiplicative Cauchy determinant.
  have h_det : (Matrix.of fun i j : Fin d =>
      (qFactorial q (s i) * qFactorial q (t j) * (1 - q ^ (1 + s i + t j)))⁻¹).det =
      (∏ i, (qFactorial q (s i))⁻¹) * ((∏ j, (qFactorial q (t j))⁻¹) * (cauchyMul x y).det) := by
    rw [← det_mul_row, ← det_mul_column]
    congr 1
    ext i j
    simp only [of_apply, cauchyMul, hxy, mul_inv]
    ring
  have h_cauchy := det_cauchyMul_mul x y hy h1xy
  -- The weighted Durfee decomposition.
  have h_hook : hookProdWith g ν = (∏ i : Fin d, ∏ j : Fin d, (1 - x i * y j)) *
      hookProdWith g (armDiagram ν) * hookProdWith g (legDiagram ν) := by
    rw [hookProdWith_eq_durfee g hν hD]
    congr 2
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    rw [hook_square hν hD, hxy]
    simp only [g, s, t]
    congr 2
    ring
  -- The `q`-Frobenius identities for the arm and the leg.
  have h_arm := hookProdWith_mul_prod g (armDiagram ν) (armDiagram_antitone hν)
  have h_leg := hookProdWith_mul_prod g (legDiagram ν) legDiagram_antitone
  -- The Cauchy product: `(x_i - x_j)(y_i - y_j) = q^{s_j + t_j + 1} g(s_i - s_j) g(t_i - t_j)`.
  have h_pairs : ∏ i, ∏ j ∈ Ioi i, ((x i - x j) * (y i - y j)) =
      q ^ (∑ i : Fin d, ∑ j ∈ Ioi i, (s j + t j + 1)) *
        ((∏ i, ∏ j ∈ Ioi i, g (s i - s j)) * ∏ i, ∏ j ∈ Ioi i, g (t i - t j)) := by
    rw [← prod_mul_distrib, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    have hs := ell_lt_ell (armDiagram ν) (armDiagram_antitone hν) (mem_Ioi.1 hj)
    have ht := ell_lt_ell (legDiagram ν) legDiagram_antitone (mem_Ioi.1 hj)
    simp only [x, y, g]
    rw [pow_sub_pow_eq q (Nat.succ_le_succ hs.le), pow_sub_pow_eq q ht.le]
    simp only [Nat.succ_sub_succ, s, t, Nat.succ_eq_add_one, pow_add, pow_one]
    ring
  have h_sq : ∏ i : Fin d, ∏ j : Fin d, (1 - x i * y j) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j _ => h1xy i j
  have h_cm : (cauchyMul x y).det = (∏ i, ∏ j ∈ Ioi i, ((x i - x j) * (y i - y j))) /
      ∏ i : Fin d, ∏ j : Fin d, (1 - x i * y j) := by
    rw [eq_div_iff h_sq, h_cauchy]
  have h_fs : ∏ i, qFactorial q (s i) ≠ 0 := prod_ne_zero_iff.2 fun i _ => hqf _
  have h_ft : ∏ i, qFactorial q (t i) ≠ 0 := prod_ne_zero_iff.2 fun i _ => hqf _
  change hookProdWith g ν * _ = _
  rw [h_det, h_hook, h_cm, h_pairs, prod_inv_distrib, prod_inv_distrib]
  have e_arm : hookProdWith g (armDiagram ν) * ∏ i, ∏ j ∈ Ioi i, g (s i - s j) =
      ∏ i, qFactorial q (s i) := h_arm
  have e_leg : hookProdWith g (legDiagram ν) * ∏ i, ∏ j ∈ Ioi i, g (t i - t j) =
      ∏ i, qFactorial q (t i) := h_leg
  field_simp
  rw [← e_arm, ← e_leg]
  ring

end HookRH
