/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.InfinitePlaces.Hooks
/-!
# Bounds by the Durfee rank and the first arm and leg

For a partition `ν` (rows `ν 0 ≥ ν 1 ≥ …`) let

* `d = durfee ν` be its Durfee rank (Frobenius rank), the number of rows `i` with `i < ν_i`, the
  side of the largest square in the diagram;
* `ℓ = len ν = tr ν 0` be its number of nonzero rows.

In Frobenius coordinates `ν = (a_1 … a_d | b_1 … b_d)` the first arm is `a_1 = ν_0 − 1` and the first
leg is `b_1 = ℓ − 1`. Then:

* every hook length is at most the corner hook `a_1 + b_1 + 1 = ν_0 + ℓ − 1` (`hook_le_corner`);
* the diagram is covered by the `d` first rows and the `d` first columns, so
  `|ν| ≤ d (ν_0 + ℓ − d) = d (a_1 + b_1 + 2 − d)` (`sum_le_durfee`);
* hence `H(ν) ≤ (a_1 + b_1 + 1)^{d (a_1 + b_1 + 2 − d)}` (`hookProd_le_durfee`).

The bound on `|ν|` is attained by the fat hooks `(ν_0^d, d^{ℓ−d})`. It never exceeds `ℓ ν_0`, the
bound by the number of rows and the longest row (`durfee_mul_le_len_mul`), and is much smaller
when the diagram has both many rows and many columns but a small Durfee square.

These are the crude counterparts of the exact Durfee decomposition
`H(ν) = ∏_{i,c<d} (s_i + t_c + 1) · H(μ) · H(ρ)` of `HookRH.Tableaux.Durfee` (`hookProd_eq_durfee`).
-/

open Finset

namespace HookRH

variable {N : ℕ}

/-- The Durfee rank: the number of rows `i` with `i < ν_i`. -/
def durfee (ν : Fin N → ℕ) : ℕ := #{i : Fin N | (i : ℕ) < ν i}

/-- The number of nonzero rows. -/
def len (ν : Fin N → ℕ) : ℕ := tr ν 0

/-- A row with `ν_i ≤ i` has at most `d` boxes: all rows `j < ν_i` have `j < ν_i ≤ ν_j`. -/
theorem le_durfee_of_le {ν : Fin N → ℕ} (hν : Antitone ν) {i : Fin N} (hi : ν i ≤ i) :
    ν i ≤ durfee ν := by
  have hlt : ν i < N := lt_of_le_of_lt hi i.isLt
  calc ν i = #(Iio (⟨ν i, hlt⟩ : Fin N)) := by simp
    _ ≤ durfee ν := card_le_card fun j hj => by
        simp only [mem_Iio, Fin.lt_def] at hj
        simp only [mem_filter, mem_univ, true_and]
        have : ν i ≤ ν j := hν (show j ≤ i from Fin.le_def.2 (by omega))
        omega

theorem durfee_le_len (ν : Fin N → ℕ) : durfee ν ≤ len ν := by
  unfold durfee len tr
  exact card_le_card fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    omega

theorem durfee_le_zero {ν : Fin (N + 1) → ℕ} (hν : Antitone ν) : durfee ν ≤ ν 0 := by
  calc durfee ν ≤ #(Iio (ν 0)) := by
        rw [durfee]
        refine card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => ?_) (fun a _ b _ h => Fin.ext h)
        simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hi
        simp only [coe_Iio, Set.mem_Iio]
        exact lt_of_lt_of_le hi (hν (Fin.zero_le _))
    _ = ν 0 := by simp

/-- **Every hook is at most the corner hook** `a_1 + b_1 + 1 = ν_0 + ℓ − 1`. -/
theorem hook_le_corner {ν : Fin (N + 1) → ℕ} (hν : Antitone ν) (i : Fin (N + 1)) {c : ℕ}
    (hc : c < ν i) : hook ν i c ≤ ν 0 + len ν - 1 := by
  have h1 : ν i ≤ ν 0 := hν (Fin.zero_le i)
  have h2 : tr ν c ≤ tr ν 0 := tr_antitone ν (Nat.zero_le c)
  simp only [hook, len]
  omega

/-- **The size by the Durfee rank.** `|ν| ≤ d (ν_0 + ℓ − d)`: the rows `i < d` have at most `ν_0`
boxes each, and the other nonzero rows, `ℓ − d` of them, at most `d` each. -/
theorem sum_le_durfee {ν : Fin (N + 1) → ℕ} (hν : Antitone ν) :
    ∑ i, ν i ≤ durfee ν * (ν 0 + len ν - durfee ν) := by
  classical
  set S : Finset (Fin (N + 1)) := {i | (i : ℕ) < ν i} with hS
  set Z : Finset (Fin (N + 1)) := {i | 0 < ν i} with hZ
  have hd : durfee ν = #S := rfl
  have hl : len ν = #Z := by simp [len, tr, hZ]
  have hSZ : S ⊆ Z := fun i hi => by
    simp only [hS, hZ, mem_filter, mem_univ, true_and] at hi ⊢; omega
  -- the nonzero rows outside the Durfee square
  have h_out : #(Z.filter fun i : Fin (N + 1) => ¬ (i : ℕ) < ν i) = len ν - durfee ν := by
    have := card_filter_add_card_filter_not (s := Z) (fun i : Fin (N + 1) => (i : ℕ) < ν i)
    have hZS : Z.filter (fun i : Fin (N + 1) => (i : ℕ) < ν i) = S := by
      ext i; simp only [hS, hZ, mem_filter, mem_univ, true_and]; constructor
      · exact fun h => h.2
      · exact fun h => ⟨by omega, h⟩
    rw [hZS] at this
    omega
  rw [← sum_filter_add_sum_filter_not univ (fun i : Fin (N + 1) => (i : ℕ) < ν i)]
  have hA : ∑ i ∈ univ.filter (fun i : Fin (N + 1) => (i : ℕ) < ν i), ν i ≤ durfee ν * ν 0 := by
    calc _ ≤ ∑ _i ∈ S, ν 0 := sum_le_sum fun i _ => hν (Fin.zero_le i)
      _ = durfee ν * ν 0 := by simp [hd]
  have hB : ∑ i ∈ univ.filter (fun i : Fin (N + 1) => ¬ (i : ℕ) < ν i), ν i ≤
      durfee ν * (len ν - durfee ν) := by
    rw [← sum_filter_add_sum_filter_not _ (fun i : Fin (N + 1) => 0 < ν i)]
    have hzero : ∑ i ∈ (univ.filter fun i : Fin (N + 1) => ¬ (i : ℕ) < ν i).filter
        (fun i => ¬ 0 < ν i), ν i = 0 := sum_eq_zero fun i hi => by
      simp only [mem_filter] at hi; omega
    rw [hzero, add_zero]
    have hset : (univ.filter fun i : Fin (N + 1) => ¬ (i : ℕ) < ν i).filter (fun i => 0 < ν i) =
        Z.filter fun i : Fin (N + 1) => ¬ (i : ℕ) < ν i := by
      ext i; simp only [hZ, mem_filter, mem_univ, true_and]; tauto
    rw [hset]
    calc _ ≤ ∑ _i ∈ Z.filter (fun i : Fin (N + 1) => ¬ (i : ℕ) < ν i), durfee ν := sum_le_sum fun i hi => by
          simp only [mem_filter] at hi
          exact le_durfee_of_le hν (by omega)
      _ = durfee ν * (len ν - durfee ν) := by rw [sum_const, h_out, smul_eq_mul, mul_comm]
  have hdl := durfee_le_len ν
  calc _ ≤ durfee ν * ν 0 + durfee ν * (len ν - durfee ν) := add_le_add hA hB
    _ = durfee ν * (ν 0 + len ν - durfee ν) := by
        rw [← mul_add]; congr 1; omega

/-- The Durfee bound is never worse than rows times longest row: `d (ν_0 + ℓ − d) ≤ ℓ ν_0`. -/
theorem durfee_mul_le_len_mul {ν : Fin (N + 1) → ℕ} (hν : Antitone ν) :
    durfee ν * (ν 0 + len ν - durfee ν) ≤ len ν * ν 0 := by
  have h1 := durfee_le_len ν
  have h2 := durfee_le_zero hν
  obtain ⟨e, he⟩ : ∃ e, len ν = durfee ν + e := ⟨len ν - durfee ν, by omega⟩
  rw [he, show ν 0 + (durfee ν + e) - durfee ν = ν 0 + e by omega]
  rw [Nat.mul_add, Nat.add_mul]
  exact Nat.add_le_add_left ((Nat.mul_le_mul_right e h2).trans (Nat.mul_comm _ _).le) _

/-- **The hook product by the Durfee rank and the first arm and leg.**
`H(ν) ≤ (a_1 + b_1 + 1)^{d (a_1 + b_1 + 2 − d)}`, with `a_1 + 1 = ν_0`, `b_1 + 1 = ℓ`. -/
theorem hookProd_le_durfee {ν : Fin (N + 1) → ℕ} (hν : Antitone ν) :
    hookProd ν ≤ (ν 0 + len ν - 1) ^ (durfee ν * (ν 0 + len ν - durfee ν)) := by
  have h_pow : hookProd ν ≤ (ν 0 + len ν - 1) ^ ∑ i, ν i := by
    rw [hookProd, ← prod_pow_eq_pow_sum]
    refine prod_le_prod fun i _ => ?_
    calc ∏ c ∈ range (ν i), hook ν i c ≤ ∏ _c ∈ range (ν i), (ν 0 + len ν - 1) :=
          prod_le_prod fun c hc => hook_le_corner hν i (mem_range.1 hc)
      _ = _ := by simp
  rcases Nat.eq_zero_or_pos (∑ i, ν i) with h0 | hpos
  · rw [h0, pow_zero] at h_pow
    have hν0 : ν 0 = 0 := (sum_eq_zero_iff.1 h0) 0 (mem_univ _)
    have hd : durfee ν = 0 := by have := durfee_le_zero hν; omega
    rw [hd, zero_mul, pow_zero]
    exact h_pow
  · have h_base : 1 ≤ ν 0 + len ν - 1 := by
      obtain ⟨i, -, hi⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => 0) (g := ν)
        (by simpa using hpos)
      have h1 : ν i ≤ ν 0 := hν (Fin.zero_le i)
      have h2 : 1 ≤ len ν := by
        simp only [len, tr]
        exact card_pos.2 ⟨i, by simp; omega⟩
      omega
    exact h_pow.trans (Nat.pow_le_pow_right h_base (sum_le_durfee hν))

end HookRH
