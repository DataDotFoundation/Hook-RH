/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.InfinitePlaces.Hooks
import HookRH.Rewrite.InfinitePlaces.Bridge
/-!
# Crude bounds for the hook product from its exact value

`H(ν) ≤ (ν_0 + N)^{|ν|}`: each hook length is at most `ν_0 + N` (`hook_le`), and there are `|ν|`
boxes. For the rows `rowLen κ N` of a weight with `κ h` columns of height `h`, the number of boxes is
`∑_h h κ_h` (`sum_rowLen`). These turn the exact value of a hook number into the crude bounds the
GRH formalisation uses (`HookRH/Rewrite/InfinitePlaces/FrameConstant.lean`).
-/

open Finset

namespace HookRH

variable {N : ℕ}

/-- Each hook length is at most `ν_0 + N`. -/
theorem hook_le (ν : Fin (N + 1) → ℕ) (hν : Antitone ν) (i : Fin (N + 1)) (c : ℕ) :
    hook ν i c ≤ ν 0 + (N + 1) := by
  have h1 : ν i ≤ ν 0 := hν (Fin.zero_le i)
  have h2 := tr_le ν c
  simp only [hook]
  omega

/-- `H(ν) ≤ (ν_0 + N)^{|ν|}`. -/
theorem hookProd_le_pow (ν : Fin (N + 1) → ℕ) (hν : Antitone ν) :
    hookProd ν ≤ (ν 0 + (N + 1)) ^ ∑ i, ν i := by
  rw [hookProd, ← prod_pow_eq_pow_sum]
  refine prod_le_prod' fun i _ => ?_
  calc ∏ c ∈ range (ν i), hook ν i c ≤ ∏ _c ∈ range (ν i), (ν 0 + (N + 1)) :=
        prod_le_prod' fun c _ => hook_le ν hν i c
    _ = (ν 0 + (N + 1)) ^ ν i := by simp

/-- The number of boxes of the weight with `κ h` columns of height `h` is `∑_{h<N} h κ_h`. -/
theorem sum_rowLen (κ : ℕ → ℕ) (N : ℕ) :
    ∑ i : Fin N, rowLen κ N i = ∑ h ∈ range N, h * κ h := by
  simp only [rowLen]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ h ∈ Ioo i N, κ h) N, sum_comm' (t' := range N)
    (s' := fun h => range h)]
  · refine sum_congr rfl fun h _ => ?_
    simp
  · intro i h
    simp only [mem_range, mem_Ioo]
    omega

/-- For a weight with at most `G` columns of each height and rank `M`,
`H(rowLen κ M) ≤ (M G + M)^{M (M G)}`. -/
theorem hookProd_rowLen_le (κ : ℕ → ℕ) (M G : ℕ) (hκ : ∀ h, κ h ≤ G) :
    hookProd (rowLen κ M) ≤ (M * G + M) ^ (M * (M * G)) := by
  rcases M with _ | N
  · simp [hookProd, Fin.prod_univ_zero]
  have h_top : rowLen κ (N + 1) 0 ≤ (N + 1) * G := by
    simp only [rowLen]
    calc ∑ h ∈ Ioo (0 : ℕ) (N + 1), κ h ≤ ∑ _h ∈ Ioo (0 : ℕ) (N + 1), G := sum_le_sum fun h _ => hκ h
      _ ≤ (N + 1) * G := by simp; exact Nat.mul_le_mul_right _ (by omega)
  have h_boxes : ∑ i, rowLen κ (N + 1) i ≤ (N + 1) * ((N + 1) * G) := by
    rw [sum_rowLen]
    calc ∑ h ∈ range (N + 1), h * κ h ≤ ∑ _h ∈ range (N + 1), (N + 1) * G :=
          sum_le_sum fun h hh => Nat.mul_le_mul (by simp at hh; omega) (hκ h)
      _ = (N + 1) * ((N + 1) * G) := by simp
  calc hookProd (rowLen κ (N + 1))
      ≤ (rowLen κ (N + 1) 0 + (N + 1)) ^ ∑ i, rowLen κ (N + 1) i :=
        hookProd_le_pow _ (rowLen_antitone κ (N + 1))
    _ ≤ ((N + 1) * G + (N + 1)) ^ ∑ i, rowLen κ (N + 1) i :=
        Nat.pow_le_pow_left (by omega) _
    _ ≤ ((N + 1) * G + (N + 1)) ^ ((N + 1) * ((N + 1) * G)) :=
        Nat.pow_le_pow_right (by positivity) h_boxes

end HookRH
