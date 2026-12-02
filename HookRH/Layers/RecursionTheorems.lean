/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Layers.Recursion
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-!
# The two recursions agree, and the recursion on hooks is symmetric

For a partition given by its rows `l` (positive, weakly decreasing), we prove in general what
`HookRH.Recursion` checks on examples:

* `boxesFrob_eq_sum`: the number of boxes computed from the Frobenius coordinates, `∑ (aᵢ + bᵢ + 1)`,
  is the sum of the rows, so the recursion on hooks and the recursion on rows agree;
* `frobenius_conj`: the Frobenius coordinates of the transposed partition `conj l` are those of `l`
  with arms and legs exchanged. The recursion on hooks is symmetric with respect to the diagonal by
  construction: transposition commutes with peeling the outer hook (`inner_conj`).
-/

namespace HookRH.Recursion

open List

/-- The diagram inside the outer hook: the rows below the first, shortened by one. -/
def inner : List ℕ → List ℕ
  | [] => []
  | _ :: rest => (rest.map (· - 1)).filter (· > 0)

/-- The transposed partition: the column lengths. -/
def conj (l : List ℕ) : List ℕ := (range (l.headD 0)).map fun c => l.countP (fun x => c < x)

/-- A partition: positive parts, weakly decreasing. -/
def IsPart (l : List ℕ) : Prop := l.Pairwise (· ≥ ·) ∧ ∀ x ∈ l, 0 < x

theorem frobenius_cons {a : ℕ} (ha : 0 < a) (rest : List ℕ) :
    frobenius (a :: rest) = (a - 1, (rest.filter (· > 0)).length) :: frobenius (inner (a :: rest)) := by
  rw [frobenius]
  split_ifs with h
  · omega
  · rfl

theorem length_inner_lt {a : ℕ} (rest : List ℕ) : (inner (a :: rest)).length < (a :: rest).length := by
  simp only [inner, length_cons]
  exact Nat.lt_succ_of_le ((length_filter_le _ _).trans (by simp))

theorem isPart_inner {l : List ℕ} (hl : IsPart l) : IsPart (inner l) := by
  rcases l with _ | ⟨a, rest⟩
  · exact ⟨Pairwise.nil, by simp [inner]⟩
  · refine ⟨?_, fun x hx => by simp [inner] at hx; omega⟩
    have h1 : rest.Pairwise (· ≥ ·) := (pairwise_cons.1 hl.1).2
    exact ((pairwise_map.2 (h1.imp fun h => Nat.sub_le_sub_right h 1))).filter _

theorem filter_pos_length {rest : List ℕ} (h : ∀ x ∈ rest, 0 < x) :
    (rest.filter (· > 0)).length = rest.length := by
  rw [filter_eq_self.2 (by simpa using h)]

theorem sum_map_pred {rest : List ℕ} (h : ∀ x ∈ rest, 0 < x) :
    (rest.map (· - 1)).sum + rest.length = rest.sum := by
  induction rest with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have := ih fun y hy => h y (by simp [hy])
    simp only [map_cons, sum_cons, length_cons]
    omega

theorem sum_filter_pos (k : List ℕ) : (k.filter (· > 0)).sum = k.sum := by
  induction k with
  | nil => simp
  | cons x xs ih => by_cases hx : x > 0 <;> simp [hx, ih]; omega

/-- **The two recursions agree.** -/
theorem boxesFrob_eq_sum : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → boxesFrob l = l.sum
  | [], _ => by simp [boxesFrob, frobenius]
  | a :: rest, h => by
    have ha : 0 < a := h a (by simp)
    have hrest : ∀ x ∈ rest, 0 < x := fun x hx => h x (by simp [hx])
    have hin : ∀ x ∈ inner (a :: rest), 0 < x := fun x hx => by simp [inner] at hx; omega
    have ih := boxesFrob_eq_sum (inner (a :: rest)) hin
    simp only [boxesFrob] at ih ⊢
    rw [frobenius_cons ha, map_cons, sum_cons, ih, filter_pos_length hrest, inner, sum_filter_pos,
      sum_cons]
    have := sum_map_pred hrest
    omega
termination_by l => l.length
decreasing_by exact length_inner_lt rest

/-! ### Transposition -/

theorem range_filter_lt {n h : ℕ} (hh : h ≤ n) : (range n).filter (fun c => decide (c < h)) = range h := by
  induction n with
  | zero => simp at hh; simp [hh]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hh with rfl | hlt
    · rw [filter_eq_self.2 (by simp)]
    · rw [range_succ, filter_append, ih (by omega)]
      simp [show ¬ n < h by omega]

theorem filter_pos_range_map {n h : ℕ} (g : ℕ → ℕ) (hh : h ≤ n) (hg : ∀ c, 0 < g c ↔ c < h) :
    ((range n).map g).filter (· > 0) = (range h).map g := by
  rw [filter_map, ← range_filter_lt hh]
  congr 1
  exact filter_congr fun c _ => by simp [hg c]

theorem countP_inner (a : ℕ) (rest : List ℕ) (c : ℕ) :
    (inner (a :: rest)).countP (fun y => c < y) = rest.countP (fun x => c + 1 < x) := by
  simp only [inner, countP_filter, countP_map]
  exact countP_congr fun x _ => by simp; omega

theorem headD_inner {a : ℕ} {rest : List ℕ} (hl : IsPart (a :: rest)) :
    (inner (a :: rest)).headD 0 = rest.headD 1 - 1 := by
  rcases rest with _ | ⟨b, rs⟩
  · rfl
  · have hrs : ∀ x ∈ rs, x ≤ b := fun x hx =>
      (pairwise_cons.1 (pairwise_cons.1 hl.1).2).1 x hx
    by_cases hb : b - 1 > 0
    · simp [inner, hb]
    · have : (rs.map (· - 1)).filter (· > 0) = [] := by
        rw [filter_eq_nil_iff]; intro y hy; simp at hy ⊢; obtain ⟨x, hx, rfl⟩ := hy
        have := hrs x hx; omega
      simp [inner, hb, this]; omega

theorem countP_succ_pos_iff {a : ℕ} {rest : List ℕ} (hl : IsPart (a :: rest)) (c : ℕ) :
    0 < rest.countP (fun x => c + 1 < x) ↔ c < rest.headD 1 - 1 := by
  rw [List.countP_pos_iff]
  rcases rest with _ | ⟨b, rs⟩
  · simp
  · have hrs : ∀ x ∈ rs, x ≤ b := fun x hx =>
      (pairwise_cons.1 (pairwise_cons.1 hl.1).2).1 x hx
    constructor
    · rintro ⟨x, hx, hcx⟩
      simp at hx hcx ⊢
      rcases hx with rfl | hx
      · omega
      · have := hrs x hx; omega
    · intro h; exact ⟨b, by simp, by simp at h ⊢; omega⟩

theorem conj_inner {a : ℕ} {rest : List ℕ} (hl : IsPart (a :: rest)) :
    conj (inner (a :: rest)) = (range (rest.headD 1 - 1)).map fun c => rest.countP (fun x => c + 1 < x) := by
  simp only [conj, headD_inner hl]
  exact map_congr_left fun c _ => countP_inner a rest c

theorem conj_cons {a : ℕ} {rest : List ℕ} (hl : IsPart (a :: rest)) :
    conj (a :: rest) = (rest.length + 1) ::
      (range (a - 1)).map fun c => 1 + rest.countP (fun x => c + 1 < x) := by
  have ha : 0 < a := hl.2 a (by simp)
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  simp only [conj, headD_cons, range_succ_eq_map, map_cons, map_map, Nat.add_sub_cancel]
  congr 1
  · rw [countP_cons, countP_eq_length.2 (fun x hx => by simpa using hl.2 x (by simp [hx]))]
    simp
  · refine map_congr_left fun c hc => ?_
    simp at hc
    simp [countP_cons, hc]; omega

/-- **The recursion on hooks is symmetric.** Transposing a partition exchanges its arms and legs. -/
theorem frobenius_conj : ∀ l : List ℕ, IsPart l → frobenius (conj l) = (frobenius l).map Prod.swap
  | [], _ => by simp [conj, frobenius]
  | a :: rest, hl => by
    have ha : 0 < a := hl.2 a (by simp)
    have hrest : ∀ x ∈ rest, 0 < x := fun x hx => hl.2 x (by simp [hx])
    have hb : rest.headD 1 - 1 ≤ a - 1 := by
      rcases rest with _ | ⟨b, rs⟩
      · simp
      · have := (pairwise_cons.1 hl.1).1 b (by simp); simp; omega
    have ih := frobenius_conj (inner (a :: rest)) (isPart_inner hl)
    rw [conj_cons hl, frobenius_cons (by omega), frobenius_cons ha, map_cons]
    simp only [Prod.swap_prod_mk, filter_pos_length hrest, Nat.add_sub_cancel]
    congr 1
    · congr 1
      rw [filter_eq_self.2 (by simp), length_map, length_range]
    · rw [← ih, conj_inner hl]
      congr 1
      simp only [inner, map_map]
      have : ((fun x => x - 1) ∘ fun c => 1 + rest.countP (fun x => c + 1 < x)) =
          fun c => rest.countP (fun x => c + 1 < x) := by funext c; simp
      rw [this]
      exact filter_pos_range_map _ hb (countP_succ_pos_iff hl)
termination_by l => l.length
decreasing_by exact length_inner_lt rest

end HookRH.Recursion
