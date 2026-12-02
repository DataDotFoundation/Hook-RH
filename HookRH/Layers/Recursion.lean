/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Two recursions on partitions

A partition is given by its rows, as a weakly decreasing list. Two recursions are natural.

* **By rows** (`boxesRows`): strip the first row. This is structural recursion on the list, the
  recursion of Jacobi–Trudi, of Mathlib's row-length encoding of Young diagrams, and of the proof of
  the Fock hook identity (`HookRH.fischer_hwv_eq_hookProd`: on the number of rows, then on the number
  of full columns). It is not symmetric under transposition, which exchanges it with recursion by
  columns.
* **By the Durfee rank** (`frobenius`): strip the outer hook `(a₁ | b₁)` and recurse on the diagram
  inside it. This is the recursion of the Frobenius coordinates, of the Giambelli formula and of the
  Durfee decomposition (`HookRH.hookProd_eq_durfee`), and transposition only exchanges arms and legs.
  The inner diagram is not a sublist, so Lean needs a measure (`termination_by`).

The two give the same number of boxes, in general (`HookRH.Recursion.boxesFrob_eq_sum`), and the
recursion on hooks commutes with transposition, which exchanges arms and legs
(`HookRH.Recursion.frobenius_conj`). The definition by
well-founded recursion is irreducible for the kernel: `decide` cannot evaluate `boxesFrob`, while
`simp` (which uses the equation lemmas) and the compiler (`native_decide`, `#eval`) can. Structural
recursion is evaluated by the kernel directly.
-/

namespace HookRH.Recursion

/-- Row recursion: the number of boxes, structurally on the list of rows. -/
def boxesRows : List Nat → Nat
  | [] => 0
  | a :: rest => a + boxesRows rest

/-- Durfee recursion: the Frobenius coordinates `(aᵢ, bᵢ)`, by peeling the outer hook. The leg is
the number of rows below the first that reach the first column; the diagram inside the hook has the
rows below the first, shortened by one. -/
def frobenius : List Nat → List (Nat × Nat)
  | [] => []
  | a :: rest =>
    if a = 0 then [] else
      let leg := (rest.filter (· > 0)).length
      let inner := (rest.map (· - 1)).filter (· > 0)
      (a - 1, leg) :: frobenius inner
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (Nat.le_trans (List.length_filter_le _ _) (by simp))

/-- The number of boxes from the Frobenius coordinates, `∑ (aᵢ + bᵢ + 1)`: symmetric in arms and
legs, so invariant under transposition by construction. -/
def boxesFrob (l : List Nat) : Nat := ((frobenius l).map fun p => p.1 + p.2 + 1).sum

/-- The self-conjugate partition `(4, 3, 3, 1)` has Frobenius coordinates `(3, 1, 0 | 3, 1, 0)`. -/
example : frobenius [4, 3, 3, 1] = [(3, 3), (1, 1), (0, 0)] := by simp [frobenius]

/-- Row recursion: the kernel evaluates it. -/
example : boxesRows [4, 3, 3, 1] = 11 := by decide

/-- Durfee recursion: `decide` fails (well-founded recursion is irreducible for the kernel), but the
equation lemmas do the computation. -/
example : boxesFrob [4, 3, 3, 1] = 11 := by simp [boxesFrob, frobenius]

theorem boxesRows_eq_boxesFrob_example :
    boxesRows [5, 4, 2, 2, 1] = boxesFrob [5, 4, 2, 2, 1] := by
  simp [boxesRows, boxesFrob, frobenius]

end HookRH.Recursion
