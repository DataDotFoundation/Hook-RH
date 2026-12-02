/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.InfinitePlaces.Bridge
import HookRH.Appendix.DirectionPlaces
import New.OneLift.HeckeValues.CharacterLift

/-!
# One-row diagrams: the hook numbers inside the archimedean local term

The archimedean local term of the direction amount is `∑_τ jetSize(κ_τ)`
(`HookRH.DirectionPlaces.localDirection`), with `jetSize j = log j! + j log (M / Ω)` the size of a
derivative of order `j` (`New.Data.jetSize`). In the GRH proof the factorial comes from the squared
norm of a lift from `U(1)`, whose weight has one row of length `j` at each place: its hook number
is `∏_τ (rowLength τ)!` (`New.LValueData.hookNumber_eq_prod_factorial`, proved there through
`hookNumber_one_row`).

That is the one-row case of the Fock hook identity of this repository: a one-row diagram `(L)` has
hook product `L!`.

* `hookProd_oneRow`: the hook product of `(L, 0, …, 0)` is `L!`;
* `rowLen_oneRow`: the weight with `L` columns of height `1` has rows `(L, 0, …, 0)`;
* `hookNumber_oneRow`: `New.hookNumber` of such weights is `∏_τ (L τ)!`, from
  `HookRH.hookNumber_eq_prod_hookProd`;
* `jetSize_eq_log_hookProd`: `jetSize j = log H((j)) + j log (M / Ω)`, so the archimedean local
  term of the direction amount is a sum over the places of logarithms of hook products plus a
  linear term (`localDirection_none_eq`).
-/

open Finset Real New

namespace HookRH

/-- The one-row diagram `(L, 0, …, 0)` with `N + 1` rows. -/
def oneRow (N L : ℕ) : Fin (N + 1) → ℕ := fun i => if i = 0 then L else 0

theorem oneRow_antitone (N L : ℕ) : Antitone (oneRow N L) := by
  intro i j hij
  by_cases hj : j = 0
  · have hi : i = 0 := le_antisymm (hj ▸ hij) (Fin.zero_le _)
    simp [oneRow, hi, hj]
  · simp [oneRow, hj]

theorem tr_oneRow {N L c : ℕ} (hc : c < L) : tr (oneRow N L) c = 1 := by
  have h_ge : 1 ≤ tr (oneRow N L) c := by
    simpa using le_tr_of_lt (oneRow_antitone N L) (i := 0) (by simpa [oneRow] using hc)
  rcases N with _ | N
  · exact le_antisymm (tr_le _ c) h_ge
  · have h_le : tr (oneRow (N + 1) L) c ≤ 1 := by
      simpa using tr_le_of_le (oneRow_antitone (N + 1) L) (j := 1) (by simp [oneRow])
    exact le_antisymm h_le h_ge

/-- **One row.** The hook product of the one-row diagram `(L)` is `L!`: the hook lengths of its
boxes are `L, L - 1, …, 1`. -/
theorem hookProd_oneRow (N L : ℕ) : hookProd (oneRow N L) = L.factorial := by
  unfold hookProd
  rw [Fin.prod_univ_succ]
  have h_rest : ∏ i : Fin N, ∏ c ∈ range (oneRow N L i.succ), hook (oneRow N L) i.succ c = 1 := by
    refine prod_eq_one fun i _ => ?_
    simp [oneRow, Fin.succ_ne_zero]
  rw [h_rest, mul_one]
  have h_hook (c : ℕ) (hc : c ∈ range (oneRow N L 0)) : hook (oneRow N L) 0 c = L - c := by
    have hc' : c < L := by simpa [oneRow] using hc
    simp only [hook, tr_oneRow hc', oneRow, ↓reduceIte, Fin.val_zero]
    omega
  rw [prod_congr rfl h_hook]
  simp only [oneRow, ↓reduceIte]
  rw [← prod_range_reflect, ← Finset.prod_range_add_one_eq_factorial]
  refine prod_congr rfl fun c hc => ?_
  have := mem_range.1 hc
  omega

/-- The weight with `L` columns of height `1` and nothing else, in rank `N + 2`, has rows
`(L, 0, …, 0)`. -/
theorem rowLen_oneRow (N L : ℕ) :
    rowLen (fun j => if j = 1 then L else 0) (N + 2) = oneRow (N + 1) L := by
  funext i
  unfold rowLen oneRow
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte]
    rw [sum_eq_single 1]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; simp at h
  · simp only [hi, ↓reduceIte]
    refine sum_eq_zero fun h hh => ?_
    have : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
    simp only [mem_Ioo] at hh
    simp only [show h ≠ 1 by omega, ↓reduceIte]

/-- **The one-row case of the Fock hook identity.** If at every place the weight has `L τ` columns
of height `1` and nothing else, in rank at least `2`, its hook number is `∏_τ (L τ)!`. -/
theorem hookNumber_oneRow {Φ : Type} [Fintype Φ] [DecidableEq Φ] (L N : Φ → ℕ)
    (hN : ∀ τ, 2 ≤ N τ) :
    New.hookNumber (fun τ j => if j = 1 then L τ else 0) N = ∏ τ, ((L τ).factorial : ℤ) := by
  rw [hookNumber_eq_prod_hookProd]
  refine prod_congr rfl fun τ _ => ?_
  obtain ⟨M, hM⟩ : ∃ M, N τ = M + 2 := ⟨N τ - 2, by have := hN τ; omega⟩
  rw [hM, rowLen_oneRow, hookProd_oneRow]

variable {P : Parameters} (D : Data P)

/-- **The size of a derivative is the logarithm of a hook product plus a linear term**:
`jetSize j = log H((j)) + j log (M / Ω)`. -/
theorem jetSize_eq_log_hookProd (N j : ℕ) :
    D.jetSize j = log (hookProd (oneRow N j)) + j * log (D.M / P.bigOmega D.towerExp) := by
  rw [hookProd_oneRow]
  rfl

/-- **The archimedean local term of the direction amount, through hook products**:
`localDirection ∞ = ∑_τ (log H((κ_τ)) + κ_τ log (M / Ω))`. -/
theorem localDirection_none_eq (N : ℕ) :
    DirectionPlaces.localDirection D none =
      ∑ τ : D.Φ, (log (hookProd (oneRow N (D.weight τ))) +
        D.weight τ * log (D.M / P.bigOmega D.towerExp)) := by
  simp only [DirectionPlaces.localDirection, jetSize_eq_log_hookProd D N]

/-- **GRH's one-row hook number, from the Fock hook identity.** For data `X` of a lift from `U(1)`,
the hook number of the weight of `X.descentPair` is `∏_τ (rowLength τ)!`: the statement of
`New.LValueData.hookNumber_eq_prod_factorial`, here as the one-row case of
`HookRH.hookNumber_eq_prod_hookProd`. -/
theorem hookNumber_descentPair_eq_prod_factorial {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] (X : LValueData E n) :
    New.hookNumber X.descentPair.columnCount (rankAt fun _ ↦ n) =
      ∏ τ : NumberField.InfinitePlace E, ((X.rowLength τ).factorial : ℤ) := by
  have h_weight : X.descentPair.columnCount =
      fun τ j => if j = 1 then X.rowLength τ else 0 := by
    funext τ j
    simp [DescentPair.columnCount, mixedWeight, Pi.single_apply]
  rw [h_weight]
  exact hookNumber_oneRow _ _ fun _ => X.one_lt_card

end HookRH
