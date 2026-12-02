/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import New.Determinant.Chain.TriangleNorms
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block

/-!
# The order of the block triangular groups of the chain, explicitly

The index of the last level of the chain of lifts (`New.Data.exists_stdLevelIndex_lastLevel_eq`)
contains a power `N(Q)^k` of the norm of the modulus of the twist, which the formalization only
shows to exist. Its source is the order of the group of invertible block upper triangular matrices
with one diagonal block indexed by `N` and `j` blocks indexed by `T`
(`New.exists_card_parabolic_blockNumber_eq`):

  `#parabolic = #GL N R · (#GL T R)^j · #R^{k_j}`,   `k_j = |N| |T| j + |T|² j(j-1)/2`

(`card_parabolic_blockNumber`): `k_j` is the number of pairs of indices in strictly increasing blocks
(`card_increasingPairs`), the dimension of the unipotent radical.
-/

open New Finset Matrix

namespace HookRH.IndexExponent

variable {N T : Type}

/-- Adding the last block leaves each earlier block unchanged as a type. -/
def blockFiberCastSucc {j : ℕ} (k : Fin (j + 1)) :
    {a : BlockIndex N T (j + 1) // blockNumber (j + 1) a = k.castSucc} ≃
      {a : BlockIndex N T j // blockNumber j a = k} := by
  letI : IsEmpty {t : T // blockNumber (R := N) (j + 1) (Sum.inr t) = k.castSucc} :=
    ⟨fun t ↦ Fin.ne_of_lt k.castSucc_lt_last (by simpa [blockNumber] using t.property.symm)⟩
  exact (Equiv.subtypeSum.trans (Equiv.sumEmpty _ _)).trans
    (Equiv.subtypeEquivRight fun _ ↦ by simp [blockNumber])

/-- The last block is a copy of `T`. -/
def blockFiberLast (j : ℕ) :
    {a : BlockIndex N T (j + 1) // blockNumber (j + 1) a = Fin.last (j + 1)} ≃ T := by
  letI : IsEmpty {a : BlockIndex N T j //
      blockNumber (T := T) (j + 1) (Sum.inl a) = Fin.last (j + 1)} :=
    ⟨fun a ↦ by
      have ha := a.property
      simp [blockNumber] at ha⟩
  exact (Equiv.subtypeSum.trans (Equiv.emptySum _ _)).trans
    (Equiv.subtypeUnivEquiv fun _ ↦ by simp [blockNumber])

variable (N T) [Fintype N] [Fintype T] [DecidableEq T] [DecidableEq N]

/-- `|BlockIndex N T j| = |N| + j |T|`. -/
theorem card_blockIndex (j : ℕ) :
    Fintype.card (BlockIndex N T j) = Fintype.card N + j * Fintype.card T := by
  induction j with
  | zero => simp [BlockIndex]
  | succ j ih =>
    change Fintype.card (BlockIndex N T j ⊕ T) = _
    rw [Fintype.card_sum, ih]
    ring

/-- **The dimension of the unipotent radical.** The pairs of indices in strictly increasing blocks
number `|N| |T| j + |T|² j(j-1)/2`. -/
theorem card_increasingPairs (j : ℕ) :
    Fintype.card {p : BlockIndex N T j × BlockIndex N T j //
        blockNumber j p.1 < blockNumber j p.2} =
      Fintype.card N * Fintype.card T * j + Fintype.card T ^ 2 * j.choose 2 := by
  induction j with
  | zero =>
    rw [Fintype.card_eq_zero_iff.2 ⟨fun p ↦ by have h := p.2; simp [blockNumber] at h⟩]
    simp
  | succ j ih =>
    rw [Fintype.card_subtype, card_filter] at ih ⊢
    change ∑ p : (BlockIndex N T j ⊕ T) × (BlockIndex N T j ⊕ T), _ = _
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_sum_type]
    simp only [blockNumber, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, if_true, lt_self_iff_false, if_false,
      sum_const_zero, add_zero, Fin.not_lt.2 (Fin.le_last _)]
    rw [Fintype.sum_prod_type] at ih
    simp only at ih
    rw [sum_add_distrib, ih, sum_const, card_univ, card_blockIndex, smul_eq_mul,
      Nat.choose_succ_succ, Nat.choose_one_right]
    simp only [sum_const, card_univ, smul_eq_mul, mul_one]
    ring

/-- **The order of the parabolic subgroup, explicitly.**
`#parabolic (blockNumber j) = #GL N R · (#GL T R)^j · #R^{|N||T| j + |T|² j(j-1)/2}`. -/
theorem card_parabolic_blockNumber.{u} (j : ℕ) (R : Type u) [CommRing R] :
    Nat.card (parabolic (R := R) (blockNumber (R := N) (T := T) j)) =
      Nat.card (GL N R) * Nat.card (GL T R) ^ j *
        Nat.card R ^ (Fintype.card N * Fintype.card T * j + Fintype.card T ^ 2 * j.choose 2) := by
  have h_blocks : (∏ a : Fin (j + 1), Nat.card (GL {i : BlockIndex N T j // blockNumber j i = a} R)) =
      Nat.card (GL N R) * Nat.card (GL T R) ^ j := by
    induction j with
    | zero =>
      rw [Fin.prod_univ_one, pow_zero, mul_one]
      exact Nat.card_congr
        (GeneralLinearGroup.reindex (R := R) (Equiv.subtypeUnivEquiv fun _ ↦ rfl)).toEquiv
    | succ j ih =>
      rw [Fin.prod_univ_castSucc]
      have h_prev (k : Fin (j + 1)) :
          Nat.card (GL {a : BlockIndex N T (j + 1) // blockNumber (j + 1) a = k.castSucc} R) =
            Nat.card (GL {a : BlockIndex N T j // blockNumber j a = k} R) :=
        Nat.card_congr (GeneralLinearGroup.reindex (R := R) (blockFiberCastSucc k)).toEquiv
      have h_last :
          Nat.card (GL {a : BlockIndex N T (j + 1) // blockNumber (j + 1) a = Fin.last (j + 1)} R) =
            Nat.card (GL T R) :=
        Nat.card_congr (GeneralLinearGroup.reindex (R := R) (blockFiberLast (N := N) j)).toEquiv
      simp only [h_prev, h_last, ih, pow_succ, mul_assoc]
  have h_group : parabolic (R := R) (blockNumber (R := N) (T := T) j) =
      TauCeti.blockTriangularGroup R (blockNumber (R := N) (T := T) j) := by
    ext g
    exact TauCeti.mem_blockTriangularGroup_iff.symm
  rw [h_group, TauCeti.natCard_blockTriangularGroup, h_blocks, Nat.card_eq_fintype_card
    (α := {p : BlockIndex N T j × BlockIndex N T j // blockNumber j p.1 < blockNumber j p.2}),
    card_increasingPairs]

end HookRH.IndexExponent
