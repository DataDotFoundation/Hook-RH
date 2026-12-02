/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.FinitePlaces.HallGiambelliIdentity
import HookRH.Rewrite.FinitePlaces.LabelSpecialize
import Mathlib.GroupTheory.Perm.Fin

/-!
# Power-sum classes: from the label characters to the hook classes

The label characters `Ξ_c` that the GRH proof uses at the chosen places specialise like products of
power sums (`HookRH/Rewrite/FinitePlaces/LabelSpecialize.lean`); the hook numbers live with the Schur classes. This file
joins the two sides through the hooks, at the level of the specialisation `ψ`.

* **The hook signs.** The sign relating the hook class `s_{(a|b)}` to the entry `G(a + 1, b)` of
  `HookRH/Rewrite/FinitePlaces/GiambelliRing.lean` is `(-1)^b` (`hookSign_eq`): the column permutation of a hook
  is the inverse rotation of `{0, …, b}` (`frobeniusPerm_hookShape_zero`), so
  `s_{(a|b)} = (-1)^b G(a + 1, b)` (`hookChar_eq_neg_one_pow`).
* **Power-sum classes.** In the Hall algebra, `p_n = ∑_{a + b + 1 = n} (-1)^b s_{(a|b)}`
  (`powerSum`), the Murnaghan–Nakayama rule for one border strip, taken as the definition. Its
  specialisation is `ψ_n(p_n) = 1 / (1 - q^n)` (`specialize_powerSum`), by Cauchy's `q`-binomial
  theorem, as for `p_n(1, q, q², …)`.
* **The label characters through the hooks.** For a label `c` of degree `r` with irreducible factors
  `P`, `ψ_r(Ξ_c) = (-1)^{r + #P} ∏_P ψ(p_{deg P})` (`specialize_labelChar_eq_prod_powerSum`), and so
  `ψ_r(Ξ_c) = ±∏_P ∑_b (-1)^b ψ(s_{(deg P - 1 - b | b)})`: the identity coefficient of the good-form
  idempotents of the proof is a product of alternating sums of `q`-hook numbers of hooks.

That `Ξ_c` *is* `±∏_P p_{deg P}` as a class function (Green's characteristic map) is not formalised;
only the specialisations agree.
-/

open Finset Matrix New New.Hall HookRH.HallIdentity

namespace HookRH

/-! ## The hook signs -/

/-- `sign(rev) = (-1)^{∑_c c}` in `ℤˣ`. -/
theorem sign_revPerm_units (N : ℕ) :
    Equiv.Perm.sign (Fin.revPerm (n := N)) = (-1 : ℤˣ) ^ (∑ c : Fin N, (c : ℕ)) := by
  have h := sign_revPerm N
  ext
  rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  exact_mod_cast h

/-- The column permutation of the hook `(0 | b)`: `0 ↦ b` and `r + 1 ↦ r`. -/
theorem frobeniusPerm_hookShape_zero_val (b : ℕ) (x : Fin (1 + b)) :
    ((frobeniusPerm (hookShape_antitone 0 b) (hookShape_isDurfee 0 b) x : Fin (1 + b)) : ℕ) =
      if (x : ℕ) = 0 then b else x - 1 := by
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
  rcases y with j | r
  · have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    simp only [frobeniusPerm, Equiv.ofBijective_apply, frobeniusFun, finSumFinEquiv_apply_left,
      finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, Fin.val_castAdd]
    have := tr_hookShape 0 b
    simp only [Fin.val_zero, if_true, this]
    omega
  · simp only [frobeniusPerm, Equiv.ofBijective_apply, frobeniusFun, Equiv.symm_apply_apply,
      Sum.elim_inr, finSumFinEquiv_apply_right, Fin.val_natAdd, hookShape]
    simp

/-- The column permutation of a hook is the inverse rotation of `{0, …, b}`. -/
theorem frobeniusPerm_hookShape_zero (b : ℕ) :
    frobeniusPerm (hookShape_antitone 0 b) (hookShape_isDurfee 0 b) = (finRotate (1 + b)).symm := by
  refine Equiv.ext fun x => ?_
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · exact Fin.ext (by
      have h1 := (frobeniusPerm (hookShape_antitone 0 0) (hookShape_isDurfee 0 0) x).isLt
      have h2 := ((finRotate (1 + 0)).symm x).isLt
      omega)
  have h1 : ((1 : Fin (1 + b)) : ℕ) = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have h_eq : (frobeniusPerm (hookShape_antitone 0 b) (hookShape_isDurfee 0 b) x) =
      (finRotate (1 + b)).symm x := by
    rw [Equiv.eq_symm_apply, finRotate_apply, Fin.ext_iff, Fin.val_add,
      frobeniusPerm_hookShape_zero_val, h1]
    have := x.isLt
    split_ifs with hx
    · rw [hx, show b + 1 = 1 + b by omega, Nat.mod_self]
    · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt this]
  rw [h_eq]

/-- **The hook sign is `(-1)^b`.** -/
theorem hookSign_eq (b : ℕ) : hookSign b = (-1) ^ b := by
  rw [hookSign, sign_revPerm_units, frobeniusPerm_hookShape_zero, Equiv.Perm.sign_symm,
    sign_finRotate, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, Nat.add_sub_cancel_left]

variable {k : Type*} [Field k] [Finite k]

/-- `s_{(a|b)} = (-1)^b G(a + 1, b)`, with `G(a, k) = ∑_{m ≤ k} h_{a+m} ε_{k-m}`. -/
theorem hookChar_eq_neg_one_pow (a b : ℕ) :
    hookChar (k := k) a b = (-1) ^ b * giambelliEntry (triv (k := k)) (a + 1) b := by
  rw [hookChar_eq, hookSign_eq]
  push_cast
  rfl

/-! ## Power-sum classes -/

/-- The power-sum class `p_n = ∑_{a + b + 1 = n} (-1)^b s_{(a|b)}`. -/
noncomputable def powerSum (n : ℕ) : Hall k :=
  ∑ b ∈ range n, ((-1 : ℤ) ^ b) • hookChar (k := k) (n - 1 - b) b

/-- `(q;q)_n` in the two notations: `∏_{1 ≤ m ≤ n} (1 - q^m) = ∏_{i<n} (1 - q · q^i)`. -/
theorem qFactorial_eq_qPochhammer {K : Type*} [Field K] (q : K) (n : ℕ) :
    qFactorial q n = TauCeti.qPochhammer q q n := by
  rw [qFactorial, TauCeti.qPochhammer_def, prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  refine prod_congr rfl fun i _ => ?_
  rw [add_comm 1 i, pow_succ']

/-- `∑_{b ≤ m} (-1)^b q^{b(b+1)/2} / ((q;q)_b (q;q)_{m-b}) = 1`: Cauchy's `q`-binomial theorem at
`z = -q`. -/
theorem sum_qbinomial_neg {K : Type*} [Field K] (q : K) (hq : ∀ n : ℕ, 1 ≤ n → q ^ n ≠ 1)
    (m : ℕ) :
    ∑ b ∈ range (m + 1), (-1) ^ b * q ^ (b.choose 2 + b) /
      (qFactorial q b * qFactorial q (m - b)) = 1 := by
  have hf (n : ℕ) : qFactorial q n ≠ 0 :=
    prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 (hq j (mem_Ico.1 hj).1).symm
  have h := TauCeti.prod_one_add_pow_mul_eq_sum_gaussianBinomial q (-q) m
  have h_lhs : ∏ i ∈ range m, (1 + q ^ i * -q) = TauCeti.qPochhammer q q m := by
    rw [TauCeti.qPochhammer_def]
    refine prod_congr rfl fun i _ => ?_
    ring
  rw [h_lhs] at h
  have hm := hf m
  rw [qFactorial_eq_qPochhammer] at hm
  calc ∑ b ∈ range (m + 1), (-1) ^ b * q ^ (b.choose 2 + b) /
        (qFactorial q b * qFactorial q (m - b))
      = ∑ b ∈ range (m + 1), q ^ b.choose 2 * TauCeti.gaussianBinomial q m b * (-q) ^ b /
          TauCeti.qPochhammer q q m := by
        refine sum_congr rfl fun b hb => ?_
        have hbm : b ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hb)
        have h_binom := TauCeti.gaussianBinomial_mul_qPochhammer_mul_qPochhammer q hbm
        have hb0 := hf b
        have hmb := hf (m - b)
        rw [qFactorial_eq_qPochhammer] at hb0 hmb
        have hG : TauCeti.gaussianBinomial q m b ≠ 0 :=
          left_ne_zero_of_mul (left_ne_zero_of_mul (h_binom ▸ hm))
        rw [qFactorial_eq_qPochhammer, qFactorial_eq_qPochhammer, ← h_binom, pow_add,
          neg_pow q]
        field_simp
    _ = 1 := by rw [← sum_div, ← h, div_self hm]

/-- **The specialisation of the power-sum class.** `ψ_n(p_n) = 1 / (1 - q^n)` for `n ≥ 1`. -/
theorem specialize_powerSum {n : ℕ} (hn : 1 ≤ n) :
    specialize n (powerSum (k := k) n) = 1 / (1 - (Nat.card k : ℂ) ^ n) := by
  set q : ℂ := (Nat.card k : ℂ)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hg (j : ℕ) (hj : 1 ≤ j) : (1 : ℂ) - q ^ j ≠ 0 := sub_ne_zero.2 (card_pow_ne_one j hj).symm
  have hf (j : ℕ) : qFactorial q j ≠ 0 :=
    prod_ne_zero_iff.2 fun i hi => hg i (mem_Ico.1 hi).1
  rw [powerSum, specialize_sum]
  have h_term (b : ℕ) (hb : b ∈ range (m + 1)) :
      specialize (m + 1) (((-1 : ℤ) ^ b) • hookChar (k := k) (m + 1 - 1 - b) b) =
        (-1) ^ b * q ^ (b.choose 2 + b) / (qFactorial q b * qFactorial q (m - b)) /
          (1 - q ^ (m + 1)) := by
    have hbm : b ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hb)
    rw [specialize_zsmul, show m + 1 - 1 - b = m - b by omega]
    have h := specialize_hookChar (k := k) (m - b) b
    rw [show m - b + (b + 1) = m + 1 by omega, show 1 + (m - b) + b = m + 1 by omega] at h
    have h_exp : ∑ c : Fin (1 + b), (c : ℕ) = b.choose 2 + b := by
      rw [Fin.sum_univ_eq_sum_range (fun c => c), sum_range_id, ← Nat.choose_two_right,
        show 1 + b = b + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [h_exp] at h
    have hden : qFactorial q (m - b) * qFactorial q b * (1 - q ^ (m + 1)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hf _) (hf _)) (hg _ (by omega))
    rw [eq_div_iff hden |>.2 h]
    simp only [zsmul_eq_mul]
    push_cast
    field_simp
    rfl
  rw [sum_congr rfl h_term, ← sum_div, sum_qbinomial_neg q card_pow_ne_one m]

/-! ## The label characters through the power sums and the hooks -/

section Labels

variable {r : ℕ} (K : Type*) [Field K] [Algebra k K] {T : MulChar K ℂ} [IsFaithfulMulChar K T]
  {c : Polynomial k}

open scoped Classical in
/-- **The label characters specialise like products of power sums.** For a label `c` of degree `r`
with irreducible factors `P`, `ψ_r(Ξ_c) = (-1)^{r + #P} ∏_P ψ_{deg P}(p_{deg P})`. -/
theorem specialize_labelChar_eq_prod_powerSum (hc : IsLabel r c) :
    specialize r (labelChar T c) =
      (-1) ^ (r + Multiset.card (UniqueFactorizationMonoid.normalizedFactors c)) *
        ((UniqueFactorizationMonoid.normalizedFactors c).map
          fun P => specialize P.natDegree (powerSum (k := k) P.natDegree)).prod := by
  rw [GreenDegree.specialize_labelChar K hc]
  have h_fac : (UniqueFactorizationMonoid.normalizedFactors c).map
      (fun P => ((Nat.card k : ℂ) ^ P.natDegree - 1)⁻¹) =
      ((UniqueFactorizationMonoid.normalizedFactors c).map
        fun P => specialize P.natDegree (powerSum (k := k) P.natDegree)).map Neg.neg := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun P hP => ?_
    have hdeg := (UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP).natDegree_pos
    simp only [Function.comp_apply]
    have h1 : (1 : ℂ) - (Nat.card k : ℂ) ^ P.natDegree ≠ 0 :=
      sub_ne_zero.2 (card_pow_ne_one _ hdeg).symm
    have h2 : (Nat.card k : ℂ) ^ P.natDegree - 1 ≠ 0 := sub_ne_zero.2 (card_pow_ne_one _ hdeg)
    rw [specialize_powerSum hdeg]
    field_simp
    ring
  rw [h_fac, Multiset.prod_map_neg, Multiset.card_map, pow_add]
  ring

end Labels

end HookRH
