/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.FinitePlaces.GreenDegree
import HookRH.Rewrite.FinitePlaces.HallJacobiTrudi
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# The label characters of the GRH proof under the specialisation

At the chosen finite places the GRH proof cuts out its good forms with the idempotents of Green's
characters `Ξ_c = New.labelChar T c` of `GL_r(𝔽_q)`, attached to labels `c` (monic squarefree
polynomials of degree `r` with nonzero constant term). These are class functions in the Hall algebra
`New.Hall k`, where `HookRH/Rewrite/FinitePlaces/HallIdentity.lean` defines the multiplicative specialisation
`ψ_r(f) = f(1_r) / (q;q)_r`. By the exact degree `Ξ_c(1) · q^{r(r-1)/2} · |T_c| = |GL_r(𝔽_q)|`
(`HookRH.GreenDegree.labelChar_one_mul_eq_card`) and `|GL_r(𝔽_q)| = q^{r(r-1)/2} (-1)^r (q;q)_r`
(`card_GL_eq`),

  `ψ_r(Ξ_c) · |T_c| = (-1)^r`,   that is   `ψ_r(Ξ_c) = (-1)^r ∏_{P | c} 1 / (q^{deg P} - 1)`

(`specialize_labelChar_mul_torusOrder`, `specialize_labelChar`). This is the form the specialisation
of a power-sum class takes: `ψ_d(p_d) = 1 / (1 - q^d)` (`HookRH/Rewrite/FinitePlaces/HallPowerSums.lean`), as for the
principal specialisation `p_d(1, q, q², …) = 1 / (1 - q^d)` of symmetric functions. So on the side
of numbers the label characters of the proof sit on the power-sum side of the Hall algebra, where
the Schur classes and hook numbers sit on the other (`HookRH/Rewrite/FinitePlaces/HallGiambelli.lean`).
-/

open Finset New New.Hall HookRH.HallIdentity

namespace HookRH.GreenDegree

variable {k : Type*} {r : ℕ} (K : Type*) [Field k] [Finite k] [Field K] [Algebra k K]
  {T : MulChar K ℂ} [IsFaithfulMulChar K T] {c : Polynomial k}

omit [Finite k] in
theorem natCard_ne_zero_complex [Finite k] : (Nat.card k : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.card_pos (α := k)).ne'

/-- `|GL_r(𝔽_q)| = q^{r(r-1)/2} ∏_{1 ≤ m ≤ r} (q^m - 1) = (∏_{i<r} q^i) · (-1)^r (q;q)_r`. -/
theorem card_GL_eq (r : ℕ) :
    (Nat.card (GL (Fin r) k) : ℂ) =
      (∏ i ∈ range r, (Nat.card k : ℂ) ^ i) * ((-1) ^ r * qFact k r) := by
  have := Fintype.ofFinite k
  rw [Matrix.card_GL_field, Fintype.card_eq_nat_card]
  have hq : 1 ≤ Nat.card k := Nat.card_pos
  have hcast : ((∏ i : Fin r, (Nat.card k ^ r - Nat.card k ^ (i : ℕ)) : ℕ) : ℂ) =
      ∏ i ∈ range r, ((Nat.card k : ℂ) ^ i * ((Nat.card k : ℂ) ^ (r - i) - 1)) := by
    rw [Nat.cast_prod,
      Fin.prod_univ_eq_prod_range (fun i => ((Nat.card k ^ r - Nat.card k ^ i : ℕ) : ℂ))]
    refine prod_congr rfl fun i hi => ?_
    simp only [mem_range] at hi
    rw [Nat.cast_sub (Nat.pow_le_pow_right hq hi.le)]
    push_cast
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hi.le]
  rw [hcast, prod_mul_distrib]
  congr 1
  rw [qFact, ← prod_Ico_pow_sub_one, prod_Ico_eq_prod_range, Nat.add_sub_cancel,
    ← prod_range_reflect]
  refine prod_congr rfl fun i hi => ?_
  simp only [mem_range] at hi
  congr 2
  omega

/-- **The label characters specialise to the inverse torus order.** For a label `c` of degree `r`,
`ψ_r(Ξ_c) · |T_c| = (-1)^r`: the finite-place counterpart of `ψ(s_ν) · H_q(ν) = q^{n(ν)}`. -/
theorem specialize_labelChar_mul_torusOrder (hc : IsLabel r c) :
    specialize r (labelChar T c) * torusOrder k c = (-1) ^ r := by
  have hc' : IsLabel (Fintype.card (Fin r)) c := by rwa [Fintype.card_fin]
  have h := labelChar_one_mul_eq_card K (n := Fin r) hc'
  rw [card_GL_eq] at h
  simp only [Fintype.card_fin] at h
  have h_eval : (labelChar T c).evalGL (n := Fin r) 1 = labelChar T c (idClass k r) := by
    simp [Hall.evalGL, idClass, Module.End.one_eq_id]
  rw [h_eval] at h
  have hP : ∏ i ∈ range r, (Nat.card k : ℂ) ^ i ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ natCard_ne_zero_complex
  have h2 : labelChar T c (idClass k r) * torusOrder k c = (-1) ^ r * qFact k r := by
    apply mul_left_cancel₀ hP
    linear_combination h
  rw [specialize, div_mul_eq_mul_div, div_eq_iff (qFact_ne_zero r), h2]

open scoped Classical in
/-- The torus order in `ℂ`: `|T_c| = ∏_{P | c} (q^{deg P} - 1)`. -/
theorem torusOrder_cast (c : Polynomial k) :
    (torusOrder k c : ℂ) = ((UniqueFactorizationMonoid.normalizedFactors c).map
      fun P => (Nat.card k : ℂ) ^ P.natDegree - 1).prod := by
  have hq : 1 ≤ Nat.card k := Nat.card_pos
  rw [torusOrder, Nat.cast_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun P _ => ?_
  simp only [Function.comp_apply]
  rw [Nat.cast_sub (Nat.one_le_pow _ _ hq)]
  push_cast
  ring

open scoped Classical in
/-- **The specialisation of a label character, factor by factor.**
`ψ_r(Ξ_c) = (-1)^r ∏_{P | c} 1 / (q^{deg P} - 1)`. -/
theorem specialize_labelChar (hc : IsLabel r c) :
    specialize r (labelChar T c) = (-1) ^ r *
      ((UniqueFactorizationMonoid.normalizedFactors c).map
        fun P => ((Nat.card k : ℂ) ^ P.natDegree - 1)⁻¹).prod := by
  have h := specialize_labelChar_mul_torusOrder K (T := T) hc
  have hτ : (torusOrder k c : ℂ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact (pow_ne_zero r (neg_ne_zero.2 one_ne_zero)) h.symm
  rw [Multiset.prod_map_inv, ← torusOrder_cast, ← div_eq_mul_inv, eq_div_iff hτ, h]

end HookRH.GreenDegree
