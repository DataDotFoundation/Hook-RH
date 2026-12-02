/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lib.LocalGL.Green.TauFunctions

/-!
# The exact degree of Green's characters attached to labels

At the chosen places of the GRH proof the good forms are cut out by the idempotents
`e_c = ∑_g (Ξ_c(1) / |G|) conj Ξ_c(g) g` of Green's characters `Ξ_c` of `G = GL_r(𝔽_q)` attached to
labels `c` (`New.labelIdem`). The normalising constant `Ξ_c(1) / |G|` is the finite-place counterpart
of `f^λ / |λ|! = 1 / H(λ)` at the infinite places, where the hook number is the frame constant of the
comparison operator. The GRH formalisation bounds it from below only
(`New.labelChar_degree_bounds`: "the exact degree is not stated here"), as it bounds the hook
number from above only.

Its proof computes the degree, though: pairing `Ξ_c` with the Möbius-weighted indicator of the
identity gives `Ξ_c(1) · ∏_{i<r} q^i · B = |G|`, where `B` is built factor by factor over the
irreducible factors `P` of `c`, each contributing `q^{deg P} - 1`. This file keeps `B` exact:
`B = |T_c| = ∏_{P | c} (q^{deg P} - 1)`, the order of the torus attached to `c`, so

  `Ξ_c(1) · q^{r(r-1)/2} · |T_c| = |GL_r(𝔽_q)|`   (`labelChar_one_mul_eq_card`),

the degree formula of Green and Deligne–Lusztig, `Ξ_c(1) = |G|_{p'} / |T_c|`. In the language of the
infinite places: `|G| / Ξ_c(1) = q^{r(r-1)/2} |T_c|` plays the part of the hook number.

The private lemmas of `Lib/LocalGL/Green/TauFunctions.lean` used for the bound are transcribed here
with the exact factor.
-/

open Module Matrix Finset Complex Fintype ComplexOrder LinearMap GeneralLinearGroup
open New New.Hall

noncomputable section

namespace HookRH.GreenDegree

variable {k n : Type*} {r : ℕ}
  (K : Type*) [Field k] [Finite k] [Field K] [Algebra k K]
  {T : MulChar K ℂ} [IsFaithfulMulChar K T] [Fintype n] {c : Polynomial k}

open scoped Classical in
/-- The order `|T_c(𝔽_q)| = ∏_{P | c} (q^{deg P} - 1)` of the torus attached to a label `c`: the
product over the monic irreducible factors `P` of `c`. -/
noncomputable def torusOrder (k : Type*) [Field k] [Finite k] (c : Polynomial k) : ℕ :=
  ((UniqueFactorizationMonoid.normalizedFactors c).map
    fun P => Nat.card k ^ P.natDegree - 1).prod

open scoped Classical in
theorem torusOrder_one : torusOrder k (1 : Polynomial k) = 1 := by
  simp [torusOrder]

open scoped Classical in
/-- Multiplying a label by a monic irreducible `P` multiplies the torus order by `q^{deg P} - 1`. -/
theorem torusOrder_mul {P c : Polynomial k} (hP : Irreducible P) (hm : P.Monic) (hc : c ≠ 0) :
    torusOrder k (P * c) = (Nat.card k ^ P.natDegree - 1) * torusOrder k c := by
  rw [torusOrder, UniqueFactorizationMonoid.normalizedFactors_mul hP.ne_zero hc,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hP, hm.normalize_eq_self]
  simp [torusOrder]

variable (k) in
/-- The power basis of `k` over itself with generator `1`. -/
private def powerBasisOne : PowerBasis k k := ⟨1, 1, .singleton (Fin 1) k, by simp⟩

variable (k) in
open Classical in
/-- The indicator function of the classes of identity maps, in every dimension. -/
private def identityIndicator : Hall k := fun c : SimClass k ↦ if ∀ x, c.out.2 x = x then 1 else 0

private lemma mulMoebius_greenCuspidal_one_mul (d : ℕ) [NeZero d] (η : K → ℂ) :
    (greenCuspidal k η).mulMoebius (simClassOf (1 : End k (Fin d → k))) * (Nat.card k ^ d - 1) =
      η 1 * Nat.card (End k (Fin d → k))ˣ := by
  have h := mulMoebius_greenCuspidal_lsmul (V := Fin d → k) (powerBasisOne k) η
  simp [minpoly.eq_X_sub_C'] at h
  simpa [powerBasisOne, Nat.card_fun, ← Nat.card_congr (generalLinearEquiv ..).toEquiv] using h

omit [IsFaithfulMulChar K T] in
private lemma rankInner_greenTau_mul_mulMoebius (P : Polynomial k) (hP : Irreducible P) (m : ℕ)
    (F : Hall k) :
    rankInner (P.natDegree + m) (greenTau T P * F) (identityIndicator k).mulMoebius *
        (Nat.card k ^ P.natDegree - 1 : ℕ) =
      (-1) ^ P.natDegree * rankInner m F (identityIndicator k).mulMoebius := by
  classical
  have h_deg_ne : NeZero P.natDegree := .of_pos hP.natDegree_pos
  have h_mulMu_one (η : K → ℂ) :
      (greenCuspidal k η).mulMoebius (simClassOf (1 : End k (Fin P.natDegree → k))) *
          (Nat.card k ^ P.natDegree - 1) =
        η 1 * Nat.card (End k (Fin P.natDegree → k))ˣ :=
    mulMoebius_greenCuspidal_one_mul K P.natDegree η
  rw [rankInner_mul_eq_rankInner_skew greenTau_eq_zero_of_dim_ne, ← star_inj]
  set one : SimClass k := simClassOf (1 : End k (Fin P.natDegree → k))
  set one_m : SimClass k := simClassOf (1 : End k (Fin m → k))
  have h_theta_one :
      greenCuspidal k (thetaChar T (Nat.card k ^ P.natDegree) (chosenRoot K P)) one *
          moebius one * ((Nat.card k : ℂ) ^ P.natDegree - 1) =
        Fintype.card (End k (Fin P.natDegree → k))ˣ := by
    simpa using h_mulMu_one (thetaChar T (Nat.card k ^ P.natDegree) (chosenRoot K P))
  simp [identityIndicator, skew, greenTau, field, ite_div, ite_and, forall_and,
    LinearMap.ext_iff (M := _ × _), rankInner, finMean, finsum_eq_sum_of_fintype,
    simClassOf_out_eq_one_iff]
  linear_combination (F one_m * moebius one_m) * h_theta_one

/-- **The pairing with the torus order.** For a label `c` of degree `r`, the pairing of `Ξ_c` with
the Möbius-weighted indicator of the identity, times the torus order `|T_c|`, is `(-1)^r`. -/
private lemma rankInner_labelChar_mul_torusOrder (hc : IsLabel r c) :
    rankInner r (labelChar T c) (identityIndicator k).mulMoebius * torusOrder k c = (-1) ^ r := by
  classical
  refine hc.induction_irreducible_mul K (p := fun r c => rankInner r (labelChar T c)
      (identityIndicator k).mulMoebius * torusOrder k c = (-1) ^ r) ?_
    fun P m c' _ξ hm hP _hP_coeff _hξ ih ↦ ?_
  · simp [torusOrder_one, identityIndicator, mulMoebius, moebius_eq_one_of_dim_eq_zero, rankInner,
      finMean, finsum_eq_sum_of_fintype, simClassOf_out_eq_one_iff, eq_iff_true_of_subsingleton]
  -- `c' ≠ 0`, or the pairing in `ih` would vanish.
  have hc' : c' ≠ 0 := by
    rintro rfl
    simp [labelChar, rankInner, finMean] at ih
    exact pow_ne_zero m (neg_ne_zero.2 one_ne_zero) ih.symm
  rw [torusOrder_mul hP hm hc', Nat.cast_mul, map_mul, labelChar_eq_greenTau T hP hm, ← mul_assoc,
    rankInner_greenTau_mul_mulMoebius K P hP, mul_assoc, ih, pow_add]

/-- **The exact degree of `Ξ_c`.** For a label `c` of degree `r = |n|` and `q = |k|`,
`Ξ_c(1) · ∏_{i<r} q^i · |T_c| = |GL_r(𝔽_q)|`, with `|T_c| = ∏_{P | c} (q^{deg P} - 1)`: the degree
formula `Ξ_c(1) = |G|_{p'} / |T_c|` of Green and Deligne–Lusztig. -/
theorem labelChar_one_mul_eq_card [DecidableEq n]
    (hc : IsLabel (Fintype.card n) c) :
    (labelChar T c).evalGL (n := n) 1 * (∏ i ∈ range (card n), (Nat.card k : ℂ) ^ i) *
        torusOrder k c = Nat.card (GL n k) := by
  classical
  have h_pair := rankInner_labelChar_mul_torusOrder K (T := T) hc
  have μ_one :
      moebius (simClassOf (1 : End k (n → k))) = ∏ i ∈ range (card n), -(Nat.card k : ℂ) ^ i := by
    simpa [powerBasisOne, Lagrange.eval_nodal] using
      moebius_simClassOf_lsmul (V := n → k) (powerBasisOne k)
  rw [← finrank_pi k, rankInner_eq_classInner_simClassOf, classInner, ← star_inj] at h_pair
  have h_value : labelChar T c (simClassOf (1 : End k (n → k))) *
      (∏ i ∈ range (card n), (Nat.card k : ℂ) ^ i) * torusOrder k c = Nat.card (GL n k) := by
    simpa [identityIndicator, μ_one, prod_neg, field, ↓← Nat.card_congr toLin.toEquiv, finMean,
      finsum_eq_sum_of_fintype, simClassOf_out_eq_one_iff, NeZero.ne] using h_pair
  simpa [evalGL, End.one_eq_id] using h_value

/-- The torus order of a label of degree `r` is at most `q^r`, and the label is nonzero. -/
theorem torusOrder_le_pow [IsAlgClosed K] (hc : IsLabel r c) :
    c ≠ 0 ∧ torusOrder k c ≤ Nat.card k ^ r := by
  refine hc.induction_irreducible_mul K (p := fun r c => c ≠ 0 ∧ torusOrder k c ≤ Nat.card k ^ r)
    ⟨one_ne_zero, by simp [torusOrder_one]⟩ fun P m c' _ξ hm hP _hP_coeff _hξ ⟨hc', ih⟩ ↦ ?_
  refine ⟨mul_ne_zero hP.ne_zero hc', ?_⟩
  rw [torusOrder_mul hP hm hc', pow_add]
  exact Nat.mul_le_mul (Nat.sub_le _ _) ih

/-- **GRH's degree bound from the exact degree.** The bound `New.labelChar_degree_bounds` used in
the GRH proof follows from the exact degree `labelChar_one_mul_eq_card` and `|T_c| ≤ q^r`:
`Ξ_c(1) ≥ 0`, and `Ξ_c(1) conj Ξ_c(1) / |G| ≥ (1 - r/q) / q^r`. -/
theorem labelChar_degree_bounds_of_exact [DecidableEq n] (hc : IsLabel (Fintype.card n) c) :
    let d := (labelChar T c).evalGL (n := n) 1
    0 ≤ d.re ∧
    ((1 - Fintype.card n / Nat.card k) / Nat.card k ^ Fintype.card n : ℝ) ≤
      d / Nat.card (GL n k) * star d := by
  classical
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have h_exact := labelChar_one_mul_eq_card K (T := T) hc
  obtain ⟨-, hB⟩ := torusOrder_le_pow K hc
  set B : ℕ := torusOrder k c
  have hB₀ : B ≠ 0 := by
    intro h0
    have h := h_exact
    rw [h0, Nat.cast_zero, mul_zero] at h
    exact (Nat.cast_ne_zero.2 Nat.card_pos.ne') h.symm
  let v : ℝ := Nat.card (GL n k) / B / ∏ i ∈ range (card n), (Nat.card k : ℝ) ^ i
  have value : (labelChar T c).evalGL (n := n) 1 = v := by
    have h_prod : (∏ i ∈ range (card n), (Nat.card k : ℂ) ^ i) ≠ 0 :=
      prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')
    have hB' : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hB₀
    simp only [v]
    push_cast
    rw [eq_div_iff h_prod, eq_div_iff hB', ← h_exact]
  suffices h : 0 ≤ v ∧
      (1 - card n / Nat.card k : ℝ) / Nat.card k ^ card n ≤ v / Nat.card (GL n k) * v by
    simp only [value, star_def, conj_ofReal]
    exact_mod_cast h
  rify at hq hB hB₀
  refine ⟨by positivity, ?_⟩
  have h_prod := sub_mul_pow_mul_prod_le_mul_prod hq (card n)
  unfold v
  grw [hB, hB]
  simpa [card_GL_eq_prod, field, prod_mul_distrib] using h_prod

end HookRH.GreenDegree

end
