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

end HookRH.GreenDegree

end
