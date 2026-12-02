/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.Skeleton.ExactTriangle
import HookRH.Rewrite.Skeleton.ExactExponent
import New.Determinant.Chain.NormOfChain

/-!
# The exponent `e` of the chain determinant

`New.Data.exists_div_chainDeterminant_one_eq` writes `Z(ϑ)/Z(1)` with a factor `(Nm Q)^{e d / 2}`
for some integer `e`. Following the exponents through the triangle of lifts
(`HookRH.ExactTriangle`), the exchange constants (`HookRH.ExactExchange`) and the index of the last
level (`HookRH.ExactExponent`), the same proofs give

  `e = 2 t² m(m-1)/2 - 2 (r t m + t² m(m-1)/2) = -2 r t m`   (`eChain`),

with `r` the rank of `Y₀`, `t` the rank step of the tower and `m` the number of lifts
(`div_chainDeterminant_one_eq`).
-/

open TauCeti.ArrowTriangle Finset LinearMap Module
open New New.Data

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3

noncomputable section

namespace HookRH.ExactE

variable {P : Parameters} (D : Data P)

/-- The exponent of the norm of the modulus in the chain determinant: `-2 r t m`. -/
def eChain : ℤ := -(2 * (Fintype.card D.RowIndex * D.t * D.m : ℕ) : ℤ)

/-- The squared norm of the weighted chain of lifts. The triangle of lifts is a triangular array of
spaces of forms, with theta lifts `triangleLift` from position `(i, n)` to position `(i, n + 1)`;
the flag `false` picks one of the two triangles, the one whose characters are twisted by powers of
`ϑ`. The chain of its first `m` lifts from `Y₀`, each times its weight `triangleGLCard`
(`TauCeti.ArrowTriangle.weightedChain`), is taken on the target forms. Its Gram form is `κ ϑ`
times a ratio of group orders, divided by the `m`-th power of the number of matrices modulo
`D.twistModulus ϑ 1` indexed by `D.Y 1 × D.RowIndex`, times the form of `New.Data.rallisProduct`.
Here `triangleGLCard false ϑ n` is the order of the general linear group in the `n`-th place of the
triangle over the residue ring of its modulus, and `D.twistModulus ϑ 1` is the product of the chosen
places and the places of the twist. The statement `HasAbsUpToNormPower κ f` says
`‖κ ϑ‖² = C (normQ ϑ)^k (f ϑ)²` with `C` and `k` independent of `ϑ`; here `f` is the product over
`1 ≤ i < j ≤ m` of `quotientRatio i j`, the ratios of Hecke values of the quotient of the `j`-th and
`i`-th lift characters at `ϑ ^ (j - i)`. -/
lemma exists_inner_weightedChain_eq :
    ∃ κ : D.MFoldTwist → ℂ,
      HasNormPow D ((2 * (D.t ^ 2 * D.m.choose 2) : ℕ) : ℤ) κ
        (∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j) ∧
      ∀ (ϑ : D.MFoldTwist) (x y : D.targetForms),
        let u := weightedChain (fun ϑ n ↦ (D.triangleGLCard false ϑ n : ℝ))
          (D.triangleLift false) ϑ 0 D.m
        inner ℂ (u x.val.val) (u y.val.val) =
          κ ϑ * (triangleGLCard false ϑ 0 * triangleGLCard false ϑ 1 ^ D.m /
            triangleGLCard false ϑ D.m) /
            Fintype.card (D.Y 1 × D.RowIndex → (D.twistModulus ϑ 1).ResidueRing) ^ D.m *
            inner ℂ x (D.rallisProduct ϑ y) := by
  -- By Rallis' formula the Gram form of the first lift in place `i` of the triangle, times
  -- `triangleGLCard false ϑ 0`, is a constant `C i` times the Gram form of the series
  -- `rallisFactor ϑ i` divided by `matrixCard ϑ`. The triangle multiplies these Gram forms.
  let matrixCard (ϑ : D.MFoldTwist) : ℂ := Fintype.card
    (D.Y 1 × D.RowIndex → (D.twistModulus ϑ 1).ResidueRing)
  let rallisFactor (ϑ : D.MFoldTwist) (i : ℕ) : End ℂ D.targetForms :=
    D.rallisOnGood (D.spaceY 0) (ϑ.pow (i + 1)) (i + 1)
  choose! C _ hC_sum using D.exists_hasSum_inner_triangleFirstLift false
  have h_first (i : ℕ) (hi : i < D.m) (ϑ : D.MFoldTwist) (x : D.principalForms (D.spaceY 0))
      (y : D.targetForms) :
      triangleGLCard false ϑ 0 *
          inner ℂ (D.triangleLift false ϑ i 0 (D.triangleNegEquiv false i x.val))
            (D.triangleLift false ϑ i 0 (D.triangleNegEquiv false i y.val.val)) =
        C i * inner ℂ x (((matrixCard ϑ)⁻¹ • rallisFactor ϑ i) y).val := by
    have h_series := D.hasSum_inner_rallisOperator (ϑ.pow (i + 1)) (i + 1) (D.spaceY 0) x y.val
    rw [(hC_sum i hi ϑ y.val x.val).unique
        ((h_series.div_const (matrixCard ϑ)).mul_left (C i)),
      div_eq_inv_mul, ← inner_smul_right]
    rfl
  obtain ⟨d, h_triangle, h_moduli⟩ := HookRH.ExactTriangle.exists_isTriangle D false
  obtain ⟨κ, hκ, h_inner⟩ := HookRH.ExactTriangle.exists_inner_weightedChain_eq h_triangle
    (s := fun y : D.targetForms ↦ y.val) (h_moduli rfl)
    (fun ϑ i ↦ (matrixCard ϑ)⁻¹ • rallisFactor ϑ i) (fun i ↦ HasNormPow.const (C i))
      (by simpa only [RCLike.ofReal_natCast] using! h_first) D.m 0 (zero_add D.m)
  refine ⟨κ, hκ, fun ϑ x y ↦ ?_⟩
  have h_prod : ((List.range' 0 D.m).map fun i ↦ (matrixCard ϑ)⁻¹ • rallisFactor ϑ i).prod =
      (matrixCard ϑ)⁻¹ ^ D.m • D.rallisProduct ϑ := by
    simpa [rallisProduct, rallisFactor, Function.comp_def, ← List.range_eq_range'] using
      (List.smul_prod ((List.range D.m).map (rallisFactor ϑ)) (matrixCard ϑ)⁻¹).symm
  rw [div_eq_mul_inv _ (matrixCard ϑ ^ D.m), mul_assoc _ (matrixCard ϑ ^ D.m)⁻¹, ← inv_pow,
    ← inner_smul_right, ← LinearMap.smul_apply, ← h_prod]
  simpa using! h_inner ϑ x.val y


/-- The Gram form of the chain. For an `m`-fold twist `ϑ` let `Θ = D.Θ ϑ` be the chain of lifts from
forms on `Y₀` to forms on `Y_m`, restricted to the target forms. There are numbers `c ϑ`, a real `C`
(possibly `0`) and an integer `k` such that for all `ϑ`
* `‖c ϑ‖ ^ 2 = C (Nm Q) ^ k (∏_{1 ≤ i < j ≤ m} quotientRatio i j ϑ) ^ 2` (`HasAbsUpToNormPower`),
* `⟪Θ x, Θ y⟫ = c ϑ * c_Q ^ m * ⟪x, R y⟫` for all target forms `x` and `y`.

Here `Q` is the set of places of `ϑ` and `Nm Q = ϑ.normQ` the product of their norms `q_w`. The
operator `R = D.rallisProduct ϑ` is the product over `1 ≤ j ≤ m` of the series of Rallis' formula
for the `j`-th lift at `ϑ ^ j`. The number `c_Q = (D.descentPair ϑ 1).twistFactor` is
`(Nm Q) ^ (r t) ∏_{w ∈ Q} ∏_{t < i ≤ t + r} (1 - q_w ^ (-i))`, and `quotientRatio i j ϑ` is the
product of the ratios of Hecke values of the quotient of the `j`-th and `i`-th lift characters at
`ϑ ^ (j - i)`. -/
theorem exists_inner_chain_eq :
    ∃ c : D.MFoldTwist → ℂ,
      HasNormPow D (eChain D) c (∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j) ∧
      ∀ (ϑ : D.MFoldTwist) (x y : D.targetForms), inner ℂ (D.Θ ϑ x) (D.Θ ϑ y) =
        c ϑ * (D.descentPair ϑ 1).twistFactor ^ D.m * inner ℂ x (D.rallisProduct ϑ y) := by
  obtain ⟨κ, hκ, h_weighted⟩ := exists_inner_weightedChain_eq D
  -- The index of the last level is `γ * N ^ l * gramFactor ^ m * N_m / (N_0 * N_1 ^ m)`, with `N`
  -- the norm of the modulus and `N_n` the orders `triangleGLCard`.
  obtain ⟨γ, h_index⟩ := HookRH.ExactExponent.exists_stdLevelIndex_lastLevel_eq_explicit D
  set l : ℤ := -((Fintype.card D.RowIndex * D.t * D.m + D.t ^ 2 * D.m.choose 2 : ℕ) : ℤ) with hl
  simp only [Fintype.card_eq_nat_card] at h_index
  -- The constant is `κ * indexFactor`; as `indexFactor` is a fixed number times a power of the norm
  -- of the modulus, `HasAbsUpToNormPower indexFactor 1` holds.
  let indexConst : ℂ :=
    Fintype.card (WeylIndex (D.Y D.m) D.columnsY) * γ * (D.descentPair .one 1).chosenFactor ^ D.m
  let indexFactor (ϑ : D.MFoldTwist) : ℂ :=
    indexConst * Nat.card (D.twistModulus ϑ 0).ResidueRing ^ l
  have h_index_factor : HasNormPow D (l * 2) indexFactor 1 :=
    HasNormPow.of_norm_sq_eq_mul_card_zpow 0 (‖indexConst‖ ^ 2) (l * 2) fun ϑ ↦ by
      simp [indexFactor, mul_pow, zpow_mul]
  refine ⟨κ * indexFactor, ?_, fun ϑ x y ↦ ?_⟩
  · have h := hκ.mul h_index_factor
    simp only [mul_one] at h
    refine h.congr_exp ?_
    rw [hl, eChain]
    have h2 : 2 * D.m.choose 2 = D.m * (D.m - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self D.m).two_dvd
    push_cast [h2]
    ring
  let matrixCard : ℂ := Fintype.card (D.Y 1 × D.RowIndex → (D.twistModulus ϑ 1).ResidueRing)
  -- On the target the inner product is the index times a dimension times the Petersson product.
  have h_chain : inner ℂ (D.Θ ϑ x) (D.Θ ϑ y) =
      stdLevelIndex (lastLevel ϑ.toTameChar) * Fintype.card (WeylIndex (D.Y D.m) D.columnsY) *
        (κ ϑ * (triangleGLCard false ϑ 0 * triangleGLCard false ϑ 1 ^ D.m /
          triangleGLCard false ϑ D.m) / matrixCard ^ D.m * inner ℂ x (D.rallisProduct ϑ y)) := by
    rw [← h_weighted ϑ x y]
    exact D.inner_lowerChainAtLevel ϑ x.val y.val
  -- The chosen places and the ranks do not depend on `ϑ`.
  have h_factor : (D.descentPair ϑ 1).gramFactor / matrixCard =
      (D.descentPair .one 1).chosenFactor * (D.descentPair ϑ 1).twistFactor :=
    (D.descentPair ϑ 1).gramFactor_div_card
  -- The orders `triangleGLCard` cancel.
  rw [h_chain, h_index, (div_eq_iff (NeZero.out : matrixCard ≠ 0)).1 h_factor]
  simp [indexFactor, matrixCard, mul_pow, field]


/-- **Norm of the chain.** For an `m`-fold twist `ϑ` let `Θ = D.Θ ϑ` be the chain of lifts from
forms on `Y₀` to forms on `Y_m`, restricted to the target forms. There are a constant `C > 0`, an
integer `e` and numbers `c ϑ` such that for all `ϑ`
* `‖c ϑ‖ = C (Nm Q) ^ (e / 2) ∏_{1 ≤ i < j ≤ m} quotientRatio i j ϑ`, and
* `Θ* Θ = c ϑ * c_Q ^ m * R`.

Here `Q` is the set of places of `ϑ` and `Nm Q = ϑ.normQ` the product of their norms `q_w`. The
operator `R = D.rallisProduct ϑ` is the product over `1 ≤ j ≤ m` of the series of Rallis' formula
for the `j`-th lift at `ϑ ^ j`. The number `c_Q = (D.descentPair ϑ 1).twistFactor` is
`(Nm Q) ^ (r t) ∏_{w ∈ Q} ∏_{t < i ≤ t + r} (1 - q_w ^ (-i))`, and `quotientRatio i j ϑ` is the
product of the ratios of Hecke values of the quotient of the `j`-th and `i`-th lift characters at
`ϑ ^ (j - i)`. -/
theorem exists_adjoint_chain_comp_eq_smul_rallisProduct (D : Data P) :
    ∃ (C : ℝ) (c : D.MFoldTwist → ℂ),
      0 < C ∧
      (∀ ϑ : D.MFoldTwist, ‖c ϑ‖ = C * ((ϑ.normQ : ℝ) ^ (eChain D / 2 : ℝ) *
        ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ)) ∧
      ∀ ϑ : D.MFoldTwist, (D.Θ ϑ).adjoint ∘ₗ D.Θ ϑ =
        (c ϑ * (D.descentPair ϑ 1).twistFactor ^ D.m) • D.rallisProduct ϑ := by
  -- The Gram form of the chain gives the operator identity. If `c 1 ≠ 0`, divide by `c 1` to get
  -- the modulus of `c`; if `c 1 = 0`, the target forms are zero and any factor serves.
  obtain ⟨c, h_modulus, h_gram⟩ := exists_inner_chain_eq D
  let ratio (ϑ : D.MFoldTwist) : ℝ := ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ
  by_cases hc_one : c 1 = 0
  · have h_injective : Function.Injective (D.Θ 1) :=
      (D.lowerChainAtLevel_injective 1).comp D.targetForms.injective_subtype
    have h_forms_zero (y : D.targetForms) : y = 0 := by
      have h_inner : inner ℂ (D.Θ 1 y) (D.Θ 1 y) = 0 := by
        rw [h_gram, hc_one, zero_mul, zero_mul]
      have h_image : D.Θ 1 y = 0 := inner_self_eq_zero.1 h_inner
      exact (map_eq_zero_iff (D.Θ 1) h_injective).1 h_image
    have h_end (S : End ℂ D.targetForms) : S = 0 := LinearMap.ext fun y ↦ h_forms_zero (S y)
    have h_norm (ϑ : D.MFoldTwist) :
        ‖((((ϑ.normQ : ℝ) ^ (eChain D / 2 : ℝ) * ratio ϑ : ℝ)) : ℂ)‖ =
          1 * ((ϑ.normQ : ℝ) ^ (eChain D / 2 : ℝ) * ratio ϑ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity)
        (D.prod_quotientRatio_nonneg ϑ)), one_mul]
    refine ⟨1, fun ϑ ↦ (((ϑ.normQ : ℝ) ^ (eChain D / 2 : ℝ) * ratio ϑ : ℝ) : ℂ), one_pos, h_norm,
      fun ϑ ↦ ?_⟩
    rw [h_end ((D.Θ ϑ).adjoint ∘ₗ D.Θ ϑ), h_end (D.rallisProduct ϑ), smul_zero]
  · have h_div (ϑ : D.MFoldTwist) :
        ‖c ϑ / c 1‖ = (ϑ.normQ : ℝ) ^ (eChain D / 2 : ℝ) * ratio ϑ :=
      (h_modulus.norm_div_eq (by simp [D.prod_quotientRatio_one])
        (fun ϑ ↦ by simpa only [Finset.prod_apply] using D.prod_quotientRatio_nonneg ϑ) hc_one ϑ).trans
        (by simp only [Finset.prod_apply]; rfl)
    have h_pos : 0 < ‖c 1‖ := norm_pos_iff.2 hc_one
    have h_norm (ϑ : D.MFoldTwist) :
        ‖c ϑ‖ = ‖c 1‖ * ((ϑ.normQ : ℝ) ^ (eChain D / 2 : ℝ) * ratio ϑ) :=
      calc ‖c ϑ‖ = ‖c 1‖ * (‖c ϑ‖ / ‖c 1‖) := (mul_div_cancel₀ ‖c ϑ‖ h_pos.ne').symm
        _ = ‖c 1‖ * ((ϑ.normQ : ℝ) ^ (eChain D / 2 : ℝ) * ratio ϑ) := by rw [← norm_div, h_div]
    have h_inner (ϑ : D.MFoldTwist) (x y : D.targetForms) :
        inner ℂ x (((D.Θ ϑ).adjoint ∘ₗ D.Θ ϑ) y) =
          inner ℂ x (((c ϑ * (D.descentPair ϑ 1).twistFactor ^ D.m) • D.rallisProduct ϑ) y) := by
      rw [comp_apply, adjoint_inner_right, h_gram, LinearMap.smul_apply, inner_smul_right]
    refine ⟨‖c 1‖, c, h_pos, h_norm, fun ϑ ↦ ?_⟩
    exact LinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ h_inner ϑ x y


/-- There are a constant `C > 0` and an integer `e` such that for every `m`-fold twist `ϑ` `det (Θ*
Θ) = (C (Nm Q) ^ (e / 2) ∏_{1 ≤ i < j ≤ m} quotientRatio i j ϑ) ^ d ∏_{1 ≤ j ≤ m} λ_j`. Here
`Θ = D.Θ ϑ` is the chain of lifts from forms on `Y₀` to forms on `Y_m`, restricted to the target
forms (the good forms on `Y₀`, of dimension `d = D.targetDim`), and `det (Θ* Θ)` is
`D.chainDeterminant ϑ`. The number `λ_j = D.liftDeterminant ϑ j` is `det (u* u)` for the `j`-th
single lift `u` at `ϑ ^ j` on the good forms (`goodLift`), `Nm Q = ϑ.normQ` is the product of the
norms of the places of `ϑ`, and `quotientRatio i j ϑ` is the product of the ratios of Hecke values
of the quotient of the `j`-th and `i`-th lift characters at `ϑ ^ (j - i)`. -/
lemma exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant :
    ∃ C : ℝ, 0 < C ∧ ∀ ϑ : D.MFoldTwist,
      D.chainDeterminant ϑ =
        ((C * ((ϑ.normQ : ℝ) ^ (eChain D / 2 : ℝ) *
            ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ) : ℝ) : ℂ) ^ D.targetDim *
          ∏ j ∈ Icc 1 D.m, D.liftDeterminant ϑ j := by
  -- Compare the determinant of the chain Gram operator with those of the single lifts.
  -- Both contain the same Rallis determinants and modulus factor c_Q.
  obtain ⟨C, c, hC, hc, h_chain_gram⟩ := exists_adjoint_chain_comp_eq_smul_rallisProduct D
  choose A hA h_single_gram using fun i : Fin D.m ↦ D.exists_normDet_goodLift_sq_eq ⟨i + 1, by simp⟩
  have h_normalizers_ne : ∏ i, A i ≠ 0 := prod_ne_zero_iff.2 fun i _ ↦ hA i
  refine ⟨C * ‖∏ i, A i‖⁻¹, by positivity, fun ϑ ↦ ?_⟩
  let cQ : ℂ := (D.descentPair ϑ 1).twistFactor
  let rallisDet (i : ℕ) : ℂ := (D.rallisOnGood (D.spaceY 0) (ϑ.pow (i + 1)) (i + 1)).det
  -- The powers of `ϑ` have the same modulus `Q`, hence the same `c_Q`.
  have h_liftDet (i : Fin D.m) :
      D.liftDeterminant ϑ (i + 1) = (A i * cQ) ^ D.targetDim * rallisDet i :=
    h_single_gram i (ϑ.pow (i + 1))
  have h_rallis_det : (D.rallisProduct ϑ).det = ∏ i : Fin D.m, rallisDet i := by
    simp [rallisProduct, rallisDet, map_list_prod, Function.comp_def, prod_range,
      ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
  have h_reindex_lifts : ∏ j ∈ Icc 1 D.m, D.liftDeterminant ϑ j = ∏ i : Fin D.m,
    D.liftDeterminant ϑ (i + 1) := by
    rw [← prod_range fun i ↦ D.liftDeterminant ϑ (i + 1), range_eq_Ico, prod_Ico_add',
      zero_add, Ico_add_one_right_eq_Icc]
  have h_chain_factorization : D.chainDeterminant ϑ =
      (c ϑ * (∏ i, A i)⁻¹) ^ D.targetDim * ∏ j ∈ Icc 1 D.m, D.liftDeterminant ϑ j := by
    calc D.chainDeterminant ϑ = ((D.Θ ϑ).adjoint ∘ₗ D.Θ ϑ).det := by
          simpa [chainDeterminant] using (D.Θ ϑ).normDet_sq
      _ = (c ϑ * cQ ^ D.m) ^ D.targetDim * ∏ i : Fin D.m, rallisDet i := by
        rw [h_chain_gram, det_smul, h_rallis_det]
      _ = (c ϑ * (∏ i, A i)⁻¹) ^ D.targetDim * ∏ i, ((A i * cQ) ^ D.targetDim * rallisDet i) := by
        simp_rw [prod_mul_distrib, prod_pow, prod_mul_distrib, Fin.prod_const]
        rw [← mul_assoc, ← mul_pow]
        field_simp
      _ = _ := by simp_rw [h_reindex_lifts, h_liftDet]
  -- The determinants are squares of real numbers, so they equal their norms.
  rw [mul_right_comm, ← hc]
  simpa [chainDeterminant, liftDeterminant] using
    congrArg (fun z : ℂ ↦ (‖z‖ : ℂ)) h_chain_factorization


/-- There is an integer `e` such that, for every twist `ϑ` whose first `m` powers are twists, the
ratio `chainDeterminant ϑ / chainDeterminant 1` is `(normQ ϑ ^ (e / 2) * ∏_{1 ≤ i < j ≤ m}
quotientRatio i j ϑ) ^ targetDim` times the product over `1 ≤ j ≤ m` of the ratios
`liftDeterminant ϑ j / liftDeterminant 1 j`. -/
theorem div_chainDeterminant_one_eq :
    ∀ ϑ : D.MFoldTwist,
      D.chainDeterminant ϑ / D.chainDeterminant 1 =
        (((ϑ.normQ : ℝ) ^ (eChain D / 2 : ℝ) *
            ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ : ℝ) : ℂ) ^ D.targetDim *
          ∏ j ∈ Icc 1 D.m, D.liftDeterminant ϑ j / D.liftDeterminant 1 j := by
  intro ϑ
  obtain ⟨C, hC, h_absolute_volume⟩ := exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant D
  -- Divide by the untwisted volume: the character-independent normalization cancels,
  -- leaving the pairwise exchange ratios and the single-lift ratios.
  have h_untwisted_volume :
      D.chainDeterminant 1 = C ^ D.targetDim * ∏ j ∈ Icc 1 D.m, D.liftDeterminant 1 j := by
    simp [h_absolute_volume, D.prod_quotientRatio_one, toAutChar_one_and_toTwist_one_and_Q_one]
  rw [h_absolute_volume ϑ, h_untwisted_volume, prod_div_distrib, Complex.ofReal_mul, mul_pow,
    mul_assoc, mul_div_mul_left _ _ (by simp [hC.ne']), mul_div_assoc]


end HookRH.ExactE

end
