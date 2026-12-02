/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.Skeleton.NormPow
import HookRH.Rewrite.Skeleton.IndexExponent
/-!
# The exchange constants of the triangle of lifts, with their exponents

The formalization of the GRH proof bounds the constants of the exchanges in the triangle of lifts
(`New.Data.exists_isTriangle`) only up to an unspecified power of the norm of the modulus. The
lemmas below are those of `New.Determinant.Chain.ChainNorms`, with the same proofs, and with the
exponent made explicit (`HookRH.HasNormPow`):

* the commutation constant of a square: `t²` (the critical point of every quotient pair is `t`);
* the kernel reversal of the left pair at `(n, n + 1)`: `-g_n g_{n+1}`, `g_n = |GridIndex 0 n|`;
* the Gauss sum of the reversed exchange: `-t (t + 2 |Y n|)`;
* the adjoint constant of a square, the product of the two reversals, the Gauss sum and a phase:
  `-g_n g_{n+1} - t (t + 2 |Y n|) + g_{n+1} g_{n+2} = t²` (`adjExp_eq`), as `g_n = |Y n| = r + n t`.
-/

open MeasureTheory Matrix Complex ComplexConjugate Fintype LinearMap
open New New.Data
open TauCeti.ArrowTriangle
open New.Rows New.Exchange New.WeilData New.Space New.Modulus New.SiegelWeil ComplexInnerProductSpace

noncomputable section

namespace HookRH.ExactExchange

attribute [local implicit_reducible] New.Data.GridIndex New.BlockIndex New.Exchange.kernelPair

variable {P : Parameters}

/-- The exponent of the kernel reversal of the left pair at `(n, n + 1)`. -/
def turnExp (D : Data P) (n : ℕ) : ℕ :=
  card (D.GridIndex false 0 n) * card (D.GridIndex false 0 (n + 1))

/-- The exponent of the Gauss sum of the reversed exchange at `n`. -/
def gaussExp (D : Data P) (n : ℕ) : ℕ := card (Fin D.t) * (card (Fin D.t) + card (D.Y n) * 2)

theorem card_gridIndex (D : Data P) (n : ℕ) :
    card (D.GridIndex false 0 n) = card D.RowIndex + n * D.t := by
  change card (BlockIndex (BlockIndex (BlockIndex D.RowIndex Unit 0) (Fin (D.t + 0)) 0)
    (Fin (D.t - 0)) n) = _
  rw [HookRH.IndexExponent.card_blockIndex, HookRH.IndexExponent.card_blockIndex,
    HookRH.IndexExponent.card_blockIndex]
  simp

theorem card_Y (D : Data P) (n : ℕ) : card (D.Y n) = card D.RowIndex + n * D.t := by
  change card (BlockIndex D.RowIndex (Fin D.t) n) = _
  rw [HookRH.IndexExponent.card_blockIndex]
  simp

/-- **The adjoint constant has exponent `t²`.** -/
theorem adjExp_eq (D : Data P) (n : ℕ) :
    -(turnExp D n : ℤ) + -(gaussExp D n : ℤ) + 0 + (turnExp D (n + 1) : ℤ) = ((D.t ^ 2 : ℕ) : ℤ) := by
  simp only [turnExp, gaussExp, card_gridIndex, card_Y, Fintype.card_fin]
  push_cast
  ring

/-- The first commutation relation, in the square with nodes `(i, n + 1)`, `(i, n + 2)`,
`(i + 1, n)`, `(i + 1, n + 1)` of the triangle `z`, for `i + n + 1 < D.m`, the number of lifts of
the data `D`. The transposed lifts `triangleTransposedLift` go from `(i, j + 1)` to `(i + 1, j)` and
are formed with polynomials at infinity `Φ₀`, `Φ₁` that make edges along the left pairs at `(i, n)`,
`(i, n + 1)` (`IsLeftPair`). For every twist `ϑ` and function `Ψ` on matrices modulo the modulus,
the transposed lift with datum `Ψ` followed by the lift, weighted by the group order
`triangleGLCard z ϑ n`, is a multiple of the lift followed by the transposed lift with datum
`nextDatum Ψ`, weighted by `triangleGLCard z ϑ (n + 2)`. The factor is `conj (β ϑ)⁻¹`, which is `0`
where `β ϑ = 0`. For `z = false`, `‖β ϑ‖²` is the square of `quotientRatio`, a product of ratios of
Hecke values, times a constant and a fixed power of the norm of the modulus Q of `ϑ`. -/
theorem exists_triangleLift_triangleTransposedLift_comm {P : Parameters} (D : Data P) (z : Bool)
    {i n : ℕ} (h_lt : i + (n + 1) < D.m) {Φ₀ : D.EdgePoly z n (n + 1)}
    {Φ₁ : D.EdgePoly z (n + 1) (n + 1 + 1)} (h_pair₀ : D.IsLeftPair z i n Φ₀)
    (h_pair₁ : D.IsLeftPair z i (n + 1) Φ₁) :
    ∃ β : D.MFoldTwist → ℂ,
      (∀ (ϑ : D.MFoldTwist) (Ψ : D.EdgeDatum z ϑ n (n + 1)) (y : D.TriangleForm z i (n + 1))
          (x : D.TriangleForm z (i + 1) (n + 1)),
        triangleGLCard z ϑ n * ⟪x, D.triangleLift z ϑ (i + 1) n
          (D.triangleTransposedLift z ϑ i n Φ₀ Ψ y)⟫ =
          conj (β ϑ)⁻¹ * triangleGLCard z ϑ (n + 2) *
            ⟪x, D.triangleTransposedLift z ϑ i (n + 1) Φ₁ (nextDatum Ψ)
              (D.triangleLift z ϑ i (n + 1) y)⟫) ∧
      (z = false → HasNormPow D ((D.t ^ 2 : ℕ) : ℤ) β (D.quotientRatio (i + 1) (i + 1 + n + 1))) := by
  -- Expand both finite data in point data, for which the square law holds, and apply
  -- `SquareLaw.sum_eq_nextDatum`.
  let dist : D.LiftIndex := ⟨n + 1, n.succ_pos, by omega⟩
  let ν : D.CriticalPair := D.quotientPair dist
  choose C κ c _hc_ne hc_norm h_law using
    D.exists_squareLaw_triangleTransposedLift z h_lt dist.prop h_pair₀ h_pair₁
      fun ϑ : D.MFoldTwist ↦ ν.isTameFor_inv_mul_pow (isRamified_quotientPair dist)
        (D.triangleExponent z) dist (triangleTwist ϑ z)
  refine ⟨fun ϑ ↦ conj (c ϑ / κ), fun ϑ Ψ y x ↦ ?_, ?_⟩
  · rw [D.triangleTransposedLift_eq_sum z ϑ Φ₀, D.triangleTransposedLift_eq_sum z ϑ Φ₁]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right, map_inv₀, conj_conj, inv_div]
    simpa [triangleLift_eq_triangleDatumLift] using! (h_law ϑ y (innerₛₗ ℂ x)).sum_eq_nextDatum Ψ
  · rintro rfl
    have h_ratio : D.quotientRatio (i + 1) (i + 1 + n + 1) =
        fun ϑ ↦ D.lRatioProd ν.character ν.z (ϑ.pow dist) :=
          funext (quotientRatio_add_eq_lRatioProd dist (i + 1))
    rw [h_ratio]
    refine HasNormPow.of_norm_sq_eq_lValueProd ν 1 dist (C := C / ‖κ‖ ^ 2) fun ϑ ↦ ?_
    have h_norm : ‖c ϑ‖ ^ 2 =
        C * lValueProd (D.twistModulus ϑ 1).places (ν.character * ϑ.toAutChar ^ dist.val)⁻¹ ν.z :=
          hc_norm ϑ
    rw [RCLike.norm_conj, norm_div, div_pow, h_norm, div_mul_eq_mul_div]


/-- The commutation relation in the square with reversed pairs of the triangle `z = false` (the
twisted one), for `i + n + 1 < D.m`, the number of lifts of the data `D`. The reversed lifts
`triangleReversedLift` go from `(i + 1, j)` to `(i, j + 1)`. They are formed with polynomials `Φ₀`,
`Φ₁` that make edges along the reversed pairs at `(i, n)`, `(i, n + 1)` (`IsReversedPair`), and with
`fourierDatum`, the Fourier transform of the complex conjugate, of a datum `Ψ` and of its extension
`nextDatum Ψ` to the next column. The reversed lift followed by the lift is `γ ϑ` times the lift
followed by the reversed lift, where `‖γ ϑ‖²` is a constant times a fixed power of the norm of the
modulus Q of the twist `ϑ` (`HasAbsUpToNormPower γ 1`). -/
theorem exists_triangleLift_triangleReversedLift_comm {P : Parameters} (D : Data P) {i n : ℕ}
    (h_lt : i + (n + 1) < D.m) {Φ₀ : D.EdgePoly false (n + 1) n}
    {Φ₁ : D.EdgePoly false (n + 1 + 1) (n + 1)} (h_rev₀ : D.IsReversedPair false i n Φ₀)
    (h_rev₁ : D.IsReversedPair false i (n + 1) Φ₁) :
    ∃ γ : D.MFoldTwist → ℂ, HasNormPow D (-(gaussExp D n : ℤ)) γ 1 ∧
      ∀ (ϑ : D.MFoldTwist) (Ψ : D.EdgeDatum false ϑ n (n + 1)) (y : D.TriangleForm false (i + 1) n)
          (x : D.TriangleForm false i (n + 1 + 1)),
        ⟪x, D.triangleLift false ϑ i (n + 1)
          (D.triangleReversedLift false ϑ i n Φ₀ (D.fourierDatum false ϑ Ψ) y)⟫ =
          γ ϑ * ⟪x, D.triangleReversedLift false ϑ i (n + 1) Φ₁
            (D.fourierDatum false ϑ (nextDatum Ψ))
            (D.triangleLift false ϑ (i + 1) n y)⟫ := by
  -- The modulus is squarefree, so the tame character `χ ϑ` is primitive. Expand both Fourier
  -- transforms in point data and apply `SquareLaw.exists_sum_matrixFourier_eq_sum_nextDatum`.
  let dist : D.LiftIndex := ⟨n + 1, n.succ_pos, by omega⟩
  let ν : D.CriticalPair := D.quotientPair dist
  let χ (ϑ : D.MFoldTwist) : MulChar (triangleModulus false ϑ).ResidueRing ℂ :=
    ((triangleModulus false ϑ).charOfTamePart (ν.tamePart * ϑ.tamePart ^ (n + 1)))⁻¹
  have h_tame (ϑ : D.MFoldTwist) : IsTameFor (triangleModulus false ϑ)
      (ν.character * ϑ.toAutChar ^ (n + 1))⁻¹ (fun τ ↦ ν.negWeight τ) (χ ϑ) :=
    ν.isTameFor_inv_mul_pow (isRamified_quotientPair dist) 1 dist ϑ
  choose C κ c _hc_ne hc_norm h_law using
    D.exists_squareLaw_triangleReversedLift h_lt dist.prop h_rev₀ h_rev₁ h_tame
  choose γ hγ h_fourier using fun ϑ : D.MFoldTwist ↦
    SquareLaw.exists_sum_matrixFourier_eq_sum_nextDatum (D.Y n) (Fin D.t)
      (isPrimitive_primAddChar _)
      (isPrimitiveMulChar_of_isTameFor (h_tame ϑ))
  refine ⟨γ * fun ϑ ↦ κ / c ϑ, ?_, fun ϑ Ψ y x ↦ ?_⟩
  · have h_gauss := HasNormPow.of_norm_sq_mul_card_pow_eq_one (D := D) hγ
    have h_exchange : HasNormPow D 0 (fun ϑ ↦ κ / c ϑ) 1 :=
      HasNormPow.of_norm_sq_eq_mul_card_zpow 1 (‖κ‖ ^ 2 / C) 0 (by simp [hc_norm, div_pow])
    have h := h_gauss.mul h_exchange
    simp only [mul_one, add_zero] at h
    exact h
  · rw [D.triangleReversedLift_eq_sum false ϑ Φ₀, D.triangleReversedLift_eq_sum false ϑ Φ₁]
    simpa [inner_sum, inner_smul_right, triangleLift_eq_triangleDatumLift] using!
      h_fourier ϑ Ψ (h_law ϑ y (innerₛₗ ℂ x))

/-! ### Adjoints of descents and the triangle conditions -/


/-- Reversal of the theta kernel of a left pair of the triangle `z = false` (the twisted one),
between the hermitian spaces `V`, `W` at the nodes `(i + 1, n)`, `(i, n + 1)`, with the characters
`χ ϑ n`, `χ ϑ (n + 1)` given by `leftPairChar`. The kernel `modKernel` depends on a datum `Ψ`, a
function on matrices modulo the modulus (`EdgeDatum`), and a polynomial `Φ` at infinity
(`EdgePoly`). Its conjugate is `τ ϑ ≠ 0` times the kernel from `W` to `V` with datum
`fourierDatum Ψ`, the Fourier transform of the conjugate of `Ψ`, and with the signed transpose
`flipPoly` of the conjugate of `Φ`, translated by the scalar matrix `reversalScalar`. Here `‖τ ϑ‖²`
is a constant times a fixed power of the norm of the modulus Q of `ϑ`. -/
lemma exists_conj_modKernel_leftPair_eq {P : Parameters} (D : Data P) (i n : ℕ) :
    let V : Space D.E (D.GridIndex false 0 n) (D.gridSigns false (i + 1) 0 n) :=
      D.gridSpace (i + 1) false 0 n
    let W : Space D.E (D.GridIndex false 0 (n + 1)) (D.gridSigns false i 0 (n + 1)) :=
      D.gridSpace i false 0 (n + 1)
    let χ (ϑ : D.MFoldTwist) (j : ℕ) : AutChar D.E :=
      D.leftPairChar false ϑ i (D.GridIndex false 0 j)
    ∃ τ : D.MFoldTwist → ℂ, HasNormPow D (-(turnExp D n : ℤ)) τ 1 ∧ (∀ ϑ : D.MFoldTwist, τ ϑ ≠ 0) ∧
      ∀ (ϑ : D.MFoldTwist) (Ψ : D.EdgeDatum false ϑ n (n + 1)) (Φ : D.EdgePoly false n (n + 1))
          (g : New.G D.E (D.gridSigns false (i + 1) 0 n))
          (h : New.G D.E (D.gridSigns false i 0 (n + 1))),
        conj (modKernel V W (χ ϑ n) (χ ϑ (n + 1)) (triangleModulus false ϑ) Ψ Φ g h) =
          τ ϑ * modKernel W V (χ ϑ (n + 1)) (χ ϑ n) (triangleModulus false ϑ)
            (D.fourierDatum false ϑ Ψ) (flipPoly (D.gridSigns false (i + 1) 0 n)
              (D.gridSigns false i 0 (n + 1)) (Φ.map conj)) h
                (g * (1, D.reversalScalar false ϑ n)) := by
  intro V W χ
  choose τ h_norm h_swap using fun ϑ : D.MFoldTwist ↦
    exists_conj_modKernel_eq_swap (triangleModulus false ϑ) V W (χ ϑ n) (χ ϑ (n + 1))
  refine ⟨τ, HasNormPow.of_norm_sq_mul_card_pow_eq_one h_norm, fun ϑ ↦ ?_, h_swap⟩
  simpa using left_ne_zero_of_mul_eq_one (h_norm ϑ)


/-- In the triangle `z = false` (the twisted one), let `Φ` make an edge along the left pair from
`(i + 1, n)` to `(i, n + 1)` (`IsLeftPair`) and `Φ'` in the other direction (`IsReversedPair`). The
adjoint of `triangleTransposedLift` with `Φ` and datum `Ψ`, from forms at `(i, n + 1)` to forms at
`(i + 1, n)`, is `c ϑ` times the following map: right translation (`triangleRep`) by the inverse of
the scalar matrix `reversalScalar`, then `triangleReversedLift` with `Φ'` and `fourierDatum Ψ`, the
Fourier transform of the conjugate of `Ψ`. Here `‖c ϑ‖²` is a constant times a fixed power of the
norm of the modulus Q of the twist `ϑ`. -/
lemma exists_inner_triangleTransposedLift_eq {P : Parameters} (D : Data P) {i n : ℕ}
    {Φ : D.EdgePoly false n (n + 1)} {Φ' : D.EdgePoly false (n + 1) n}
    (hΦ : D.IsLeftPair false i n Φ) (hΦ' : D.IsReversedPair false i n Φ') :
    ∃ c : D.MFoldTwist → ℂ, HasNormPow D (-(turnExp D n : ℤ)) c 1 ∧
      ∀ (ϑ : D.MFoldTwist) (Ψ : D.EdgeDatum false ϑ n (n + 1)) (x : D.TriangleForm false i (n + 1))
          (y : D.TriangleForm false (i + 1) n),
        ⟪D.triangleTransposedLift false ϑ i n Φ Ψ x, y⟫ =
          c ϑ * ⟪x, D.triangleReversedLift false ϑ i n Φ' (D.fourierDatum false ϑ Ψ)
            (D.triangleRep false (i + 1) n (D.reversalScalar false ϑ n)⁻¹ y)⟫ := by
  -- Reverse the kernel of the descent, and trade the transposed polynomial for `Φ'` and `κ`.
  obtain ⟨turn, h_turn_modulus, -, h_turn⟩ := exists_conj_modKernel_leftPair_eq D i n
  let Q : D.EdgePoly false (n + 1) n :=
    flipPoly (D.gridSigns false (i + 1) 0 n) (D.gridSigns false i 0 (n + 1)) (Φ.map conj)
  obtain ⟨κ, hκ⟩ := hΦ'.petersson_lift_eq_mul_inner_modTransposedLift Q
  refine ⟨turn * fun _ ↦ conj κ, by
      simpa using h_turn_modulus.mul (HasNormPow.const (D := D) (conj κ)),
    fun ϑ Ψ x y ↦ ?_⟩
  let u : Gf D.E (D.GridIndex false 0 n) := D.reversalScalar false ϑ n
  let y' : D.TriangleForm false (i + 1) n := D.triangleRep false (i + 1) n u⁻¹ y
  -- `L` is the lift of the conjugate of `x` along the reversed pair
  let L : New.G D.E (D.gridSigns false (i + 1) 0 n) → ℂ := Space.lift
    (pairThetaKer (D.gridSpace i false 0 (n + 1)) (D.gridSpace (i + 1) false 0 n)
      (D.leftPairChar false ϑ i (D.GridIndex false 0 (n + 1)))
      (D.leftPairChar false ϑ i (D.GridIndex false 0 n)))
    (modDatum _ _ (triangleModulus false ϑ) (D.fourierDatum false ϑ Ψ) (Fock.polyVector _ Q))
    (star x.val)
  have h_conj (g : New.G D.E (D.gridSigns false (i + 1) 0 n)) :
      conj ((D.triangleTransposedLift false ϑ i n Φ Ψ x).val g) = turn ϑ * L (g * (1, u)) := by
    refine (congrArg conj (hΦ.modTransposedLift_apply _ _ ϑ Ψ x g)).trans ?_
    simp [L, Q, u, lift_modDatum_apply, conj_integral_mul (h_turn ϑ Ψ Φ g)]
  have h_trade : (D.gridSpace (i + 1) false 0 n).petersson y'.val (star L) =
      κ * ⟪D.triangleReversedLift false ϑ i n Φ' (D.fourierDatum false ϑ Ψ) y', x⟫ :=
    hκ ϑ _ _ (triangleModulus false ϑ) (D.fourierDatum false ϑ Ψ) x y'
  calc ⟪D.triangleTransposedLift false ϑ i n Φ Ψ x, y⟫
      = ⟪formRep _ _ u⁻¹ (D.triangleTransposedLift false ϑ i n Φ Ψ x), y'⟫ :=
        (inner_formRep u⁻¹ _ y).symm
    _ = turn ϑ * (D.gridSpace (i + 1) false 0 n).petersson (star L) y'.val := by
      simp [inner_eq_petersson, petersson, formRep_apply, h_conj, mul_assoc, integral_const_mul,
        Prod.mk_one_one]
    _ = turn ϑ * conj κ * ⟪x, D.triangleReversedLift false ϑ i n Φ' (D.fourierDatum false ϑ Ψ)
      y'⟫ := by
      rw [← conj_petersson, h_trade, map_mul, inner_conj_symm, mul_assoc]


/-- In the triangle `z = false` (the twisted one), let `Φ` make an edge along the left pair from
`(i + 1, n)` to `(i, n + 1)` (`IsLeftPair`) and `Φ'` in the other direction (`IsReversedPair`).
Right translation (`triangleRep`) by the inverse of the scalar matrix `reversalScalar`, followed by
`triangleReversedLift` with `Φ'` and `fourierDatum Ψ`, the Fourier transform of the conjugate of
`Ψ`, is `c ϑ` times the adjoint of `triangleTransposedLift` with `Φ` and `Ψ`. Here `‖c ϑ‖²` is a
constant times a fixed power of the norm of the modulus Q of the twist `ϑ`. -/
lemma exists_inner_triangleReversedLift_eq {P : Parameters} (D : Data P) {i n : ℕ}
    {Φ : D.EdgePoly false n (n + 1)} {Φ' : D.EdgePoly false (n + 1) n}
    (hΦ : D.IsLeftPair false i n Φ) (hΦ' : D.IsReversedPair false i n Φ') :
    ∃ c : D.MFoldTwist → ℂ, HasNormPow D (turnExp D n : ℤ) c 1 ∧
      ∀ (ϑ : D.MFoldTwist) (Ψ : D.EdgeDatum false ϑ n (n + 1)) (x : D.TriangleForm false i (n + 1))
          (y : D.TriangleForm false (i + 1) n),
        ⟪x, D.triangleReversedLift false ϑ i n Φ' (D.fourierDatum false ϑ Ψ)
            (D.triangleRep false (i + 1) n (D.reversalScalar false ϑ n)⁻¹ y)⟫ =
          c ϑ * ⟪D.triangleTransposedLift false ϑ i n Φ Ψ x, y⟫ := by
  -- Write `Φ'` as the transpose of the conjugate of some `Q`, reverse the kernel, and trade `Q` for
  -- `Φ`.
  obtain ⟨Q, hQ⟩ :=
    exists_flipPoly_map_conj_eq (D.gridSigns false (i + 1) 0 n) (D.gridSigns false i 0 (n + 1)) Φ'
  obtain ⟨turn, h_turn_modulus, h_turn_ne, h_turn⟩ := exists_conj_modKernel_leftPair_eq D i n
  obtain ⟨κ, hκ⟩ := hΦ.petersson_lift_eq_mul_inner_modTransposedLift Q
  refine ⟨turn⁻¹ * fun _ ↦ κ, by
      simpa using h_turn_modulus.inv.mul (HasNormPow.const (D := D) κ),
    fun ϑ Ψ x y ↦ ?_⟩
  let A : D.TriangleForm false i (n + 1) :=
    D.triangleReversedLift false ϑ i n Φ' (D.fourierDatum false ϑ Ψ)
    (D.triangleRep false (i + 1) n (D.reversalScalar false ϑ n)⁻¹ y)
  -- `L` is the lift of the conjugate of `y` along the left pair, with the polynomial `Q`
  let L : New.G D.E (D.gridSigns false i 0 (n + 1)) → ℂ := Space.lift
    (pairThetaKer (D.gridSpace (i + 1) false 0 n) (D.gridSpace i false 0 (n + 1))
      (D.leftPairChar false ϑ i (D.GridIndex false 0 n))
      (D.leftPairChar false ϑ i (D.GridIndex false 0 (n + 1))))
    (modDatum _ _ (triangleModulus false ϑ) Ψ (Fock.polyVector _ Q)) (star y.val)
  have h_conj (h : New.G D.E (D.gridSigns false i 0 (n + 1))) :
      conj (L h) = turn ϑ * A.val h := by
    -- write both sides as integrals, conjugate under the integral and reverse the kernel
    refine .trans ?_ (congrArg _ (hΦ'.modTransposedLift_formRep_inv_apply _ _ ϑ _ _ y h).symm)
    simp [L, lift_modDatum_apply, conj_integral_mul (fun g ↦ h_turn ϑ Ψ Q g h), hQ]
  rw [Pi.mul_apply, Pi.inv_apply, mul_assoc, eq_inv_mul_iff_mul_eq₀ (h_turn_ne ϑ)]
  calc turn ϑ * ⟪x, A⟫ = (D.gridSpace i false 0 (n + 1)).petersson x.val (star L) := by
        simp [inner_eq_petersson, petersson, h_conj, mul_left_comm _ (turn ϑ), integral_const_mul]
    _ = κ * ⟪D.triangleTransposedLift false ϑ i n Φ Ψ x, y⟫ :=
      hκ ϑ _ _ (triangleModulus false ϑ) Ψ y x


/-- The second commutation relation in adjoint form, in the triangle `z = false` (the twisted one),
for `i + n + 1 < D.m`, the number of lifts of the data `D`. The transposed lifts
`triangleTransposedLift` go from `(i, j + 1)` to `(i + 1, j)` and are formed with polynomials `Φ₀`,
`Φ₁` that make edges along the left pairs at `(i, n)`, `(i, n + 1)` (`IsLeftPair`). Let `x'` be the
image of `x` under the adjoint of `triangleLift` from `(i, n + 1)` to `(i, n + 2)`. Take the
transposed lift of `x` with `nextDatum Ψ`, the extension of the datum `Ψ` to the next column, and
apply the adjoint of `triangleLift` from `(i + 1, n)` to `(i + 1, n + 1)`. Up to a factor
`conj (κ ϑ)` this is the transposed lift of `x'` with `Ψ`, where `‖κ ϑ‖²` is a constant times a
fixed power of the norm of the modulus Q of the twist `ϑ` (`HasAbsUpToNormPower κ 1`). -/
theorem exists_triangleTransposedLift_adjoint_comm {P : Parameters} (D : Data P) {i n : ℕ}
    (h_lt : i + (n + 1) < D.m) {Φ₀ : D.EdgePoly false n (n + 1)}
    {Φ₁ : D.EdgePoly false (n + 1) (n + 1 + 1)} (h_pair₀ : D.IsLeftPair false i n Φ₀)
    (h_pair₁ : D.IsLeftPair false i (n + 1) Φ₁) :
    ∃ κ : D.MFoldTwist → ℂ, HasNormPow D ((D.t ^ 2 : ℕ) : ℤ) κ 1 ∧
      ∀ (ϑ : D.MFoldTwist) (Ψ : D.EdgeDatum false ϑ n (n + 1))
          (x : D.TriangleForm false i (n + 1 + 1)) (x' : D.TriangleForm false i (n + 1)),
        (∀ y : D.TriangleForm false i (n + 1), ⟪D.triangleLift false ϑ i (n + 1) y, x⟫ = ⟪y, x'⟫) →
        ∀ y : D.TriangleForm false (i + 1) n, ⟪D.triangleTransposedLift false ϑ i n Φ₀ Ψ x', y⟫ =
          κ ϑ * ⟪D.triangleTransposedLift false ϑ i (n + 1) Φ₁ (nextDatum Ψ) x,
            D.triangleLift false ϑ (i + 1) n y⟫ := by
  -- Turn the first descent into a reversed lift, commute it with the lift, and turn it back.
  obtain ⟨Φ₀', h_rev₀⟩ := D.exists_isReversedPair (i := i) (n := n) false h_lt.le
  obtain ⟨Φ₁', h_rev₁⟩ := D.exists_isReversedPair false h_lt
  obtain ⟨c₀, hc₀, h_descent⟩ := exists_inner_triangleTransposedLift_eq D h_pair₀ h_rev₀
  obtain ⟨c₁, hc₁, h_ascent⟩ := exists_inner_triangleReversedLift_eq D h_pair₁ h_rev₁
  obtain ⟨γ, hγ, h_comm⟩ := exists_triangleLift_triangleReversedLift_comm D h_lt h_rev₀ h_rev₁
  choose η hη h_shift using fun ϑ : D.MFoldTwist ↦
    D.exists_triangleLift_reversalScalar_eq (i := i + 1) (n := n) false ϑ
      (lt_of_eq_of_lt (Nat.add_right_comm i 1 n) h_lt)
  have hη' : HasNormPow D 0 η 1 := ⟨1, by simp [hη]⟩
  refine ⟨c₀ * γ * η * c₁, by
      have h := ((hc₀.mul hγ).mul hη').mul hc₁
      simp only [mul_one] at h
      exact h.congr_exp (adjExp_eq D n),
    fun ϑ Ψ x x' h_adj y ↦ ?_⟩
  let A₀ : D.TriangleForm false (i + 1) n →ₗ[ℂ] D.TriangleForm false i (n + 1) :=
    D.triangleReversedLift false ϑ i n Φ₀' (D.fourierDatum false ϑ Ψ)
  let A₁ : D.TriangleForm false (i + 1) (n + 1) →ₗ[ℂ] D.TriangleForm false i (n + 1 + 1) :=
    D.triangleReversedLift false ϑ i (n + 1) Φ₁' (D.fourierDatum false ϑ (nextDatum Ψ))
  let y' : D.TriangleForm false (i + 1) n :=
    D.triangleRep false (i + 1) n (D.reversalScalar false ϑ n)⁻¹ y
  calc ⟪D.triangleTransposedLift false ϑ i n Φ₀ Ψ x', y⟫ = c₀ ϑ * ⟪x', A₀ y'⟫ := h_descent ϑ Ψ x' y
    _ = c₀ ϑ * ⟪x, D.triangleLift false ϑ i (n + 1) (A₀ y')⟫ := by
      rw [← inner_conj_symm x', ← h_adj, inner_conj_symm]
    _ = c₀ ϑ * (γ ϑ * ⟪x, A₁ (D.triangleLift false ϑ (i + 1) n y')⟫) := by rw [h_comm]
    _ = c₀ ϑ * (γ ϑ * (η ϑ * (c₁ ϑ * ⟪D.triangleTransposedLift false ϑ i (n + 1) Φ₁ (nextDatum Ψ) x,
          D.triangleLift false ϑ (i + 1) n y⟫))) := by
      rw [h_shift, map_smul, inner_smul_right, h_ascent]
    _ = _ := by simp only [Pi.mul_apply, mul_assoc]


end HookRH.ExactExchange

end
