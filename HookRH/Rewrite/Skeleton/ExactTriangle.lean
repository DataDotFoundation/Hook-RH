/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.Skeleton.ExactExchange
/-!
# The triangle of lifts, with the exponents of its constants

`New.Data.exists_isTriangle` makes the lifts and descents of the twisted triangle into a
`TauCeti.IsArrowTriangle` whose squares have constants of moduli `quotientRatio` up to unspecified
powers of the norm of the modulus, and adjoint constants of modulus `1` up to such powers. Here both
powers are explicit, `t²` for every square (`HasSquareExps`), and the Gram form of the weighted chain
of length `n` from the row `i` (with `i + n = m`) has a constant with exponent
`2 t² n(n-1)/2 = t² n (n - 1)` (`exists_inner_weightedChain_eq`). The proofs are those of
`TauCeti.ArrowTriangle` and `New.Determinant.Chain.ChainNorms`, with the exponents followed.
-/

open MeasureTheory Matrix Complex ComplexConjugate Fintype LinearMap Finset
open New New.Data
open TauCeti TauCeti.ArrowTriangle
open New.Rows New.Exchange New.WeilData New.Space New.Modulus New.SiegelWeil ComplexInnerProductSpace
open scoped InnerProductSpace

noncomputable section

namespace HookRH.ExactTriangle

attribute [local implicit_reducible] New.Data.GridIndex New.BlockIndex New.Exchange.kernelPair

section Abstract

variable {P : Parameters} (D : Data P)
  {F : ℕ → ℕ → Type} [∀ i n, NormedAddCommGroup (F i n)] [∀ i n, InnerProductSpace ℂ (F i n)]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The squares of a triangle indexed by `m`-fold twists commute with constants of modulus
`quotientRatio` up to `(Nm Q)^{t²}`, and obey the adjoint law with constants of modulus `1` up to
`(Nm Q)^{t²}`. -/
structure HasSquareExps (m : ℕ) (w : D.MFoldTwist → ℕ → ℝ)
    (a : D.MFoldTwist → ∀ i n, F i n →ₗ[ℂ] F i (n + 1))
    (d : D.MFoldTwist → ∀ i n, F i (n + 1) →ₗ[ℂ] F (i + 1) n) : Prop where
  commutes (i n : ℕ) (h : i + (n + 1) < m) : ∃ β : D.MFoldTwist → ℂ,
    HasNormPow D ((D.t ^ 2 : ℕ) : ℤ) β (D.quotientRatio (i + 1) (i + 1 + n + 1)) ∧
      SquareCommutes w a d i n β
  adjoint (i n : ℕ) (h : i + (n + 1) < m) : ∃ κ : D.MFoldTwist → ℂ,
    HasNormPow D ((D.t ^ 2 : ℕ) : ℤ) κ 1 ∧ SquareAdjoint a d i n κ

variable {D} {m : ℕ} {w : D.MFoldTwist → ℕ → ℝ}
  {a : D.MFoldTwist → ∀ i n, F i n →ₗ[ℂ] F i (n + 1)}
  {d : D.MFoldTwist → ∀ i n, F i (n + 1) →ₗ[ℂ] F (i + 1) n} {j : ∀ i, V →ₗᵢ[ℂ] F i 0}

theorem exists_chainCommutes (h_tri : IsArrowTriangle m w a d j) (h : HasSquareExps D m w a d)
    (i n : ℕ) (hi : i + n < m) :
    ∃ β : D.MFoldTwist → ℂ, HasNormPow D ((D.t ^ 2 * n : ℕ) : ℤ) β
      (∏ k ∈ Ioc (i + 1) (i + 1 + n), D.quotientRatio (i + 1) k) ∧ ChainCommutes w a d i n β := by
  induction n with
  | zero =>
    exact ⟨1, by simpa [Ioc_self] using (HasNormPow.one (D := D)),
      chainCommutes_zero h_tri.weight_ne_zero i⟩
  | succ n ih =>
    obtain ⟨β, hβ, h_chain⟩ := ih (by lia)
    obtain ⟨β', hβ', h_square⟩ := h.commutes i n hi
    refine ⟨β * β', ?_, h_chain.succ h_square⟩
    rw [← add_assoc, prod_Ioc_succ_top (by lia)]
    exact (hβ.mul hβ').congr_exp (by push_cast; ring)

theorem exists_chainAdjoint (h_tri : IsArrowTriangle m w a d j) (h : HasSquareExps D m w a d)
    (i n : ℕ) (hi : i + n < m) :
    ∃ κ : D.MFoldTwist → ℂ, HasNormPow D ((D.t ^ 2 * n : ℕ) : ℤ) κ 1 ∧ ChainAdjoint w a d j i n κ := by
  induction n with
  | zero =>
    exact ⟨1, by simpa using (HasNormPow.one (D := D)), fun t y z ↦ by
      simp [h_tri.first_adjoint i hi]⟩
  | succ n ih =>
    obtain ⟨κ, hκ, h_chain⟩ := ih (by lia)
    obtain ⟨κ', hκ', h_square⟩ := h.adjoint i n hi
    refine ⟨κ * κ', ?_, h_chain.succ h_square⟩
    have := hκ.mul hκ'
    simp only [mul_one] at this
    exact this.congr_exp (by push_cast; ring)

/-- **The Gram form of a full chain, with the exponent.** As
`TauCeti.ArrowTriangle.IsArrowTriangle.exists_inner_weightedChain_eq`, for a triangle with
`HasSquareExps` and first Gram forms with constants of exponent `0`: the constant of the chain of
length `n` from the row `i` (`i + n = m`) has modulus `∏_{i < r < k ≤ m} quotientRatio r k` up to
`(Nm Q)^{2 t² n(n-1)/2}`. -/
theorem exists_inner_weightedChain_eq (h_tri : IsArrowTriangle m w a d j)
    (h : HasSquareExps D m w a d) {U : Type*} [AddCommGroup U] [Module ℂ U]
    {s : U → V} (S : D.MFoldTwist → ℕ → Module.End ℂ U) {C : ℕ → D.MFoldTwist → ℂ}
    (hC : ∀ i : ℕ, HasNormPow D 0 (C i) 1)
    (hS : ∀ i < m, ∀ (t : D.MFoldTwist) (x : V) (y : U),
      w t 0 * ⟪a t i 0 (j i x), a t i 0 (j i (s y))⟫_ℂ = C i t * ⟪x, s (S t i y)⟫_ℂ)
    (n i : ℕ) (hi : i + n = m) :
    ∃ κ : D.MFoldTwist → ℂ,
      HasNormPow D ((2 * (D.t ^ 2 * n.choose 2) : ℕ) : ℤ) κ
        (∏ r ∈ Ioc i m, ∏ k ∈ Ioc r m, D.quotientRatio r k) ∧
      ∀ (t : D.MFoldTwist) (x : V) (y : U),
        ⟪weightedChain w a t i n (j i x), weightedChain w a t i n (j i (s y))⟫_ℂ =
          κ t * ((w t 0 * w t 1 ^ n / w t n : ℝ) : ℂ) *
            ⟪x, s (((List.range' i n).map (S t)).prod y)⟫_ℂ := by
  induction n generalizing i with
  | zero =>
    obtain rfl : i = m := hi
    refine ⟨1, by simpa [Ioc_self] using (HasNormPow.one (D := D)), fun t x y ↦ ?_⟩
    have := h_tri.weight_ne_zero t 0
    simp [this]
  | succ n ih =>
    have hin_lt : i + n < m := by lia
    have hi_lt : i < m := by lia
    have h_end : i + 1 + n = m := by lia
    obtain ⟨κ, hκ, gram_next⟩ := ih (i + 1) h_end
    obtain ⟨β, hβ, h_commutes⟩ : ∃ β : D.MFoldTwist → ℂ,
        HasNormPow D ((D.t ^ 2 * n : ℕ) : ℤ) β (∏ k ∈ Ioc (i + 1) m, D.quotientRatio (i + 1) k) ∧
          ChainCommutes w a d i n β := by
      simpa only [h_end] using exists_chainCommutes h_tri h i n hin_lt
    obtain ⟨κ', hκ', h_adjoint⟩ := exists_chainAdjoint h_tri h i n hin_lt
    have h_modulus : HasNormPow D ((2 * (D.t ^ 2 * (n + 1).choose 2) : ℕ) : ℤ) (κ' * β * κ * C i)
        (∏ r ∈ Ioc i m, ∏ k ∈ Ioc r m, D.quotientRatio r k) := by
      rw [← prod_Ioc_consecutive _ i.le_succ hi_lt, Nat.Ioc_succ_singleton, prod_singleton]
      have h4 := ((hκ'.mul hβ).mul hκ).mul (hC i)
      simp only [one_mul, mul_one] at h4
      refine h4.congr_exp ?_
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      push_cast
      ring
    refine ⟨κ' * β * κ * C i, h_modulus, fun t x y ↦ ?_⟩
    rw [List.range'_succ, List.map_cons, List.prod_cons, mul_apply_eq_comp]
    obtain ⟨x', hx'⟩ := h_tri.comp_mem_range i hi_lt t x
    set T : Module.End ℂ U := ((List.range' (i + 1) n).map (S t)).prod
    have gram_first : w t 0 * ⟪x', s (T y)⟫_ℂ = C i t * ⟪x, s (S t i (T y))⟫_ℂ := by
      rw [← (j (i + 1)).inner_map_map, hx', ← h_tri.first_adjoint i hi_lt, hS i hi_lt]
    have hw (k : ℕ) : (w t k : ℂ) ≠ 0 := by exact_mod_cast h_tri.weight_ne_zero t k
    calc
      ⟪weightedChain w a t i (n + 1) (j i x), weightedChain w a t i (n + 1) (j i (s y))⟫_ℂ =
          κ' t * β t * ((w t 0 * w t 1 * w t n / w t (n + 1) : ℝ) : ℂ) *
            (κ t * ((w t 0 * w t 1 ^ n / w t n : ℝ) : ℂ) * ⟪x', s (T y)⟫_ℂ) := by
        rw [h_tri.inner_weightedChain_succ hin_lt h_commutes h_adjoint hx', gram_next]
        rfl
      _ = κ' t * β t * κ t * ((w t 0 * w t 1 ^ (n + 1) / w t (n + 1) : ℝ) : ℂ) *
          (w t 0 * ⟪x', s (T y)⟫_ℂ) := by
        push_cast
        field_simp [hw n, hw (n + 1)]
        ring
      _ = (κ' * β * κ * C i) t * ((w t 0 * w t 1 ^ (n + 1) / w t (n + 1) : ℝ) : ℂ) *
          ⟪x, s (S t i (T y))⟫_ℂ := by
        rw [gram_first, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply]
        ring

end Abstract

/-- Let `triangleTransposedLift z ϑ i 0 Φ Ψ` be adjoint to `triangleLift z ϑ i 0` up to
`formNegEquiv`. If the copy of `v` in row `i + 1` is the transposed lift of the lift of the copy of
the base form `y` in row `i`, then `⟪v, x⟫ = ⟪a y, a x⟫` for `a = triangleFirstLift`, so `v` is a
base form and `v = 0` only if `y = 0`. -/
lemma mem_triangleBase_of_eq_triangleTransposedLift' {P : Parameters} (D : Data P)
    {z : Bool} {i : ℕ} (h : i < D.m) {ϑ : D.MFoldTwist} {Φ : D.EdgePoly z 0 (0 + 1)}
    {Ψ : D.EdgeDatum z ϑ 0 (0 + 1)}
    (h_adj : ∀ (y : D.TriangleForm z i 0) (x : D.TriangleForm z i 1),
      ⟪x, D.triangleLift z ϑ i 0 y⟫ =
        ⟪D.triangleTransposedLift z ϑ i 0 Φ Ψ x, formNegEquiv _ _ y⟫)
    {y : D.triangleBase z} {v : D.TriangleForm z 0 0}
    (hv : D.triangleNegEquiv z (i + 1) v =
      D.triangleTransposedLift z ϑ i 0 Φ Ψ (D.triangleLift z ϑ i 0 (D.triangleEmbedding z i y))) :
    v ∈ D.triangleBase z ∧ (v = 0 → y = 0) := by
  have h_pair (x : D.TriangleForm z 0 0) :
      ⟪v, x⟫ = ⟪D.triangleFirstLift z ϑ i y, D.triangleFirstLift z ϑ i x⟫ := by
    rw [← (D.triangleNegEquiv z (i + 1)).inner_map_map, hv]
    exact (h_adj (D.triangleNegEquiv z i x) _).symm
  obtain ⟨C, h_lift⟩ := D.exists_hasSum_inner_triangleFirstLift z i h
  obtain ⟨h_level, -⟩ := h_lift ϑ y
  exact h_level v h_pair


/-- There are linear maps `d`, the descents, from `(i, n + 1)` to `(i + 1, n)` with the following
properties. With the theta lifts `triangleLift` from `(i, n)` to `(i, n + 1)`, the group orders
`triangleGLCard` as weights and the embeddings `triangleEmbedding` at `(i, 0)` of the forms at
`(0, 0)` fixed by the base level, they form a `TauCeti.IsArrowTriangle` of size `D.m`: each square
commutes up to a constant, on the copies of the base forms the first lift is adjoint to the first
descent, and their composite maps the copy in row `i` injectively to that in row `i + 1`. For
`z = false` the squares satisfy `HasSquareModuli`: their constants have the moduli `quotientRatio`
in the sense of `HasAbsUpToNormPower`, and the descent of the adjoint image of a form under the
upper lift is a multiple of the adjoint image of its descent under the lower lift, by a constant of
modulus `1` in the sense of `HasAbsUpToNormPower`. -/
theorem exists_isTriangle {P : Parameters} (D : Data P) (z : Bool) :
    ∃ d : D.MFoldTwist → ∀ i n : ℕ, D.TriangleForm z i (n + 1) →ₗ[ℂ] D.TriangleForm z (i + 1) n,
      TauCeti.IsArrowTriangle D.m (fun ϑ n ↦ (D.triangleGLCard z ϑ n : ℝ))
        (D.triangleLift z) d (D.triangleEmbedding z) ∧
      (z = false →
        HasSquareExps D D.m (fun ϑ n ↦ (D.triangleGLCard z ϑ n : ℝ)) (D.triangleLift z) d) := by
  -- The datum at `n = 0` makes the descent the adjoint of the lift; `nextDatum` gives the others.
  choose! Φ h_left_pair using fun (i n : ℕ) (h : i + n < D.m) ↦ D.exists_isLeftPair z h
  have h_adjoint_datum (i : ℕ) (h : i + 0 < D.m) (ϑ : D.MFoldTwist) :
      ∃ Ψ : D.EdgeDatum z ϑ 0 1, ∀ (y : D.TriangleForm z i 0) (x : D.TriangleForm z i 1),
        ⟪x, D.triangleLift z ϑ i 0 y⟫ = ⟪D.triangleTransposedLift z ϑ i 0 (Φ i 0) Ψ x,
          formNegEquiv _ _ y⟫ :=
    (D.isEdgeFamily_triangleKernel z h).exists_inner_modLift_eq_inner_modTransposedLift
      (D.gridSpace i z 0 0)
      (D.gridSpace i z 0 (0 + 1)) (h_left_pair i 0 h) ϑ
        (pointDatum (triangleModulus z ϑ).ResidueRing)
  choose! Ψ₀ h_adjoint using h_adjoint_datum
  -- the datum of the descent at `(i, n)` is defined by recursion on `n`
  let e (ϑ : D.MFoldTwist) (i : ℕ) : ∀ n : ℕ, D.EdgeDatum z ϑ n (n + 1) :=
    Nat.rec (Ψ₀ i ϑ) fun _ ↦ nextDatum
  let d (ϑ : D.MFoldTwist) (i n : ℕ) : D.TriangleForm z i (n + 1) →ₗ[ℂ] D.TriangleForm z (i + 1)
    n :=
    D.triangleTransposedLift z ϑ i n (Φ i n) (e ϑ i n)
  -- the first commutation relation
  have h_square (i n : ℕ) (h : i + (n + 1) < D.m) : ∃ β : D.MFoldTwist → ℂ,
      SquareCommutes (fun ϑ n ↦ (D.triangleGLCard z ϑ n : ℝ)) (D.triangleLift z) d i n β ∧
      (z = false → HasNormPow D ((D.t ^ 2 : ℕ) : ℤ) β (D.quotientRatio (i + 1) (i + 1 + n + 1))) := by
    obtain ⟨β, h_comm, hβ⟩ :=
      HookRH.ExactExchange.exists_triangleLift_triangleTransposedLift_comm D z h (h_left_pair i n h.le)
        (h_left_pair i (n + 1) h)
    refine ⟨β, squareCommutes_iff.2 (fun ϑ y ↦ ext_inner_left ℂ fun x ↦ ?_), hβ⟩
    rw [inner_smul_right, inner_smul_right, div_eq_inv_mul, ← map_inv₀]
    -- the datum `e ϑ i (n + 1)` is by definition `nextDatum (e ϑ i n)`
    simpa only [RCLike.ofReal_natCast] using! h_comm ϑ (e ϑ i n) y x
  -- Nonzero weights, commuting squares, adjointness, return to the base and injectivity.
  refine ⟨d, ⟨fun ϑ n ↦ by exact_mod_cast (NeZero.ne (D.triangleGLCard z ϑ n)),
    fun i n h ↦ ?_, fun i h ϑ y ↦ ?_, fun i h ϑ y ↦ ?_, fun i h ϑ y hy ↦ ?_⟩, ?_⟩
  · obtain ⟨β, h_comm, -⟩ := h_square i n h
    exact ⟨β, h_comm⟩
  · -- the adjointness holds by the choice of the datum at `n = 0`
    exact h_adjoint i h ϑ (D.triangleEmbedding z i y)
  · obtain ⟨v, hv⟩ := (D.triangleNegEquiv z (i + 1)).surjective
      (d ϑ i 0 (D.triangleLift z ϑ i 0 (D.triangleEmbedding z i y)))
    obtain ⟨hv_mem, -⟩ := mem_triangleBase_of_eq_triangleTransposedLift' D h (h_adjoint i h ϑ) hv
    exact ⟨⟨v, hv_mem⟩, hv⟩
  · obtain ⟨-, h_inj⟩ := mem_triangleBase_of_eq_triangleTransposedLift' D h (h_adjoint i h ϑ)
      (by rw [hy, map_zero] : D.triangleNegEquiv z (i + 1) 0 = d ϑ i 0 (D.triangleLift z ϑ i 0 _))
    exact h_inj rfl
  · rintro rfl
    refine ⟨fun i n h ↦ ?_, fun i n h ↦ ?_⟩
    · obtain ⟨β, h_comm, hβ⟩ := h_square i n h
      exact ⟨β, hβ rfl, h_comm⟩
    · -- the second commutation relation
      obtain ⟨κ, hκ, h_adj⟩ :=
        HookRH.ExactExchange.exists_triangleTransposedLift_adjoint_comm D h (h_left_pair i n h.le)
          (h_left_pair i (n + 1) h)
      refine ⟨κ, hκ, squareAdjoint_iff.2 fun ϑ x ↦ ?_⟩
      obtain ⟨x', hx'⟩ := D.exists_inner_triangleLift_eq false ϑ h x
      exact ⟨x', hx', h_adj ϑ (e ϑ i n) x x' hx'⟩


end HookRH.ExactTriangle

end
