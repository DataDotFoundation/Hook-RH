/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Complements.CentredIntegrated
import Lib.Adelic.Reduction.FirstMinimumShortBases
import Lib.General.Analysis.PackingAndSobolev

/-!
# The lattice estimates of the theta kernel in the homogeneous coordinates

`New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean` bounds sums over a lattice of the Fock
coordinates `New.realCoord (V.vecAtPoint y) = y_w / κ_w` of rational vectors
(`New.Rows.le_norm_realCoord`, `New.Rows.tsum_inv_norm_realCoord_pow_le`). Its hypothesis is one
inequality per infinite place, `m |Φ_w c| ≤ κ_w⁻¹ λ` with `κ_w⁻¹ = √(2π Im Φ_w(ȷ))` and `λ` the
first minimum, with a different right side at every place.

In the homogeneous coordinate `centredCoord y = y_w / κ̄` the same argument runs with the
place-independent right side `κ̄⁻¹ λ`:

* `le_norm_centredCoord`, `le_norm_centredCoord_sub`: the nonzero points, and the differences of
  points, of `c⁻¹ Λ` have homogeneous coordinates of norm at least `m`, if
  `m |Φ_w c| ≤ κ̄⁻¹ λ` at every place.
* `tsum_inv_norm_centredCoord_pow_le`: the packing bound `∑ |y|^{-2q} ≤ (5/m)^{2q}`.

Since `∏_w κ_w = κ̄^f` (`HookRH.CentredAdelicSum.prod_relScale`), the two families of right sides
have the same geometric mean; the homogeneous one replaces the per-place thresholds by their mean.
`relScale_eq_one_iff` says exactly when the two hypotheses coincide.
-/

open NumberField New WeilData Space

namespace HookRH.CentredAdelicSum

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- `κ̄⁻¹`, the common counterpart of the per-place factors `κ_w⁻¹ = √(2π Im Φ_w(ȷ))`. -/
theorem commonScale_inv_pos : 0 < (commonScale E)⁻¹ := inv_pos.2 (commonScale_pos E)

/-- **Lattice points are far in the homogeneous coordinates.** Let `c ≠ 0` and `m > 0` satisfy
`m |Φ_w c| ≤ κ̄⁻¹ λ` at every infinite place `w`, with `λ = V.firstMinimum`. If `y ≠ 0` and `c y`
lies in the lattice, then `‖centredCoord (V.vecAtPoint y)‖ ≥ m`. -/
theorem le_norm_centredCoord {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} (V : Space E ι ε)
    {c : E} (hc_ne : c ≠ 0) {m : ℝ} (hm_pos : 0 < m)
    (hm : ∀ w : InfinitePlace E, m * ‖Φ w c‖ ≤ (commonScale E)⁻¹ * V.firstMinimum)
    {y : ι → E} (hy_mem : c • y ∈ V.baseLattice) (hy_ne : y ≠ 0) :
    m ≤ ‖WithLp.toLp 2 (centredCoord E ι (V.vecAtPoint y))‖ := by
  have hκ : (0 : ℝ) < commonScale E := commonScale_pos E
  refine le_of_mul_le_mul_right ?_ V.firstMinimum_pos
  calc m * V.firstMinimum ≤ ‖m • V.archCoords (c • y)‖ := by
        grw [norm_smul_of_nonneg hm_pos.le, firstMinimum_le hy_mem (smul_ne_zero hc_ne hy_ne)]
    _ ≤ ‖V.firstMinimum • WithLp.toLp 2 (centredCoord E ι (V.vecAtPoint y))‖ := by
      simp only [EuclideanSpace.norm_eq]
      gcongr with ⟨w, i⟩
      calc _ = m * ‖Φ w c‖ * ‖(V.vecAtPoint y i).1 w‖ := by
            simp [abs_of_nonneg, hm_pos.le, archCoords, mul_assoc]
        _ ≤ (commonScale E)⁻¹ * V.firstMinimum * ‖(V.vecAtPoint y i).1 w‖ := by grw [hm w]
        _ = _ := by
          simp [abs_of_nonneg, centredCoord, V.firstMinimum_pos.le, hκ.le, field]
    _ = _ := by simp [norm_smul, V.firstMinimum_pos.le, mul_comm]

/-- The homogeneous coordinates of distinct points of `c⁻¹ Λ` are at distance at least `m`. -/
theorem le_norm_centredCoord_sub {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}
    (V : Space E ι ε) {c : E} (hc_ne : c ≠ 0) {m : ℝ} (hm_pos : 0 < m)
    (hm : ∀ w : InfinitePlace E, m * ‖Φ w c‖ ≤ (commonScale E)⁻¹ * V.firstMinimum)
    {y z : ι → E} (hy_mem : c • y ∈ V.baseLattice) (hz_mem : c • z ∈ V.baseLattice) (hyz : y ≠ z) :
    m ≤ ‖WithLp.toLp 2 (centredCoord E ι (V.vecAtPoint y)) -
      WithLp.toLp 2 (centredCoord E ι (V.vecAtPoint z))‖ := by
  have diff_far : m ≤ ‖WithLp.toLp 2 (centredCoord E ι (V.vecAtPoint (y - z)))‖ :=
    le_norm_centredCoord V hc_ne hm_pos hm (by simpa [smul_sub] using sub_mem hy_mem hz_mem)
      (sub_ne_zero.2 hyz)
  simpa [← sub_div, centredCoord, EuclideanSpace.norm_eq] using diff_far

/-- **The packing bound in the homogeneous coordinates.** Under the place-uniform hypothesis
`m |Φ_w c| ≤ κ̄⁻¹ λ`, for `q` larger than the number of coordinates, `∑ |y|^{-2q}` over the nonzero
`y` with `c y` in the lattice converges and is at most `(5/m)^{2q}`, with `|y|` the norm of
`centredCoord (V.vecAtPoint y)`. -/
theorem tsum_inv_norm_centredCoord_pow_le {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}
    (V : Space E ι ε) {c : E} (hc_ne : c ≠ 0) {m : ℝ} (hm_pos : 0 < m)
    (hm : ∀ w : InfinitePlace E, m * ‖Φ w c‖ ≤ (commonScale E)⁻¹ * V.firstMinimum)
    {q : ℕ} (hq : Fintype.card (InfinitePlace E × ι) < q) :
    (∀ y : {y : ι → E | c • y ∈ V.baseLattice ∧ y ≠ 0},
      m ≤ ‖WithLp.toLp 2 (centredCoord E ι (V.vecAtPoint y))‖) ∧
    Summable (fun y : {y : ι → E | c • y ∈ V.baseLattice ∧ y ≠ 0} ↦
      ‖WithLp.toLp 2 (centredCoord E ι (V.vecAtPoint y))‖⁻¹ ^ (2 * q)) ∧
    ∑' y : {y : ι → E | c • y ∈ V.baseLattice ∧ y ≠ 0},
      ‖WithLp.toLp 2 (centredCoord E ι (V.vecAtPoint y))‖⁻¹ ^ (2 * q) ≤ (5 / m) ^ (2 * q) := by
  let L : Set (ι → E) := {y | c • y ∈ V.baseLattice ∧ y ≠ 0}
  let f (y : L) : EuclideanSpace ℂ (InfinitePlace E × ι) :=
    WithLp.toLp 2 (centredCoord E ι (V.vecAtPoint y))
  have h_far : ∀ y : L, m ≤ ‖f y‖ := fun ⟨_, hy, hy_ne⟩ ↦
    le_norm_centredCoord V hc_ne hm_pos hm hy hy_ne
  have h_sep : Pairwise fun y z : L ↦ m ≤ ‖f y - f z‖ := fun ⟨_, hy, _⟩ ⟨_, hz, _⟩ hyz ↦
    le_norm_centredCoord_sub V hc_ne hm_pos hm hy hz (Subtype.coe_ne_coe.2 hyz)
  have h_dim : Module.finrank ℝ (EuclideanSpace ℂ (InfinitePlace E × ι)) + 2 ≤ 2 * q := by
    simpa [finrank_real_of_complex, ← mul_add_one, le_of_lt] using hq
  exact ⟨h_far, tsum_inv_pow_le_of_separated hm_pos h_sep h_far h_dim⟩

end HookRH.CentredAdelicSum
