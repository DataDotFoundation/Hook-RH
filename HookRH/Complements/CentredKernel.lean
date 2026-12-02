/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Complements.CentredEstimates
import New.OneLift.ComparisonOperator.ThetaKernelEstimates

/-!
# The theta-kernel coefficient in the homogeneous coordinates

`New.Rows.dataInner_traceChar` reads the pairing `⟨v ⊗ Ψ_t ⊗ vac, ϱ(z)(w ⊗ Ψ_t ⊗ vac)⟩` as a
finite factor times the Fock coefficient `⟨v, ϱ(realCoord z) w⟩` at the place-dependent coordinate
`realCoord z = z_∞ / κ_w`. This file reads the same coefficient on the relative Fock model at the
homogeneous coordinate `centredCoord z = z_∞ / κ̄`.

* `modelInner_modelEquiv`: `modelEquiv` is unitary, `⟨D^* v, D^* w⟩_rel = ⟨v, w⟩`.
* `fockInner_realHeisenbergOp_eq`: `⟨v, ϱ(realCoord z) w⟩ = ⟨D^* v, ϱ_rel(centredCoord z) D^* w⟩_rel`.
* `dataInner_traceChar_centred`: the pairing of the theta kernel in these terms.

Together with `HookRH/Complements/CentredEstimates.lean` this moves the sparse-theta-sum argument of
`ThetaKernelEstimates` to the homogeneous coordinate: the lattice condition becomes the same at
every place, and the relative scales `ρ_w` sit in the relative Fock model (whose Gaussian has width
`ρ_w` at the place `w`) instead of in the coordinate.
-/

open MeasureTheory NumberField New WeilData Space New.Heisenberg New.Heisenberg.IsVacuum Fock

namespace HookRH.CentredAdelicSum

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

/-- **`modelEquiv` is unitary**: the inner product of the relative model of the transported
vectors is the Fock inner product. -/
theorem modelInner_modelEquiv (v w : Model (realHeisenberg (realSigns E s))) :
    modelInner (modelEquiv E n s v) (modelEquiv E n s w) = fockInner v w := by
  rw [modelInner_apply, modelInner_apply]
  simp_rw [modelEquiv_apply]
  exact (measurePreserving_relInv E n s).integral_comp (relInv E n).measurableEmbedding
    (fun x => (starRingEnd ℂ) (v x) * w x)

/-- **The Fock coefficient at the homogeneous coordinate**: `⟨v, ϱ(realCoord z) w⟩` is the
coefficient of the transported vectors on the relative model at `centredCoord z = z_∞ / κ̄`. -/
theorem fockInner_realHeisenbergOp_eq (v w : Model (realHeisenberg (realSigns E s)))
    (z : n → 𝔸 E) :
    fockInner v (realHeisenbergOp (realCoord z) w) =
      modelInner (modelEquiv E n s v) (heisenbergOp (centredCoord E n z) (modelEquiv E n s w)) := by
  rw [← modelEquiv_heisenbergOp, relInv_centredCoord, modelInner_modelEquiv]

end HookRH.CentredAdelicSum

namespace HookRH.CentredAdelicSum

open New.Rows

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ}

/-- **The theta-kernel pairing in homogeneous coordinates**: a finite factor, the coefficient of
the relative Fock model at `centredCoord z`, and the vacuum indicator of the finite part. -/
theorem dataInner_traceChar_centred (S : Space E n s) (T : Space E n' s') {𝔪 : Modulus E}
    (t : Matrix n n' 𝔪.ResidueRing) (v w : fockSpace (realSigns E (homSigns s s')))
    (z : n' × n → 𝔸 E) :
    (S.hom T).dataInner (modDatum S T 𝔪 (traceChar t) v)
        ((S.hom T).ϱ z (modDatum S T 𝔪 (traceChar t) w)) =
      𝔪.liftFn (traceChar t ∘ vecToMatrix) (finCoord z) *
        (modelInner (modelEquiv E (n' × n) (homSigns s s') v)
            (heisenbergOp (centredCoord E (n' × n) z) (modelEquiv E (n' × n) (homSigns s s') w)) *
          vacuumFn (finVec (finCoord z))) := by
  rw [dataInner_traceChar, fockInner_realHeisenbergOp_eq]

end HookRH.CentredAdelicSum

/-! ## The decay of the relative coefficients -/

namespace HookRH.CentredAdelicSum

open MvPolynomial WithLp Matrix.Norms.L2Operator

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

omit [DecidableEq n] in
/-- **The cost of the relative scaling**: if every relative scale is at most `R`, then
`‖z‖ ≤ R ‖D z‖`, `D` the relative scaling by `ρ_w⁻¹`. -/
theorem norm_le_mul_norm_relInv {R : ℝ} (hR : ∀ w : InfinitePlace E, relScale E w ≤ R)
    (z : InfinitePlace E × n → ℂ) :
    ‖toLp 2 z‖ ≤ R * ‖toLp 2 (relInv E n z)‖ := by
  have hR0 : 0 ≤ R := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace E))
    exact (relScale_pos E w).le.trans (hR w)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq hR0, ← Real.sqrt_mul (sq_nonneg _),
    Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun p _ => ?_)
  have hρ := relScale_pos E p.1
  have hz : ‖z p‖ = relScale E p.1 * ‖relInv E n z p‖ := by
    rw [relInv_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      mul_inv_cancel_left₀ hρ.ne']
  rw [hz, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ.le (hR p.1) 2) (sq_nonneg _)

/-- **Decay of the relative coefficients.** For a homogeneous polynomial `P` of degree `d` with
Fock vector `v`, `σ ∈ U(ε)` and `z ≠ 0`, if every relative scale is at most `R`,
`|⟨D^* v, ϱ_rel(z) D^* ω(σ) v⟩_rel| ≤ ‖σ‖^{|ι|+2k} ⟨v, v⟩ (4(A+k))^k R^{2k} |z|^{-2k}`: the decay
of `New.Fock.norm_fockInner_realHeisenbergOp_le`, at the cost `R^{2k}` of the anisotropy of the
relative model. -/
theorem norm_modelInner_heisenbergOp_le [Nonempty (InfinitePlace E × n)]
    {P : MvPolynomial (InfinitePlace E × n) ℂ} {v : fockSpace (realSigns E s)}
    (σ : USign (n := InfinitePlace E × n) (realSigns E s)) (hv : v = polyVector (realSigns E s) P)
    {d A k : ℕ} (hP : ∀ (c : ℝ) (x : InfinitePlace E × n → ℂ), eval (c • x) P = c ^ d * eval x P)
    (hA : d + Fintype.card (InfinitePlace E × n) ≤ A) {R : ℝ}
    (hR : ∀ w : InfinitePlace E, relScale E w ≤ R) {z : InfinitePlace E × n → ℂ}
    (hz : 0 < ‖toLp 2 z‖) :
    ‖modelInner (modelEquiv E n s v) (heisenbergOp z (modelEquiv E n s (realWeil σ v)))‖ ≤
      ‖(σ : Matrix (InfinitePlace E × n) (InfinitePlace E × n) ℂ)‖ ^
          (Fintype.card (InfinitePlace E × n) + 2 * k) * (fockInner v v).re *
        (4 * (A + k)) ^ k * (R ^ (2 * k) * ‖toLp 2 z‖⁻¹ ^ (2 * k)) := by
  have h_le := norm_le_mul_norm_relInv (n := n) hR z
  have hR0 : 0 < R := by
    obtain ⟨⟨w, _⟩⟩ := (inferInstance : Nonempty (InfinitePlace E × n))
    exact (relScale_pos E w).trans_le (hR w)
  have hDz : 0 < ‖toLp 2 (relInv E n z)‖ :=
    pos_of_mul_pos_right (hz.trans_le h_le) hR0.le
  rw [← modelEquiv_heisenbergOp, modelInner_modelEquiv]
  refine (Fock.norm_fockInner_realHeisenbergOp_le (n := k) σ hv hP hA hDz).trans ?_
  have h_inv : ‖toLp 2 (relInv E n z)‖⁻¹ ≤ R * ‖toLp 2 z‖⁻¹ := by
    rw [inv_le_comm₀ hDz (by positivity), mul_inv, inv_inv]
    calc R⁻¹ * ‖toLp 2 z‖ ≤ R⁻¹ * (R * ‖toLp 2 (relInv E n z)‖) := by gcongr
      _ = _ := by field_simp
  have h_pow : ‖toLp 2 (relInv E n z)‖⁻¹ ^ (2 * k) ≤ R ^ (2 * k) * ‖toLp 2 z‖⁻¹ ^ (2 * k) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h_inv _
  have h_coef : 0 ≤ ‖(σ : Matrix (InfinitePlace E × n) (InfinitePlace E × n) ℂ)‖ ^
      (Fintype.card (InfinitePlace E × n) + 2 * k) * (fockInner v v).re * (4 * (A + k)) ^ k := by
    have : 0 ≤ (fockInner v v).re := by
      have h_pt (x : InfinitePlace E × n → ℂ) :
          (starRingEnd ℂ) (v x) * v x = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul']; push_cast; rfl
      rw [modelInner_apply]
      simp_rw [h_pt]
      rw [integral_complex_ofReal, Complex.ofReal_re]
      exact integral_nonneg fun x => sq_nonneg _
    positivity
  exact mul_le_mul_of_nonneg_left h_pow h_coef

end HookRH.CentredAdelicSum
