import HookRH.CentredEstimates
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

Together with `HookRH/CentredEstimates.lean` this moves the sparse-theta-sum argument of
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
