import New.Reduction.Lattices.TwistedLattice

/-!
# The Gram determinant of the lifts, place by place

The GRH formalisation bounds the Gram determinant of the lifts of a family of target forms from
both sides (`New/Reduction/MainInequality.lean`: "one covolume, corrected by an index, is bounded
from both sides"). It measures that determinant in two languages:

* at the archimedean places, the conjugates `σ : ℂ ≃+* ℂ`, by the covolume
  (`New.TwistedLattice.CovolumeLe`), for the untwisted lift `Θ₁`;
* at the finite places, the pairs `ι ∣ ℓ` of a prime and an isomorphism `ℂ ≃ ℚ̄_ℓ`, by the index
  (`New.TwistedLattice.IndexLe`), an integral matrix with determinant of bounded valuation, for a
  twist `ξ_ι` chosen at each prime;

and joins them in `New.TwistedLattice.covolume_add_index_nonneg` ("a twist for each prime") through
the product formula `TauCeti.PrimePadicIso.HeightLe.nonneg_of_one`.

This file states that argument homogeneously over all places.

* `Place`: the places of `ℂ` seen by the proof, archimedean (`σ`) or finite (`ι`), with the
  absolute value `absAt` and the local twist `twistAt θ` (`1` at `σ`, `θ ι` at `ι`).
* `gramAt L θ y v`: the Gram determinant of the family `y` under the local lift `Θ_{twistAt θ v}`.
* `LocalGramLe L θ y b`: the local bound `|gramAt v|_v ≤ e^{b v}` at every place `v`.
* `localGramLe_of_covolumeLe_of_indexLe`: the covolume supplies the local bounds at the archimedean
  places and the index those at the finite places, with total budget `c + 2 δ`.
* `gram_product_formula`: for a basis, local bounds at every place with budget `c + d`, together with
  a bound `b_vol` on the height of the twist ratios `Z(1) / Z(ξ_ι)`, give `0 ≤ c + d + b_vol`: the
  product formula for the Gram determinant.
* `covolume_add_index_nonneg_basis`: Theorem C for a basis, as the composite of the two.
-/

open Finset Matrix Module Real InnerProductSpace
open New TauCeti TauCeti.PrimePadicIso

namespace HookRH.GramPlaces

/-- The places of `ℂ` seen by the proof: an automorphism `σ` of `ℂ` (archimedean) or a pair `ι` of
a prime `ℓ` and an isomorphism `ℂ ≃ ℚ̄_ℓ` (finite). -/
abbrev Place : Type := (ℂ ≃+* ℂ) ⊕ PrimePadicIso

/-- The absolute value at a place: `‖σ x‖` at `σ`, `‖ι x‖_ℓ` at `ι`. -/
noncomputable def absAt : Place → ℂ → ℝ
  | .inl σ, x => ‖σ x‖
  | .inr ι, x => ‖ι.iso x‖

/-- The twist used at a place: the trivial twist at the archimedean places, `θ ι` at `ι`. -/
def twistAt {T : Type} [One T] (θ : PrimePadicIso → T) : Place → T
  | .inl _ => 1
  | .inr ι => θ ι

section

variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [One T]
  (L : TwistedLattice V T) (θ : PrimePadicIso → T)

/-- The Gram determinant of the family `y` under the lift for the twist used at the place `v`. -/
noncomputable def gramAt {S : Type} [Fintype S] [DecidableEq S] (y : S → V) (v : Place) : ℂ :=
  (gram ℂ (L.lift (twistAt θ v) ∘ y)).det

/-- **Local bounds for the Gram determinant at every place**: `|gramAt v|_v ≤ e^{b v}`. -/
def LocalGramLe {S : Type} [Fintype S] [DecidableEq S] (y : S → V) (b : Place → ℝ) : Prop :=
  ∀ v : Place, absAt v (gramAt L θ y v) ≤ exp (b v)

/-- The local bounds `b` have budget `c + d`: at most `c` at every archimedean place, and at most
`e ℓ` at every finite place above `ℓ`, with `∑ e ℓ ≤ d` over every finite set of primes. -/
def BudgetLe (b : Place → ℝ) (c d : ℝ) : Prop :=
  (∀ σ : ℂ ≃+* ℂ, b (.inl σ) ≤ c) ∧
    ∃ e : ℕ → ℝ, (∀ ι : PrimePadicIso, b (.inr ι) ≤ e ι.prime) ∧
      ∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) → ∑ l ∈ U, e l ≤ d

variable {L θ}

/-- **The two kinds of places supply the local bounds.** If `y` has covolume at most `c` and index
at most `δ`, and every `θ ι` is allowed at the prime of `ι`, then the Gram determinant of `y` has
local bounds at every place with budget `c + 2 δ`: `c` at the archimedean places (the covolume),
`2 δ_ℓ log ℓ` at the places above `ℓ` (the index). -/
theorem localGramLe_of_covolumeLe_of_indexLe {n : ℕ} {y : Fin n → V} {c δ : ℝ}
    (hc : L.CovolumeLe y c) (hδ : L.IndexLe y δ)
    (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι)) :
    ∃ b : Place → ℝ, LocalGramLe L θ y b ∧ BudgetLe b c (2 * δ) := by
  obtain ⟨e, -, he_sum, h_carries⟩ := hδ
  refine ⟨fun v => match v with
    | .inl _ => c
    | .inr ι => 2 * (e ι.prime * log ι.prime), ?_, fun σ => le_rfl,
      fun l => 2 * (e l * log l), fun ι => le_rfl, fun U hU => ?_⟩
  · rintro (σ | ι)
    · exact hc.norm_map_det_gram_le σ
    · obtain ⟨⟨u, hu⟩, ⟨u', hu'⟩⟩ := h_carries ι, h_carries ι.conj
      have h := L.norm_pow_mul_det_gram_le (z := (Fin.elim0 : Fin 0 → V)) (γ := 1) (hθ ι) hu hu'
        (fun i => i.elim0) (fun i => i.elim0)
      have h_elim : (gram ℂ (L.lift (θ ι) ∘ Sum.elim y (Fin.elim0 : Fin 0 → V))).det =
          (gram ℂ (L.lift (θ ι) ∘ y)).det := by
        have h_eq : (gram ℂ (L.lift (θ ι) ∘ Sum.elim y (Fin.elim0 : Fin 0 → V))) =
            (gram ℂ (L.lift (θ ι) ∘ y)).submatrix (Equiv.sumEmpty (Fin n) (Fin 0))
              (Equiv.sumEmpty (Fin n) (Fin 0)) := by
          ext (i | i) (k | k) <;> first | exact i.elim0 | exact k.elim0 | rfl
        rw [h_eq, det_submatrix_equiv_self]
      simp only [absAt, gramAt, twistAt]
      convert h using 3
      rw [pow_zero, one_mul, h_elim]
      rfl
  · simpa [← mul_sum] using he_sum U hU

end

section ProductFormula

variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] [One T]
  {L : TwistedLattice V T} {θ : PrimePadicIso → T}

/-- **The product formula for the Gram determinant.** Let `y` be a basis of `V`, with the
untwisted lift injective and the selected volumes `Z(θ ι)` nonzero. If the Gram determinant of `y`
has local bounds at every place with budget `c + d`, and the twist ratios `Z(1) / Z(θ ι)` have
height at most `b_vol`, then `0 ≤ c + d + b_vol`. -/
theorem gram_product_formula {n : ℕ} {y : Fin n → V} (h_inj : Function.Injective (L.lift 1))
    (h_indep : LinearIndependent ℂ y) (h_card : finrank ℂ V = n)
    (h_volume_ne : ∀ ι : PrimePadicIso, L.volume (θ ι) ≠ 0)
    {b : Place → ℝ} {c d b_vol : ℝ} (hb : LocalGramLe L θ y b) (h_budget : BudgetLe b c d)
    (hZ : HeightLe (fun ι : PrimePadicIso ↦ L.volume 1 / L.volume (θ ι)) b_vol) :
    0 ≤ c + d + b_vol := by
  obtain ⟨h_arch, e, h_fin, he_sum⟩ := h_budget
  let G (ξ : T) : ℂ := (gram ℂ (L.lift ξ ∘ y)).det
  have hG (ξ : T) : G ξ = L.volume ξ * (gram ℂ y).det :=
    det_gram_comp (L.lift ξ) _ (by simpa using h_card)
  have h_gram_ne : (gram ℂ y).det ≠ 0 := det_gram_ne_zero_iff_linearIndependent.2 h_indep
  -- The archimedean places bound the inverse of the untwisted Gram determinant.
  have h_inv : HeightLe (fun _ ↦ (G 1)⁻¹) c :=
    .inv_const fun σ => (hb (.inl σ)).trans (exp_le_exp.2 (h_arch σ))
  -- The finite places bound the Gram determinants of the local twists.
  have h_fin_ht : HeightLe (fun ι ↦ G (θ ι)) d :=
    .of_le (e := e) he_sum fun ι => (hb (.inr ι)).trans (exp_le_exp.2 (h_fin ι))
  -- Their product is the twist ratio `Z(θ ι) / Z(1)`, which `hZ` inverts.
  have h_one : HeightLe 1 (c + d + b_vol) := by
    convert (h_inv.mul h_fin_ht).mul hZ using 1
    funext ι
    simp only [Pi.mul_apply, Pi.one_apply, hG]
    have h1 : L.volume 1 ≠ 0 := TwistedLattice.volume_ne_zero h_inj
    field_simp [h1, h_volume_ne ι, h_gram_ne]
  exact h_one.nonneg_of_one

/-- **Theorem C for a basis, place by place.** For a basis `y` with covolume at most `c` and index at
most `δ`, the covolume and the index give local bounds for the Gram determinant at every place
(`localGramLe_of_covolumeLe_of_indexLe`), and the product formula
(`gram_product_formula`) gives `0 ≤ c + 2 δ + b_vol`. This is
`New.TwistedLattice.covolume_add_index_nonneg` when the family is already a basis. -/
theorem covolume_add_index_nonneg_basis {n : ℕ} {y : Fin n → V}
    (h_inj : Function.Injective (L.lift 1)) (h_indep : LinearIndependent ℂ y)
    (h_card : finrank ℂ V = n) (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    (h_volume_ne : ∀ ι : PrimePadicIso, L.volume (θ ι) ≠ 0) {c δ b_vol : ℝ}
    (hc : L.CovolumeLe y c) (hδ : L.IndexLe y δ)
    (hZ : HeightLe (fun ι : PrimePadicIso ↦ L.volume 1 / L.volume (θ ι)) b_vol) :
    0 ≤ c + 2 * δ + b_vol := by
  obtain ⟨b, hb, h_budget⟩ := localGramLe_of_covolumeLe_of_indexLe hc hδ hθ
  exact gram_product_formula h_inj h_indep h_card h_volume_ne hb h_budget hZ

end ProductFormula

end HookRH.GramPlaces
