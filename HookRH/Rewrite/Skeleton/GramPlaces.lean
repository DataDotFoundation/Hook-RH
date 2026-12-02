/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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
* `LocalTwistedLe`, `heightLe_twist_ratio`: the pattern for any number `Δ(ξ)` that depends on a
  twist: local bounds at the local twists of all places bound the height of `Δ(θ ι) / Δ(1)`.
* Completing a family to a basis: `LocalClearedGramLe` allows a clearing factor `λ_v` at each place
  (`clearAt γ n'`: `1` at the archimedean places, `|γ_ι|^{2n'}` at `ι`, for the denominators `γ_ι` of
  the `n'` added vectors). `localClearedGramLe_completion` supplies the local bounds of the completed
  family, `cleared_gram_product_formula` is the product formula with clearing factors, and
  `covolume_add_index_nonneg_places` proves the conclusion of
  `New.TwistedLattice.covolume_add_index_nonneg`, under its hypotheses, by this route.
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

/-- **Local bounds with a clearing factor**: `|λ_v · gramAt v|_v ≤ e^{b v}` at every place. The
factor `λ_v` clears the denominators of the vectors that complete a family to a basis; it is `1`
where nothing is cleared. -/
def LocalClearedGramLe {S : Type} [Fintype S] [DecidableEq S] (lam : Place → ℂ) (y : S → V)
    (b : Place → ℝ) : Prop :=
  ∀ v : Place, absAt v (lam v * gramAt L θ y v) ≤ exp (b v)

/-- The clearing factor of `n'` added vectors with denominators `γ_ι`: `1` at the archimedean
places, `|γ_ι|^{2 n'}` at `ι`. -/
noncomputable def clearAt (γ : PrimePadicIso → ℂ) (n' : ℕ) : Place → ℂ
  | .inl _ => 1
  | .inr ι => ((‖γ ι‖ : ℂ) ^ 2) ^ n'

variable {L θ}

/-- Without a clearing factor the two notions agree. -/
theorem localClearedGramLe_one_iff {S : Type} [Fintype S] [DecidableEq S] {y : S → V}
    {b : Place → ℝ} : LocalClearedGramLe L θ (fun _ => 1) y b ↔ LocalGramLe L θ y b := by
  simp [LocalClearedGramLe, LocalGramLe]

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

/-- **The local bounds for a completed family.** Let `y` have covolume at most `c` and index at most
`δ`, and complete it by `z_1, …, z_n'` with `⟨σ Θ₁ z_i, σ Θ₁ z_i⟩ ≤ e^{b_short}` at every `σ` and
`γ_ι Θ_{θ ι} z_i` integral at `ι` and at `ῑ`. Then the Gram determinant of `y, z` has local bounds,
cleared by `clearAt γ n'`, at every place: `c + n' b_short` at the archimedean places (covolume and
Hadamard), `2 δ_ℓ log ℓ` above `ℓ` (index and denominators). -/
theorem localClearedGramLe_completion {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V} {c δ b_short : ℝ}
    (hc : L.CovolumeLe y c) (hδ : L.IndexLe y δ)
    (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι)) {γ : PrimePadicIso → ℂ}
    (hz_int : ∀ (ι : PrimePadicIso) (i : Fin n'), γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι)
    (hz_conj : ∀ (ι : PrimePadicIso) (i : Fin n'),
      γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι.conj)
    (hz_short : ∀ (i : Fin n') (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ exp b_short) :
    ∃ b : Place → ℝ, LocalClearedGramLe L θ (clearAt γ n') (Sum.elim y z) b ∧
      BudgetLe b (c + n' * b_short) (2 * δ) := by
  obtain ⟨e, -, he_sum, h_carries⟩ := hδ
  have h_cov : L.CovolumeLe (Sum.elim y z) (c + n' * b_short) :=
    hc.sumElim (TwistedLattice.covolumeLe_of_normSqAt_le hz_short)
  refine ⟨fun v => match v with
    | .inl _ => c + n' * b_short
    | .inr ι => 2 * (e ι.prime * log ι.prime), ?_, fun σ => le_rfl,
      fun l => 2 * (e l * log l), fun ι => le_rfl, fun U hU => ?_⟩
  · rintro (σ | ι)
    · have h := h_cov.norm_map_det_gram_le σ
      simp only [absAt, clearAt, gramAt, twistAt, one_mul]
      convert h using 3
      rfl
    · obtain ⟨⟨u, hu⟩, ⟨u', hu'⟩⟩ := h_carries ι, h_carries ι.conj
      have h := L.norm_pow_mul_det_gram_le (hθ ι) hu hu' (hz_int ι) (hz_conj ι)
      simp only [absAt, clearAt, gramAt, twistAt]
      convert h using 4
      rfl
  · simpa [← mul_sum] using he_sum U hU

end

section TwistRatio

/-- **Local bounds for a number that depends on the twist**: at every place `v`, the number `Δ` at
the local twist of `v` (`1` at an archimedean place, `θ ι` at `ι`) is at most `e^{b v}` for the
absolute value of `v`. -/
def LocalTwistedLe {T : Type} [One T] (θ : PrimePadicIso → T) (Δ : T → ℂ) (b : Place → ℝ) : Prop :=
  ∀ v : Place, absAt v (Δ (twistAt θ v)) ≤ exp (b v)

/-- **The height of a twist ratio from local bounds.** If `Δ` has local bounds at every place, at
the local twists, with budget `c + d`, and `Δ 1 ≠ 0`, then the family of ratios `Δ (θ ι) / Δ 1` has
height at most `c + d`. This is the common pattern of the two determinants of the lower bound: the
Gram determinant of the lifts (Theorem C) and the comparison determinant of one lift
(`HookRH/Rewrite/Skeleton/LiftCostPlaces.lean`). -/
theorem heightLe_twist_ratio {T : Type} [One T] {θ : PrimePadicIso → T} {Δ : T → ℂ}
    {b : Place → ℝ} {c d : ℝ} (hΔ : LocalTwistedLe θ Δ b) (h_budget : BudgetLe b c d)
    (h_one : Δ 1 ≠ 0) :
    HeightLe (fun ι ↦ Δ (θ ι) / Δ 1) (c + d) := by
  obtain ⟨h_arch, e, h_fin, he_sum⟩ := h_budget
  refine .of_mul_le (H := Δ 1) h_one (α := c)
    (fun σ => (hΔ (.inl σ)).trans (exp_le_exp.2 (h_arch σ))) e (fun ι => ?_)
    (fun U hU => by linarith [he_sum U hU])
  rw [mul_div_cancel₀ _ h_one]
  exact (hΔ (.inr ι)).trans (exp_le_exp.2 (h_fin ι))

end TwistRatio

section ProductFormula

variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] [One T]
  {L : TwistedLattice V T} {θ : PrimePadicIso → T}

/-- **The product formula for the Gram determinant, with clearing factors.** Let `w` be a basis of
`V`, with the untwisted lift injective and the selected volumes `Z(θ ι)` nonzero. Let the Gram
determinant of `w` have local bounds at every place, cleared by `λ` (`1` at the archimedean places,
nonzero at the finite ones), with budget `c + d`. If the family `λ_ι⁻¹` has height at most `b_clear`
and the twist ratios `Z(1) / Z(θ ι)` have height at most `b_vol`, then
`0 ≤ c + d + b_clear + b_vol`. -/
theorem cleared_gram_product_formula {S : Type} [Fintype S] [DecidableEq S] {w : S → V}
    (h_inj : Function.Injective (L.lift 1)) (h_indep : LinearIndependent ℂ w)
    (h_card : finrank ℂ V = Fintype.card S)
    (h_volume_ne : ∀ ι : PrimePadicIso, L.volume (θ ι) ≠ 0)
    {lam : Place → ℂ} (h_lam_arch : ∀ σ : ℂ ≃+* ℂ, lam (.inl σ) = 1)
    (h_lam_ne : ∀ ι : PrimePadicIso, lam (.inr ι) ≠ 0)
    {b : Place → ℝ} {c d b_clear b_vol : ℝ} (hb : LocalClearedGramLe L θ lam w b)
    (h_budget : BudgetLe b c d)
    (h_lam : HeightLe (fun ι : PrimePadicIso ↦ (lam (.inr ι))⁻¹) b_clear)
    (hZ : HeightLe (fun ι : PrimePadicIso ↦ L.volume 1 / L.volume (θ ι)) b_vol) :
    0 ≤ c + d + b_clear + b_vol := by
  obtain ⟨h_arch, e, h_fin, he_sum⟩ := h_budget
  let G (ξ : T) : ℂ := (gram ℂ (L.lift ξ ∘ w)).det
  have hG (ξ : T) : G ξ = L.volume ξ * (gram ℂ w).det :=
    det_gram_comp (L.lift ξ) _ (by simpa using h_card)
  have h_gram_ne : (gram ℂ w).det ≠ 0 := det_gram_ne_zero_iff_linearIndependent.2 h_indep
  -- The archimedean places bound the inverse of the untwisted Gram determinant.
  have h_inv : HeightLe (fun _ ↦ (G 1)⁻¹) c := .inv_const fun σ => by
    have h := (hb (.inl σ)).trans (exp_le_exp.2 (h_arch σ))
    simp only [absAt, gramAt, twistAt, h_lam_arch σ, one_mul] at h
    convert h using 3
    rfl
  -- The finite places bound the cleared Gram determinants of the local twists.
  have h_fin_ht : HeightLe (fun ι ↦ lam (.inr ι) * G (θ ι)) d :=
    .of_le (e := e) he_sum fun ι => (hb (.inr ι)).trans (exp_le_exp.2 (h_fin ι))
  -- With the clearing factors and the twist ratios, the product is one.
  have h_one : HeightLe 1 (c + d + b_clear + b_vol) := by
    convert ((h_inv.mul h_fin_ht).mul h_lam).mul hZ using 1
    funext ι
    simp only [Pi.mul_apply, Pi.one_apply, hG]
    have h1 : L.volume 1 ≠ 0 := TwistedLattice.volume_ne_zero h_inj
    field_simp [h1, h_volume_ne ι, h_gram_ne, h_lam_ne ι]
  exact h_one.nonneg_of_one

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
  have h_one : HeightLe (fun _ : PrimePadicIso ↦ (1 : ℂ)⁻¹) 0 := .inv_const fun σ => by simp
  have h := cleared_gram_product_formula h_inj h_indep (by simpa using h_card) h_volume_ne
    (lam := fun _ => 1) (fun σ => rfl) (fun ι => one_ne_zero)
    (localClearedGramLe_one_iff.2 hb) h_budget h_one hZ
  linarith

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

/-- **Theorem C, place by place.** The conclusion of `New.TwistedLattice.covolume_add_index_nonneg`,
under the same hypotheses, proved homogeneously: the covolume, the index and the completing
vectors give local bounds for the Gram determinant at every place
(`localClearedGramLe_completion`), and the product formula
(`cleared_gram_product_formula`) gives `0 ≤ c + 2 δ + n' (b_short + b_denom) + b_volume`. -/
theorem covolume_add_index_nonneg_places {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    (h_inj : Function.Injective (L.lift 1))
    (h_indep : LinearIndependent ℂ (Sum.elim y z)) (h_card : finrank ℂ V = n + n')
    (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    (h_volume_ne : ∀ ι : PrimePadicIso, L.volume (θ ι) ≠ 0)
    {c δ b_volume b_short b_denom : ℝ} (hc : L.CovolumeLe y c) (hδ : L.IndexLe y δ)
    {γ : PrimePadicIso → ℂ} (hγ_ne : ∀ ι, γ ι ≠ 0)
    (hz_int : ∀ (ι : PrimePadicIso) (i : Fin n'), γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι)
    (hz_conj : ∀ (ι : PrimePadicIso) (i : Fin n'),
      γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι.conj)
    (hz_short : ∀ (i : Fin n') (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ exp b_short)
    (hγ : HeightLe (fun ι : PrimePadicIso ↦ ((‖γ ι‖ : ℂ) ^ 2)⁻¹) b_denom)
    (hZ : HeightLe (fun ι : PrimePadicIso ↦ L.volume 1 / L.volume (θ ι)) b_volume) :
    0 ≤ c + 2 * δ + n' * (b_short + b_denom) + b_volume := by
  obtain ⟨b, hb, h_budget⟩ := localClearedGramLe_completion hc hδ hθ hz_int hz_conj hz_short
  have h_lam : HeightLe (fun ι : PrimePadicIso ↦ (clearAt γ n' (.inr ι))⁻¹) (n' * b_denom) := by
    convert hγ.pow n' using 1
    funext ι
    simp [clearAt, inv_pow]
  have h := cleared_gram_product_formula h_inj h_indep (by simpa using h_card) h_volume_ne
    (fun σ => rfl) (fun ι => by simp [clearAt, hγ_ne ι]) hb h_budget h_lam hZ
  linarith

end ProductFormula

end HookRH.GramPlaces
