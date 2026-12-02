/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.InfinitePlaces.Bridge
/-!
# One Fock space per place

The GRH formalisation's polynomials live in one array of variables `x_{(τ,a),b}`, one block per
place `τ`. This file proves that its Fock pairing `New.fockPairing ℤ` sees these blocks
independently: for families `p τ`, `q τ` of one-place polynomials, renamed into block `τ`,

  `⟨∏_τ p_τ, ∏_τ q_τ⟩_F = ∏_τ ⟨p_τ, q_τ⟩_F`   (`fockPairing_prod_places`).

So the Fock space of all places is the product of identical one-place Fock spaces, with the
one-place pairing at each place. This is the bilinear statement; the hook number is its diagonal
case (`hookNumber_eq_prod_places`).

## The argument

* `fockPairing_mul_mul_of_disjoint`: if `p, p'` only involve variables in `S` and `q, q'` only
  variables outside `S`, then `⟨p q, p' q'⟩ = ⟨p, p'⟩⟨q, q'⟩`. An exponent `a + b` with `a` in `S`
  and `b` outside determines `a` and `b`, its coefficient in `p' q'` is `p'_a q'_b`
  (`coeff_mul_add_of_disjoint`), and `(a + b)! = a! b!`.
* `fockPairing_rename`: the pairing is invariant under injective renaming of the variables.
* Induction over the places, with `S` the block of the new place.
-/

open MvPolynomial Finset

namespace HookRH

section Disjoint

variable {σ : Type} {S : Set σ}

theorem support_subset_of_vars {p : MvPolynomial σ ℤ} {T : Set σ} (hp : (↑p.vars : Set σ) ⊆ T)
    {d : σ →₀ ℕ} (hd : d ∈ p.support) : (↑d.support : Set σ) ⊆ T := fun x hx =>
  hp ((mem_vars_iff_mem_support x).mpr ⟨d, hd, hx⟩)

theorem apply_eq_zero_of_support {c : σ →₀ ℕ} {T : Set σ} (hc : (↑c.support : Set σ) ⊆ T)
    {v : σ} (hv : v ∉ T) : c v = 0 :=
  Finsupp.notMem_support_iff.mp fun h' => hv (hc h')

/-- An exponent split between `S` and its complement is split in only one way. -/
theorem eq_of_add_eq_add {a x b y : σ →₀ ℕ} (ha : (↑a.support : Set σ) ⊆ S)
    (hx : (↑x.support : Set σ) ⊆ S) (hb : (↑b.support : Set σ) ⊆ Sᶜ)
    (hy : (↑y.support : Set σ) ⊆ Sᶜ) (h : a + b = x + y) : a = x ∧ b = y := by
  have hv : ∀ v, a v + b v = x v + y v := fun v => by
    have := congrArg (fun e : σ →₀ ℕ => e v) h
    simpa only [Finsupp.add_apply] using this
  refine ⟨Finsupp.ext fun v => ?_, Finsupp.ext fun v => ?_⟩
  · by_cases hS : v ∈ S
    · have h1 := apply_eq_zero_of_support hb (v := v) (fun h' => h' hS)
      have h2 := apply_eq_zero_of_support hy (v := v) (fun h' => h' hS)
      have := hv v
      omega
    · rw [apply_eq_zero_of_support ha hS, apply_eq_zero_of_support hx hS]
  · by_cases hS : v ∈ S
    · rw [apply_eq_zero_of_support hb (v := v) (fun h' => h' hS),
        apply_eq_zero_of_support hy (v := v) (fun h' => h' hS)]
    · have h1 := apply_eq_zero_of_support ha hS
      have h2 := apply_eq_zero_of_support hx hS
      have := hv v
      omega

theorem coeff_mul_add_of_disjoint {p q : MvPolynomial σ ℤ} (hp : (↑p.vars : Set σ) ⊆ S)
    (hq : (↑q.vars : Set σ) ⊆ Sᶜ) {a b : σ →₀ ℕ} (ha : (↑a.support : Set σ) ⊆ S)
    (hb : (↑b.support : Set σ) ⊆ Sᶜ) : (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  classical
  rw [coeff_mul]
  refine (sum_eq_single (a, b) (fun x hx hne => ?_) (fun h => ?_)).trans rfl
  · by_contra h0
    have h1 : x.1 ∈ p.support := mem_support_iff.mpr (left_ne_zero_of_mul h0)
    have h2 : x.2 ∈ q.support := mem_support_iff.mpr (right_ne_zero_of_mul h0)
    have hx' : x.1 + x.2 = a + b := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    obtain ⟨e1, e2⟩ := eq_of_add_eq_add ha (support_subset_of_vars hp h1) hb
      (support_subset_of_vars hq h2) hx'.symm
    exact hne (Prod.ext e1.symm e2.symm)
  · exact absurd (by simp) h

/-- **The Fock pairing of products in disjoint variables factorises.** -/
theorem fockPairing_mul_mul_of_disjoint {p p' q q' : MvPolynomial σ ℤ}
    (hp : (↑p.vars : Set σ) ⊆ S) (hp' : (↑p'.vars : Set σ) ⊆ S) (hq : (↑q.vars : Set σ) ⊆ Sᶜ)
    (hq' : (↑q'.vars : Set σ) ⊆ Sᶜ) :
    New.fockPairing ℤ (p * q) (p' * q') = New.fockPairing ℤ p p' * New.fockPairing ℤ q q' := by
  classical
  conv_lhs => rw [p.as_sum, q.as_sum, sum_mul]
  rw [LinearMap.map_sum₂, New.fockPairing_eq_sum p, New.fockPairing_eq_sum q, sum_mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum, LinearMap.map_sum₂]
  refine sum_congr rfl fun b hb => ?_
  have hsa := support_subset_of_vars hp ha
  have hsb := support_subset_of_vars hq hb
  have hdisj : Disjoint a.support b.support := by
    rw [Finset.disjoint_left]
    intro v hva hvb
    exact (hsb hvb) (hsa hva)
  rw [monomial_mul_monomial, New.fockPairing_monomial, coeff_mul_add_of_disjoint hp' hq' hsa hsb,
    Finsupp.prod_add_index_of_disjoint hdisj]
  push_cast
  ring

/-- The Fock pairing is invariant under injective renaming of the variables. -/
theorem fockPairing_rename {τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (p q : MvPolynomial σ ℤ) : New.fockPairing ℤ (rename f p) (rename f q) = New.fockPairing ℤ p q := by
  classical
  rw [New.fockPairing_eq_sum, New.fockPairing_eq_sum, support_rename_of_injective hf,
    sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  refine sum_congr rfl fun d _ => ?_
  rw [coeff_rename_mapDomain f hf, coeff_rename_mapDomain f hf,
    Finsupp.prod_mapDomain_index_inj hf]

end Disjoint

/-! ## Places -/

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ}

/-- The block of place `τ` in the GRH formalisation's array of variables. -/
def placeEmb (N : Φ → ℕ) (τ : Φ) : Fin (N τ) × ℕ → ((τ : Φ) × Fin (N τ)) × ℕ :=
  Prod.map (Sigma.mk (β := fun τ => Fin (N τ)) τ) id

omit [Fintype Φ] [DecidableEq Φ] in
theorem placeEmb_injective (τ : Φ) : Function.Injective (placeEmb N τ) :=
  Function.Injective.prodMap sigma_mk_injective Function.injective_id

omit [Fintype Φ] in
theorem vars_rename_placeEmb (τ : Φ) (p : MvPolynomial (Fin (N τ) × ℕ) ℤ) :
    (↑(rename (placeEmb N τ) p).vars : Set (((τ : Φ) × Fin (N τ)) × ℕ)) ⊆ {v | v.1.1 = τ} := by
  intro v hv
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (vars_rename _ p hv)
  show (placeEmb N τ w).1.1 = τ
  rfl

omit [Fintype Φ] in
/-- **One Fock space per place**: the Fock pairing of products over places of polynomials, each
renamed into the block of its place, is the product of the one-place pairings. -/
theorem fockPairing_prod_places (s : Finset Φ) (p q : ∀ τ, MvPolynomial (Fin (N τ) × ℕ) ℤ) :
    New.fockPairing ℤ (∏ τ ∈ s, rename (placeEmb N τ) (p τ))
        (∏ τ ∈ s, rename (placeEmb N τ) (q τ))
      = ∏ τ ∈ s, New.fockPairing ℤ (p τ) (q τ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty, prod_empty, ← C_1, New.fockPairing_C]
    simp
  | insert σ s hσ ih =>
    have hrest : ∀ r : ∀ τ, MvPolynomial (Fin (N τ) × ℕ) ℤ,
        (↑(∏ τ ∈ s, rename (placeEmb N τ) (r τ)).vars : Set (((τ : Φ) × Fin (N τ)) × ℕ))
          ⊆ {v | v.1.1 = σ}ᶜ := by
      intro r v hv
      obtain ⟨τ, hτ, hvτ⟩ := Finset.mem_biUnion.mp (vars_prod _ hv)
      have := vars_rename_placeEmb τ (r τ) hvτ
      change v.1.1 = τ at this
      intro h
      change v.1.1 = σ at h
      exact hσ (h ▸ this ▸ hτ)
    rw [prod_insert hσ, prod_insert hσ, prod_insert hσ,
      fockPairing_mul_mul_of_disjoint (vars_rename_placeEmb σ _) (vars_rename_placeEmb σ _)
        (hrest p) (hrest q), ih, fockPairing_rename (placeEmb_injective σ)]

omit [DecidableEq Φ] in
/-- The block of place `τ` of `New.highestPoly` is the renamed one-place polynomial. -/
theorem highestPoly_eq_prod_places (κ : Φ → ℕ → ℕ) (N : Φ → ℕ) :
    New.highestPoly ℤ κ N = ∏ τ, rename (placeEmb N τ) (highestOne (N τ) (κ τ)) :=
  highestPoly_eq κ N

/-- **The hook number is the product of the one-place Fock norms**, the diagonal case of
`fockPairing_prod_places`. -/
theorem hookNumber_eq_prod_places (κ : Φ → ℕ → ℕ) (N : Φ → ℕ) :
    New.hookNumber κ N
      = ∏ τ, New.fockPairing ℤ (highestOne (N τ) (κ τ)) (highestOne (N τ) (κ τ)) := by
  rw [New.hookNumber, highestPoly_eq_prod_places, fockPairing_prod_places]

end HookRH
