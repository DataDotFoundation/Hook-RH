/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The Fock norm is multiplicative over colours

For each colour `τ` let `p_τ = Σ_{i ∈ I τ} c τ i · x^{e τ i}` be a sum of monomials with distinct
exponents, all in the variables of colour `τ`. Then
`⟨∏_τ p_τ, ∏_τ p_τ⟩ = ∏_τ ⟨p_τ, p_τ⟩` for the Fock pairing `⟨p, q⟩ = Σ_α α! p_α q_α` over `ℤ`
(`fock_prod_sum_monomial`).
-/

open MvPolynomial Finset

namespace HookRH

variable {Φ : Type*}

/-- The Fock pairing `⟨p, p′⟩_F = Σ_α α! p_α p′_α`. -/
noncomputable def fock {σ : Type*} (p p' : MvPolynomial σ ℤ) : ℤ :=
  ∑ α ∈ p.support, (∏ x ∈ α.support, ((α x).factorial : ℤ)) * p.coeff α * p'.coeff α


/-- The factorial weight `α! = ∏_x α_x!` of an exponent. -/
def fockWeight {σ : Type*} (α : σ →₀ ℕ) : ℤ := ∏ x ∈ α.support, ((α x).factorial : ℤ)

theorem fock_self_eq_sum {σ : Type*} (p : MvPolynomial σ ℤ) (S : Finset (σ →₀ ℕ))
    (hS : p.support ⊆ S) : fock p p = ∑ α ∈ S, fockWeight α * p.coeff α * p.coeff α := by
  unfold fock fockWeight
  apply sum_subset hS
  intro α _ hα
  rw [notMem_support_iff.mp hα]
  ring

theorem coeff_sum_monomial {σ ι : Type*} [DecidableEq σ] (I : Finset ι) (e : ι → σ →₀ ℕ)
    (c : ι → ℤ) (hinj : Set.InjOn e I) {i : ι} (hi : i ∈ I) :
    (∑ j ∈ I, monomial (e j) (c j)).coeff (e i) = c i := by
  rw [coeff_sum, sum_eq_single i]
  · simp [coeff_monomial]
  · intro j hj hji
    rw [coeff_monomial, ite_eq_right]
    exact fun h => hji (hinj hj hi h)
  · intro h
    exact absurd hi h

theorem support_sum_monomial_subset {σ ι : Type*} [DecidableEq σ] (I : Finset ι)
    (e : ι → σ →₀ ℕ) (c : ι → ℤ) : (∑ j ∈ I, monomial (e j) (c j)).support ⊆ I.image e := by
  intro α hα
  obtain ⟨j, hj, hα'⟩ := mem_biUnion.mp (support_sum hα)
  exact mem_image.mpr ⟨j, hj, (mem_singleton.mp (support_monomial_subset hα')).symm⟩

/-- **The pairing of a sum of monomials with distinct exponents.** -/
theorem fock_sum_monomial {σ ι : Type*} [DecidableEq σ] (I : Finset ι) (e : ι → σ →₀ ℕ)
    (c : ι → ℤ) (hinj : Set.InjOn e I) :
    fock (∑ j ∈ I, monomial (e j) (c j)) (∑ j ∈ I, monomial (e j) (c j))
      = ∑ i ∈ I, fockWeight (e i) * c i * c i := by
  rw [fock_self_eq_sum _ _ (support_sum_monomial_subset I e c), sum_image fun x hx y hy h => hinj hx hy h]
  exact sum_congr rfl fun i hi => by rw [coeff_sum_monomial I e c hinj hi]

theorem prod_monomial' {σ ι : Type*} (s : Finset ι) (a : ι → σ →₀ ℕ) (b : ι → ℤ) :
    ∏ i ∈ s, monomial (a i) (b i) = monomial (∑ i ∈ s, a i) (∏ i ∈ s, b i) := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro j s hj ih
  rw [prod_insert hj, prod_insert hj, sum_insert hj, ih, monomial_mul_monomial]

theorem fockWeight_add {σ : Type*} [DecidableEq σ] (α β : σ →₀ ℕ)
    (h : Disjoint α.support β.support) : fockWeight (α + β) = fockWeight α * fockWeight β := by
  unfold fockWeight
  rw [Finsupp.support_add_eq h, prod_union h]
  congr 1
  · refine prod_congr rfl fun x hx => ?_
    rw [Finsupp.add_apply, Finsupp.notMem_support_iff.mp (disjoint_left.mp h hx), add_zero]
  · refine prod_congr rfl fun x hx => ?_
    rw [Finsupp.add_apply, Finsupp.notMem_support_iff.mp (disjoint_right.mp h hx), zero_add]

/-- The factorial weight of a sum of exponents of distinct colours is the product of the weights. -/
theorem fockWeight_sum {σ : Type*} [DecidableEq σ] [DecidableEq Φ] (col : σ → Φ) (s : Finset Φ)
    (a : Φ → σ →₀ ℕ) (hcol : ∀ τ, ∀ v ∈ (a τ).support, col v = τ) :
    fockWeight (∑ τ ∈ s, a τ) = ∏ τ ∈ s, fockWeight (a τ) := by
  refine Finset.induction_on s (by simp [fockWeight]) ?_
  intro τ s hτ ih
  rw [sum_insert hτ, prod_insert hτ, fockWeight_add, ih]
  refine disjoint_left.mpr fun v hv hv' => ?_
  obtain ⟨τ', hτ', hv''⟩ := mem_biUnion.mp (Finsupp.support_finsetSum hv')
  have h1 := hcol τ v hv
  have h2 := hcol τ' v hv''
  exact hτ (h1 ▸ h2 ▸ hτ')

theorem sum_colour_apply {σ : Type*} [Fintype Φ] {ι : Φ → Type*} (e : ∀ τ, ι τ → σ →₀ ℕ)
    (col : σ → Φ) (hcol : ∀ τ i, ∀ v ∈ (e τ i).support, col v = τ) (g : ∀ τ, ι τ) (v : σ) :
    (∑ τ, e τ (g τ)) v = e (col v) (g (col v)) v := by
  classical
  rw [Finsupp.finsetSum_apply, sum_eq_single (col v)]
  · intro b _ hb
    by_contra hne
    exact hb (hcol b (g b) v (Finsupp.mem_support_iff.mpr hne)).symm
  · intro h
    exact absurd (mem_univ _) h

theorem sum_colour_injOn {σ : Type*} [Fintype Φ] [DecidableEq Φ] {ι : Φ → Type*}
    (I : ∀ τ, Finset (ι τ)) (e : ∀ τ, ι τ → σ →₀ ℕ) (col : σ → Φ)
    (hcol : ∀ τ i, ∀ v ∈ (e τ i).support, col v = τ) (hinj : ∀ τ, Set.InjOn (e τ) (I τ)) :
    Set.InjOn (fun g : ∀ τ, ι τ => ∑ τ, e τ (g τ)) (Fintype.piFinset I : Set (∀ τ, ι τ)) := by
  intro g hg g' hg' h
  funext τ
  apply hinj τ (Fintype.mem_piFinset.mp hg τ) (Fintype.mem_piFinset.mp hg' τ)
  ext v
  have hv := congrArg (fun f : σ →₀ ℕ => f v) h
  simp only at hv
  rw [sum_colour_apply e col hcol, sum_colour_apply e col hcol] at hv
  by_cases hc : col v = τ
  · subst hc
    exact hv
  · rw [Finsupp.notMem_support_iff.mp (fun hm => hc (hcol τ (g τ) v hm)),
      Finsupp.notMem_support_iff.mp (fun hm => hc (hcol τ (g' τ) v hm))]

/-- **Multiplicativity over colours.** If `f_τ = Σ_{i ∈ I_τ} c_{τ,i} y^{e_{τ,i}}` with distinct
exponents, all supported in the variables of colour `τ`, then `⟨∏ f_τ, ∏ f_τ⟩ = ∏ ⟨f_τ, f_τ⟩`. -/
theorem fock_prod_sum_monomial {σ : Type*} [DecidableEq σ] [Fintype Φ] [DecidableEq Φ]
    {ι : Φ → Type*} (I : ∀ τ, Finset (ι τ)) (e : ∀ τ, ι τ → σ →₀ ℕ) (c : ∀ τ, ι τ → ℤ)
    (col : σ → Φ) (hcol : ∀ τ i, ∀ v ∈ (e τ i).support, col v = τ)
    (hinj : ∀ τ, Set.InjOn (e τ) (I τ)) :
    fock (∏ τ, ∑ i ∈ I τ, monomial (e τ i) (c τ i)) (∏ τ, ∑ i ∈ I τ, monomial (e τ i) (c τ i))
      = ∏ τ, ∑ i ∈ I τ, fockWeight (e τ i) * c τ i * c τ i := by
  rw [prod_univ_sum]
  simp_rw [prod_monomial']
  have hF := fock_sum_monomial (Fintype.piFinset I) (fun g : ∀ τ, ι τ => ∑ τ, e τ (g τ))
    (fun g => ∏ τ, c τ (g τ)) (sum_colour_injOn I e col hcol hinj)
  rw [hF, prod_univ_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [fockWeight_sum col univ _ (fun τ v hv => hcol τ (g τ) v hv), ← prod_mul_distrib,
    ← prod_mul_distrib]


end HookRH
