/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Complements.CentredKernel
/-!
# The sparse theta sum in the homogeneous coordinates

`New.Rows.exists_norm_modKernel_sub_fockInner_le` is the step of the GRH proof where a mean over
additive characters turns a theta kernel into a sparse theta sum whose term at `0`, the Fock
coefficient `⟨v, Ω(u, u') v⟩`, dominates. Its hypothesis is one inequality per infinite place,
`m |Φ_w c| ≤ κ_w⁻¹ λ` with `κ_w⁻¹ = √(2π Im Φ_w(ȷ))`.

`exists_norm_modKernel_sub_fockInner_le_centred` proves the same conclusion under the
place-uniform hypothesis `m |Φ_w c| ≤ κ̄⁻¹ λ`, with the common scale `κ̄`, at the cost of one
global factor `R^{2q}` for a bound `R` on the relative scales `ρ_w`. The two ingredients are the
packing bound in the homogeneous coordinate (`tsum_inv_norm_centredCoord_pow_le`) and the decay of
the coefficients of the relative Fock model (`norm_modelInner_heisenbergOp_le`). When all `κ_w`
are equal, `ρ_w = 1`, `R = 1` works, and the two hypotheses coincide.
-/

open New MeasureTheory NumberField Matrix ComplexConjugate Fock WeilData Norms.L2Operator Fintype
  New.Rows Space G Finset
open scoped BigOperators

namespace HookRH.CentredAdelicSum

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (T : Space E n' s') {S : Space E n s}

/-- **One term of the sparse theta sum**, in the homogeneous coordinate: the coefficient
`⟨v, ϱ(realCoord x) ω(σ) v⟩` decays like `|centredCoord x|^{-2q}`, at the cost `R^{2q}`. -/
theorem norm_fockInner_realCoord_le [Nonempty (InfinitePlace E × n' × n)]
    {Q : MvPolynomial (InfinitePlace E × n' × n) ℂ} {v : fockSpace (realSigns E (homSigns s s'))}
    (hv : v = polyVector (realSigns E (homSigns s s')) Q) {d : ℕ}
    (hQ : ∀ (r : ℝ) (x : InfinitePlace E × n' × n → ℂ), Q.eval (r • x) = r ^ d * Q.eval x)
    (σ : USign (realSigns E (homSigns s s'))) {R : ℝ} (hR : ∀ w : InfinitePlace E, relScale E w ≤ R)
    {q : ℕ} (x : n' × n → 𝔸 E) (hx : 0 < ‖WithLp.toLp 2 (centredCoord E (n' × n) x)‖) :
    ‖fockInner v (realHeisenbergOp (realCoord x) (realWeil σ v))‖ ≤
      ‖(σ : Matrix (InfinitePlace E × n' × n) (InfinitePlace E × n' × n) ℂ)‖ ^
          (card (InfinitePlace E × n' × n) + 2 * q) * (fockInner v v).re *
        (4 * ((d + card (InfinitePlace E × n' × n) : ℕ) + q)) ^ q *
        (R ^ (2 * q) * ‖WithLp.toLp 2 (centredCoord E (n' × n) x)‖⁻¹ ^ (2 * q)) := by
  rw [fockInner_realHeisenbergOp_eq]
  exact_mod_cast norm_modelInner_heisenbergOp_le (k := q) σ hv hQ le_rfl hR hx

/-- The mean of the theta products over the characters `Ψ_t`, minus the Fock coefficient, as a sum
over the lattice in the homogeneous coordinate: the centred form of the private lemma
`New.Rows.norm_mean_theta_sub_fockInner_le`. -/
theorem norm_mean_theta_sub_fockInner_le_centred [Nonempty n] [Nonempty n'] {𝔪 : Modulus E}
    (p : G E (homSigns s s')) {c : E}
    (hc : ∀ z : Ô E, 𝔪.reduction z = 0 → (c : 𝔸f E) * (α.val * z.val) ∈ Ô E) {m : ℝ}
    (hm_pos : 0 < m) {q : ℕ} {R : ℝ} (hR : ∀ w : InfinitePlace E, relScale E w ≤ R)
    (h_far : ∀ y : {y : n' × n → E | c • y ∈ ((S.hom T).move p).baseLattice ∧ y ≠ 0},
      m ≤ ‖WithLp.toLp 2 (centredCoord E (n' × n) (((S.hom T).move p).vecAtPoint y))‖)
    (h_summable :
      Summable (fun y : {y : n' × n → E | c • y ∈ ((S.hom T).move p).baseLattice ∧ y ≠ 0} ↦
        ‖WithLp.toLp 2 (centredCoord E (n' × n) (((S.hom T).move p).vecAtPoint y))‖⁻¹ ^ (2 * q)))
    {Q : MvPolynomial (InfinitePlace E × n' × n) ℂ} {v : fockSpace (realSigns E (homSigns s s'))}
    (hv : v = polyVector (realSigns E (homSigns s s')) Q) {d : ℕ}
    (hQ : ∀ (r : ℝ) (x : InfinitePlace E × n' × n → ℂ), Q.eval (r • x) = r ^ d * Q.eval x)
    {γ γ' : InfinitePlace E → ℤ} (u : GInf E s) (u' : GInf E s') :
    ‖(∑ t : Matrix n n' 𝔪.ResidueRing,
          (S.hom T).θ ((S.hom T).ω p (modDatum S T 𝔪 (traceChar t) (realPairWeil γ γ' (u, u') v))) *
          conj ((S.hom T).θ ((S.hom T).ω p (modDatum S T 𝔪 (traceChar t) v)))) /
          card (Matrix n n' 𝔪.ResidueRing) -
        fockInner v (realPairWeil γ γ' (u, u') v)‖ ≤
      ‖(pairHomInf (u, u') :
          Matrix (InfinitePlace E × n' × n) (InfinitePlace E × n' × n) ℂ)‖ ^
          (card (InfinitePlace E × n' × n) + 2 * q) *
        (fockInner v v).re * (4 * ((d + card (InfinitePlace E × n' × n) : ℕ) + q)) ^ q *
        (R ^ (2 * q) *
          ∑' y : {y : n' × n → E | c • y ∈ ((S.hom T).move p).baseLattice ∧ y ≠ 0},
            ‖WithLp.toLp 2 (centredCoord E (n' × n) (((S.hom T).move p).vecAtPoint y))‖⁻¹ ^
              (2 * q)) := by
  classical
  let V : Space E (n' × n) (homSigns s s') := (S.hom T).move p
  let L : Set (n' × n → E) := {y | c • y ∈ V.baseLattice ∧ y ≠ 0}
  let len (y : n' × n → E) : ℝ := ‖WithLp.toLp 2 (centredCoord E (n' × n) (V.vecAtPoint y))‖
  let w : fockSpace (realSigns E (homSigns s s')) := realPairWeil γ γ' (u, u') v
  let φ (t : Matrix n n' 𝔪.ResidueRing) (f : fockSpace (realSigns E (homSigns s s'))) :
    𝒮 (S.hom T) :=
    (S.hom T).ω p (modDatum S T 𝔪 (traceChar t) f)
  let mean : ℂ := (∑ t, (S.hom T).θ (φ t w) * conj ((S.hom T).θ (φ t v))) /
    card (Matrix n n' 𝔪.ResidueRing)
  let term (y : n' × n → E) : ℂ :=
    (∑ t, (S.hom T).dataInner (φ t v) ((S.hom T).ϱ ((S.hom T).vecAtPoint y) (φ t w))) /
      card (Matrix n n' 𝔪.ResidueRing)
  have h_sum : HasSum term mean :=
    (hasSum_sum fun t _ ↦ hasSum_dataInner _ (φ t w) (φ t v)).div_const _
  let x (y : n' × n → E) : n' × n → 𝔸 E := V.vecAtPoint y
  let χ (y : n' × n → E) : Circle :=
    ψf E ((traceOne * j / 2 : E) * ∑ i, star (x y i).2 * (x y i).2)
  have term_eq (y : n' × n → E) : term y =
      if ∃ hx : ∀ i, finCoord (x y) i ∈ Ô E, ∀ i, 𝔪.reduction ⟨finCoord (x y) i, hx i⟩ = 0 then
        fockInner v (realHeisenbergOp (realCoord (x y)) w) * χ y
      else 0 :=
    sum_dataInner_traceChar_div_card T p v w y
  have h_supp : Function.support (fun y ↦ if y = 0 then 0 else term y) ⊆ L := by
    intro y hy
    obtain ⟨y_ne, term_ne⟩ := ite_ne_left_iff.1 hy
    obtain ⟨⟨hz, hz_zero⟩, -⟩ := ite_ne_right_iff.1 ((term_eq y).symm.trans_ne term_ne.symm)
    exact ⟨fun i ↦ by simpa [x, finCoord] using hc _ (hz_zero i), y_ne⟩
  have h_rest : HasSum (fun y : L ↦ if y.val = 0 then 0 else term y) (mean - term 0) :=
    (hasSum_subtype_iff_of_support_subset h_supp).2 (hasSum_ite_sub_hasSum h_sum 0)
  set dim : ℕ := card (InfinitePlace E × n' × n)
  let σ : USign (realSigns E (homSigns s s')) := pairHomInf (u, u')
  let normσ : ℝ := ‖(σ : Matrix (InfinitePlace E × n' × n) (InfinitePlace E × n' × n) ℂ)‖
  have term_le (y : L) :
      ‖if y.val = 0 then 0 else term y‖ ≤
        normσ ^ (dim + 2 * q) * (fockInner v v).re * (4 * ((d + dim : ℕ) + q)) ^ q *
          (R ^ (2 * q) * (len y)⁻¹ ^ (2 * q)) := by
    calc _ ≤ ‖fockInner v (realHeisenbergOp (realCoord (x y)) (realWeil σ v))‖ := by
          rw [term_eq]
          split_ifs <;> simp [w, σ, realPairWeil, prod_mul_distrib, Circle.norm_coe]
      _ ≤ _ := norm_fockInner_realCoord_le hv hQ σ hR (x y) (hm_pos.trans_le (h_far y))
  have h_zero : term 0 = fockInner v w := by
    simp [term_eq, x, χ, finCoord, ← ZeroMemClass.zero_def, realCoord.eq_unfold, ← Pi.zero_def]
  rw [← h_zero, ← tsum_mul_left]
  exact h_rest.norm_le_of_bounded ((h_summable.mul_left (R ^ (2 * q))).hasSum.mul_left _) term_le

/-- **The sparse theta sum in homogeneous coordinates.** The conclusion of
`New.Rows.exists_norm_modKernel_sub_fockInner_le`, under the place-uniform hypothesis
`m |Φ_w c| ≤ κ̄⁻¹ λ` (`κ̄` the common scale, `λ` the first minimum) instead of
`m |Φ_w c| ≤ κ_w⁻¹ λ` at each place, at the cost of the factor `R^{2q}` for a bound `R` on the
relative scales: some `Ψ` modulo `𝔪` has, for all real points `u`, `u'`, its theta kernel at
`(g u, h u')` within `R^{2q} (100 (d + 2q) / m²)^q (‖u‖ ‖u'‖)^{3q} |⟨v, v⟩|` of
`⟨v, Ω(u, u') v⟩`. -/
theorem exists_norm_modKernel_sub_fockInner_le_centred [Nonempty n] [Nonempty n']
    {a b : AutChar E} {γ γ' : InfinitePlace E → ℤ}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} {𝔪 : Modulus E} {g : G E s}
    (ha : a.HasWeight γ ψ) (hb : b.HasWeight γ' ψ') {c : E} (hc_ne : c ≠ 0)
    (hc : ∀ z : Ô E, 𝔪.reduction z = 0 → (c : 𝔸f E) * (α.val * z.val) ∈ Ô E) (h : G E s') (m : ℝ)
    (q : ℕ) (hm_pos : 0 < m)
    (hm : ∀ w : InfinitePlace E, m * ‖Φ w c‖ ≤
      (commonScale E)⁻¹ * ((S.move g).hom (T.move h)).firstMinimum)
    {R : ℝ} (hR : ∀ w : InfinitePlace E, relScale E w ≤ R)
    (hq : Fintype.card (InfinitePlace E × n' × n) < q)
    (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ) {v : fockSpace (realSigns E (homSigns s s'))}
    (hv : v = polyVector (realSigns E (homSigns s s')) Q) (d : ℕ)
    (hQ : ∀ (r : ℝ) (x : InfinitePlace E × n' × n → ℂ), Q.eval (r • x) = r ^ d * Q.eval x) :
    ∃ Ψ : Matrix n' n 𝔪.ResidueRing → ℂ, ∀ (u : GInf E s) (u' : GInf E s'),
      ‖modKernel S T a b 𝔪 Ψ Q (g * (u, 1)) (h * (u', 1)) -
          fockInner v (realPairWeil γ γ' (u, u') v)‖ ≤
        R ^ (2 * q) * (maxOpNorm u' ^ (3 * q) * (100 * (d + 2 * q) / m ^ 2) ^ q *
          ‖fockInner v v‖ * maxOpNorm u ^ (3 * q)) := by
  classical
  refine ⟨𝔼 t, conj (modKernel S T a b 𝔪 (traceChar t) Q g h) • traceChar t, fun u u' ↦ ?_⟩
  let p : G E (homSigns s s') := G.onHom (g, h)
  let V : Space E (n' × n) (homSigns s s') := (S.hom T).move p
  rw [show (S.move g).hom (T.move h) = V by
    simp [V, p, move, Space.hom, Units.ext_iff, mul_kronecker_mul, G.onHom]] at hm
  let L : Set (n' × n → E) := {y | c • y ∈ V.baseLattice ∧ y ≠ 0}
  let len (y : n' × n → E) : ℝ := ‖WithLp.toLp 2 (centredCoord E (n' × n) (V.vecAtPoint y))‖
  obtain ⟨h_far, h_summable, h_tsum⟩ : (∀ y : L, m ≤ len y) ∧
      Summable (fun y : L ↦ (len y)⁻¹ ^ (2 * q)) ∧
      ∑' y : L, (len y)⁻¹ ^ (2 * q) ≤ (5 / m) ^ (2 * q) :=
    tsum_inv_norm_centredCoord_pow_le V hc_ne hm_pos hm hq
  have hR0 : 0 ≤ R := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace E))
    exact (relScale_pos E w).le.trans (hR w)
  set dim : ℕ := card (InfinitePlace E × n' × n)
  let σ : USign (realSigns E (homSigns s s')) := pairHomInf (u, u')
  let normσ : ℝ := ‖(σ : Matrix (InfinitePlace E × n' × n) (InfinitePlace E × n' × n) ℂ)‖
  rw [modKernel_expect_traceChar T ha hb g h Q hv u u']
  calc _
      ≤ normσ ^ (dim + 2 * q) * (fockInner v v).re * (4 * ((d + dim : ℕ) + q)) ^ q *
          (R ^ (2 * q) * ∑' y : L, (len y)⁻¹ ^ (2 * q)) :=
        norm_mean_theta_sub_fockInner_le_centred T p hc hm_pos hR h_far h_summable hv hQ u u'
    _ ≤ (maxOpNorm u * maxOpNorm u') ^ (q + 2 * q) * ‖fockInner v v‖ * (4 * ((d + q : ℕ) + q)) ^ q *
        (R ^ (2 * q) * (5 / m) ^ (2 * q)) := by
      have one_le : 1 ≤ normσ := U.one_le_norm σ
      have normσ_le : normσ ≤ maxOpNorm u * maxOpNorm u' := norm_pairHomInf_le_mul u u'
      grw [Complex.re_le_norm, h_tsum, hq, hq, normσ_le]
    _ = _ := by
      have h100 : (100 * ((d : ℝ) + 2 * q) / m ^ 2) = 4 * (((d + q : ℕ) : ℝ) + q) * (5 / m) ^ 2 := by
        push_cast
        field_simp
        ring
      rw [h100, mul_pow (4 * (((d + q : ℕ) : ℝ) + q)), ← pow_mul, mul_pow (maxOpNorm u)]
      ring

end HookRH.CentredAdelicSum
