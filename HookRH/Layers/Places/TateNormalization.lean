/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.FinitePlaces.HallPowerSums
/-!
# Tate's normalisation at the finite places

The specialisation `ψ_n(f) = f(1_n) / (q;q)_n` of `HookRH/Rewrite/FinitePlaces/HallIdentity.lean` works in base `q = |k|`,
which makes it exactly multiplicative. Tate's normalisation works in base `t = q⁻¹ = |ϖ|`, with the
self-dual Haar measure (`vol M_n(ℤ_p) = 1`, so `vol GL_n(ℤ_p) = (t;t)_n`). The two differ by a
character of the degree:

  `ψ^T_n(f) = (-q)^n ψ_n(f) = t^{n(n-1)/2} f(1_n) / vol GL_n(ℤ_p)`   (`specializeT`),

which is still exactly multiplicative (`specializeT_mul`), as `(q;q)_n = (-1)^n q^{n(n+1)/2} (t;t)_n`
(`qPochhammer_inv_base`). In this normalisation:

* the trivial characters go to `ψ^T(h_n) = t^{n(n-1)/2} / (t;t)_n` (`specializeT_triv`), the principal
  specialisation of `e_n` at `(1, t, t², …)`: Tate's normalisation transposes diagrams;
* the Schur classes satisfy `ψ^T(s_ν) · ∏_□ (1 - t^{h(□)}) · ∏_□ q^{h(□)} = q^{|ν| + n(ν)}`
  (`specializeT_schur_mul`); with the classical `∑_□ h(□) = n(ν) + n(ν') + |ν|` this is
  `ψ^T(s_ν) = t^{n(ν')} / ∏_□ (1 - t^{h(□)})`;
* the hook classes specialise to `ψ^T(s_{(a|b)}) · (t;t)_a (t;t)_b (1 - t^{1+a+b}) = t^{a(a+1)/2}`
  (`specializeT_hookChar`), and the Giambelli determinant to
  `ψ^T(det [s_{(s_i|t_j)}]) · ∏_□ (1 - t^{h(□)}) = ∏_i t^{s_i(s_i+1)/2} · t^{∑_{i<j} (s_j + t_j + 1)}`
  (`specializeT_det_giambelli_mul`);
* the power sums go to `ψ^T(p_n) = (-1)^{n-1} / (1 - t^n)` (`specializeT_powerSum`), and the label
  characters of the GRH proof to the positive Euler-type product
  `ψ^T(Ξ_c) = ∏_{P | c} (1 - t^{deg P})⁻¹` (`specializeT_labelChar`).
-/

open Finset Matrix New New.Hall HookRH.HallIdentity

namespace HookRH

/-- `(q;q)_n = (-1)^n q^{n(n+1)/2} (q⁻¹;q⁻¹)_n`. -/
theorem qPochhammer_inv_base {K : Type*} [Field K] (q : K) (hq : q ≠ 0) (n : ℕ) :
    TauCeti.qPochhammer q q n =
      (-1) ^ n * q ^ ((n + 1).choose 2) * TauCeti.qPochhammer q⁻¹ q⁻¹ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (n + 1 + 1).choose 2 = (n + 1).choose 1 + (n + 1).choose 2 := Nat.choose_succ_succ _ _
    have hf : 1 - q * q ^ n = -(q ^ (n + 1)) * (1 - q⁻¹ * q⁻¹ ^ n) := by
      rw [show q⁻¹ * q⁻¹ ^ n = (q ^ (n + 1))⁻¹ by rw [pow_succ', mul_inv, inv_pow], mul_sub,
        mul_one, neg_mul, mul_inv_cancel₀ (pow_ne_zero _ hq), pow_succ']
      ring
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, ih, h2, Nat.choose_one_right, hf]
    ring

/-- `(q;q)_n = (-1)^n q^{n(n+1)/2} (q⁻¹;q⁻¹)_n` in the notation `∏_{1 ≤ m ≤ n} (1 - q^m)`. -/
theorem qFactorial_inv_base {K : Type*} [Field K] (q : K) (hq : q ≠ 0) (n : ℕ) :
    qFactorial q n = (-1) ^ n * q ^ ((n + 1).choose 2) * qFactorial q⁻¹ n := by
  rw [qFactorial_eq_qPochhammer, qFactorial_eq_qPochhammer, qPochhammer_inv_base q hq]

/-- The weighted hook product of a pointwise product is the product. -/
theorem hookProdWith_mul' {M : Type*} [CommMonoid M] {N : ℕ} (g g' : ℕ → M) (ν : Fin N → ℕ) :
    hookProdWith (fun m => g m * g' m) ν = hookProdWith g ν * hookProdWith g' ν := by
  simp only [hookProdWith, prod_mul_distrib]

variable {k : Type*} [Field k] [Finite k]

/-- **Tate's specialisation** `ψ^T_n(f) = (-q)^n ψ_n(f)`, in base `t = q⁻¹`. -/
noncomputable def specializeT (n : ℕ) (f : Hall k) : ℂ := (-(Nat.card k : ℂ)) ^ n * specialize n f

/-- `ψ^T` is exactly multiplicative on homogeneous class functions. -/
theorem specializeT_mul {f h : Hall k} {a b : ℕ} (hf : IsHomog a f) :
    specializeT (a + b) (f * h) = specializeT a f * specializeT b h := by
  rw [specializeT, specializeT, specializeT, specialize_mul hf, pow_add]
  ring

/-- `ψ^T(h_n) = t^{n(n-1)/2} / (t;t)_n`, the principal specialisation of `e_n`. -/
theorem specializeT_triv (n : ℕ) :
    specializeT n (triv (k := k) n) =
      (Nat.card k : ℂ)⁻¹ ^ n.choose 2 / TauCeti.qPochhammer (Nat.card k : ℂ)⁻¹ (Nat.card k : ℂ)⁻¹ n := by
  have hq := card_ne_zero' (k := k)
  have hF := qFact_ne_zero (k := k) n
  rw [qFact, qPochhammer_inv_base _ hq] at hF
  have hT : TauCeti.qPochhammer (Nat.card k : ℂ)⁻¹ (Nat.card k : ℂ)⁻¹ n ≠ 0 := right_ne_zero_of_mul hF
  rw [specializeT, specialize_triv, qFact, qPochhammer_inv_base _ hq]
  have h2 : (n + 1).choose 2 = n.choose 1 + n.choose 2 := Nat.choose_succ_succ _ _
  rw [h2, Nat.choose_one_right, inv_pow]
  field_simp
  ring

/-- **Schur classes in Tate's normalisation.**
`ψ^T(s_ν) · ∏_□ (1 - t^{h(□)}) · ∏_□ q^{h(□)} = q^{|ν| + n(ν)}`. -/
theorem specializeT_schur_mul {N : ℕ} (ν : Fin N → ℕ) (hν : Antitone ν) :
    specializeT (∑ i, ν i) (schur (k := k) ν) *
        hookProdWith (fun m => 1 - (Nat.card k : ℂ)⁻¹ ^ m) ν *
        hookProdWith (fun m => (Nat.card k : ℂ) ^ m) ν =
      (Nat.card k : ℂ) ^ (∑ i, ν i + ∑ i : Fin N, (i : ℕ) * ν i) := by
  have hq := card_ne_zero' (k := k)
  have h := specialize_schur_mul_hookProd (k := k) ν hν
  have h_split : hookProdWith (fun m => 1 - (Nat.card k : ℂ) ^ m) ν =
      (-1) ^ (∑ i, ν i) * (hookProdWith (fun m => 1 - (Nat.card k : ℂ)⁻¹ ^ m) ν *
        hookProdWith (fun m => (Nat.card k : ℂ) ^ m) ν) := by
    rw [← hookProdWith_mul']
    refine hookProdWith_neg _ _ (fun m => ?_) ν
    rw [inv_pow]
    field_simp
    ring
  rw [h_split] at h
  rw [specializeT, neg_pow, pow_add]
  linear_combination (Nat.card k : ℂ) ^ (∑ i, ν i) * h

/-- **Hook classes in Tate's normalisation.**
`ψ^T(s_{(a|b)}) · (t;t)_a (t;t)_b (1 - t^{1+a+b}) = t^{a(a+1)/2}`. -/
theorem specializeT_hookChar (a b : ℕ) :
    specializeT (a + (b + 1)) (hookChar (k := k) a b) *
        (qFactorial (Nat.card k : ℂ)⁻¹ a * qFactorial (Nat.card k : ℂ)⁻¹ b *
          (1 - (Nat.card k : ℂ)⁻¹ ^ (1 + a + b))) =
      (Nat.card k : ℂ)⁻¹ ^ ((a + 1).choose 2) := by
  set q : ℂ := (Nat.card k : ℂ)
  have hq : q ≠ 0 := card_ne_zero'
  have h := specialize_hookChar (k := k) a b
  have h_exp : ∑ c : Fin (1 + b), (c : ℕ) = b.choose 2 + b := by
    rw [Fin.sum_univ_eq_sum_range (fun c => c), sum_range_id, ← Nat.choose_two_right,
      show 1 + b = b + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hF (x : ℕ) : qFactorial q x = (-q) ^ x * q ^ x.choose 2 * qFactorial q⁻¹ x := by
    rw [qFactorial_inv_base q hq x, show (x + 1).choose 2 = x.choose 1 + x.choose 2 from
      Nat.choose_succ_succ _ _, Nat.choose_one_right, pow_add, neg_pow]
    ring
  have hN : (1 : ℂ) - q ^ (1 + a + b) = -(q ^ (1 + a + b)) * (1 - q⁻¹ ^ (1 + a + b)) := by
    rw [inv_pow, mul_sub, mul_one, neg_mul, mul_inv_cancel₀ (pow_ne_zero _ hq)]
    ring
  rw [h_exp, hF a, hF b, hN] at h
  rw [specializeT, inv_pow q ((a + 1).choose 2)]
  apply eq_inv_of_mul_eq_one_left
  apply mul_left_cancel₀ (pow_ne_zero (b.choose 2 + b) hq)
  rw [show (a + 1).choose 2 = a.choose 1 + a.choose 2 from Nat.choose_succ_succ _ _,
    Nat.choose_one_right]
  linear_combination h

/-- `ψ^T(p_n) = (-1)^{n-1} / (1 - t^n)` for `n ≥ 1`. -/
theorem specializeT_powerSum {n : ℕ} (hn : 1 ≤ n) :
    specializeT n (powerSum (k := k) n) =
      (-1) ^ (n - 1) / (1 - (Nat.card k : ℂ)⁻¹ ^ n) := by
  have hq := card_ne_zero' (k := k)
  have h1 : (1 : ℂ) - (Nat.card k : ℂ) ^ n ≠ 0 := sub_ne_zero.2 (card_pow_ne_one n hn).symm
  have hp : (Nat.card k : ℂ) ^ n ≠ 0 := pow_ne_zero _ hq
  have e : (1 : ℂ) - (Nat.card k : ℂ)⁻¹ ^ n =
      -(1 - (Nat.card k : ℂ) ^ n) * ((Nat.card k : ℂ) ^ n)⁻¹ := by
    rw [inv_pow, neg_mul, sub_mul, one_mul, mul_inv_cancel₀ hp]
    ring
  rw [specializeT, specialize_powerSum hn, e, neg_pow]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  generalize (Nat.card k : ℂ) ^ (m + 1) = X at h1 hp ⊢
  field_simp
  ring

/-- **The Giambelli determinant in Tate's normalisation.** For `ν` with Frobenius coordinates
`(s | t)`, `ψ^T(det [s_{(s_i|t_j)}]) · ∏_□ (1 - t^{h(□)}) = ∏_i t^{s_i(s_i+1)/2} · t^{∑_{i<j} (s_j+t_j+1)}`,
`t = q⁻¹`: the `t`-Giambelli identity with a row factor. -/
theorem specializeT_det_giambelli_mul {d e : ℕ} {ν : Fin (d + e) → ℕ} (hν : Antitone ν)
    (hD : IsDurfee ν) :
    specializeT (∑ i, ell (armDiagram ν) i + ∑ j, (ell (legDiagram ν) j + 1))
        (giambelliMatrix (k := k) ν).det *
        hookProdWith (fun m => 1 - (Nat.card k : ℂ)⁻¹ ^ m) ν =
      (∏ i : Fin d, (Nat.card k : ℂ)⁻¹ ^ ((ell (armDiagram ν) i + 1).choose 2)) *
        (Nat.card k : ℂ)⁻¹ ^
          (∑ i : Fin d, ∑ j ∈ Ioi i, (ell (armDiagram ν) j + ell (legDiagram ν) j + 1)) := by
  set q : ℂ := (Nat.card k : ℂ)
  set s := ell (armDiagram ν)
  set u := ell (legDiagram ν)
  have hq : q ≠ 0 := card_ne_zero'
  have ht0 : q⁻¹ ≠ 0 := inv_ne_zero hq
  have htm : ∀ m : ℕ, 1 ≤ m → q⁻¹ ^ m ≠ 1 := fun m hm h =>
    card_pow_ne_one (k := k) m hm (by rw [inv_pow] at h; exact inv_eq_one.1 h)
  have hg (m : ℕ) (hm : 1 ≤ m) : (1 : ℂ) - q⁻¹ ^ m ≠ 0 := sub_ne_zero.2 (htm m hm).symm
  have hf (n : ℕ) : qFactorial q⁻¹ n ≠ 0 := prod_ne_zero_iff.2 fun j hj => hg j (mem_Ico.1 hj).1
  set M := Matrix.of fun i j => specialize (s i + (u j + 1)) (giambelliMatrix (k := k) ν i j)
  have h_det : specializeT (∑ i, s i + ∑ j, (u j + 1)) (giambelliMatrix (k := k) ν).det =
      (Matrix.of fun i j => specializeT (s i + (u j + 1)) (giambelliMatrix (k := k) ν i j)).det := by
    rw [specializeT, specialize_det_of_isHomog (giambelliMatrix (k := k) ν) s (fun j => u j + 1)
      (fun i j => isHomog_hookChar _ _)]
    have e1 : (Matrix.of fun i j => specializeT (s i + (u j + 1)) (giambelliMatrix (k := k) ν i j)) =
        Matrix.of fun i j => (-q) ^ s i * ((Matrix.of fun i j => (-q) ^ (u j + 1) * M i j) i j) := by
      ext i j
      simp only [of_apply, specializeT, M, pow_add]
      ring
    rw [e1, det_mul_column, show (Matrix.of fun i j => (-q) ^ (u j + 1) * M i j).det =
      (∏ j, (-q) ^ (u j + 1)) * M.det from det_mul_row (fun j => (-q) ^ (u j + 1)) M,
      prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, pow_add]
    ring
  have h_entry (i j : Fin d) : specializeT (s i + (u j + 1)) (giambelliMatrix (k := k) ν i j) =
      q⁻¹ ^ ((s i + 1).choose 2) *
        (qFactorial q⁻¹ (s i) * qFactorial q⁻¹ (u j) * (1 - q⁻¹ ^ (1 + s i + u j)))⁻¹ := by
    have hne : qFactorial q⁻¹ (s i) * qFactorial q⁻¹ (u j) * (1 - q⁻¹ ^ (1 + s i + u j)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hf _) (hf _)) (hg _ (by omega))
    rw [eq_mul_inv_iff_mul_eq₀ hne]
    exact specializeT_hookChar (s i) (u j)
  rw [h_det]
  simp only [h_entry]
  rw [show (Matrix.of fun i j : Fin d => q⁻¹ ^ ((s i + 1).choose 2) *
      (qFactorial q⁻¹ (s i) * qFactorial q⁻¹ (u j) * (1 - q⁻¹ ^ (1 + s i + u j)))⁻¹).det =
      (∏ i, q⁻¹ ^ ((s i + 1).choose 2)) * (Matrix.of fun i j : Fin d =>
        (qFactorial q⁻¹ (s i) * qFactorial q⁻¹ (u j) * (1 - q⁻¹ ^ (1 + s i + u j)))⁻¹).det from
    det_mul_column (fun i => q⁻¹ ^ ((s i + 1).choose 2)) _]
  have hG := qHookProd_mul_det_qGiambelli q⁻¹ ht0 htm hν hD
  rw [← hG]
  ring

section Labels

variable {r : ℕ} (K : Type*) [Field K] [Algebra k K] {T : MulChar K ℂ} [IsFaithfulMulChar K T]
  {c : Polynomial k}

/-- `x^{∑ f} = ∏ x^f` over a multiset. -/
theorem pow_multiset_sum {α M : Type*} [CommMonoid M] (x : M) (s : Multiset α) (f : α → ℕ) :
    x ^ (s.map f).sum = (s.map fun a => x ^ f a).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, pow_add, ih]

open scoped Classical in
/-- The degree of a label is the sum of the degrees of its irreducible factors. -/
theorem natDegree_eq_sum_normalizedFactors (hc : IsLabel r c) :
    r = ((UniqueFactorizationMonoid.normalizedFactors c).map Polynomial.natDegree).sum := by
  obtain ⟨_, _, hdeg, h0⟩ := hc
  have hc0 : c ≠ 0 := fun h => h0 (by simp [h])
  rw [← hdeg, ← Polynomial.natDegree_multiset_prod _
    (UniqueFactorizationMonoid.zero_notMem_normalizedFactors c)]
  exact Polynomial.natDegree_eq_of_degree_eq
    (Polynomial.degree_eq_degree_of_associated (UniqueFactorizationMonoid.prod_normalizedFactors hc0)).symm

open scoped Classical in
/-- **The label characters in Tate's normalisation.** `ψ^T(Ξ_c) = ∏_{P | c} (1 - t^{deg P})⁻¹`. -/
theorem specializeT_labelChar (hc : IsLabel r c) :
    specializeT r (labelChar T c) =
      ((UniqueFactorizationMonoid.normalizedFactors c).map
        fun P => (1 - (Nat.card k : ℂ)⁻¹ ^ P.natDegree)⁻¹).prod := by
  have hq := card_ne_zero' (k := k)
  rw [specializeT, GreenDegree.specialize_labelChar K hc, ← mul_assoc, ← mul_pow, neg_mul_neg,
    mul_one]
  conv_lhs => rw [natDegree_eq_sum_normalizedFactors hc]
  rw [pow_multiset_sum, ← Multiset.prod_map_mul]
  congr 1
  refine Multiset.map_congr rfl fun P _ => ?_
  rw [inv_pow]
  by_cases h : (Nat.card k : ℂ) ^ P.natDegree - 1 = 0
  · have h' : (1 : ℂ) - ((Nat.card k : ℂ) ^ P.natDegree)⁻¹ = 0 := by
      rw [sub_eq_zero] at h ⊢; rw [h, inv_one]
    rw [h, h', _root_.inv_zero, mul_zero]
  · have hp : (Nat.card k : ℂ) ^ P.natDegree ≠ 0 := pow_ne_zero _ hq
    rw [show (1 : ℂ) - ((Nat.card k : ℂ) ^ P.natDegree)⁻¹ =
        ((Nat.card k : ℂ) ^ P.natDegree - 1) / (Nat.card k : ℂ) ^ P.natDegree by
      rw [sub_div, div_self hp, one_div], inv_div, div_eq_mul_inv, mul_comm]

end Labels

end HookRH
