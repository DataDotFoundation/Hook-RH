/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.FinitePlaces.HallJacobiTrudi
import HookRH.Rewrite.FinitePlaces.QGiambelli
/-!
# Schur classes, the `q`-hook formula and the Giambelli bridge in the Hall algebra

In the Hall algebra `New.Hall k` of class functions on all `GL_n(𝔽_q)`, the **Schur class** of a
diagram `ν` is the Jacobi–Trudi determinant of trivial characters, with the columns put in the
standard order: `s_ν = sign(rev) · det [h_{ℓ_i - c}]` (`schur`). It is homogeneous of degree `|ν|`
(`isHomog_schur`), and its specialisation `ψ(f) = f(1_n) / (q;q)_n` is given by the `q`-hook formula

  `ψ_{|ν|}(s_ν) · H_q(ν) = q^{n(ν)}`,   `H_q(ν) = ∏_□ (1 - q^{h(□)})`,  `n(ν) = ∑_i i ν_i`

(`specialize_schur_mul_hookProd`), the principal specialisation `s_ν(1, q, q², …)` of the classical
theory. At the identity this is the degree formula of the unipotent characters of `GL_n(𝔽_q)`,

  `s_ν(1_n) · ∏_□ (1 - q^{h(□)}) = q^{n(ν)} · (q;q)_n`   (`schur_apply_one_mul_hookProd`);

that `s_ν` *is* (up to sign) the unipotent character of `ν` is Green's theorem, not formalised here.

The **hook classes** `s_{(a|b)} = s_{(a+1, 1^b)}` (`hookChar`) specialise to the entries of the
`q`-Giambelli matrix, up to a column factor (`specialize_hookChar`):
`ψ(s_{(a|b)}) · (q;q)_a (q;q)_b (1 - q^{1+a+b}) = q^{b(b+1)/2}`. So for a diagram `ν` of Durfee rank
`d` with Frobenius coordinates `(s | t)`, the Giambelli determinant of hook classes evaluates as

  `ψ(det [s_{(s_i | t_j)}]) · H_q(ν) = q^{∑_j t_j(t_j+1)/2} · q^{∑_{i<j} (s_j + t_j + 1)}`

(`specialize_det_giambelli_mul`), from the `q`-Giambelli identity `HookRH.qHookProd_mul_det_qGiambelli`:
the finite-place counterpart, in the Hall algebra, of the Giambelli form of the hook numbers at the
infinite places (`HookRH.hookProd_mul_det_giambelli`).

With `|ν| = ∑ s_i + ∑ (t_j + 1)` (`sum_eq_frobenius`) and
`n(ν) = ∑_j t_j(t_j+1)/2 + ∑_{i<j} (s_j + t_j + 1)` (`sum_mul_eq_frobenius`), both from the
double counting of the boxes below the Durfee square (`sum_leg_rows`), this is the **specialised
Giambelli identity** `ψ_{|ν|}(det [s_{(s_i | t_j)}]) = ψ_{|ν|}(s_ν)` (`specialize_det_giambelli_eq`).
The identity `det [s_{(s_i | t_j)}] = s_ν` itself, in the Hall algebra, is
`HookRH.schur_eq_det_giambelliMatrix` (`HookRH/Rewrite/FinitePlaces/HallGiambelliIdentity.lean`), which uses this file
to fix its sign.
-/

open Finset Matrix New New.Hall

namespace HookRH

namespace HallIdentity

variable {k : Type*} [Field k] [Finite k]

/-! ## Homogeneity -/

theorem isHomog_zero (m : ℕ) : IsHomog m (0 : Hall k) := fun c _ => Hall.zero_apply c

theorem isHomog_add {m : ℕ} {f h : Hall k} (hf : IsHomog m f) (hh : IsHomog m h) :
    IsHomog m (f + h) := fun c hc => by rw [Hall.add_apply, hf c hc, hh c hc, add_zero]

theorem isHomog_sum {ι : Type*} (s : Finset ι) {m : ℕ} (f : ι → Hall k)
    (hf : ∀ i ∈ s, IsHomog m (f i)) : IsHomog m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact isHomog_zero m
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact isHomog_add (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem isHomog_zsmul {m : ℕ} (z : ℤ) {f : Hall k} (hf : IsHomog m f) : IsHomog m (z • f) :=
  fun c hc => by
    change z • f c = 0
    rw [hf c hc, smul_zero]

/-- The Jacobi–Trudi determinant `det [h_{ℓ_i - c}]` is homogeneous of degree `∑ ℓ_i - ∑ c`. -/
theorem isHomog_det_jtMatrix {N : ℕ} (ℓ : Fin N → ℕ) :
    IsHomog (∑ i, ℓ i - ∑ c : Fin N, (c : ℕ)) (jtMatrix (k := k) ℓ).det := by
  rw [det_apply]
  refine isHomog_sum _ _ fun σ _ => ?_
  rw [Units.smul_def]
  refine isHomog_zsmul _ ?_
  by_cases hσ : ∀ i : Fin N, (i : ℕ) ≤ ℓ (σ i)
  · have h_entries : ∏ i, jtMatrix (k := k) ℓ (σ i) i = ∏ i, triv (k := k) (ℓ (σ i) - i) :=
      prod_congr rfl fun i _ => by simp only [jtMatrix, of_apply, if_pos (hσ i)]
    have h_deg : ∑ i : Fin N, (ℓ (σ i) - (i : ℕ)) = ∑ i, ℓ i - ∑ c : Fin N, (c : ℕ) := by
      have h_sum : ∑ i : Fin N, ℓ (σ i) = ∑ i, ℓ i := Equiv.sum_comp σ ℓ
      have h_le : ∑ i : Fin N, (i : ℕ) ≤ ∑ i : Fin N, ℓ (σ i) := sum_le_sum fun i _ => hσ i
      rw [← h_sum, eq_tsub_iff_add_eq_of_le h_le, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => Nat.sub_add_cancel (hσ i)
    rw [h_entries, ← h_deg]
    exact (specialize_prod univ _ _ fun i => isHomog_triv _).1
  · obtain ⟨i, hi⟩ := not_forall.1 hσ
    rw [prod_eq_zero (f := fun j => jtMatrix (k := k) ℓ (σ j) j) (mem_univ i)
      (by simp only [jtMatrix, of_apply, if_neg hi])]
    exact isHomog_zero _

/-- **The specialisation of a determinant of homogeneous entries.** If the entry `(i, j)` has
degree `a_i + b_j`, then `ψ_{∑ a + ∑ b}(det M) = det [ψ_{a_i + b_j}(M_{ij})]`. -/
theorem specialize_det_of_isHomog {d : ℕ} (M : Matrix (Fin d) (Fin d) (Hall k)) (a b : Fin d → ℕ)
    (hM : ∀ i j, IsHomog (a i + b j) (M i j)) :
    specialize (∑ i, a i + ∑ j, b j) M.det =
      (Matrix.of fun i j => specialize (a i + b j) (M i j)).det := by
  rw [det_apply, det_apply, specialize_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, specialize_zsmul]
  congr 1
  have h_deg : ∑ i, (a (σ i) + b i) = ∑ i, a i + ∑ j, b j := by
    rw [sum_add_distrib, Equiv.sum_comp σ a]
  rw [← h_deg, (specialize_prod univ _ _ fun i => hM (σ i) i).2]
  rfl

end HallIdentity

open HallIdentity

/-! ## Schur classes -/

/-- `∑ ℓ_i = ∑ ν_i + ∑ c`. -/
theorem sum_ell {N : ℕ} (ν : Fin N → ℕ) : ∑ i, ell ν i = ∑ i, ν i + ∑ c : Fin N, (c : ℕ) := by
  simp only [ell, sum_add_distrib]
  congr 1
  exact Fintype.sum_equiv Fin.revPerm _ _ (fun x => by simp [Fin.val_rev]; omega)

/-- `∏_□ g'(h(□)) = (-1)^{|ν|} ∏_□ g(h(□))` when `g' = -g`. -/
theorem hookProdWith_neg {M : Type*} [CommRing M] {N : ℕ} (g g' : ℕ → M) (h : ∀ m, g' m = -g m)
    (ν : Fin N → ℕ) : hookProdWith g' ν = (-1) ^ (∑ i, ν i) * hookProdWith g ν := by
  simp only [hookProdWith, h]
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_neg, card_range]

/-- `∑_{r<N} r (N - 1 - r) = ∑_{r<N} r(r-1)/2`, both being `N(N-1)(N-2)/6`. -/
theorem sum_range_mul_sub (N : ℕ) :
    ∑ r ∈ range N, r * (N - 1 - r) = ∑ r ∈ range N, r.choose 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ (fun r => r.choose 2), ← ih, sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, mul_zero, add_zero]
    have h (r : ℕ) (hr : r ∈ range N) : r * (N - r) = r * (N - 1 - r) + r := by
      simp only [mem_range] at hr
      rw [← Nat.mul_add_one]
      congr 1
      omega
    rw [sum_congr rfl h, sum_add_distrib, sum_range_id, Nat.choose_two_right]

/-- **The exponent of the Jacobi–Trudi evaluation is `n(ν)` plus the column correction.**
`∑_{i<j} ℓ'_i = ∑_i i ν_i + ∑_c c(c-1)/2`. -/
theorem sum_Ioi_ell_rev {N : ℕ} (ν : Fin N → ℕ) :
    ∑ i : Fin N, ∑ j ∈ Ioi i, ell ν i.rev =
      ∑ i : Fin N, (i : ℕ) * ν i + ∑ c : Fin N, (c : ℕ).choose 2 := by
  simp only [sum_const, Fin.card_Ioi, smul_eq_mul]
  rw [show ∑ i : Fin N, (N - 1 - i) * ell ν i.rev = ∑ i : Fin N, (i : ℕ) * ell ν i from
    Fintype.sum_equiv Fin.revPerm _ _ (fun x => by simp [Fin.val_rev]; congr 1; omega)]
  simp only [ell, mul_add, sum_add_distrib]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun r => r * (N - 1 - r)),
    Fin.sum_univ_eq_sum_range (fun r => r.choose 2), sum_range_mul_sub]

/-- **The Schur class** `s_ν = sign(rev) · det [h_{ℓ_i - c}]` of a diagram `ν` in the Hall algebra,
the Jacobi–Trudi determinant of trivial characters with the columns in the standard order. -/
noncomputable def schur {k : Type*} [Field k] [Finite k] {N : ℕ} (ν : Fin N → ℕ) : Hall k :=
  ((-1 : ℤ) ^ (∑ c : Fin N, (c : ℕ))) • (jtMatrix (k := k) (ell ν)).det

variable {k : Type*} [Field k] [Finite k]

/-- The Schur class `s_ν` is homogeneous of degree `|ν|`. -/
theorem isHomog_schur {N : ℕ} (ν : Fin N → ℕ) : IsHomog (∑ i, ν i) (schur (k := k) ν) := by
  have h := isHomog_det_jtMatrix (k := k) (ell ν)
  rw [sum_ell, Nat.add_sub_cancel] at h
  exact isHomog_zsmul _ h

/-- `q = |k|` is not a root of unity. -/
theorem card_pow_ne_one (m : ℕ) (hm : 1 ≤ m) : (Nat.card k : ℂ) ^ m ≠ 1 := by
  have hq2 : (2 : ℝ) ≤ Nat.card k := by exact_mod_cast Finite.one_lt_card
  intro h
  have h' : ((Nat.card k : ℝ) ^ m : ℝ) = 1 := by exact_mod_cast h
  have : (1 : ℝ) < (Nat.card k : ℝ) ^ m := one_lt_pow₀ (by linarith) (by omega)
  linarith

theorem card_ne_zero' : (Nat.card k : ℂ) ≠ 0 := by
  have : 0 < Nat.card k := Nat.card_pos
  exact_mod_cast this.ne'

/-- **The `q`-hook formula for Schur classes**, with the column correction:
`ψ_{|ν|}(s_ν) · H_q(ν) · q^{∑_c c(c-1)/2} = q^E`. -/
theorem specialize_schur_mul {N : ℕ} (ν : Fin N → ℕ) (hν : Antitone ν) :
    specialize (∑ i, ν i) (schur (k := k) ν) *
        hookProdWith (fun m => 1 - (Nat.card k : ℂ) ^ m) ν *
        ∏ c : Fin N, (Nat.card k : ℂ) ^ (c : ℕ).choose 2 =
      (Nat.card k : ℂ) ^ (∑ i : Fin N, ∑ j ∈ Ioi i, ell ν i.rev) := by
  have h_main := specialize_det_jtMatrix_mul' (k := k) ν hν
  rw [show ∑ i, ell ν i - ∑ c : Fin N, (c : ℕ) = ∑ i, ν i by rw [sum_ell, Nat.add_sub_cancel],
    hookProdWith_neg (fun m => 1 - (Nat.card k : ℂ) ^ m) _ (fun m => by ring), sum_ell,
    pow_add] at h_main
  rw [schur, specialize_zsmul, zsmul_eq_mul]
  push_cast
  have hu : ((-1 : ℂ) ^ (∑ i, ν i)) * (-1) ^ (∑ i, ν i) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  linear_combination h_main + (-((-1 : ℂ) ^ (∑ c : Fin N, (c : ℕ)) *
    specialize (∑ i, ν i) (jtMatrix (k := k) (ell ν)).det *
    hookProdWith (fun m => 1 - (Nat.card k : ℂ) ^ m) ν *
    ∏ c : Fin N, (Nat.card k : ℂ) ^ (c : ℕ).choose 2)) * hu

/-- **The `q`-hook formula.** `ψ_{|ν|}(s_ν) · ∏_□ (1 - q^{h(□)}) = q^{n(ν)}`, `n(ν) = ∑_i i ν_i`: the
principal specialisation `s_ν(1, q, q², …) = q^{n(ν)} / H_q(ν)`. -/
theorem specialize_schur_mul_hookProd {N : ℕ} (ν : Fin N → ℕ) (hν : Antitone ν) :
    specialize (∑ i, ν i) (schur (k := k) ν) *
        hookProdWith (fun m => 1 - (Nat.card k : ℂ) ^ m) ν =
      (Nat.card k : ℂ) ^ (∑ i : Fin N, (i : ℕ) * ν i) := by
  have h := specialize_schur_mul (k := k) ν hν
  rw [sum_Ioi_ell_rev, pow_add, prod_pow_eq_pow_sum] at h
  exact mul_right_cancel₀ (pow_ne_zero _ card_ne_zero') h

/-- **The degree of the Schur class is the unipotent degree.**
`s_ν(1_n) · ∏_□ (1 - q^{h(□)}) = q^{n(ν)} · (q;q)_n`, `n = |ν|`, i.e.
`s_ν(1_n) = q^{n(ν)} ∏_{m ≤ n} (q^m - 1) / ∏_□ (q^{h(□)} - 1)`, Green's degree formula for the
unipotent character of `GL_n(𝔽_q)` attached to `ν`. -/
theorem schur_apply_one_mul_hookProd {N : ℕ} (ν : Fin N → ℕ) (hν : Antitone ν) :
    schur (k := k) ν (idClass k (∑ i, ν i)) *
        hookProdWith (fun m => 1 - (Nat.card k : ℂ) ^ m) ν =
      (Nat.card k : ℂ) ^ (∑ i : Fin N, (i : ℕ) * ν i) * qFact k (∑ i, ν i) := by
  rw [← specialize_schur_mul_hookProd ν hν, specialize]
  have := qFact_ne_zero (k := k) (∑ i, ν i)
  field_simp

/-! ## Hook classes and the Giambelli bridge -/

/-- The hook `(a | b) = (a + 1, 1^b)`, as a diagram with `1 + b` rows. -/
def hookShape (a b : ℕ) : Fin (1 + b) → ℕ := fun i => if (i : ℕ) = 0 then a + 1 else 1

theorem hookShape_antitone (a b : ℕ) : Antitone (hookShape a b) := by
  intro i j hij
  have := Fin.le_iff_val_le_val.1 hij
  simp only [hookShape]
  split_ifs <;> omega

theorem hookShape_isDurfee (a b : ℕ) : IsDurfee (d := 1) (e := b) (hookShape a b) := by
  intro i
  simp only [hookShape]
  split_ifs <;> omega

theorem sum_hookShape (a b : ℕ) : ∑ i, hookShape a b i = a + 1 + b := by
  simp only [hookShape]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i = 0 then a + 1 else 1), add_comm 1 b,
    sum_range_succ']
  simp
  omega

/-- `n((a | b)) = ∑_{c ≤ b} c = b(b+1)/2`, whatever the arm. -/
theorem sum_mul_hookShape (a b : ℕ) :
    ∑ i : Fin (1 + b), (i : ℕ) * hookShape a b i = ∑ c : Fin (1 + b), (c : ℕ) := by
  refine sum_congr rfl fun i _ => ?_
  simp only [hookShape]
  split_ifs with h
  · rw [h, zero_mul]
  · rw [mul_one]

/-- The `q`-hook product of the hook `(a | b)` is `(q;q)_a (q;q)_b (1 - q^{1+a+b})`: the `q`-Giambelli
identity in Durfee rank one. -/
theorem hookProdWith_hookShape {K : Type*} [Field K] (q : K) (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 ≤ m → q ^ m ≠ 1) (a b : ℕ) :
    hookProdWith (fun m => 1 - q ^ m) (hookShape a b) =
      qFactorial q a * qFactorial q b * (1 - q ^ (1 + a + b)) := by
  have hν := hookShape_antitone a b
  have hD := hookShape_isDurfee a b
  have h := qHookProd_mul_det_qGiambelli q hq0 hq hν hD
  have h_arm : ell (armDiagram (hookShape a b)) 0 = a := by
    rw [ell_armDiagram hν hD]; simp [hookShape]
  have h_leg : ell (legDiagram (hookShape a b)) 0 = b := by
    rw [ell_legDiagram hν hD]
    have h_tr : tr (hookShape a b) 0 = 1 + b := by
      rw [tr, filter_true_of_mem (fun i _ => by simp only [hookShape]; split_ifs <;> omega),
        card_univ, Fintype.card_fin]
    show tr (hookShape a b) 0 - 0 - 1 = b
    omega
  rw [det_unique, of_apply] at h
  have hE : ∀ f : Fin 1 → ℕ, ∑ i : Fin 1, ∑ j ∈ Ioi i, f j = 0 := fun f => by
    rw [Fin.sum_univ_one]
    refine sum_eq_zero fun j hj => absurd (Fin.lt_iff_val_lt_val.1 (mem_Ioi.1 hj)) ?_
    have := j.isLt
    simp
  rw [hE, pow_zero, Fin.default_eq_zero, h_arm, h_leg] at h
  have hX : (qFactorial q a * qFactorial q b * (1 - q ^ (1 + a + b)))⁻¹ ≠ 0 :=
    right_ne_zero_of_mul_eq_one h
  exact (mul_inv_eq_one₀ (fun h0 => hX (by rw [h0, _root_.inv_zero]))).1 h

/-- The hook class `s_{(a|b)} = s_{(a+1, 1^b)}`. -/
noncomputable def hookChar (a b : ℕ) : Hall k := schur (hookShape a b)

theorem isHomog_hookChar (a b : ℕ) : IsHomog (a + (b + 1)) (hookChar (k := k) a b) := by
  have h := isHomog_schur (k := k) (hookShape a b)
  rwa [sum_hookShape, show a + 1 + b = a + (b + 1) by ring] at h

/-- **The hook classes specialise to the `q`-Giambelli entries**, up to a column factor:
`ψ(s_{(a|b)}) · (q;q)_a (q;q)_b (1 - q^{1+a+b}) = q^{∑_{c ≤ b} c}`. -/
theorem specialize_hookChar (a b : ℕ) :
    specialize (a + (b + 1)) (hookChar (k := k) a b) *
        (qFactorial (Nat.card k : ℂ) a * qFactorial (Nat.card k : ℂ) b *
          (1 - (Nat.card k : ℂ) ^ (1 + a + b))) =
      (Nat.card k : ℂ) ^ (∑ c : Fin (1 + b), (c : ℕ)) := by
  have h := specialize_schur_mul_hookProd (k := k) (hookShape a b) (hookShape_antitone a b)
  rwa [sum_hookShape, show a + 1 + b = a + (b + 1) by ring, sum_mul_hookShape,
    hookProdWith_hookShape _ card_ne_zero' card_pow_ne_one] at h

/-- The Giambelli matrix of hook classes `[s_{(s_i | t_j)}]`, with `(s | t)` the Frobenius
coordinates of `ν`. -/
noncomputable def giambelliMatrix {d e : ℕ} (ν : Fin (d + e) → ℕ) :
    Matrix (Fin d) (Fin d) (Hall k) :=
  .of fun i j => hookChar (ell (armDiagram ν) i) (ell (legDiagram ν) j)

/-- **The Giambelli bridge.** For a diagram `ν` of Durfee rank `d` with Frobenius coordinates
`(s | t)`, the Giambelli determinant of hook classes in the Hall algebra evaluates as
`ψ(det [s_{(s_i | t_j)}]) · ∏_□ (1 - q^{h(□)}) = ∏_j q^{t_j(t_j+1)/2} · q^{∑_{i<j} (s_j + t_j + 1)}`. -/
theorem specialize_det_giambelli_mul {d e : ℕ} {ν : Fin (d + e) → ℕ} (hν : Antitone ν)
    (hD : IsDurfee ν) :
    specialize (∑ i, ell (armDiagram ν) i + ∑ j, (ell (legDiagram ν) j + 1))
        (giambelliMatrix (k := k) ν).det *
        hookProdWith (fun m => 1 - (Nat.card k : ℂ) ^ m) ν =
      (∏ j : Fin d, (Nat.card k : ℂ) ^ (∑ c : Fin (1 + ell (legDiagram ν) j), (c : ℕ))) *
        (Nat.card k : ℂ) ^
          (∑ i : Fin d, ∑ j ∈ Ioi i, (ell (armDiagram ν) j + ell (legDiagram ν) j + 1)) := by
  set q : ℂ := (Nat.card k : ℂ)
  set s := ell (armDiagram ν)
  set t := ell (legDiagram ν)
  rw [specialize_det_of_isHomog (giambelliMatrix (k := k) ν) s (fun j => t j + 1)
    (fun i j => isHomog_hookChar _ _)]
  have hg (m : ℕ) (hm : 1 ≤ m) : (1 : ℂ) - q ^ m ≠ 0 := sub_ne_zero.2 (card_pow_ne_one m hm).symm
  have hf (n : ℕ) : qFactorial q n ≠ 0 := prod_ne_zero_iff.2 fun m hm => hg m (mem_Ico.1 hm).1
  have h_entry (i j : Fin d) : specialize (s i + (t j + 1)) (giambelliMatrix (k := k) ν i j) =
      q ^ (∑ c : Fin (1 + t j), (c : ℕ)) *
        (qFactorial q (s i) * qFactorial q (t j) * (1 - q ^ (1 + s i + t j)))⁻¹ := by
    have hne : qFactorial q (s i) * qFactorial q (t j) * (1 - q ^ (1 + s i + t j)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hf _) (hf _)) (hg _ (by omega))
    rw [eq_mul_inv_iff_mul_eq₀ hne]
    exact specialize_hookChar (s i) (t j)
  simp only [h_entry]
  rw [show (of fun i j => q ^ (∑ c : Fin (1 + t j), (c : ℕ)) *
      (qFactorial q (s i) * qFactorial q (t j) * (1 - q ^ (1 + s i + t j)))⁻¹).det =
      (∏ j, q ^ (∑ c : Fin (1 + t j), (c : ℕ))) * (of fun i j : Fin d =>
        (qFactorial q (s i) * qFactorial q (t j) * (1 - q ^ (1 + s i + t j)))⁻¹).det from
    det_mul_row (fun j => q ^ (∑ c : Fin (1 + t j), (c : ℕ))) _]
  have hG := qHookProd_mul_det_qGiambelli q card_ne_zero' card_pow_ne_one hν hD
  rw [← hG]
  ring

/-! ## The specialised Giambelli identity -/

section Frobenius

variable {d e : ℕ} {ν : Fin (d + e) → ℕ}

/-- **Double counting of the leg region.** `∑_{r<e} w(d+r) ν_{d+r} = ∑_{c<d} ∑_{d ≤ m < ν'_c} w(m)`:
the boxes below the Durfee square, counted by rows and by columns. -/
theorem sum_leg_rows (w : ℕ → ℕ) (hν : Antitone ν) (hD : IsDurfee ν) :
    ∑ r : Fin e, w (d + r) * ν (Fin.natAdd d r) = ∑ c : Fin d, ∑ m ∈ Ico d (tr ν c), w m := by
  have h_row (r : Fin e) : w (d + r) * ν (Fin.natAdd d r) =
      ∑ c : Fin d, if d + (r : ℕ) < tr ν c then w (d + r) else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    congr 1
    rw [← card_filter_fin_lt (le_d_of_isDurfee hν hD r)]
    congr 1
    ext c
    simp only [mem_filter, mem_univ, true_and]
    have := lt_iff_lt_tr hν (Fin.natAdd d r) c
    simp only [Fin.val_natAdd] at this
    exact this
  rw [sum_congr rfl fun r _ => h_row r, sum_comm]
  refine sum_congr rfl fun c _ => ?_
  have hM1 := le_tr_of_isDurfee hν hD c
  have hM2 : tr ν c ≤ d + e := tr_le ν c
  rw [Fin.sum_univ_eq_sum_range (fun r => if d + r < tr ν c then w (d + r) else 0), ← sum_filter,
    sum_Ico_eq_sum_range]
  congr 1
  ext r
  simp only [mem_filter, mem_range]
  omega

/-- `∑_{j<d} (2j + 1) = d²`. -/
theorem sum_two_mul_add_one (d : ℕ) : ∑ j : Fin d, (2 * (j : ℕ) + 1) = d * d := by
  rw [Fin.sum_univ_eq_sum_range (fun j => 2 * j + 1)]
  induction d with
  | zero => simp
  | succ d ih => rw [sum_range_succ, ih]; ring

/-- **The size in Frobenius coordinates.** `|ν| = ∑_i s_i + ∑_j (t_j + 1)`. -/
theorem sum_eq_frobenius (hν : Antitone ν) (hD : IsDurfee ν) :
    ∑ i, ν i = ∑ i, ell (armDiagram ν) i + ∑ j, (ell (legDiagram ν) j + 1) := by
  have h_leg := sum_leg_rows (fun _ => 1) hν hD
  simp only [one_mul, sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at h_leg
  rw [Fin.sum_univ_add, h_leg]
  refine Nat.add_right_cancel (m := d * d) ?_
  have h_pt (j : Fin d) : ν (Fin.castAdd e j) + (tr ν j - d) + d =
      ell (armDiagram ν) j + (ell (legDiagram ν) j + 1) + (2 * (j : ℕ) + 1) := by
    have := le_of_isDurfee hν hD j
    have := le_tr_of_isDurfee hν hD j
    have := j.isLt
    rw [ell_armDiagram hν hD, ell_legDiagram hν hD]
    omega
  have h_sum := sum_congr rfl fun j (_ : j ∈ (univ : Finset (Fin d))) => h_pt j
  have h2 := sum_two_mul_add_one d
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h_sum h2 ⊢
  omega

/-- `∑_i ∑_{j>i} f(j) = ∑_j j f(j)`. -/
theorem sum_Ioi_eq_sum_mul (f : Fin d → ℕ) :
    ∑ i : Fin d, ∑ j ∈ Ioi i, f j = ∑ j : Fin d, (j : ℕ) * f j := by
  rw [show ∑ i : Fin d, ∑ j ∈ Ioi i, f j = ∑ i : Fin d, ∑ j : Fin d, if i < j then f j else 0 by
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter]; congr 1; ext j; simp]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  congr 1
  rw [← card_filter_fin_lt (d := d) (m := j) j.isLt.le]
  rfl

/-- `∑_{j<d} (j(j+1) + ∑_{m<j} m) = d ∑_{m<d} m`. -/
theorem sum_aux_triangle (d : ℕ) :
    ∑ j : Fin d, ((j : ℕ) * (j + 1) + ∑ m ∈ range j, m) = d * ∑ m ∈ range d, m := by
  rw [Fin.sum_univ_eq_sum_range (fun j => j * (j + 1) + ∑ m ∈ range j, m)]
  induction d with
  | zero => simp
  | succ d ih => rw [sum_range_succ, ih, sum_range_succ]; ring

/-- One column of the Durfee square: with `V = ν_j`, `M = ν'_j`, `s = V - j - 1`, `t = M - j - 1`,
`j V + ∑_{d ≤ m < M} m + T(d) = T(t + 1) + j (s + t + 1) + j (j + 1) + T(j)`, `T(n) = ∑_{m<n} m`. -/
theorem column_identity (j V M d : ℕ) (hV : j < V) (hM : j < M) (hdM : d ≤ M) :
    j * V + ∑ m ∈ Ico d M, m + ∑ m ∈ range d, m =
      ∑ m ∈ range (1 + (M - j - 1)), m + j * ((V - j - 1) + (M - j - 1) + 1) +
        j * (j + 1) + ∑ m ∈ range j, m := by
  rw [add_assoc, add_comm (∑ m ∈ Ico d M, m), sum_range_add_sum_Ico _ hdM]
  obtain ⟨u, rfl⟩ : ∃ u, V = u + j + 1 := ⟨V - j - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, M = b + 1 + j := ⟨M - j - 1, by omega⟩
  rw [show u + j + 1 - j - 1 = u by omega, show b + 1 + j - j - 1 = b by omega,
    show 1 + b = b + 1 by omega, sum_range_add, sum_add_distrib, sum_const, card_range, smul_eq_mul]
  ring

/-- **`n(ν)` in Frobenius coordinates.**
`∑_i i ν_i = ∑_j t_j (t_j + 1)/2 + ∑_{i<j} (s_j + t_j + 1)`, with `t(t+1)/2 = ∑_{c ≤ t} c`. -/
theorem sum_mul_eq_frobenius (hν : Antitone ν) (hD : IsDurfee ν) :
    ∑ i : Fin (d + e), (i : ℕ) * ν i =
      ∑ j : Fin d, ∑ c : Fin (1 + ell (legDiagram ν) j), (c : ℕ) +
        ∑ i : Fin d, ∑ j ∈ Ioi i, (ell (armDiagram ν) j + ell (legDiagram ν) j + 1) := by
  have h_leg := sum_leg_rows (fun m => m) hν hD
  rw [Fin.sum_univ_add]
  simp only [Fin.val_castAdd, Fin.val_natAdd]
  rw [h_leg, sum_Ioi_eq_sum_mul]
  simp only [Fin.sum_univ_eq_sum_range (fun c => c)]
  refine Nat.add_right_cancel (m := d * ∑ m ∈ range d, m) ?_
  have h3 := sum_aux_triangle d
  have h_pt (j : Fin d) : (j : ℕ) * ν (Fin.castAdd e j) + ∑ m ∈ Ico d (tr ν j), m +
      ∑ m ∈ range d, m =
      ∑ m ∈ range (1 + ell (legDiagram ν) j), m +
        (j : ℕ) * (ell (armDiagram ν) j + ell (legDiagram ν) j + 1) +
        ((j : ℕ) * (j + 1) + ∑ m ∈ range j, m) := by
    have h1 := le_of_isDurfee hν hD j
    have h2 := le_tr_of_isDurfee hν hD j
    rw [ell_armDiagram hν hD, ell_legDiagram hν hD, ← add_assoc]
    exact column_identity j _ _ d (by omega) (by omega) h2
  have h_sum := sum_congr rfl fun j (_ : j ∈ (univ : Finset (Fin d))) => h_pt j
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h_sum h3 ⊢
  omega

end Frobenius

/-- **The specialised Giambelli identity.** For a diagram `ν` with Frobenius coordinates `(s | t)`,
the Giambelli determinant of hook classes and the Schur class have the same specialisation:
`ψ_{|ν|}(det [s_{(s_i | t_j)}]) = ψ_{|ν|}(s_ν)`. -/
theorem specialize_det_giambelli_eq {d e : ℕ} {ν : Fin (d + e) → ℕ} (hν : Antitone ν)
    (hD : IsDurfee ν) :
    specialize (∑ i, ν i) (giambelliMatrix (k := k) ν).det =
      specialize (∑ i, ν i) (schur (k := k) ν) := by
  have h1 := specialize_det_giambelli_mul (k := k) hν hD
  have h2 := specialize_schur_mul_hookProd (k := k) ν hν
  rw [← sum_eq_frobenius hν hD, prod_pow_eq_pow_sum, ← pow_add, ← sum_mul_eq_frobenius hν hD]
    at h1
  have hH : hookProdWith (fun m => 1 - (Nat.card k : ℂ) ^ m) ν ≠ 0 :=
    right_ne_zero_of_mul (h2 ▸ pow_ne_zero _ card_ne_zero')
  exact mul_right_cancel₀ hH (h1.trans h2.symm)

end HookRH
