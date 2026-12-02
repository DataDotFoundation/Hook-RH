/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.FinitePlaces.HallGiambelli
import HookRH.Rewrite.FinitePlaces.GiambelliRing
/-!
# Giambelli's identity in the Hall algebra

For a diagram `ν` with Frobenius coordinates `(s | t)`, the Schur class is the Giambelli determinant
of hook classes, as class functions on `GL_n(𝔽_q)`:

  `s_ν = det [s_{(s_i | t_j)}]_{i,j<d}`   (`schur_eq_det_giambelliMatrix`).

The proof has two halves. Over any commutative ring, the Jacobi–Trudi determinant reduces to a
`d × d` determinant of entries `G(s_i + 1, t_j)` up to sign (`HookRH.det_jtR_eq`); for a hook that
determinant is the single entry, so `G(a + 1, b) = κ_b · s_{(a|b)}` with a sign `κ_b` depending only
on the leg (`giambelliEntry_eq`). Hence `s_ν = z · det [s_{(s_i | t_j)}]` with `z = ±1`. The sign is
then read off from the specialisation: both sides have the same nonzero image under
`ψ(f) = f(1_n) / (q;q)_n` (`HookRH.specialize_det_giambelli_eq` and the `q`-hook formula), so `z = 1`.
-/

open Finset Matrix New New.Hall HookRH.HallIdentity

namespace HookRH

variable {k : Type*} [Field k] [Finite k]

theorem cast_units_mul_self {R : Type*} [CommRing R] (u : ℤˣ) :
    ((u : ℤ) : R) * ((u : ℤ) : R) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

theorem jtMatrix_eq_jtR {N : ℕ} (ℓ : Fin N → ℕ) : jtMatrix (k := k) ℓ = jtR triv ℓ := rfl

theorem triv_zero : triv (k := k) 0 = 1 := rfl

/-- **The Schur class as a `d × d` determinant**, up to an explicit sign. -/
theorem schur_eq_units_smul_det {d e : ℕ} {ν : Fin (d + e) → ℕ} (hν : Antitone ν)
    (hD : IsDurfee ν) :
    schur (k := k) ν = ((((-1 : ℤˣ) ^ (∑ c : Fin (d + e), (c : ℕ))) *
        Equiv.Perm.sign (Fin.revPerm (n := d + e)) * Equiv.Perm.sign (frobeniusPerm hν hD) : ℤˣ) :
          ℤ) •
      (Matrix.of fun i j : Fin d =>
        giambelliEntry (triv (k := k)) (ell (armDiagram ν) i + 1) (ell (legDiagram ν) j)).det := by
  have h := det_jtR_eq (triv (k := k)) triv_zero hν hD
  rw [schur, jtMatrix_eq_jtR]
  have hJ : (jtR (triv (k := k)) (ell ν)).det =
      ((Equiv.Perm.sign (Fin.revPerm (n := d + e)) : ℤ) : Hall k) *
        ((Equiv.Perm.sign (frobeniusPerm hν hD) : ℤ) : Hall k) *
        (Matrix.of fun i j : Fin d =>
          giambelliEntry (triv (k := k)) (ell (armDiagram ν) i + 1) (ell (legDiagram ν) j)).det := by
    rw [mul_assoc, ← h, ← mul_assoc, cast_units_mul_self, one_mul]
  rw [hJ]
  simp only [zsmul_eq_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  ring

/-! ## Hooks -/

theorem ell_armDiagram_hookShape (a b : ℕ) : ell (armDiagram (hookShape a b)) 0 = a := by
  rw [ell_armDiagram (hookShape_antitone a b) (hookShape_isDurfee a b)]
  simp [hookShape]

theorem tr_hookShape (a b : ℕ) : tr (hookShape a b) 0 = 1 + b := by
  rw [tr, filter_true_of_mem (fun i _ => by simp only [hookShape]; split_ifs <;> omega),
    card_univ, Fintype.card_fin]

theorem ell_legDiagram_hookShape (a b : ℕ) : ell (legDiagram (hookShape a b)) 0 = b := by
  rw [ell_legDiagram (hookShape_antitone a b) (hookShape_isDurfee a b)]
  show tr (hookShape a b) 0 - 0 - 1 = b
  rw [tr_hookShape]
  omega

/-- The column partition of a hook does not depend on its arm. -/
theorem frobeniusFun_hookShape (a b : ℕ) :
    frobeniusFun (hookShape a b) = frobeniusFun (hookShape 0 b) := by
  funext x
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
  rcases x with j | r
  · have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    simp only [frobeniusFun, Equiv.symm_apply_apply, Sum.elim_inl]
    have h1 := tr_hookShape a b
    have h2 := tr_hookShape 0 b
    simp only [Fin.ext_iff]
    exact congrArg (fun x => x - ((0 : Fin 1) : ℕ) - 1) (h1.trans h2.symm)
  · simp [frobeniusFun, hookShape]

theorem frobeniusPerm_hookShape (a b : ℕ) :
    frobeniusPerm (hookShape_antitone a b) (hookShape_isDurfee a b) =
      frobeniusPerm (hookShape_antitone 0 b) (hookShape_isDurfee 0 b) :=
  Equiv.ext fun x => congrFun (frobeniusFun_hookShape a b) x

/-- The sign `κ_b` relating hook classes to the entries `G`. -/
noncomputable def hookSign (b : ℕ) : ℤˣ :=
  (-1 : ℤˣ) ^ (∑ c : Fin (1 + b), (c : ℕ)) * Equiv.Perm.sign (Fin.revPerm (n := 1 + b)) *
    Equiv.Perm.sign (frobeniusPerm (hookShape_antitone 0 b) (hookShape_isDurfee 0 b))

/-- `s_{(a|b)} = κ_b · G(a + 1, b)`. -/
theorem hookChar_eq (a b : ℕ) :
    hookChar (k := k) a b = ((hookSign b : ℤ) : Hall k) * giambelliEntry (triv (k := k)) (a + 1) b := by
  rw [hookChar, schur_eq_units_smul_det (hookShape_antitone a b) (hookShape_isDurfee a b),
    frobeniusPerm_hookShape, det_unique, of_apply, Fin.default_eq_zero,
    ell_armDiagram_hookShape, ell_legDiagram_hookShape, zsmul_eq_mul]
  rfl

/-- `G(a + 1, b) = κ_b · s_{(a|b)}`. -/
theorem giambelliEntry_eq (a b : ℕ) :
    giambelliEntry (triv (k := k)) (a + 1) b = ((hookSign b : ℤ) : Hall k) * hookChar (k := k) a b := by
  rw [hookChar_eq, ← mul_assoc, cast_units_mul_self, one_mul]

/-! ## Giambelli's identity -/

/-- **Giambelli's identity in the Hall algebra.** For a diagram `ν` with Frobenius coordinates
`(s | t)`, `s_ν = det [s_{(s_i | t_j)}]_{i,j<d}` as class functions. -/
theorem schur_eq_det_giambelliMatrix {d e : ℕ} {ν : Fin (d + e) → ℕ} (hν : Antitone ν)
    (hD : IsDurfee ν) : schur (k := k) ν = (giambelliMatrix (k := k) ν).det := by
  set t := ell (legDiagram ν)
  have hF : (Matrix.of fun i j : Fin d =>
      giambelliEntry (triv (k := k)) (ell (armDiagram ν) i + 1) (t j)).det =
      (∏ j, ((hookSign (t j) : ℤ) : Hall k)) * (giambelliMatrix (k := k) ν).det := by
    rw [← det_mul_row]
    congr 1
    ext i j
    simp only [of_apply, giambelliMatrix]
    rw [giambelliEntry_eq]
  set z : ℤˣ := (-1 : ℤˣ) ^ (∑ c : Fin (d + e), (c : ℕ)) *
    Equiv.Perm.sign (Fin.revPerm (n := d + e)) * Equiv.Perm.sign (frobeniusPerm hν hD) *
      ∏ j, hookSign (t j)
  have h_z : schur (k := k) ν = (z : ℤ) • (giambelliMatrix (k := k) ν).det := by
    rw [schur_eq_units_smul_det hν hD, hF]
    simp only [z, zsmul_eq_mul, Units.val_mul, Int.cast_mul, Units.coe_prod, Int.cast_prod]
    ring
  -- The sign is `1`: compare the specialisations.
  have h_eq := specialize_det_giambelli_eq (k := k) hν hD
  have h_ne : specialize (∑ i, ν i) (schur (k := k) ν) ≠ 0 :=
    left_ne_zero_of_mul ((specialize_schur_mul_hookProd (k := k) ν hν) ▸
      pow_ne_zero _ card_ne_zero')
  have h1 := congrArg (specialize (∑ i, ν i)) h_z
  rw [specialize_zsmul, h_eq] at h1
  rcases Int.units_eq_one_or z with hz | hz
  · rw [h_z, hz, Units.val_one, one_smul]
  · exfalso
    rw [hz, Units.val_neg, Units.val_one, neg_smul, one_smul] at h1
    exact h_ne (by linear_combination h1 / 2)

end HookRH
