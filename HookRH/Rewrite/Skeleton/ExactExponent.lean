/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import New.Determinant.Chain.ChainNorms
import HookRH.Rewrite.Skeleton.IndexExponent
/-!
# The index of the last level, with its exponent

`New.Data.exists_stdLevelIndex_lastLevel_eq` gives the index of the last level of the chain of
lifts as `C N(Q)^k δ(ϑ)^m N_m / (N_0 N_1^m)` for some integer `k`. With the explicit order of the
parabolic subgroups (`HookRH.IndexExponent.card_parabolic_blockNumber`) the same proof gives
`k = -(r t m + t² m(m-1)/2)`, with `r` the rank of `Y₀` and `t` the rank step of the tower
(`exists_stdLevelIndex_lastLevel_eq_explicit`). The proof is that of the formalization, with the
explicit exponent.
-/

open New New.Data
open Finset Fintype New.Exchange Subgroup New.LevelPlaces TauCeti.ArrowTriangle

namespace HookRH.ExactExponent

theorem exists_stdLevelIndex_lastLevel_eq_explicit {P : Parameters} (D : Data P) :
    ∃ C : ℂ, ∀ ϑ : D.MFoldTwist,
      (stdLevelIndex (D.lastLevel ϑ) : ℂ) =
        C * Fintype.card (D.twistModulus ϑ 0).ResidueRing ^
          (-((card D.RowIndex * D.t * D.m + D.t ^ 2 * D.m.choose 2 : ℕ) : ℤ)) * (D.descentPair ϑ 1).gramFactor ^ D.m
          *
            D.triangleGLCard false ϑ D.m /
          (D.triangleGLCard false ϑ 0 * D.triangleGLCard false ϑ 1 ^ D.m) := by
  -- Every quantity is a product over the chosen places times a product over `TwistIndex`. The
  -- former factors do not depend on `ϑ`; the constant (values at the trivial twist) absorbs
  -- them. At `w ∈ TwistIndex`, counting the flag groups leaves a fixed power of the number of
  -- elements of the residue field at `w`.
  obtain ⟨k, hk_def⟩ : ∃ k : ℕ → ℕ, k = fun j ↦ card D.RowIndex * D.t * j + D.t ^ 2 * j.choose 2 :=
    ⟨_, rfl⟩
  have card_parab : ∀ (j : ℕ) (R : Type) [CommRing R],
      Nat.card (parabolic (R := R) (blockNumber (R := D.RowIndex) (T := Fin D.t) j)) =
        Nat.card (GL D.RowIndex R) * Nat.card (GL (Fin D.t) R) ^ j * Nat.card R ^ k j := by
    intro j R _
    simpa [hk_def, Fintype.card_fin] using
      HookRH.IndexExponent.card_parabolic_blockNumber D.RowIndex (Fin D.t) j R
  have hk : ((k 1 : ℤ) - D.t * card D.RowIndex) * D.m - k D.m =
      -((card D.RowIndex * D.t * D.m + D.t ^ 2 * D.m.choose 2 : ℕ) : ℤ) := by
    subst hk_def
    simp only [show Nat.choose 1 2 = 0 from rfl]
    push_cast
    ring
  refine ⟨D.triangleGLCard false 1 0 *
      (D.triangleGLCard false 1 1 / (D.descentPair .one 1).gramFactor) ^ D.m, fun ϑ ↦ ?_⟩
  rw [← hk]
  let κ (w : (D.levelPlaces ϑ).TwistIndex) : Type := ResField ((D.levelPlaces ϑ).twistPlace w)
  -- Lagrange's theorem for the flag group in `GL (D.GridIndex false 0 n)` over the residue field at
  -- `w ∈ TwistIndex`.
  have card_GL_eq (n : ℕ) (w : (D.levelPlaces ϑ).TwistIndex) :
      (parabolic (R := κ w) (blockNumber (R := D.RowIndex) (T := Fin D.t) n)).index *
          (Nat.card (GL D.RowIndex (κ w)) * Nat.card (GL (Fin D.t) (κ w)) ^ n *
            Nat.card (κ w) ^ k n) =
        Nat.card (GL (D.GridIndex false 0 n) (κ w)) := by
    rw [← card_parab]
    exact index_mul_card _
  -- The trivial twist has empty `TwistIndex`.
  have no_places : (univ : Finset (D.levelPlaces .one).TwistIndex) = ∅ :=
    univ_eq_empty_iff.2 ⟨nofun⟩
  simp only [D.stdLevelIndex_lastLevel_eq_prod ϑ, D.triangleGLCard_false_eq_prod]
  -- Write both sides as products over the places, replace the orders of
  -- `GL (D.GridIndex false 0 1)` and `GL (D.GridIndex false 0 D.m)` at `w ∈ TwistIndex` by the flag
  -- count, and clear denominators. The index that enters `DescentPair.gramFactor` is that of the
  -- flag group of `D.GridIndex false 0 1`.
  simp +instances [κ, index_rangeParabolic_inl_eq, no_places, ← card_GL_eq 1, ← card_GL_eq D.m,
    DescentPair.gramFactor, descentPair, DescentPair.rankDiff, descentResidueLevel,
    card_levelModulus_residueRing, card_ResField, relIndex_levelOf, Nat.card_pi,
      Seesaw.index_pi_univ,
    div_pow, prod_eq_zero_iff, zpow_sub₀, zpow_add₀, zpow_mul, prod_pow,
    -Nat.card_eq_fintype_card, prod_mul_distrib, IsDedekindDomain.HeightOneSpectrum.ne_bot]
  field_simp [prod_eq_zero_iff, NeZero.ne, index_ne_zero_of_finite,
    IsDedekindDomain.HeightOneSpectrum.ne_bot]
  -- The factors at the chosen places for `ϑ` and for the trivial twist agree by definition.
  ring!

end HookRH.ExactExponent
