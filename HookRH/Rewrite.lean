/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Rewrite.Skeleton.ExactChain
import HookRH.Rewrite.Skeleton.ExactE
import HookRH.Rewrite.Skeleton.ExactExchange
import HookRH.Rewrite.Skeleton.ExactExponent
import HookRH.Rewrite.Skeleton.ExactFinal
import HookRH.Rewrite.Skeleton.ExactTriangle
import HookRH.Rewrite.Skeleton.GramPlaces
import HookRH.Rewrite.Skeleton.IndexExponent
import HookRH.Rewrite.Skeleton.LiftCostPlaces
import HookRH.Rewrite.Skeleton.NormPow
import HookRH.Rewrite.InfinitePlaces.Bridge
import HookRH.Rewrite.InfinitePlaces.Cauchy
import HookRH.Rewrite.InfinitePlaces.Durfee
import HookRH.Rewrite.InfinitePlaces.Fock.Basic
import HookRH.Rewrite.InfinitePlaces.Fock.Cayley
import HookRH.Rewrite.InfinitePlaces.Fock.CayleyConst
import HookRH.Rewrite.InfinitePlaces.Fock.HookIdentity
import HookRH.Rewrite.InfinitePlaces.FrameConstant
import HookRH.Rewrite.InfinitePlaces.Giambelli
import HookRH.Rewrite.InfinitePlaces.HookBounds
import HookRH.Rewrite.InfinitePlaces.Hooks
import HookRH.Rewrite.InfinitePlaces.JacobiTrudi
import HookRH.Rewrite.InfinitePlaces.OneRowHooks
import HookRH.Rewrite.InfinitePlaces.StaircaseColumns
import HookRH.Rewrite.FinitePlaces.GiambelliRing
import HookRH.Rewrite.FinitePlaces.GreenDegree
import HookRH.Rewrite.FinitePlaces.HallGiambelli
import HookRH.Rewrite.FinitePlaces.HallGiambelliIdentity
import HookRH.Rewrite.FinitePlaces.HallIdentity
import HookRH.Rewrite.FinitePlaces.HallJacobiTrudi
import HookRH.Rewrite.FinitePlaces.HallPowerSums
import HookRH.Rewrite.FinitePlaces.LabelSpecialize
import HookRH.Rewrite.FinitePlaces.QGiambelli
import HookRH.Rewrite.FinitePlaces.QHooks
import HookRH.Rewrite.FinitePlaces.QJacobiTrudi
import HookRH.Rewrite.Bounds.DurfeeBounds
import HookRH.Rewrite.Bounds.DurfeeStaircase
import HookRH.Rewrite.Bounds.ExactBoxes
import HookRH.Rewrite.Bounds.ExplicitExponents
import HookRH.Rewrite.Bounds.KernelSize
import HookRH.Rewrite.Bounds.OtherExponents

/-!
# Section 4 of the paper: a formalized rewrite of parts of the condensed proof

* `HookRH.Rewrite.Skeleton` — §4.1, the skeleton of the lower bound place by place, and the exact
  ratio of chain determinants with `e = -2rtm` (`ExactFinal.chainDeterminant_div_one_eq_euler`).
* `HookRH.Rewrite.InfinitePlaces` — §4.2, hook numbers: the Fock hook identity (`Fock`), Frobenius's
  identity, the Durfee decomposition and the Giambelli form (`Hooks`, `Durfee`, `Cauchy`, `Giambelli`),
  the bridge to the condensed proof (`Bridge`), the staircase `μ⁻_j` and the frame constant.
* `HookRH.Rewrite.FinitePlaces` — §4.3, the Hall algebra: Schur classes, Jacobi–Trudi and Giambelli as
  class functions, power sums and the label characters, Green's degrees.
* `HookRH.Rewrite.Bounds` — §4.5, accounting of the bounds: the size of `μ⁻_j`, the Durfee bounds, and
  the exponent `999` replaced by `54`, and the definite kernels measured by the short side (`KernelSize`).

§3 (insights from the random matrix conjectures) and §4.4 (lower order terms) have no Lean counterpart
of their own; the Giambelli identities they rely on are in `InfinitePlaces` and `FinitePlaces`.
-/
