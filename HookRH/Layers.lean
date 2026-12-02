/-
Copyright (c) 2026 Paul-Olivier Dehaye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HookRH.Layers.Places.CentredScaling
import HookRH.Layers.Places.CentredTwists
import HookRH.Layers.Places.CentredWeights
import HookRH.Layers.Places.ColourSplit
import HookRH.Layers.Places.Places
import HookRH.Layers.Places.TateGaussian
import HookRH.Layers.Places.TateNormalization
import HookRH.Layers.Recursion
import HookRH.Layers.RecursionTheorems

/-!
# Section 2 of the paper: two layers of normalisation

* `HookRH.Layers.Places` — §2.1, the mathematical layer, across places: Tate's Gaussian and local zeta
  integral at the complex places (`TateGaussian`), Tate's normalisation at the finite places
  (`TateNormalization`), centring at the infinite places (`CentredScaling`, `CentredWeights`,
  `CentredTwists`), and one Fock space per place (`Places`, `ColourSplit`).
* `HookRH.Layers.Recursion` — §2.2, the computational layer: recursion on partitions by rows and by
  hooks, and `termination_by`; `HookRH.Layers.RecursionTheorems` proves that the two recursions agree
  and that the recursion on hooks is symmetric under transposition.
-/
