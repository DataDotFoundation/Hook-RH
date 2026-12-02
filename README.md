# Hook-RH

The Lean companion of the paper *Normalizations and recursions in the Lean proof of GRH*
(P.-O. Dehaye, M. Fröhlich; draft in [`paper/fock_hook_identity.tex`](paper/fock_hook_identity.tex),
complements in [`paper/complements.tex`](paper/complements.tex)).

In studies of the moment conjectures for the Riemann zeta function, the conjectures take a simpler form
with the Hardy phase, a normalization at the infinite places respectful of a global norm equal to 1, and
lower order terms come out of Giambelli identities, which rest on a recursion on partitions by Durfee
rank, arms and legs, and interleave factors at the infinite and the finite places. Aided by Lean, the
paper explores how some of the most mysterious parts of the Lean proof of GRH for Dirichlet
L-functions can be rewritten respecting those symmetries, with a more precise accounting of some of the
bounds involved. The results are partial and preliminary. The aim is also to start a conversation with
the mathematical community on tools that support the exploration of proof structures, now that formal
proofs, many of them AI-assisted, are becoming abundant.

This is not a new proof of anything. Hook-RH works on top of the condensed proof, which it does not
modify.

## Structure

| module | paper |
|---|---|
| `HookRH.Layers.Places` | §2.1, the mathematical layer: normalization across places |
| `HookRH.Layers.Recursion`, `HookRH.Layers.RecursionTheorems` | §2.2, the computational layer: recursion |
| `HookRH.Rewrite.Skeleton` | §4.1, the skeleton of the lower bound, place by place |
| `HookRH.Rewrite.InfinitePlaces` | §4.2, local factors at the infinite places: hook numbers |
| `HookRH.Rewrite.FinitePlaces` | §4.3, local factors at the finite places: the Hall algebra |
| `HookRH.Rewrite.Bounds` | §4.5, accounting of the bounds |
| `HookRH.Appendix` | the appendices |
| `HookRH.Complements` | the complements |

Each folder has an umbrella module (`HookRH/Layers.lean`, `HookRH/Rewrite.lean`, …) whose docstring maps
its files to the paper. Sections 3, 4.4 and 5 have no Lean of their own.

## Referring to declarations

The paper writes `condensed-rh:<name>` for a fully qualified declaration (or `condensed-rh:src/...` for a
file) in the pinned condensed proof, `leanprover-community/riemann-hypothesis` at commit `c5a6c91`, and
`hook-rh:<name>` for declarations of this repository; dependencies are `mathlib:`, `tauceti:` and
`lean:` (core), at the versions in `lake-manifest.json`. An explicit commit can be added after the
prefix, as in `condensed-rh@c5a6c91:New.Rows.hookNumberMinus_le`.

## Reproducing

```bash
lake exe mathlib/cache get        # Mathlib's cache only
lake build                        # builds the condensed proof's imported modules from source, then Hook-RH
lake env lean HookRH/Audit.lean   # axioms of the main results
lake build New Main               # the whole condensed proof, from source (needed by the audit script)
scripts/scale_audit.sh 290        # x^1000 ≤ x₁ weakened to x^290 ≤ x₁ (and 999 → 49): the proof builds
scripts/scale_audit.sh 280        # fails only in New.Spanning.Bessel.FillingData
GAP=1 scripts/scale_audit.sh 1000 # halfGap r^8 → r^6 m^9 (threshold r^7 → r^6 m^8): the proof builds
```

The audit script builds a private copy of the condensed proof in a temporary directory; nothing
upstream is modified. The condensed proof's own build cache is not used here: it contains unverified
third-party builds.

## Files

**§2 Two layers of normalization** (`HookRH/Layers`)

- `Places/CentredScaling.lean` — Centred scalings: a common scale times a part of product one
- `Places/CentredTwists.lean` — The determinant twists of the real Weil representations: a common part
- `Places/CentredWeights.lean` — The lift weights along the tower: a common part and a centred part
- `Places/ColourSplit.lean` — The Fock norm is multiplicative over colours
- `Places/Places.lean` — One Fock space per place
- `Places/TateGaussian.lean` — Tate's Gaussian on `ℂ`: moments and local zeta integral
- `Places/TateNormalization.lean` — Tate's normalisation at the finite places
- `Recursion.lean` — Two recursions on partitions
- `RecursionTheorems.lean` — The two recursions agree, and the recursion on hooks is symmetric

**§4.1 The skeleton of the lower bound** (`HookRH/Rewrite/Skeleton`)

- `ExactChain.lean` — The chain determinant of the GRH proof, exactly
- `ExactE.lean` — The exponent `e` of the chain determinant
- `ExactExchange.lean` — The exchange constants of the triangle of lifts, with their exponents
- `ExactExponent.lean` — The index of the last level, with its exponent
- `ExactFinal.lean` — The chain determinant of the GRH proof, with no unknown exponent
- `ExactTriangle.lean` — The triangle of lifts, with the exponents of its constants
- `GramPlaces.lean` — The Gram determinant of the lifts, place by place
- `IndexExponent.lean` — The order of the block triangular groups of the chain, explicitly
- `LiftCostPlaces.lean` — The cost of one lift, place by place
- `NormPow.lean` — Absolute values up to a norm power, with the exponent

**§4.2 Local factors at the infinite places** (`HookRH/Rewrite/InfinitePlaces`)

- `Bridge.lean` — `FockHookStatement`: the hook numbers of the GRH formalisation are hook products
- `Cauchy.lean` — The Cauchy determinant
- `Durfee.lean` — The Durfee decomposition of the hook product
- `Fock/Basic.lean` — The Fischer pairing
- `Fock/Cayley.lean` — The column step of the Fock hook identity
- `Fock/CayleyConst.lean` — The Cayley constant
- `Fock/HookIdentity.lean` — The Fock hook identity
- `FrameConstant.lean` — The frame constant of the comparison operator, place by place
- `Giambelli.lean` — The Giambelli expression of the hook number
- `HookBounds.lean` — Crude bounds for the hook product from its exact value
- `Hooks.lean` — Frobenius's hook identity
- `JacobiTrudi.lean` — The hook product as a determinant (Jacobi–Trudi form)
- `OneRowHooks.lean` — One-row diagrams: the hook numbers inside the archimedean local term
- `StaircaseColumns.lean` — The diagram `μ⁻_j` is the same staircase at every place

**§4.3 Local factors at the finite places** (`HookRH/Rewrite/FinitePlaces`)

- `GiambelliRing.lean` — Jacobi–Trudi to Giambelli over any commutative ring
- `GreenDegree.lean` — The exact degree of Green's characters attached to labels
- `HallGiambelli.lean` — Schur classes, the `q`-hook formula and the Giambelli bridge in the Hall algebra
- `HallGiambelliIdentity.lean` — Giambelli's identity in the Hall algebra
- `HallIdentity.lean` — The Hall product at the identity: the `q`-exponential specialisation
- `HallJacobiTrudi.lean` — The Jacobi–Trudi determinant of class functions, evaluated
- `HallPowerSums.lean` — Power-sum classes: from the label characters to the hook classes
- `LabelSpecialize.lean` — The label characters of the GRH proof under the specialisation
- `QGiambelli.lean` — The `q`-analogue of the Giambelli expression
- `QHooks.lean` — Weighted hook identities: the `q`-analogue of Frobenius's identity
- `QJacobiTrudi.lean` — The `q`-analogue of the Jacobi–Trudi determinant of the hook product

**§4.5 Accounting of the bounds** (`HookRH/Rewrite/Bounds`)

- `DurfeeBounds.lean` — Bounds by the Durfee rank and the first arm and leg
- `DurfeeStaircase.lean` — The hook number of `μ⁻_j` by its Durfee rank and its first arm and leg
- `ExactBoxes.lean` — The size of the diagram `μ⁻_j`, exactly
- `ExplicitExponents.lean` — The three uses of `x^999`, with explicit exponents
- `KernelSize.lean` — The size of the definite theta kernels, by the short side
- `OtherExponents.lean` — The exponents `2000` and `4000`, made explicit

**Appendices** (`HookRH/Appendix`)

- `DirectionPlaces.lean` — The direction amount as a sum over the places of `ℚ`
- `HeckeRatioPlaces.lean` — The ratio of Hecke values, place by place
- `UpperBoundPlaces.lean` — The upper bound, place by place

**Complements (`paper/complements.tex`)** (`HookRH/Complements`)

- `CentredAdelicSum.lean` — The centred scaling of `New.adelicSum`
- `CentredEstimates.lean` — The lattice estimates of the theta kernel in the homogeneous coordinates
- `CentredFock.lean` — A place-homogeneous identification of the adelic Fock model
- `CentredGRHData.lean` — For the fields of the GRH proof the scales are already homogeneous
- `CentredIntegrated.lean` — The integrated action `v ⊗ f` in the homogeneous coordinates
- `CentredJets.lean` — Rational vectors in the homogeneous coordinates (`New.vecAtPoint_eq_adelicSum`, centred)
- `CentredKernel.lean` — The theta-kernel coefficient in the homogeneous coordinates
- `CentredThetaSum.lean` — The sparse theta sum in the homogeneous coordinates
- `CentredWeil.lean` — The Weil action and the theta functional in the homogeneous coordinates
- `Radial.lean` — The radial/angular split of the Fock norm, and the relative Mellin moments
- `RelativeDirection.lean` — The archimedean local term in the relative Fock language
- `RelativeFock.lean` — Relative coordinates across the infinite places
- `RelativeFockBridge.lean` — Proposed bridge to the RH archimedean Fock construction
- `RelativeLift.lean` — Conjugates of the squared norm of a lift, in the relative Fock language

## Axioms

Every result in `HookRH/Audit.lean` depends only on the standard axioms `propext`, `Classical.choice`
and `Quot.sound`; there is no `sorry` and no added axiom.

## Pins

The condensed proof is pinned at commit `c5a6c91c7753bcd3e11563c6637b538ecf31b89c` (2 December 2026,
`lakefile.toml`), with Lean `v4.37.0-rc1`, Mathlib `31ce06ea` and TauCeti `2a9233e5`. All results and
audits were rechecked at this commit, built from source.

## Use of AI

The Lean files, the audits and much of the paper were produced with Claude (Anthropic) in Claude Code,
under the direction of the authors. What Lean checks is marked by `hook-rh:` anchors in the paper; see
its section *Use of AI*.

## License

- Lean code, scripts and build files: Apache License 2.0 (`LICENSE`), © 2026 Paul-Olivier Dehaye.
  This is the license of Mathlib, TauCeti and the condensed proof.
- Paper (`paper/*.tex` and the PDFs built from them): Creative Commons Attribution 4.0 International
  (`paper/LICENSE`), © 2026 Paul-Olivier Dehaye.

Some files adapt proofs from the condensed proof
([leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis),
Apache 2.0, © its authors), for instance `HookRH/Rewrite/Skeleton/ExactExchange.lean`,
`HookRH/Rewrite/Bounds/ExplicitExponents.lean`, `KernelSize.lean` and `OtherExponents.lean`. These
files have been modified from the originals; their docstrings name the declarations they adapt.

## Claude Code environment

`scripts/setup.sh` sets up a machine: it installs elan if missing, fetches Mathlib's cache, runs
`lake build`, and installs the TeX packages for the paper. It is idempotent.

For Claude Code on the web, the environment **Hook-RH** runs it at the start of each session. To
recreate it (Settings → Environments), use:

* setup script, which starts in the directory holding the repository checkouts:
  ```bash
  for d in hook-rh Hook-RH; do
    if [ -f "$d/scripts/setup.sh" ]; then bash "$d/scripts/setup.sh"; fi
  done
  ```
* network: limited, with package managers allowed, plus `github.com`, `raw.githubusercontent.com`,
  `release-assets.githubusercontent.com`, `release.lean-lang.org`, `releases.lean-lang.org` (elan and Lean toolchain downloads)
  and `cache.mathlib.org` (Mathlib's cache).

Use `lake exe mathlib/cache get` here, not `lake exe cache get`: the latter runs the GRH
formalisation's own cache script, which only works inside its repository.
