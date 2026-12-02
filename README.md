# Hook-RH

A partial Lean formalization accompanying the paper *Symmetries across places in the Lean proof of
GRH: normalisation, Giambelli identities and explicit bounds* (P.-O. Dehaye, M. Fröhlich; draft in
[`paper/fock_hook_identity.tex`](paper/fock_hook_identity.tex)).

In studies of the moment conjectures for the Riemann zeta function, the conjectures take a simpler form
with the Hardy phase, a normalisation at the infinite places respectful of a global norm equal to 1, and
lower order terms come out of Giambelli identities, which interleave factors at the infinite and the
finite places. Aided by Lean, the paper rewrites a condensed version of the most mysterious parts of the
GRH proof respecting those symmetries, with a more precise accounting of some of the bounds involved.
The results are partial and preliminary. The aim is also to start a conversation with the mathematical
community on tools that support the exploration of proof structures, now that formal proofs, many of them
AI-assisted, are becoming abundant.

**Structure.** The Lean files follow the paper:

| module | paper |
|---|---|
| `HookRH.Layers.Places` | §2.1, the mathematical layer: normalisation across places |
| `HookRH.Layers.Recursion` | §2.2, the computational layer: recursion |
| `HookRH.Rewrite.Skeleton` | §4.1, the skeleton of the lower bound, place by place |
| `HookRH.Rewrite.InfinitePlaces` | §4.2, local factors at the infinite places: hook numbers |
| `HookRH.Rewrite.FinitePlaces` | §4.3, local factors at the finite places: the Hall algebra |
| `HookRH.Rewrite.Bounds` | §4.5, accounting of the bounds |
| `HookRH.Appendix` | the appendices |
| `HookRH.Complements` | the complements (`paper/complements.tex`) |

Each folder has an umbrella module (`HookRH/Layers.lean`, `HookRH/Rewrite.lean`, …) whose docstring maps
its files to the paper. Sections 3 and 4.4 have no Lean of their own.

**Referring to declarations.** The paper writes `condensed-rh:<name>` for a fully qualified declaration
(or `condensed-rh:src/...` for a file) in the pinned condensed proof, `leanprover-community/riemann-hypothesis`
at commit `c5a6c91`, and `hook-rh:<name>` for declarations that appear only in this repository; dependencies
are `mathlib:`, `tauceti:` and `lean:` (core), at the versions in `lake-manifest.json`. An explicit commit
can be added after the prefix, as in `condensed-rh@c5a6c91:New.Rows.hookNumberMinus_le`.

The motivation for the Giambelli expressions is that they make lower order terms appear naturally,
as in the inspiration below: there each lower order term is a determinant whose size is set by a small
deviation from the leading shape. The GRH proof keeps only leading terms and bounds them; the aim here
is to compute these quantities, lower order terms included, to understand better that part of the
proof.

Its inspiration is [arXiv:1201.4478](https://arxiv.org/abs/1201.4478) (P.-O. Dehaye, *Combinatorics of
lower order terms in the moment conjectures for the Riemann zeta function*): there the moment
computations reduce to determinants of much smaller size than expected, and behind them, though not
made fully explicit, is a uniform view of the moment conjectures, lower order terms included, as a
homogeneous description across places with an overall integral matching the factors by total weight.

This is not a new proof of the Riemann hypothesis. It works inside an existing Lean formalization of
GRH for Dirichlet L-functions, which it does not modify: it computes exactly a constant that proof
only bounds, and reorganises its archimedean data so that every infinite place looks the same. At
the chosen finite places it builds the counterpart of the hook numbers in the Hall algebra of
`GL_n(𝔽_q)`, Schur classes with the `q`-hook formula and Giambelli's identity, so that the
determinantal expression of the hook numbers has the same shape at every place.

The hook numbers of the Lean formalisation of GRH for Dirichlet L-functions
([leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis),
commit [`c5a6c91`](https://github.com/leanprover-community/riemann-hypothesis/commit/c5a6c91c7753bcd3e11563c6637b538ecf31b89c))
are products of hook lengths.

`New.hookNumber κ N` is the Fock (Fischer) norm over ℤ of a product of leading principal minors,
`P_κ = ∏_τ ∏_{h < N_τ} Δ_{τ,h}^{κ_τ(h)}`. The GRH proof uses it only through `hookNumber_pos` and
`hookNumber_le`. This repository proves its value (the paper's Theorem 1, the *Fock hook identity*):

```lean
theorem HookRH.hookNumber_eq_prod_hookProd (κ : Φ → ℕ → ℕ) (N : Φ → ℕ) :
    New.hookNumber κ N = ∏ τ, (HookRH.hookProd (rowLen (κ τ) (N τ)) : ℤ)

theorem HookRH.fockHookStatement : FockHookStatement
-- hookNumber κ N * ∏_τ ∏_{i<j} (β_i − β_j) = ∏_τ ∏_i β_i!,  β_i = λ_τ(i) + N_τ − 1 − i
```

## The paper and what is formalized

The paper does not describe the formalization; it links here. This table maps it to the code.

| paper | status here |
|---|---|
| §1 Context: centring across the infinite places, product one, nesting of stages | proved (`RelativeFock.lean`) |
| §1 Context: the stage-`q` staircase `P_q = Δ_q^B ∏_{h<q} Δ_h^{g−1}`, the same at every place | proved from the GRH data (`StaircaseColumns.lean`) |
| §1 Context: the lift weights centred across the places, the centred part constant along the tower | proved (`CentredWeights.lean`) |
| §1 Context: the relative moment identity for the weighted Gaussian Fock space | stated only (`ArchimedeanMellinBridge`), not proved |
| §1 Context, Status: multiplicativity over places; radial ratio at integer shifts | proved (`Places.lean`, `Radial.lean`) |
| §2 The object: `hk(κ, N)` | the GRH formalisation's `New.hookNumber` |
| §3 Theorem 1 (hook product and beta-number forms) | proved, standard axioms only (`fockHookStatement`, `hookNumber_eq_prod_hookProd`) |
| §3 Corollary `f^λ · ‖v_λ‖² = \|λ\|!` | not formalized (standard tableaux are not defined here) |
| §4 Readings: Fischer, hook product, Frobenius, Cayley–Capelli, evaluation at `I` | proved (`fischer`, `fischer_hwv_eq_hookProd`, `frobenius`, `cayleyConst`, `evalI_detD_hwv_mul_det`) |
| §4 Readings: Bargmann–Fock (Ginibre), tableaux, representation-theoretic | not formalized |
| §5 Proof: reductions, adjunction, raising operators, the constant as a count | proved, standard axioms only |
| §5 Proof: uniqueness (`hwv_unique`) | proved, by Gaussian elimination (no analysis needed) |
| §6 Consequences for the GRH proof (explicit `hk(μ⁻_j)`, a Giambelli form in the spirit of [DeL] — Barnes `G` of the bounding box over a Frobenius–Schur determinant of the complement, polynomial in `halfGap` —, sharper bound, primes) | not formalized (the [DeL]-type form is checked in exact arithmetic); the shape of `μ⁻_j` they rely on is proved (`StaircaseColumns.lean`) |
| §7 The Gram matrix of the lifts, place by place: local bounds, product formula (Proposition), the same pattern for one lift, the direction amount over the places of `ℚ`, hook numbers at `∞` | proved, standard axioms only (`GramPlaces.lean`, `LiftCostPlaces.lean`, `DirectionPlaces.lean`, `HeckeRatioPlaces.lean`, `OneRowHooks.lean`, `UpperBoundPlaces.lean`, `FrameConstant.lean`) |
| §7 The finite-place counterpart: Green degrees, `q`-Jacobi–Trudi and `q`-Giambelli identities, the Hall-algebra specialisation | proved, standard axioms only (`GreenDegree.lean`, `Tableaux/QJacobiTrudi.lean`, `Tableaux/QGiambelli.lean`, `HallIdentity.lean`, `HallJacobiTrudi.lean`) |
| §7 Schur classes: `q`-hook formula, unipotent degree, Giambelli's identity `s_ν = det[s_{(s_i\|t_j)}]` in the Hall algebra | proved, standard axioms only (`HallGiambelli.lean`, `Tableaux/GiambelliRing.lean`, `HallGiambelliIdentity.lean`) |
| §7 The label characters of the proof: `ψ_r(Ξ_c)·\|T_c\| = (−1)^r`; power-sum classes through the hooks, `ψ(p_n) = 1/(1−q^n)`; `ψ(Ξ_c) = ±∏_P ψ(p_{deg P})` | proved, standard axioms only (`LabelSpecialize.lean`, `HallPowerSums.lean`) |
| §1 *Two normalisations*; the main text in Tate's normalisation, Appendix A in the formalized one | the formalization uses the Fischer pairing (the Gaussian `π⁻¹e^{−\|z\|²}`, moments `a!`) and `ψ_n = f(1_n)/(q;q)_n` in base `q`; Tate's finite-place normalisation `ψ^T_n = (−q)^n ψ_n` and its statements are proved (`TateNormalization.lean`); the archimedean Tate moments `∫\|P\|²dμ_T = (2π)^{−deg P}⟨P,P⟩_F` are a rescaling (Gaussian measures are not formalized). The paper contrasts both with the proof's own normalisation: Mathlib's `NumberField` (Tate at finite places, unsquared at complex places with `mult w = 2`) indexes the archimedean data, while the heights (`HeightLe`) bound every conjugate (`σ ∈ Aut ℂ`, `ι : ℂ ≃ ℚ̄_ℓ`) and use the product formula only over `ℚ`, for the norm of the multiplier (`HeightLe.nonneg_of_one`) |
| §7 `s_ν` is the unipotent character of `ν` (Green's theorem); the good-form idempotents in terms of Schur classes | not formalized |

## Layout

| file | content |
|---|---|
| `HookRH/Rewrite/InfinitePlaces/Fock/Basic.lean` | the Fischer pairing, adjunctions, row operators, derivations of determinants |
| `HookRH/Rewrite/InfinitePlaces/Fock/Cayley.lean` | the column step: `det(∂)` adjoint to `det X`, raising operators, uniqueness of highest-weight vectors (raising operators integrated to row and column operations, Gaussian elimination, a vanishing argument) |
| `HookRH/Rewrite/InfinitePlaces/Fock/CayleyConst.lean` | the Cayley constant `∏_i (μ_i + n − i)`, as a count |
| `HookRH/Rewrite/InfinitePlaces/Fock/HookIdentity.lean` | the Fock hook identity for one matrix (`HookRH.Fock.fischer_hwv_eq_hookProd`) |
| `HookRH/Rewrite/InfinitePlaces/Hooks.lean` | hook products and Frobenius's identity |
| `HookRH/Rewrite/InfinitePlaces/JacobiTrudi.lean` | the hook product as a determinant, the `R = ∞` Jacobi–Trudi form of the moments side: `H(ν) · det [1/(ℓ'_i − k)!] = 1` (`hookProd_mul_det_jacobiTrudi`), from Frobenius's identity and the falling-factorial Vandermonde determinant |
| `HookRH/Rewrite/FinitePlaces/QHooks.lean` | Frobenius's identity weighted by any function `g` of the hook lengths (`hookProdWith_mul_prod`; `HookRH.row_identity_with` in `Hooks.lean`, from which `row_identity` now follows), and its `q`-analogue `∏_□ (1 − q^h) · ∏_{i<j} (1 − q^{ℓ_i−ℓ_j}) = ∏_i ∏_{k≤ℓ_i} (1 − q^k)` (`qHookProd_mul_prod`), also at `−q` for Ennola duality (`qHookProd_neg_mul_prod`): the candidate local factor at a finite place |
| `HookRH/Rewrite/InfinitePlaces/Cauchy.lean` | the Cauchy determinant `det[1/(x_i + y_j)] · ∏(x_i + y_j) = ∏_{i<j}(x_j − x_i)(y_j − y_i)` (`det_cauchy_mul`) |
| `HookRH/Rewrite/InfinitePlaces/Durfee.lean` | the Durfee decomposition: the hook product is the product of the hooks of the Durfee square, of the arm diagram and of the leg diagram (`hookProd_eq_durfee`) |
| `HookRH/Rewrite/InfinitePlaces/Giambelli.lean` | the Giambelli identity at `R = ∞`, the limit of the moments side: with Frobenius coordinates `(s \| t)`, `H(ν) · det[1/(s_i! t_j! (1 + s_i + t_j))]_{i,j<d} = 1` (`hookProd_mul_det_giambelli`): a full `d × d` determinant in which arms and legs interact through the Cauchy kernel |
| `HookRH/Rewrite/FinitePlaces/QJacobiTrudi.lean` | the `q`-analogue of the Jacobi–Trudi determinant: with `H_q(ν) = ∏_□ (q^h − 1)`, `H_q(ν) · det[∏_{j<k}(q^{ℓ'_i} − q^j) / ∏_{m≤ℓ'_i}(q^m − 1)] = q^E` (`qHookProd_mul_det_qJacobiTrudi`), from the `q`-Frobenius identity and a Vandermonde determinant: the finite-place counterpart of `JacobiTrudi.lean` |
| `HookRH/Rewrite/FinitePlaces/GiambelliRing.lean` | Jacobi–Trudi to Giambelli over any commutative ring, for any sequence `h` with `h_0 = 1`: with the dual sequence `∑_{m≤K} h_m ε_{K−m} = δ_{K0}` (`dualSeq`, `dualSeq_conv`), the Jacobi–Trudi matrix times the unitriangular Toeplitz matrix of `ε` has unit vectors as its rows below the Durfee square (`jtR_mul_dualMat_bottom`) and entries `G(s_i+1, k) = ∑_{m≤k} h_{s_i+1+m} ε_{k−m}` above it (`jtR_mul_dualMat_top`); the unit columns and the leg coordinates `t_j` partition the columns (`frobeniusPerm`), so `sign(rev)·det[h_{ℓ_i−c}] = sign(π)·det[G(s_i+1, t_j)]_{i,j<d}` (`det_jtR_eq`, via `det_of_unit_rows`) |
| `HookRH/Rewrite/FinitePlaces/QGiambelli.lean` | the `q`-analogue of the Giambelli identity: `H_q(ν) · det[1/((q;q)_{s_i} (q;q)_{t_j} (1 − q^{1+s_i+t_j}))] = q^{∑_{i<j}(s_j+t_j+1)}` with `H_q(ν) = ∏_□ (1 − q^h)` (`qHookProd_mul_det_qGiambelli`), from the weighted Durfee decomposition (`hookProdWith_eq_durfee`), the `q`-Frobenius identity, and the multiplicative Cauchy determinant `det[1/(1 − x_i y_j)] · ∏(1 − x_i y_j) = ∏_{i<j}(x_i − x_j)(y_i − y_j)` (`det_cauchyMul_mul`) |
| `HookRH/Rewrite/InfinitePlaces/HookBounds.lean` | crude bounds from the exact value: each hook is at most `ν_0 + N`, `H(ν) ≤ (ν_0 + N)^{\|ν\|}`, the number of boxes of a weight is `∑_h h κ_h`, and `H(rowLen κ M) ≤ (M G + M)^{M (M G)}` when `κ ≤ G` (`hookProd_rowLen_le`) |
| `HookRH/Layers/Places/ColourSplit.lean` | the Fock norm is multiplicative over places |
| `HookRH/Rewrite/InfinitePlaces/Bridge.lean` | the bookkeeping to `New.hookNumber`: pairings over ℤ and ℚ, one place, the places, the beta-number form |
| `HookRH/Complements/RelativeFock.lean` | relative coordinates across the infinite places: centring, product one, relative Mellin moments, their nesting |
| `HookRH/Complements/RelativeFockBridge.lean` | the proposed moment identity for the polynomial-weighted Gaussian Fock space (`ArchimedeanMellinBridge`), stated as a proposition, not proved |
| `HookRH/Layers/Places/Places.lean` | one Fock space per place: `⟨∏_τ p_τ, ∏_τ q_τ⟩ = ∏_τ ⟨p_τ, q_τ⟩` for the GRH formalisation's `fockPairing` (`fockPairing_prod_places`) |
| `HookRH/Complements/Radial.lean` | the radial/angular split `‖P‖² = ∏β_i! / ∏(β_i − β_j)` per place, and at integer centred shifts the radial ratio equals `RelativeFock.towerMellin` (`radial_ratio_eq_towerMellin`, `hookNumber_ratio_eq_towerMellin`) |
| `HookRH/Layers/Places/CentredScaling.lean` | a positive vector over the places as a common scale times a part of product one (`geomMean`, `rel`, `prod_rel`, `rel_smul`, `rel_eq_one_iff`) |
| `HookRH/Complements/CentredAdelicSum.lean` | the scaling idele of the GRH formalisation's `New.adelicSum` in centred form: `κ_w = κ̄ · ρ_w` with `∏_w ρ_w = 1` (`adelicSum_equiv_fst`, `prod_relScale`, `relScale_eq`, `relScale_eq_one_iff`) |
| `HookRH/Complements/CentredFock.lean` | the place-homogeneous identification: pull-back of a Heisenberg datum and its vacuum (`isVacuum_comap`); `centredSum`, an orthogonal sum for the adelic datum that is multiplication by `κ̄` at every infinite place (`centredSum_equiv_fst`), with the relative scales moved into the real datum (`relHeisenberg`, `relVac_apply`); and the isomorphism of the archimedean models (`modelEquiv`, `measurePreserving_relInv`) |
| `HookRH/Complements/CentredWeil.lean` | the adelic Weil representation in the homogeneous coordinates: tensor products agree (`tmul_modelEquiv`), `modelEquiv` intertwines the Heisenberg operators (`modelEquiv_heisenbergOp`), the adelic unitary group acts by the same block-diagonal matrices (`adeleMatrix_mulVec_centredSum`), `ω(g)` splits as the transported real Weil operator `relWeil` tensored with the finite one (`omega_tmul`), and the theta functional takes the same values (`theta_tmul_modelEquiv`) |
| `HookRH/Complements/CentredJets.lean` | two results of the GRH formalisation's `ThetaJets` restated in the homogeneous coordinates: rational vectors (`vecAtPoint_eq_centredSum`, with `centredImage γ = κ̄⁻¹ · τ(γ)`, the same scale at every place) and the translation law for theta functions (`centredTheta_translate_finiteImage`, with the relative scales moved into the form `B_D = ∑ ρ_τ⁻² l̄ z`), plus the product formula on rational vectors (`beta_centredImage_mul_finite_eq_one`) |
| `HookRH/Layers/Places/CentredWeights.lean` | the lift weights `κ_j(σ) = κ(σ) + (j + 1/2)Δ` of the GRH formalisation split into a mean, moved by the tower (`mean_liftWeight`), and a centred part, the same at every stage `j` (`centre_liftWeight`, `liftWeight_eq_mean_add_centre`) |
| `HookRH/Complements/CentredIntegrated.lean` | the integrated action `v ⊗ f` (`New.Space.integrated`) in the homogeneous coordinates: `centredIntegrated` over `centredSum` agrees with it along `modelEquiv` (`centredIntegrated_modelEquiv`); the real coordinate `centredCoord y = y_∞ / κ̄`, one scale for all places, with `relInv (centredCoord y) = realCoord y`; the Heisenberg action (`rho_centredIntegrated`) and the Weil action (`omega_centredIntegrated`) on `v ⊗ f` in these coordinates |
| `HookRH/Layers/Places/CentredTwists.lean` | the determinant twists `∏_w (det y_w)^{γ_w}` of `New.realPairWeil`: a common integer shift of the weights is a power of the global character `∏_w det` (`realPairWeil_add_const`); the slice weight `targetWeight` and the lift weights along the tower differ from their base by such a shift (`realPairWeil_targetWeight`, `realPairWeil_neg_liftWeight`); the descent pair's exponent `detExp` is the same at every place (`detExp_descentPair_indep`), so its twist is a global character (`realPairWeil_detExp_descentPair`) |
| `HookRH/Complements/CentredEstimates.lean` | the lattice estimates of `ThetaKernelEstimates` (`New.Rows.le_norm_realCoord`, `New.Rows.tsum_inv_norm_realCoord_pow_le`) in the homogeneous coordinate, under the place-uniform hypothesis `m ‖Φ_w c‖ ≤ κ̄⁻¹ λ` instead of `m ‖Φ_w c‖ ≤ κ_w⁻¹ λ` (`le_norm_centredCoord`, `tsum_inv_norm_centredCoord_pow_le`) |
| `HookRH/Complements/CentredKernel.lean` | `modelEquiv` is unitary (`modelInner_modelEquiv`); the Fock coefficient `⟨v, ϱ(realCoord z) w⟩` is the relative coefficient at `centredCoord z` (`fockInner_realHeisenbergOp_eq`); the theta-kernel pairing of `New.Rows.dataInner_traceChar` in these terms (`dataInner_traceChar_centred`); the decay of the relative coefficients, `\|⟨D^*v, ϱ_rel(z) D^*ω(σ)v⟩\| ≤ C_k R^{2k} \|z\|^{-2k}` when every `ρ_w ≤ R` (`norm_le_mul_norm_relInv`, `norm_modelInner_heisenbergOp_le`) |
| `HookRH/Complements/CentredThetaSum.lean` | the sparse-theta-sum step `New.Rows.exists_norm_modKernel_sub_fockInner_le` in the homogeneous coordinate: the same conclusion under the place-uniform hypothesis `m ‖Φ_w c‖ ≤ κ̄⁻¹ λ`, with the extra factor `R^{2q}` for a bound `R` on the relative scales (`exists_norm_modKernel_sub_fockInner_le_centred`) |
| `HookRH/Complements/CentredGRHData.lean` | for the fields `P.E s` of the GRH proof, `Im Φ_w(ȷ) = 1/√d` at every place (`imJ_eq`), so every relative scale is `1` (`relScale_eq_one`), `centredSum = adelicSum`, `centredCoord = realCoord`, and the homogeneous threshold is the per-place one (`commonScale_inv_eq`) |
| `HookRH/Rewrite/Skeleton/GramPlaces.lean` | the Gram determinant of the lifts place by place: one type `Place` of archimedean (`σ : ℂ ≃+* ℂ`) and finite (`ι ∣ ℓ`) places, the local twist (`1` at `σ`, `ξ_ι` at `ι`), local bounds `\|Gram(ξ_v)\|_v ≤ e^{b_v}` (`LocalGramLe`); the covolume and the index are the archimedean and finite suppliers of these bounds (`localGramLe_of_covolumeLe_of_indexLe`), and Theorem C is the product formula for the Gram determinant (`gram_product_formula`, `covolume_add_index_nonneg_basis`) |
| `HookRH/Rewrite/Skeleton/LiftCostPlaces.lean` | the comparison determinant `Δ(ϑ) = det(pr U_ϑ)` of one lift (`New.Data.heightLe_liftDeterminant_ratio`) has local bounds at every place at the local twist (`1` at `σ`, `ξ_ι^j` at `ι`, `localTwistedLe_comparisonDet`), the same pattern as the Gram determinant of Theorem C; hence the height of `Δ(ξ_ι^j)/Δ(1)` (`heightLe_comparisonDet_ratio`, through `HookRH.GramPlaces.heightLe_twist_ratio`) |
| `HookRH/Appendix/DirectionPlaces.lean` | the direction amount `∑_σ (s_∞ − s_fin)` as a sum over the places of `ℚ`: `∑_τ jetSize(κ_τ)` at `∞` and `−2 log p · localPrimeSumTotal p` at `p` (`directionAmount_eq_sum_places`), zero at `p ≥ x₁` (`localDirection_eq_zero`) |
| `HookRH/Appendix/HeckeRatioPlaces.lean` | the ratio of Hecke values in the cost of one lift, with its ingredients read through `localDirection`: at `∞` the squared norm of the untwisted lift (`heightLe_norm_trivialLift_sq_places`), at each prime `l` the test-form pairings, which lose at most `e^{localDirection l / 2}` (`exists_isTestForm_le_norm_inner_places`), and the height of the inverse ratio as `6B − ∑_v localDirection v`, reproved as a ledger over the places of `ℚ` (`heightLe_inv_ratio_places`) |
| `HookRH/Rewrite/InfinitePlaces/OneRowHooks.lean` | one-row diagrams: `H((L)) = L!` (`hookProd_oneRow`); the one-row case of the Fock hook identity (`hookNumber_oneRow`), which gives the GRH formalisation's `LValueData.hookNumber_eq_prod_factorial` (`hookNumber_descentPair_eq_prod_factorial`); and `jetSize j = log H((j)) + j log (M/Ω)` (`jetSize_eq_log_hookProd`), so the archimedean local term of the direction amount is a sum of logarithms of hook products plus a linear term (`localDirection_none_eq`) |
| `HookRH/Appendix/UpperBoundPlaces.lean` | the upper bound place by place: the normalising factor `c_B = ∏ l^{-g_l}` of Theorem A satisfies the product formula `log c_B + ∑_l g_l log l = 0` (`log_invGainFactor_add_sum_eq_zero`), so trading divisibility for size moves budget between places without changing the total; and the family of Theorems A and B has local Gram bounds at every place, with the archimedean and finite budgets also bounded below by Theorem C (`exists_family_localGramLe`) |
| `HookRH/Complements/RelativeDirection.lean` | the archimedean local term in the relative Fock language: with the weights split as `κ_τ = κ̄ + κ̃_τ`, `δ_∞ = f (log Γ(κ̄+1) + κ̄ log(M/Ω)) + ∑_τ log(Γ(κ̄+1+κ̃_τ)/Γ(κ̄+1))` (`localDirection_none_eq_mean_add_relative`), and the relative part is the one-row tower moment `RelativeFock.towerMellin κ̄ Δ 1 κ` (`localDirection_none_eq_towerMellin`) |
| `HookRH/Complements/RelativeLift.lean` | the relative moment does not depend on the numbering of the places (`relPart_comp_equiv`), as a conjugate `σ` permutes them; for any weights, `∑_τ jetSize(w_τ)` is a mean term plus the relative moment (`sum_jetSize_eq_mean_add_relative`); and every conjugate `log \|σ ‖φ₁‖²\|` of the squared norm of an untwisted lift is, up to `c + r`, the mean term plus the relative moment of the row lengths (`exists_log_norm_map_norm_sq_trivialLift_relative`) |
| `HookRH/Rewrite/InfinitePlaces/FrameConstant.lean` | the frame constant `hk = hookNumberMinus j` of the comparison operator `U_ϑ = n_Aut hk² glue glue*` is a pure power of one local hook product, `hk(μ⁻_j) = H(λ)^f`, since `μ⁻_j` is the same staircase at every place (`hookNumberMinus_eq_pow`); from this exact value, `hk ≤ L^L ≤ e^{x^999}`, the bound the GRH proof uses (`hookNumberMinus_le_exp_of_exact`) |
| `HookRH/Rewrite/Bounds/ExactBoxes.lean` | **the size of `μ⁻_j`, exactly.** The GRH proof bounds the size of `μ⁻_j` over the `f` infinite places by `L = f t (t Δ) = 50 f r¹⁰` (`sum_mul_colsMinus_le`) and then `hk ≤ (L^L)³`. From the staircase (`StaircaseColumns.colsMinus_eq`), at each place `\|μ⁻_j\| = qB + (Δ−1)·q(q−1)/2 ≤ (Δ/2) q²` with `q = m − j` (`boxes_colsMinus_eq`, `boxes_colsMinus_le`), so `2t² · f\|μ⁻_j\| ≤ q² L` (`two_mul_sq_t_mul_boxes_le`), and `hk(μ⁻_j) ≤ (qΔ + t)^{f (Δ/2) q²}` (`hookNumberMinus_le_staircase`) |
| `HookRH/Rewrite/Bounds/ExplicitExponents.lean` | **the three uses of `x^999`, with explicit exponents.** The proof uses `x^999` for the hook number of `μ⁻_j`, for the number of its column fillings, and for the twist errors, always through `le_of_hasLogBound`. With the proof's crude bounds the exponents needed are `123` (`3L² ≤ x^123`) and `67` (`L(t+1) ≤ x^67`); with the staircase both are at most `e^{x^54}` for every lift (`hookNumberMinus_le_exp_x54`, `card_columnFilling_le_exp_x54`); the twist errors are negligible with exponent `49` (`isNegligible_twistError_49`). Downstream, the archimedean bound of one lift closes with `6x^54 ≤ A/2` (`card_prod_mul_card_tightFrameIndex_mul_sq_le_54`) and the twist height budget with `x^49 ≤ x₁` (`sum_twistError_mul_log_le_x₁`). `53` and `48` are out of reach of the size estimates. `StaircaseColumns.colsMinus_eq` now holds for `j ≤ m` |
| `HookRH/Rewrite/Bounds/KernelSize.lean` | **the definite kernels by the short side** (paper, §4.5, the ablation on the type of recursion). The condensed proof bounds the constants of a definite theta kernel on `Hom(L, N)` under `\|L\|, \|N\| ≤ Δ = 2r⁸` (the long side), which needs about `x^185 ≤ x₁`; at its four call sites `\|N\|\|L\| ≤ 20 r m` (`card_carrier_le`, `card_firstFactor_le`, `card_added_le`, `card_two_le`), and then `x^40 ≤ x₁` suffices (`M_pow_mul_card_mul_exp_le_x40`) |
| `scripts/scale_audit.sh` | **audit of the hierarchy of scales** (paper, §4.5). Builds a private copy of the condensed proof with `1000 * logX ≤ logX₁` weakened to `K * logX ≤ logX₁` (and the twist-error exponent 999 lowered to 49) and lists the failing proofs. Results: `K = 290` builds the whole proof including `Main`; below that `New.Spanning.Bessel.FillingData` fails (a condition `(200 f k rd_E)^1000 ≤ b` on `b`), then from `K = 175` `New.UpperBound.Kernels.DefiniteKernelSize`, and at `K = 100` the crystalline sizes. The other negligible exponents: 2000 → 298 (odd class bound), 4000 → 918 (denominator errors) |
| `HookRH/Rewrite/Bounds/DurfeeBounds.lean`, `HookRH/Rewrite/Bounds/DurfeeStaircase.lean` | **bounds by the Durfee rank and the first arm and leg.** For a partition with Durfee rank `d`, first arm `a₁ = ν₀ − 1` and first leg `b₁ = ℓ − 1`: every hook is at most `a₁ + b₁ + 1` (`hook_le_corner`), `\|ν\| ≤ d(a₁ + b₁ + 2 − d) ≤ ℓ ν₀` (`sum_le_durfee`, `durfee_mul_le_len_mul`), so `H(ν) ≤ (a₁ + b₁ + 1)^{d(a₁+b₁+2−d)}` (`hookProd_le_durfee`), the crude counterpart of `Durfee.hookProd_eq_durfee`. For `μ⁻_j`: `d ≤ ℓ ≤ q`, `ν₀ ≤ qΔ`, so `hk(μ⁻_j) ≤ (qΔ + q)^{f q² Δ}` (`hookNumberMinus_le_durfee`) and again `hk ≤ e^{x^54}` (`hookNumberMinus_le_exp_x54_durfee`) |
| `HookRH/Layers/Recursion.lean` | **two recursions on partitions** (paper, Appendix F): by rows (`boxesRows`, structural, evaluated by the kernel with `decide`) and by peeling the outer hook (`frobenius`, the Frobenius coordinates, by well-founded recursion with `termination_by`; `decide` cannot evaluate it, `simp` with the equation lemmas can). The second is symmetric under transposition by construction |
| `HookRH/Rewrite/FinitePlaces/GreenDegree.lean` | the exact degree of Green's characters attached to labels at the chosen places: `Ξ_c(1) · q^{r(r−1)/2} · \|T_c\| = \|GL_r(𝔽_q)\|` with `\|T_c\| = ∏_{P\|c}(q^{deg P} − 1)` (`labelChar_one_mul_eq_card`), the degree formula of Green and Deligne–Lusztig; GRH only states a lower bound (`labelChar_degree_bounds`). `\|G\|/Ξ_c(1) = q^{r(r−1)/2}\|T_c\|` is the finite-place counterpart of the hook number. With `\|T_c\| ≤ q^r` (`torusOrder_le_pow`) the exact degree gives back GRH's bound (`labelChar_degree_bounds_of_exact`) |
| `HookRH/Rewrite/FinitePlaces/HallIdentity.lean` | the Hall product at the identity: for `f` of degree `a`, `(f * h)(1_{a+b}) = [a+b choose a]_q · f(1_a) · h(1_b)` (`mul_apply_idClass`); the specialisation `ψ_n(f) = f(1_n)/(q;q)_n` is then exactly multiplicative (`specialize_mul`), the `q`-analogue of the exponential specialisation `s_λ ↦ f^λ/n! = 1/H(λ)`, and sends the trivial characters `h_n` of `GL_n(𝔽_q)` to `1/(q;q)_n` (`specialize_triv`, `specialize_triv_mul_triv`), as `h_n ↦ 1/n!`. Products of homogeneous class functions are homogeneous (`isHomog_mul`) and specialise factor by factor (`specialize_prod`), so the Jacobi–Trudi determinant `det[h_{ℓ_i−c}]` of trivial characters, a class function in GRH's Hall algebra, specialises to the numeric determinant `det[1/(q;q)_{ℓ_i−c}]` (`specialize_det_jtMatrix`). That determinant is, up to reversing the rows and explicit signs and powers of `q` on rows and columns, the one evaluated in `Tableaux/QJacobiTrudi.lean`; `HallJacobiTrudi.lean` joins the two. That `det[h_{ℓ_i−c}]` is the unipotent character of `GL_n(𝔽_q)` attached to the diagram is Green's theorem and is not formalised here |
| `HookRH/Rewrite/FinitePlaces/HallJacobiTrudi.lean` | the Jacobi–Trudi determinant of trivial characters, evaluated: the entries of the `q`-Jacobi–Trudi matrix are those of `[1/(q;q)_{ℓ_i−c}]` up to signs and `q^{c(c−1)/2}` (`qJacobiTrudi_entry`), so `ψ_n(det[h_{ℓ_i−c}]) · H'_q(ν) · (−1)^{∑ℓ_i} · q^{∑_c c(c−1)/2} = q^E` (`specialize_det_jtMatrix_mul'`, with the sign of the reversal of `Fin N` computed as `(−1)^{∑_c c}` in `sign_revPerm`), joining the Hall-algebra bridge to the numeric identity |
| `HookRH/Rewrite/FinitePlaces/HallGiambelli.lean` | Schur classes and the Giambelli bridge in the Hall algebra: the Schur class `s_ν = sign(rev)·det[h_{ℓ_i−c}]` (`schur`) is homogeneous of degree `|ν|` (`isHomog_schur`) and satisfies the `q`-hook formula `ψ_{|ν|}(s_ν) · ∏_□(1−q^{h(□)}) = q^{n(ν)}`, `n(ν) = ∑ i ν_i` (`specialize_schur_mul_hookProd`, via `∑_{i<j} ℓ'_i = n(ν) + ∑_c c(c−1)/2`, `sum_Ioi_ell_rev`); at the identity, `s_ν(1_n) · ∏_□(1−q^{h(□)}) = q^{n(ν)} (q;q)_n`, Green's degree formula for unipotent characters (`schur_apply_one_mul_hookProd`; that `s_ν` *is* the unipotent character is not formalised). The hook classes `s_{(a\|b)}` (`hookChar`) specialise to the `q`-Giambelli entries, `ψ(s_{(a\|b)}) · (q;q)_a (q;q)_b (1−q^{1+a+b}) = q^{b(b+1)/2}` (`specialize_hookChar`, from the `q`-Giambelli identity in Durfee rank one, `hookProdWith_hookShape`); a determinant of homogeneous entries specialises entrywise (`specialize_det_of_isHomog`); so `ψ(det[s_{(s_i\|t_j)}]) · H_q(ν) = q^{∑_j t_j(t_j+1)/2} · q^{∑_{i<j}(s_j+t_j+1)}` (`specialize_det_giambelli_mul`). With `|ν| = ∑s_i + ∑(t_j+1)` (`sum_eq_frobenius`) and `n(ν) = ∑_j t_j(t_j+1)/2 + ∑_{i<j}(s_j+t_j+1)` (`sum_mul_eq_frobenius`), both by double counting the boxes below the Durfee square (`sum_leg_rows`), this gives the specialised Giambelli identity `ψ_{|ν|}(det[s_{(s_i\|t_j)}]) = ψ_{|ν|}(s_ν)` (`specialize_det_giambelli_eq`) |
| `HookRH/Rewrite/FinitePlaces/LabelSpecialize.lean` | the label characters `Ξ_c` of the GRH proof under the specialisation: `\|GL_r(𝔽_q)\| = q^{r(r−1)/2} (−1)^r (q;q)_r` (`card_GL_eq`), so the exact degree gives `ψ_r(Ξ_c) · \|T_c\| = (−1)^r` (`specialize_labelChar_mul_torusOrder`) and `ψ_r(Ξ_c) = (−1)^r ∏_{P\|c} 1/(q^{deg P} − 1)` (`specialize_labelChar`) |
| `HookRH/Rewrite/FinitePlaces/HallPowerSums.lean` | power-sum classes through the hooks: the hook signs of the Giambelli reduction are `(−1)^b` (`hookSign_eq`, the column permutation of a hook being a rotation, `frobeniusPerm_hookShape_zero`), so `s_{(a\|b)} = (−1)^b G(a+1, b)` (`hookChar_eq_neg_one_pow`); `p_n = ∑_{a+b+1=n} (−1)^b s_{(a\|b)}` (`powerSum`) has `ψ_n(p_n) = 1/(1 − q^n)` (`specialize_powerSum`, from Cauchy's `q`-binomial theorem at `z = −q`, `sum_qbinomial_neg`); and the label characters specialise like products of power sums, `ψ_r(Ξ_c) = (−1)^{r+#P} ∏_P ψ(p_{deg P})` (`specialize_labelChar_eq_prod_powerSum`). That `Ξ_c = ±∏ p_{deg P}` as class functions is Green's theorem, not formalised |
| `HookRH/Rewrite/Skeleton/ExactChain.lean` | the chain determinant of the GRH proof, exactly: `Z(ϑ)/Z(1) = (Nm Q^{e/2} ∏_{i<j} ρ_{ij}(ϑ))^d · ∏_j c_Q(ϑ^j, j)^d · det R_j(ϑ^j)/det R_j(1)` (`chainDeterminant_div_one_eq`), with `ρ_{ij}` ratios of Hecke `L`-values (`quotientRatio`), `c_Q = (Nm Q)^{rt} ∏_{w∈Q} ∏_{i=t+1}^{t+r}(1 − q_w^{−i})` local Euler factors at the places of the twist (`= 1` at the trivial twist, `twistFactor_one`), `R_j` the series of Rallis' formula (spherical Hecke operators on the target forms), and `e` an integer independent of `ϑ`; the single lift is `liftDeterminant_div_one`. The unknown positive constants (Haar normalisations, the constant of the inner product formula) cancel; nothing is bounded. The proof itself only bounds the height of this ratio (`heightLe_chainDeterminant_one_div`) |
| `HookRH/Rewrite/Skeleton/ExactFinal.lean` (with `IndexExponent`, `ExactExponent`, `NormPow`, `ExactExchange`, `ExactTriangle`, `ExactE`) | **the exponent `e` and the final exact formula.** Following the exponents of the norm of the modulus through the proof of the chain determinant (the formalization only shows they exist): the order of the parabolic subgroups is explicit, `#GL_r #GL_t^j #R^{rtj + t² j(j-1)/2}` (`card_parabolic_blockNumber`); the index of the last level has exponent `-(rtm + t² m(m-1)/2)` (`exists_stdLevelIndex_lastLevel_eq_explicit`); every square of the triangle of lifts has commutation and adjoint constants of exponent `t²` (`ExactExchange`, `adjExp_eq`: `-g_n g_{n+1} - t(t + 2\|Y_n\|) + g_{n+1} g_{n+2} = t²`); so `e = t² m(m-1) - 2(rtm + t² m(m-1)/2) = -2rtm` (`ExactE.div_chainDeterminant_one_eq`). With `c_Q = (Nm Q)^{rt} E_j` (`twistFactor_eq`) the norm powers cancel: `Z(ϑ)/Z(1) = (∏_{i<j} ρ_{ij}(ϑ))^d · ∏_j E_j(ϑ)^d · det R_j(ϑ^j)/det R_j(1)` (`chainDeterminant_div_one_eq_euler`), with `E_j = ∏_{w∈Q} ∏_{i=t+1}^{t+r} (1 − q_w^{−i})`. The proofs are those of the formalization with the exponents followed (`backward.isDefEq.respectTransparency false` is set in these files, since they are not modules) |
| `HookRH/Layers/Places/TateGaussian.lean` | Tate's Gaussian `dμ_T = 2e^{−2π\|z\|²}dz` on `ℂ`, with Mathlib's Lebesgue measure: a probability measure (`tateGaussian_mass`), moments `∫\|z\|^{2a}dμ_T = a!/(2π)^a = ζ_ℂ(a+1)` (`tateGaussian_moment`, `tateGaussian_moment_eq_zetaC`), Tate's local zeta integral `(2π)^{1−s}Γ(s)` (`tateGaussian_mellin`), and monomial moments `α!/(2π)^{\|α\|}`, the Fischer norm times `(2π)^{−deg}` (`tateGaussian_monomial`). The GRH formalisation's own constants (e.g. in `exists_zetaIntegral`) use Mathlib's `haar`, normalised by an arbitrary compact set, and are only known to be positive |
| `HookRH/Layers/Places/TateNormalization.lean` | Tate's normalisation at the finite places, `ψ^T_n = (−q)^n ψ_n = q^{−n(n−1)/2} f(1_n)/vol GL_n(𝒪)`, in base `t = q⁻¹` (`specializeT`, exactly multiplicative: `specializeT_mul`; `(q;q)_n = (−1)^n q^{n(n+1)/2}(t;t)_n`: `qPochhammer_inv_base`): `ψ^T(h_n) = t^{n(n−1)/2}/(t;t)_n`, the value of `e_n` (`specializeT_triv`: Tate's normalisation transposes diagrams); `ψ^T(s_ν)·∏_□(1−t^h)·∏_□ q^h = q^{\|ν\|+n(ν)}` (`specializeT_schur_mul`); `ψ^T(s_{(a\|b)})·(t;t)_a(t;t)_b(1−t^{1+a+b}) = t^{a(a+1)/2}` (`specializeT_hookChar`) and the `t`-Giambelli determinant with a row factor (`specializeT_det_giambelli_mul`); `ψ^T(p_n) = (−1)^{n−1}/(1−t^n)` (`specializeT_powerSum`); and the label characters of the proof, `ψ^T(Ξ_c) = ∏_{P\|c}(1−t^{deg P})⁻¹`, a product of local Euler factors (`specializeT_labelChar`) |
| `HookRH/Rewrite/FinitePlaces/HallGiambelliIdentity.lean` | **Giambelli's identity in the Hall algebra**: `s_ν = det[s_{(s_i\|t_j)}]_{i,j<d}` as class functions (`schur_eq_det_giambelliMatrix`). By `Tableaux/GiambelliRing.lean`, `s_ν = ±det[G(s_i+1, t_j)]` (`schur_eq_units_smul_det`); for a hook this is one entry, `s_{(a\|b)} = κ_b · G(a+1, b)` with a sign depending only on the leg (`hookChar_eq`, `frobeniusPerm_hookShape`); so `s_ν = z · det[s_{(s_i\|t_j)}]` with `z = ±1`, and `z = 1` because both sides have the same nonzero specialisation (`specialize_det_giambelli_eq`, `specialize_schur_mul_hookProd`) |
| `HookRH/Rewrite/InfinitePlaces/StaircaseColumns.lean` | the diagram `μ⁻_j` whose hook number the GRH proof uses (`New.Data.descentPair`, `colsMinus`) is the staircase with `B = Δ/2 − t/2 − 1` columns of height `m − j` and `Δ − 1` of each smaller height (`colsMinus_eq`), the same at every place (`colsMinus_indep`): the place weight is a common translate of the target parameter and cancels |
| `HookRH/Audit.lean` | `#print axioms` for the main results |
| `paper/fock_hook_identity.tex` | the paper (draft; compile with `xelatex` or `lualatex`) |
| `paper/complements.tex` | complements to the paper: material less directly relevant to its argument (the relative Fock space, readings of the hook number, a conjectural local moment formula, the $q$-Jacobi–Trudi identity, the statements in the normalisation of the formalization) |

The only dependency is the GRH formalisation (which brings Mathlib and Tau Ceti).

## Towards a place-homogeneous Fock space

The aim is not to improve the estimates of the GRH proof but a more Tate-aligned view of this part
of it: the same local recipe at every place, global objects as products of local ones, and the
genuinely global content isolated in constraints of product one (paper, §1, *What the
normalisation is for, and what it does not do*).

**For the GRH proof itself the scales are already homogeneous.** Its Weil data take
`ȷ = -1/√(-d)` in the imaginary quadratic subfield, so every embedding sends `ȷ` to `i/√d` and
`Im Φ_w(ȷ)` is the same at every place. `HookRH/Complements/CentredGRHData.lean` proves that all relative
scales `ρ_w` are then `1`: the homogeneous identification is `New.adelicSum` itself and the
centred coordinate is `New.realCoord`. Items 1–4, 7, 9 and 10 below hold for any CM field with
Weil data, and specialise to the GRH formalisation's own statements (with `R = 1`). The place
dependence that is genuinely present in the proof is that of the weights `γ_w` of the characters
(items 5, 6 and 8).

In the GRH formalisation the Fock space attached to a hermitian space is the adelic model
`New.𝒮 V`. `New.adelicSum` identifies it with a product of real Fock models that are the same at
every infinite place (`New.realSigns` ignores the place) and a finite one. The identification is
multiplication by `New.WeilData.scaleIdele`, whose infinite components
`κ_w = (2π Im Φ_w(ȷ))^{-1/2}` depend on the place. The place weights `γ_w` of the Weil
representation are a second source of place dependence (items 7 and 8 below).

Done so far:

1. `HookRH/Complements/CentredAdelicSum.lean` splits `κ_w = κ̄ · ρ_w`, a common scale times a relative scale
   of product one, and rewrites `New.adelicSum` that way. The relative scale depends only on the
   ratios of the `Im Φ_w(ȷ)` and is trivial exactly when they are all equal.
2. `HookRH/Complements/CentredFock.lean` builds the homogeneous identification `centredSum = adelicSum ∘ (D × id)`,
   `D` the relative scaling by `ρ_w⁻¹`. It is an orthogonal sum for the adelic datum and, at every
   infinite place, multiplication by `κ̄` alone. The relative scales now sit in the real datum
   `relHeisenberg` (the standard one pulled back along `D`; its Gaussian has width `ρ_w` at
   place `w`), and transport along `D` is an isomorphism `modelEquiv` between the GRH
   formalisation's archimedean Fock model and the model of `relHeisenberg`.

3. `HookRH/Complements/CentredWeil.lean` shows that nothing of the adelic Weil representation changes in
   these coordinates. Product vectors of `𝒮 V` agree (`tmul_modelEquiv`); `modelEquiv` intertwines
   the Heisenberg operators; the adelic unitary group acts by the same block-diagonal matrices,
   since `D` is a scalar on the block of each place; `ω(g)` acts on a product vector as
   `relWeil(blockU g_∞) ⊗ ω_f(g_f)`, with `relWeil` the real Weil representation transported
   along `D` (`omega_tmul`); and the theta functional takes the same values.

4. `HookRH/Complements/CentredJets.lean` restates two results of `Lib/Weil/Construction/ThetaJets` in these
   coordinates. A rational vector `γ` now has real image `κ̄⁻¹ · τ(γ_i)`, the Minkowski embedding
   with one scale for all places, instead of `κ_τ⁻¹ · τ(γ_i)` (`vecAtPoint_eq_centredSum`). The
   translation law `New.entireTheta_translate_finiteImage` becomes the twisted translation by this
   homogeneous vector for the pulled-back form `B_D(l, z) = ∑ ρ_τ⁻² l̄ z`
   (`centredTheta_translate_finiteImage`): the relative scales leave the lattice and enter the
   form.

5. `HookRH/Layers/Places/CentredWeights.lean` does the same for the lift weights `κ_j(σ) = κ(σ) + (j + 1/2)Δ`:
   their mean is moved by the tower and their centred part is the same at every stage `j`, the
   additive counterpart of the relative scales `ρ_w`, which do not depend on `j` either.
6. `HookRH/Rewrite/InfinitePlaces/StaircaseColumns.lean` reads the diagram `μ⁻_j` off the GRH formalisation's own
   `descentPair`: it is the staircase assumed in `RelativeFockBridge.lean` and `Radial.lean`, and it
   does not depend on the place.
7. `HookRH/Complements/CentredIntegrated.lean` restates the integrated action `v ⊗ f = ∫ v(x) ϱ(x) f dx`
   (`New.Space.integrated`), through which the proof builds its vectors from archimedean Fock
   vectors. Over `centredSum` it is the same operator (`centredIntegrated_modelEquiv`), and an
   adelic Heisenberg operator `ϱ(y)` acts on it through `y_∞ / κ̄`, one scale for all places,
   instead of `New.realCoord y = y_∞ / κ_w` (`rho_centredIntegrated`); the Weil representation acts
   through `relWeil` (`omega_centredIntegrated`).
8. `HookRH/Layers/Places/CentredTwists.lean` treats the place weights `γ_w` of `New.realPairWeil`. They are
   integer exponents of unit-modulus determinants, so they cannot be centred like the scales: the
   mean is not an integer in general and fractional powers of `det` have no canonical branch. What
   carries over is the common part: shifting all weights by one integer multiplies the action by a
   power of the global character `∏_w det` (`realPairWeil_add_const`). The tower moves the lift
   weights by `j Δ` at every place, so it changes the twist only by that character
   (`realPairWeil_neg_liftWeight`), and the descent pair's exponent `detExp` is a function of the
   column counts, which `StaircaseColumns.lean` shows are the same at every place: its twist has no
   place-dependent part at all (`realPairWeil_detExp_descentPair`).

9. `HookRH/Complements/CentredEstimates.lean` and `HookRH/Complements/CentredKernel.lean` move the sparse-theta-sum step
   of `New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean` to the homogeneous coordinate. The
   theta-kernel pairing is a finite factor times the coefficient of the relative Fock model at
   `centredCoord z = z_∞ / κ̄` (`dataInner_traceChar_centred`), and the lattice-packing bound holds
   under one threshold `κ̄⁻¹ λ` for all places instead of `κ_w⁻¹ λ` at the place `w`
   (`tsum_inv_norm_centredCoord_pow_le`). The two families of thresholds have the same geometric
   mean (`prod_relScale`). The place dependence does not disappear: it moves from the coordinate
   into the relative Fock model, whose Gaussian has width `ρ_w` at the place `w`, so the decay of
   its coefficients is anisotropic. `norm_modelInner_heisenbergOp_le` restates the decay estimate
   `New.Fock.norm_fockInner_realHeisenbergOp_le` there, at the explicit cost `R^{2k}` for a bound
   `R` on the relative scales; it is free exactly when all `ρ_w = 1`.
10. `HookRH/Complements/CentredThetaSum.lean` combines them into the sparse-theta-sum step itself,
   `exists_norm_modKernel_sub_fockInner_le_centred`: some `Ψ` modulo `𝔪` has its theta kernel at
   `(g u, h u')` within `R^{2q} (100 (d + 2q) / m²)^q (‖u‖ ‖u'‖)^{3q} |⟨v, v⟩|` of `⟨v, Ω(u, u') v⟩`,
   under `m |Φ_w c| ≤ κ̄⁻¹ λ` at every place. This is the conclusion of
   `New.Rows.exists_norm_modKernel_sub_fockInner_le` with the per-place thresholds `κ_w⁻¹ λ`
   replaced by their common geometric mean, and the place dependence collected in the single
   factor `R^{2q}`. With `R = max_w ρ_w` the factor is `1` exactly when all `κ_w` are equal.

The proof proper (`New`) uses `New.adelicSum` directly only in `New/Determinant/Exchange/RealVectors.lean`,
inside a change of variables where `New.realCoord (adelicSum y) = y.1` cancels the scales; no
place-dependent statement leaves that proof, so it needs no restatement.

Still to do: the place weights that are not common shifts, such as the weight `c_τ` of the
character in `rowLength τ = c_τ − z` (`New/OneLift/HeckeValues/CharacterLiftNorm.lean`; the `z` is a
common shift), the remaining `Lib/Weil` files that use
`New.adelicSum` (`ProductsAndTransport`, `AdelicRepresentation`, `RealTheta`, ...), and the
relative moment identity (`ArchimedeanMellinBridge`). The GRH formalisation itself is not
modified.

The files above import modules of the GRH formalisation, including some from `New`, and their
TauCeti dependencies; these have no prebuilt cache, so the first `lake build` compiles them.

## The Gram determinant of the lifts, place by place

The goal of the place-homogeneous rewrite is a homogeneous presentation of the Gram matrix of the
lifts, whose determinant the main inequality bounds from both sides
(`New/Reduction/MainInequality.lean`). The GRH formalisation measures that determinant in two
languages: by the covolume (`TwistedLattice.CovolumeLe`) at the archimedean places, for the
untwisted lift, and by the index (`TwistedLattice.IndexLe`) at the finite places, for a twist chosen
at each prime; Theorem C (`TwistedLattice.covolume_add_index_nonneg`) joins them through the product
formula (`HeightLe.nonneg_of_one`).

`HookRH/Rewrite/Skeleton/GramPlaces.lean` states this over one type of places. At every place `v` the proof uses a
local twist (`1` at an archimedean place, `ξ_ι` at `ι`) and a local bound
`|Gram(ξ_v)|_v ≤ e^{b_v}`; the covolume supplies the archimedean bounds and the index the finite ones,
with total budget `c + 2δ` (`localGramLe_of_covolumeLe_of_indexLe`); and the conclusion of Theorem C
is the product formula for the Gram determinant, `0 ≤ ∑_v b_v + b_vol`, with `b_vol` the height of
the twist ratios `Z(1)/Z(ξ_ι)` (`gram_product_formula`). A family is completed to a basis by vectors `z_i` with
archimedean sizes `b_short` and finite denominators `γ_ι`; these enter as further local bounds and a
local clearing factor `λ_v` (`1` at the archimedean places, `|γ_ι|^{2n'}` at `ι`,
`localClearedGramLe_completion`), and `covolume_add_index_nonneg_places` proves the full Theorem C,
`0 ≤ c + 2δ + n'(b_short + b_denom) + b_vol`, under the hypotheses of
`TwistedLattice.covolume_add_index_nonneg`, as the product formula with clearing factors
(`cleared_gram_product_formula`).

The same pattern bounds the second determinant of the lower bound, the comparison determinant
`Δ(ϑ) = det(pr U_ϑ)` of one lift: local bounds at the local twist of every place
(`HookRH/Rewrite/Skeleton/LiftCostPlaces.lean`), joined by one lemma for any number that depends on a twist
(`HookRH.GramPlaces.heightLe_twist_ratio`). What is left of the cost of one lift is a ratio of
Hecke values, whose height is governed by the direction amount. `HookRH/Appendix/DirectionPlaces.lean`
writes the direction amount as a sum of local terms over the places of `ℚ`: the sizes of
derivatives `∑_τ jetSize(κ_τ)` at `∞` (they enter through the archimedean size of the squared norm
of an untwisted lift) and `−2 log p · F(p)` at each prime `p` (they enter through the valuations at
`ι ∣ p` of pairings with test forms), zero for `p ≥ x₁`. `HookRH/Appendix/HeckeRatioPlaces.lean` states
those two ingredients with these local terms (the squared norm of the untwisted lift has height at
most `B − localDirection ∞`; at `l` a test-form pairing loses at most `e^{localDirection l / 2}`) and
the height of the inverse ratio of Hecke values as `6B − ∑_v localDirection v`, reproved with the
factor of the pairings bounded place by place: the final tally is a ledger over the places of `ℚ`,
and the direction amount is never formed.

At `∞` the chain ends in the hook numbers. The size of a derivative of order `j` is
`jetSize j = log j! + j log (M/Ω)`, and `j!` is the hook number of the one-row diagram `(j)`: the
squared norm of a lift from `U(1)` has hook number `∏_τ (rowLength τ)!`, the one-row case of the Fock
hook identity (`HookRH/Rewrite/InfinitePlaces/OneRowHooks.lean`). So the archimedean local term of the direction amount is
`∑_τ (log H((κ_τ)) + κ_τ log (M/Ω))`, a sum over the infinite places of logarithms of hook
products. Split the weights into their mean and centred parts, `κ_τ = κ̄ + κ̃_τ`: then
`δ_∞ = f (log Γ(κ̄+1) + κ̄ log(M/Ω)) + log towerMellin κ̄ Δ 1 κ`, a term for the mean weight, the
same at every place, plus the logarithm of the one-row moment of the relative Fock space, which
carries all the dependence on the place (`HookRH/Complements/RelativeDirection.lean`). This is the first
quantity used by the GRH proof that is written in the relative Fock language. The same holds for
every conjugate of the squared norm `‖φ₁‖²` of an untwisted lift, the archimedean input of the
Hecke ratio: `log |σ ‖φ₁‖²| = c + r + f (log Γ(ℓ̄+1) + ℓ̄ log(M/Ω)) + relPart ℓ` for the row lengths
`ℓ`, and the relative moment is unchanged when `σ` permutes the places
(`HookRH/Complements/RelativeLift.lean`).

The second archimedean input, the bound `‖σ det(pr U_1)‖ ≤ e^{3dA}` for the comparison determinant,
is different. The hook numbers enter it exactly, as the frame constant `hk²` of `U_ϑ`, and that
constant is a pure power of one local hook product, `hk(μ⁻_j) = H(λ)^f`
(`HookRH/Rewrite/InfinitePlaces/FrameConstant.lean`). But it enters the bound only through `hk ≤ e^{x^999}`, negligible
against `A = f m b log² b`; the budget `3A` is made of counts of classes and of denominators. So
this bound is not a moment of the relative Fock space, and rewriting it in that language would
only refine an error term.

The upper bound has the same form (`HookRH/Appendix/UpperBoundPlaces.lean`). Theorem A normalises its target
forms by the rational number `c_B = ∏_l l^{-g_l}`, which adds `2 log c_B` to the size at the
archimedean places and removes the gain `g_l` at `l`; by the product formula for `c_B` these
cancel, so the normalisation only moves budget between places. The family of Theorems A and B then
has local Gram bounds at every place, with archimedean budget `n (main − m rem + f a log⁴ b)` and
finite budget `2 d_T · indexBudget`, and Theorem C bounds the same two budgets from below: the main
inequality is a two-sided bound on the local budget of one Gram determinant.

At the chosen finite places the counterpart of the hook number is not a diagram of the GRH data but
a class function. The good forms are cut out by idempotents of Green's characters, whose degrees are
exact (`HookRH/Rewrite/FinitePlaces/GreenDegree.lean`). In the Hall algebra of class functions on all `GL_n(𝔽_q)` the
specialisation `ψ_n(f) = f(1_n)/(q;q)_n` is multiplicative (`HookRH/Rewrite/FinitePlaces/HallIdentity.lean`), the
`q`-analogue of `s_λ ↦ 1/H(λ)`. The Schur class `s_ν`, the Jacobi–Trudi determinant of trivial
characters, satisfies the `q`-hook formula `ψ(s_ν) · ∏_□(1 − q^{h(□)}) = q^{n(ν)}` and has the degree
of the unipotent character of `ν` (`HookRH/Rewrite/FinitePlaces/HallJacobiTrudi.lean`, `HookRH/Rewrite/FinitePlaces/HallGiambelli.lean`). It
also satisfies Giambelli's identity `s_ν = det[s_{(s_i|t_j)}]`, and its specialisation is the
`q`-Giambelli determinant with the multiplicative Cauchy kernel `1/(1 − q^{1+s_i+t_j})`, where at `∞`
the hook number has the additive kernel `1/(1+s_i+t_j)` (`HookRH/Rewrite/FinitePlaces/HallGiambelliIdentity.lean`,
`HookRH/Rewrite/FinitePlaces/QGiambelli.lean`, `HookRH/Rewrite/InfinitePlaces/Giambelli.lean`). So the local combinatorics has
the same determinantal shape at every place.

Still to do in this direction: the local factors themselves, at the archimedean places the Rallis
products whose normalisation is the hook numbers (`New/Determinant/Chain/NormOfChain.lean`), at the
finite places the valuations controlled by the prime sums, and the link between the two finite-place
pictures beyond the specialisation: that `s_ν` is the unipotent character of `ν` and `Ξ_c` a product of
power sums (Green's theorem), and the full change of basis between power sums and Schur classes
(Murnaghan–Nakayama for all border strips).

The label characters `Ξ_c` of the proof sit on the power-sum side. Their exact degree gives
`ψ_r(Ξ_c) · |T_c| = (−1)^r`, i.e. `ψ_r(Ξ_c) = (−1)^r ∏_{P|c} 1/(q^{deg P} − 1)`
(`HookRH/Rewrite/FinitePlaces/LabelSpecialize.lean`). The power-sum classes, defined through the hooks by
`p_n = ∑_{a+b+1=n} (−1)^b s_{(a|b)}`, specialise to `ψ(p_n) = 1/(1 − q^n)` (Cauchy's `q`-binomial
theorem; the hook signs are `(−1)^b`), so `ψ_r(Ξ_c) = (−1)^{r+#P} ∏_P ψ(p_{deg P})`
(`HookRH/Rewrite/FinitePlaces/HallPowerSums.lean`): the identity coefficient of the good-form idempotents is a product
of alternating sums of `ψ`-values of hook classes.

## Axioms

Every result in `HookRH/Audit.lean`, including `fockHookStatement` and `hwv_unique`, depends only on
the standard axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no
added axiom. What remains unformalized is listed in the table above: the relative moment identity
(stated as a proposition), the tableaux corollary and the readings that need tableaux, Gaussian
measures or representation theory, the consequences of §6, and the identification of the Schur
classes with unipotent characters and of the label characters with products of power sums (Green's
theorem).

## Building

The GRH formalisation is pinned at commit `c5a6c91c7753bcd3e11563c6637b538ecf31b89c` (`lakefile.toml`). Lean `v4.37.0-rc1` and
Mathlib `31ce06ea` are its pins.

```bash
lake exe cache get
lake build
lake env lean HookRH/Audit.lean
```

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
