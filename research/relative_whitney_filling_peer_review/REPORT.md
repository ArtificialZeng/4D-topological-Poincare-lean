# Independent review: relative continuous-to-immersed Whitney filling

**FINAL PASS.** Reviewer: `cell_stretching`, independent of these four author sources. No author, canonical, reference or configuration source was edited. No mathematical blocker or repair request was found in the stated contracts.

## Exact sources and reproducible verification

| Reviewed source | Public declarations | SHA256 |
|---|---:|---|
| `WhitneyImmersionApproximation.lean` | 6 | `2b72ccd01e6a6c051fb8533b74ddba0cc681232899d00e458626bd99fe7a185e` |
| `RelativeWhitneyImmersion.lean` | 5 | `cb5ae6079307d587f343cf2495db4d29348072cfda975cf6d50dbe1b86eb9eda` |
| `RelativeWhitneyFilling.lean` | 6 | `33ca81d53142270f28aec68dc761ee05d2dd32bb137a0e92b1ffafdfb32e6966` |
| `ContinuousWhitneyFilling.lean` | 3 | `fc1ab3df99bb2b56ca9a7ae6f5c02940c44c10f7edb52c357538df0975e04f56` |

All are under `research/core_reembedding/`. All four complete proofs were read, together with the directly used full `WhitneyGeneralPosition.lean` and `WhitneyFinitePatchPosition.lean` proofs. The actual Mathlib smooth approximation theorem and its relative hypotheses were checked at `Mathlib/Geometry/Manifold/SmoothApprox.lean:121`.

`verify.py` uses `family-development-environment.json` with a new peer-object directory first. It freshly recompiles both direct general-position dependencies and all four reviewed modules. It does **not** substitute the author's six existing objects for these builds. Other raw prerequisites are recorded cached dependencies, not claimed as independently rebuilt here.

Session **30682** completed with exit 0. Official Lean 4.35.0: six full-source builds have empty diagnostics; every one of the **20** explicit public declarations was queried; only `propext`, `Classical.choice`, and `Quot.sound` occur. The actual recursively resolved header closure has **5,319** sources; **5,357** source/configuration/checker hashes are unchanged before and after. There are zero forbidden tokens, zero unresolved imports, and exact four-source freeze agreement.

Evidence: `evidence/verification.json`, `reviewed-source-freeze.json`, both source-hash maps, all six source logs, `AxiomAudit.lean/.log`, environment and fresh-object hashes. Reproduce from the project root with:

```text
python3 research/relative_whitney_filling_peer_review/verify.py
```

## Full mathematical-contract review

### 1. Actual affine immersion approximation

`WhitneyImmersionApproximation.exists_small_affine_immersion` takes an arbitrary globally smooth `δ : ℂ → ℂ × ℂ`; it does **not** take initial immersion as input. It chooses two arbitrarily small constant derivative-column corrections.

For the first column it avoids the range of `z ↦ -Dδ(z)(1)`. For the second it avoids the range of `(z,a) ↦ a • (Dδ(z)(1)+v) - Dδ(z)(I)`. Each is embedded in the four-real-dimensional parameter space with a genuine fixed unused nonzero direction. Differentiating constancy in that direction proves a nontrivial derivative kernel. The proved equal-dimensional Sard result then makes the complement of each bad image dense. The two resulting columns are linearly independent at **every** plane point, and `Complex.basisOneI` gives the actual derivative injectivity.

The argument does not merely assert that a generic perturbation is an immersion. It proves the bad-column avoidance and the derivative formula. The unrestricted affine perturbation is not boundary-relative; the next module addresses that necessity.

### 2. Cutoff transition and protected germs

`RelativeWhitneyImmersion.exists_relative_immersion` assumes immersion only on `S \ K`, with a smooth compactly supported cutoff that is identically one near `K`. On the plateau it uses the actual affine immersion. On the compact support intersected with `S` outside the plateau, the old map is immersed because `K` lies inside the plateau. Openness of injective linear maps and compactness provide one uniform small parameter bound. Outside the support, eventual equality transfers the old derivative.

Thus the transition region is covered and not silently excluded. The compact stability helper assumes immersion only on the compact set where it is genuinely needed. The derivative term involving `Dρ` is present. Protected **germs**, not only protected values, are retained.

### 3. Constructed cutoff and actual finite-patch general position

`RelativeWhitneyFilling.exists_immersed_filling` constructs the bad set `K = S ∩ {z | Dδ(z) is not injective}`. It is compact, since `S` is compact and the injective-derivative locus is open. The protected-immersion assumption implies `K ⊆ U`; the cutoff is then actually constructed with compact support inside `U` and a plateau near `K`.

The uniform value-error estimate includes the bound on source coordinates over the compact support. Its smallness parameter is not merely a derivative bound. The subsequent finite-patch theorem chooses a second small plateau perturbation. The direct dependency proves simultaneous regular values for the finite family of actual coincidence maps. Finite fibres follow from compactness of `K × L_i` and local inverse-function isolation. No properness of the entire patch maps or already-finite intersection set is assumed.

The resulting map is immersed on the supplied compact working set `S`. Pairwise coincidences are finite on **`K × L_i`**. The transverse-derivative assertion is stronger in the second source parameter: for a first parameter in `K`, it holds at every coincidence, even outside `L_i`. It does not establish finiteness of intersections elsewhere on `S` or outside the chosen compact target patches.

For the smooth initial filling, the vector interpolation homotopy is jointly smooth. It is correctly **not** asserted to be a regular homotopy: an initial map with critical points cannot satisfy that conclusion at time zero.

### 4. Merely continuous interior input

`ContinuousWhitneyFilling.exists_smooth_relative_filling` assumes a genuine continuous Euclidean filling and smoothness on the complement of a compact allowed nonsmooth set `N ⊆ U`. It chooses a small thickening of `N` whose closed thickening remains inside `U`. The actual Mathlib relative approximation theorem applies to the closed complement of the open thickening; `Nᶜ` is a genuine neighborhood of that closed set. Equality there yields eventual equality outside the larger closed thickening.

This supplies an actual globally smooth intermediate map without assuming one. Its derivative agrees with the initial derivative at protected points of `S \ U`. The relative immersed/finite-patch construction can therefore be consumed. Two value errors are bounded by `ε/2`, and the compact supports are combined by union. The terminal homotopy is correctly only continuous when its initial filling is merely continuous.

## No output hidden among the hypotheses

The terminal does assume a **real initial map**, continuity, and smooth immersed protected germs; it does not assume the final immersed map, its finite intersection set, final transverse derivatives, or a final homotopy. The cutoff/support and bad-set enclosure are derived. The core `K`, finite family, and compact patch domains `L_i` specify the places where general position is requested; they are not supplied intersection answers. Empty finite families are allowed by the actual `[Finite ι]` quantification.

The whole-source reading and the transitive axiom query found no hidden axiom or desired-conclusion field. The two Sard choices are genuine choices from proved dense sets, not choices from assumed genericity statements.

## Scope that still must not be enlarged

- The input is an **actual global Euclidean-chart map** `ℂ → ℂ × ℂ`, with prescribed protected germs and finitely many smooth Euclidean patch maps. An arbitrary Whitney boundary loop in an arbitrary ambient topological four-manifold is not shown to admit these inputs.
- Immersion is asserted on `S`, not everywhere on the plane in the final relative theorem.
- Finite coincidences concern the supplied `K × L_i`; there is no self-transversality / finite self-double-point assertion, no triple-point exclusion, and no embedded-disk conclusion.
- The first continuous-to-smooth/immersed interpolation need not be regular. The later perturbation of the already immersed intermediate map is regular on the working set, as actually proved by its dependency.
- Compact support is in the **source**. It is not an ambient isotopy or a compactly supported ambient homeomorphism, and it does not establish global Whitney cancellation or complete Freedman Lemma 3.1.
- Staying in a prescribed proper target-chart open subset, coherent assembly among several ambient charts, relative framing, and existence of the original filling are separate geometric consumers.

These limitations match the author comments and the task's advertised scope. No mathematical flaw was found by this independent review of that scope.
