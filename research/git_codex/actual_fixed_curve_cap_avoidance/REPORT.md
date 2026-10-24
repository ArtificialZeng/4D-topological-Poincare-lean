# Fixed target curve avoidance for the same native4 cap

Author implementation verified. Contract integration `3fc1822e5`; frozen target commit `887f0ba69`. Import `FixedCurveCapMain`, namespace `Poincare4D.ActualFixedCurveCapAvoidance`:

- `fixedCurveCapAvoidanceTarget_holds : fixedCurveCapAvoidanceTarget`.
- `fixedCurveCapAvoidance_raw` repeats the entire frozen proposition literally and has no successful replacement premise.

The output is one map β avoiding every fixed image `c i '' K i` on all of `S`. It simultaneously preserves global smoothness, immersion and interior image on `S`, native self-transversality, absence of triples, the original injection condition from compact `A` into `S`, the existing `RelativeReplacement d β U`, and `MapsTo β B O` for arbitrary compact `B` and open `O`. The curves are arbitrary smooth maps `ℝ → X`, with arbitrary compact parameter sets. They need not be immersed, embedded or nonconstant. The family and all compact sets may be empty. No `B ⊆ S` or `B ⊆ U` hypothesis was added. The original fixed-side avoidance on `S \ U` is retained exactly as an input; it is essential for a replacement fixed outside `U`.

## Proof and actual suppliers

The bounded supplier search found that the existing protected-curve conclusion treats source curves `c : ℝ → ℂ` and their movable images `d ∘ c`. It is not the present theorem. This implementation adapts the existing finite master machinery while keeping each target curve literally fixed.

1. `FixedCurveSard` forms the actual coordinate difference `e (c t) - e (d z)` on an open subset of `ℝ × ℂ`. It consumes `DifferentialGeometry.Manifold.exists_norm_lt_regular_value_on_partialDiffeomorph`, the existing identity chart on this real three-dimensional source, and `ActualProtectedCurveAvoidance.curve_pair_linear_not_surjective`. A regular value in real dimension four has no preimage because a linear map from real dimension three cannot be surjective. The fixed curve's smoothness is used directly, not as smoothness of `d ∘ c`.
2. `FixedCurvePatch` realizes the selected difference value by the existing native chart bump patch, with the appropriate sign. A compact parameter tube preserves previous avoidance and an arbitrary open parameter gate. There is no bump-vanishing requirement on a source representative of the fixed curve.
3. `FixedCurvePackets` proves compactness of every original coincidence set `(K i ×ˢ S) ∩ {q | c i q.1 = d q.2}` by the closed equalizer in the Hausdorff target. Fixed-side avoidance puts its cap projection in `U`. At each actual coincidence, the cap's interior-image hypothesis gives an actual native interior chart. Bumps and compact buffers are constructed inside `U` and the original chart source. Compactness gives a finite family of such packets.
4. `FixedCurveChoice` uses the existing generic `curveCoreCover` and `processedCurveRegion`, but defines the correct fixed-target residual: the whole compact `K i ×ˢ S` minus the finite open core cover. No distance-to-source-diagonal restriction is present. A finite coordinate-update induction makes one master parameter avoid all processed regions for all curves; each update's open gate preserves every other curve's previous compact avoidance.
5. `FixedCurveCapCore` consumes `ActualGenericMasterStability.genericMasterStabilityTarget_holds` for rank, interior image, self-transversality, no triples and common separation. It shrinks that same parameter ball using `ActualProtectedDiskReplacement.boundary_clean_common_ball` and `ActualCrossPreparationOpenControl.eventually_compact_open_constraint_parameters`. The latter controls arbitrary `B → O`. The fixed-curve Sard selection takes place inside this final common ball. Thus every preservation property concerns the same β; there is no later perturbation that might destroy an earlier property.
6. The final residual and all processed cores cover every `K i ×ˢ S`, giving literal disjointness of image sets. `ActualFiniteSelfTransversality.family_relative_replacement` provides the existing relative replacement from the finite union of compact bump supports inside `U`. Finite reindexing by `Fintype.equivFin` provides the requested arbitrary finite index type without a nonempty-family premise.

The mathematical source is the existing native manifold regular-value Sard producer and relative smooth general-position machinery listed above. No literature novelty or independent semantic acceptance is asserted. This theorem preserves genericity of the endpoint β; it does not add a claim that every intermediate map in the relative homotopy has those genericity properties.

## Validation

Official pinned Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. No dependency library was rebuilt. Final receipts:

| Module | Receipt | Result |
|---|---|---|
| FixedCurveCapTarget | 001 | exit 0, zero warnings |
| FixedCurveSard | 001 | exit 0, zero warnings |
| FixedCurvePatch | 001 | exit 0, zero warnings |
| FixedCurvePackets | 002 | exit 0, zero warnings |
| FixedCurveChoice | 001 | exit 0, zero warnings |
| FixedCurveCapCore | 001 | exit 0, zero warnings |
| FixedCurveCapMain | 001 | exit 0, zero warnings |
| AuditFixedCurveCap | 001 | exit 0, zero warnings |

The all-owned gate audits 86 declarations, including 19 generated declarations and 0 private declarations; all use only `propext`, `Classical.choice`, `Quot.sound`. There are no owned axioms, unsafe declarations, partial declarations or `implemented_by` annotations. The transitive producer/raw closure has 51,140 constants and zero unsafe constants. It records 5 core-library `implemented_by` annotations; these are not owned declarations. The gate checks the exact frozen producer type, validates the raw consumer, requires the actual Sard, compact-cover, finite-choice and preservation suppliers, and explicitly excludes both inapplicable old source-curve conclusion theorems from the proof closure.

`environment/verify.py` verifies every final source against its immutable source snapshot and before/after hashes, each object and log against its receipt, wrapper and runtime environment equality, the frozen target, literal raw body, official pins, and a bounded list of 9 direct supplier source/commit/object hashes. `VERIFICATION.json` stores the result. This is author verification, not independent review or human acceptance.

All attempts are retained. `FixedCurvePackets-001` exited 0 with one unused-section-variable warning; `002` fixes that solely with an `omit` declaration and has zero warnings. There were no failed or watchdog-killed compilations. Maximum recorded RSS was about 4.475 GiB, below the 5 GiB limit. The builder uses 8,000,000 heartbeats; Packets uses 1,600,000 and Choice/Core 2,400,000 locally. Before Main001, unrelated inherited environment descriptions were removed and pin metadata added; Lean path, executable and watchdog runtime values remained identical, as checked by the verifier.

## Remaining original consumer

This task does not produce a cover of the actual original C3 lower-dimensional bad image strata by these fixed smooth compact curve images. It also does not prove regularity of the actual opposing original C3 branches away from those bad strata. The original fixed collar's avoidance must satisfy the stated fixed-side input before this producer can be used there. Those geometric obligations remain separate. No Whitney disk, dual, DET or full topological Poincaré completion is claimed.
