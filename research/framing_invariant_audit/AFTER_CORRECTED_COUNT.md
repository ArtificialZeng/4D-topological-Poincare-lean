# After the corrected count: the next relative-index lemma

Read-only API audit followed by the root-authorized official build probe, 2026-10-16. No canonical, reference, or configuration source was changed. This report proves no new relative-intersection or framing theorem.

## Directly reusable, now actually compiled

The reference already proves the essential **generic** degree invariance. Paths below are relative to `stable435/differential-geometry/DifferentialGeometry/`.

| Exact endpoint | Actual contract |
| --- | --- |
| `Topology/LocalDegree/FiniteHomotopy.lean:18`, `DifferentialGeometry.LocalDegree.finsum_localDegrees_eq_of_boundaryHomotopy` | Two maps continuous on a closed Euclidean ball, finite zero sets there, nonzero boundary values, and an actual jointly continuous nonvanishing boundary homotopy imply equality of the sums of local degrees. Only the two endpoint zero sets must be finite. |
| Same file, line 34, `finsum_localDegrees_eq_of_eqOn_sphere` | Equality of the boundary values is enough; its proof constructs the constant-in-time boundary homotopy. |
| `Topology/LocalDegree/Determinant.lean:22`, `euclideanLocalDegree_eq_sign_det_fderiv` | At an isolated zero, differentiability and a nonzero determinant identify the homological local degree with the integer sign of the actual real derivative determinant. |
| `Topology/LocalDegree/FiniteAdditivity.lean:70`, `euclideanBallDegree_eq_finsum_localDegrees` | The ball's relative-homology degree equals the sum of local degrees of all zeros in that ball. |

The additivity proof uses the genuine finite-puncture decomposition and `closedBallPunctureHomologyMap_fundamentalClass_eq_finsum` in `Topology/Homology/Local/ClosedBallFiniteSet.lean:56`; it does not postulate an index-sum field. `BallBoundaryHomotopy.lean:47` separately proves degree invariance without finite-zero or regularity assumptions. Thus degree can first be defined for arbitrary continuous sections nonzero at the boundary; finite regular zeros are only needed to express it as a signed count.

The coordinate bridge is the already canonical-used linear isometry

`Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`.

For a complex map `f`, use `e ∘ f ∘ e.symm` with this same `e` on source and target. Norm preservation identifies the closed balls and their spheres exactly; the derivative determinant is preserved by linear conjugation. This avoids a new orientation convention. `GlobalPlumbingFilling.lean:21`, `FiniteOuterCoordinates.lean:33`, and `PlumbingCrossingChart.lean:32` already use this actual coordinate model.

## Shortest new theorem to implement

For `f g : ℂ → ℂ`, a positive-radius closed disk, continuity on that disk, finite zero sets, nonzero boundary values, equality on its boundary, and differentiability with invertible real derivative at every zero, prove

`∑ᶠ zero_of_f, (sign (det (fderiv ℝ f zero)) : ℤ) =`
`∑ᶠ zero_of_g, (sign (det (fderiv ℝ g zero)) : ℤ)`.

This is coordinate transport of the three compiled endpoints above, with actual finite-set equivalences for the zero sets. It requires no global differentiability, no finite-zero assumption during a homotopy, no CW structure, and no desired-invariance field. The boundary-homotopy version follows from the first endpoint with the same transport.

Then instantiate one endpoint by the actual cutoff normal field. Its continuous global formula, exact two zeros, local polynomial equality, and nondegenerate derivatives are already supplied by `NormalSectionConstruction`, `SectionZeros`, and `CorrectedPushOffGerms`. This would turn the current one-constructed-field computation into a genuine invariant among regular endpoint sections with those boundary values. If comparing the **whole immersed-core push-off** count using the existing two extra crossing terms, additionally prove that the compared section stays equal to the same nonzero normal parameter on the hole pieces, or replace that restricted argument by a general intersection-theoretic proof. Boundary equality alone does not license reusing the existing constant-hole crossing formulas.

## What is still distinct

No checked endpoint located in this audit identifies `euclideanBallDegree` with the particular `AddCircle.windingNumber` used by `PuncturedNormalWinding.normalWinding`. The latter's `normalWinding_rotation` computes the actual product-twist trajectory and `normalWinding_homotopic` handles based path homotopy. Neither is the missing degree/winding comparison for every boundary map. A future comparison must normalize the positive complex boundary generator; merely knowing two cyclic groups are isomorphic allows a sign ambiguity. The reference's `HurewiczOnePathLoopBridge.lean` even records generator comparisons as “equal or negative” before a normalization is supplied. Alternatively, the relative index invariant can initially remain expressed in ball-degree language and avoid this bridge.

`VectorField/ChartIndexHomotopy.lean` has genuine index-sum invariance for tangent vector fields in a differentiable chart, but importing it does not turn the present immersed-core normal section into such a vector field. A new relative Euler-class development is unnecessary for the immediate trivial complex normal-disk lemma. Nor does `PiecewiseLinear/GlobalSolidTorusLongitude.lean` identify this actual immersed disk's preferred peripheral longitude: its PL/combinatorial solid-torus hypotheses and homological longitude construction are different data.

After index invariance there remains a geometric comparison between this invariant, the actual marked peripheral curve, and the child's preferred longitude. The specific four-point sum and the specific boundary-winding calculation do not by themselves prove that comparison or arbitrary-section/intersection invariance. None of these APIs supplies Casson-handle standardness or the final 4D recognition.

## Official build and reproducible evidence

The initial actual-header closure of `FiniteHomotopy` and `Determinant` contained 4,651 source files, including 102 reference files. Before the probe, 66 reference objects were absent from the configured reference build directory. Therefore the initial source inspection was not reported as an already checked stable theorem.

After canonical 372 passed, the root authorized this isolated build:

```sh
python3 research/relative_normal_index_probe/probe.py
```

The official Lean 4.35.0 build completed successfully, 3,161 jobs, exit 0. Existing reference imports emitted module-system advisory warnings; there were no build errors and no source patches. `Probe.lean` then imported both endpoints, checked the three theorem signatures and the complex linear-isometry type, and printed the three theorem axiom dependencies. That probe exited 0 without warnings; all three use only `Classical.choice`, `Quot.sound`, and `propext`. Its 4,652 source hashes (including the probe) and eight configuration/checker hashes were unchanged. Full commands and logs are in `research/relative_normal_index_probe/evidence/{verification.json,build.log,probe.log,hashes-before.json,hashes-after.json}`. This uses Lake's checked dependency cache and builds its necessary missing objects; it is not a claim to have independently rebuilt the entire reference library.

`CompatibilityProbe.lean` additionally imports canonical `Poincare4D.CorrectedCrossingGerms` together with both reference modules and checks the actual normal derivative and both actual frame determinant endpoints. It also exits 0 without warnings. Its exact command and five unchanged probe/entry/configuration hashes are recorded in `evidence/compatibility.json`; it adds no mathematical theorem.

Read-source hashes: `FiniteHomotopy.lean` = `fba85dfe20df6400d3aaed61fe2233a0f6a4832ed2ab55f97effc406783506b8`; `Determinant.lean` = `91a53a83154639974be49eca8ddd3b1903a5f04c279b0828896fa8f9f3d082c5`. The probe scripts, diagnostic records, and complete transitive hashes preserve the remaining provenance.
