# Frozen author result: actual whole regular embedded-arc tube

**Author-compiled candidate; ALL57 audit passed.** This is a uniform positive full transverse closed tube around the SAME whole actual regular embedded arc in the SAME original four-manifold. The final original-realization terminal constructs both physical-end tubes from `R` alone. It does not assume a tube, normal frame, metric, completeness, connected ambient manifold, or supplied original endpoint arcs.

## Exact results

Namespace `Poincare4D.RegularEmbeddedArcTube`.

- `ArcTangentComplement.exists_arc_tangent_complement` (namespace above, module `ArcTangentComplement`): for a genuine inner-product Euclidean4 model `I4`, smooth boundaryless T2 sigma-compact `M`, and smooth `γ : ℝ → M` with nonzero derivative on `[0,1]`, internally construct a positive wide interval and three smooth tangent sections whose columns together with the actual arc velocity are linearly independent. A smooth Riemannian metric is internally produced. The metric-input version is explicitly an intermediate theorem, not the final supplier.
- `exists_complete_arc_metric`: internally construct a complete smooth Riemannian metric using the actual generic complete-metric existence theorem (with compact set empty). No complete metric is a premise.
- `exists_whole_regular_arc_chart`: for the SAME `γ`, additionally injective on `[0,1]`, construct `C : PartialDiffeomorph ArcModel I4 ArcParameters M ∞` and `r > 0`, with `C (t,0) = γ t` for every real `t`, and the entire closed interval times closed normal radius contained in the actual open `C.source`. `ArcParameters = ℝ × (Fin 3 → ℝ)`.
- `exists_whole_regular_arc_chart_within`: given an open actual `D` containing the arc, construct a uniform positive radius so the WHOLE closed tube lies in `D`. This radius is obtained from compact zero-section thickening and true openness, not assumed.
- `exists_closed_tube_around_regular_arc`: additionally prove the literal closed-domain map `arcTubeMap I4 C r : Icc 0 1 × closedBall (0 : Fin 3 → ℝ) r → M` is a closed embedding. Actual source containment, smooth ambient partial diffeomorphism and inverse, exact whole axis, and whole image in `D` are outputs.
- `exists_tube_for_same_regular_arc`: package the result as `∃ T : RegularArcTube D p q, T.center = γ`. This explicitly preserves the given source arc.
- `exists_regular_arc_tube`: from `[SigmaCompactSpace M]`, original Euclidean4 smooth manifold, open `D`, distinct endpoints `p,q`, and `JoinedIn D p q`, internally obtain the real original-model regular embedded arc once and produce `Nonempty (RegularArcTube D p q)`.
- `exists_original_controlled_regular_end_tubes (R : OriginalRealization U)`: from the SAME `R` alone, produce `j : ℕ → ℕ`, `j 0 = 0`, `StrictMono j`, strict cofinality, and BOTH physical-end full tubes in the previous actual OPEN end-tail regions. The inputs for each tube are only distinct endpoints in the next retained tail with the actual same ambient-component relation. The tube image lies in `{z | bottom z ∈ interior (retainedSet R (j n))}`, or the literal top analogue. Original bottom/top sigma compactness is internally derived from `R.original_exhaustion` and the stored retractions; the actual root arc producer is called once, and that SAME arc is thickened.

`RegularArcTube` retains `center`, global smoothness, prescribed endpoint equalities, original closed-interval membership and injectivity/nonzero velocity, actual `chart`, `radius > 0`, exact whole zero axis, whole closed source inclusion, `IsClosedEmbedding`, and whole image containment. These are outputs, not hidden hypotheses.

## Genuine model and dependency boundary

The ambient model is `EuclideanSpace ℝ (Fin 4)` with its genuine inner product. No inner-product structure was invented on `Fin 4 → ℝ` with its sup norm. Root's committed actual transport `4ab2489da6e2699f2f8df858d2f046bde172b716` supplies the SAME original `𝓘(ℝ, Euclidean4)` endpoint arcs and original-end sigma compactness. The reused historical `WholeManifoldArc.exists_whole_manifold_arc_chart` explicitly has `omit [ConnectedSpace M] in`; neither generic nor final original terminal silently adds connectedness.

The closed transverse section is explicitly the sup-norm closed three-dimensional box `closedBall (0 : Fin 3 → ℝ) r`, a genuine three-dimensional disk carrier. No Euclidean round-ball identity, orthonormal framing, canonical smooth structure on the closed box, or endpoint-foot compatibility is asserted. Smoothness and inverse smoothness hold on the actual open source/target of the produced ambient partial diffeomorphism.

Only the exact missing ten non-Morse generic metric references were first-built. No existing Morse library or unchanged historical arc proof was rebuilt. Existing historical normal-frame/whole-arc objects were reused. `direct-source-bindings.json` pins their direct sources; `metric-reference-bindings.json` pins the exact ten sources and successful receipts. The existing DG namespace is a local symlink merge cache, excluded from the host manifest.

One explicit compatibility copy lives in `reference_sources/DifferentialGeometry/Geometry/Metric/Comparison/CompactLowerBound.lean`. Original readonly reference source was untouched. The copy adds the transparency elaboration option and splits the chained compact-image boundedness proof into an explicitly typed `Bornology.IsBounded` intermediate before selecting its positive norm bound. All theorem statements and mathematical assumptions are unchanged. `CompactLowerBound-compatibility.diff` records the exact change. All fifteen declarations in that compatibility module were included in the audit, in addition to the three new mathematical modules.

## Exact successful evidence

Official Lean 4.35.0 binary is pinned in both environment files. No fresh dependency-wide audit/build was performed.

| Module | Current source SHA256 | Successful receipt |
|---|---|---|
| ArcTangentComplement | `4faad28df36940f5a2f622253a351c8310e8a7372616523186fb37cc5096acc0` | `build/ArcTangentComplement-005.json` |
| WholeRegularArcTube | `59321baa25b210593684406099ee84f1e4fbc85f0d89d5db8c1932f0dc477526` | `build/WholeRegularArcTube-003.json` |
| ActualRegularArcTube | `86d79728603b56652788b1f6390faa0ad49c76328b8805899ecbdf9e57593c7b` | `build/ActualRegularArcTube-002.json` |
| Audit | `1f8027200a7c38e9504b29d79fe2c620555b621abc23b1bbb389928f3cd4b448` | `build/Audit-001.json` |

All four receipts have exit code 0 and bind actual start/finish UTC, stable source before/after, environment, log and resulting object SHA256. Mathematical builds retain harmless linter warnings; they are not represented as empty logs. The audit discovers all owned declarations, including generated/private details: frame module 3, whole-tube module 7, actual producer module 32, compatibility reference module 15; total **57**. Every dependency set is a subset of `{propext, Classical.choice, Quot.sound}`. Owned axioms, unsafe declarations, partial definitions, and `implementedBy` are rejected. The three principal theorem axiom prints are standard-three only.

Failed earlier attempts are preserved honestly, including namespace/typeclass compatibility attempts, explicit bound/basepoint elaboration corrections, and the diagnostic non-mathematical `ProbeCLM.txt`. The probe is not a mathematical deliverable and is excluded from owned mathematical modules; its one failed receipt remains historical evidence. No claimed theorem relies on it.

## Precise remaining consumer

No transversality of this arc to the original fixed regular height level, finite crossing decomposition, neat feet, compatibility with the original foot charts, relative `(5,4)` handle pair, geometric exchange, physical-end component finiteness, π₀ injection, Whitney disk, DET, cancellation, or product theorem is asserted. In particular the next real producer is a compactly supported ambient perturbation in the same `D`, fixing endpoints, which makes the SAME embedded arc transverse to the given actual regular level; then finite splitting and neat foot matching remain genuine obligations. No requested transversality/perturbation certificate is smuggled into the present full-tube theorem.

No Git/index/Engine operation, readonly-source modification, other-scope source edit or worker launch was performed. This is an author compilation and automated axiom/safety audit, not independent semantic or human-expert acceptance. Current mathematics is frozen.
