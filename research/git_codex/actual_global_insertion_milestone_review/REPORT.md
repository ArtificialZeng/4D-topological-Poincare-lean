# Scoped semantic review: actual global boundary-twist insertion

**PASS — the unchanged frozen global insertion statement and its expanded original-input consumer.** Reviewed immutable C4 author commit `19634bfa84d6d43683f331bb204bb8c9ad07d04f`. This accepts the new globally smooth map, exact patch recipe, lens rank/native interior, and preservation of the entire original boundary. It does not accept a framing correction, intersection ledger, Whitney move, DET, or full original theorem.

The review read the 11 new mathematical modules and 3 audit modules, reused the previously sealed room/patch/fitting proofs, and verified selected exact existing compilation bindings. No Lean compilation, dependency rebuild, whole-bank hash census, model launch, or foreign edit was performed. The reviewer earlier prepared the dispatch specification and a separate retained-family midpoint lemma; C4 independently authored this implementation.

## Literal contract and same original data

[InsertionTarget.lean](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_global_boundary_twist_insertion/source/InsertionTarget.lean:73) takes the actual native manifold context and SAME `A`, `γL`, `γR`, `E`, `W`, `F`, `N`, `B : ProtectedGenericDisk W.collar F N`, and an open `U` containing `A.arcs.leftExtension (1/2)`. These existing collar/disk suppliers are visible hypotheses: this is not an R/A/D-only construction. It does not take a `NativeRoom`, successful fitting, negative strip, extension containment, desired new map, or desired rank as input.

[SelectionCore.lean](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_global_boundary_twist_insertion/source/SelectionCore.lean:32) internally obtains the actual room from the sealed C2 producer and applies the sealed fitting theorem to that SAME room and U. [InsertionFinal.lean](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_global_boundary_twist_insertion/source/InsertionFinal.lean:57) uses one selected room, τ, ε, η, χ, V and D for both signs. The final theorem is explicitly annotated by the frozen target; [RawInsertionConsumer.lean](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_global_boundary_twist_insertion/source/RawInsertionConsumer.lean:25) repeats the literal body and applies that theorem.

## Source inverse and the side of the lens

The actual source map is `planeCoordinates.symm (lowerRibbonSource (ε*v, 1/2+ε*(u-τ)))`; the inverse first applies `lowerRibbonSource.symm ∘ planeCoordinates`, then sends `(p₁,p₂)` to `((p₂-1/2)/ε+τ,p₁/ε)`. [SourceCore.lean](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_global_boundary_twist_insertion/source/SourceCore.lean:11) proves both globally smooth and proves both exact inverse equations for ε>0, yielding a genuine source homeomorphism. The derivative rank proofs use these inverse identities.

[SourceCore.lean](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_global_boundary_twist_insertion/source/SourceCore.lean:41) proves the needed converse from literal lens membership. The lens lower inequality is `0 ≤ edgeScale(time)*(ε*v)`. Since both factors preceding v are positive, every point of the lens has inverse coordinate v≥0. This is stronger than merely showing that a selected positive rectangle maps into the lens, and it is the fact used by the global rank and boundary arguments.

## Genuine negative-band control in an arbitrary chart

The interpolation is `baseline(u,v) + λ • (patch(sg,u,v)-baseline(u,v))`. [NegativeStrip.lean](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_global_boundary_twist_insertion/source/NegativeStrip.lean:40) takes the compact parameter set `[0,1]×[0,1]` for bottom position u and interpolation coefficient λ. At v=0 every interpolation equals the actual baseline, which is in the genuine chart source by fitting and the bottom identity. The set of parameters satisfying both membership in V and chart-source membership is open. The compact tube lemma therefore supplies a whole negative v strip for all u and λ. [NegativeStrip.lean](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_global_boundary_twist_insertion/source/NegativeStrip.lean:69) takes the positive minimum of the two sign-specific widths.

This controls the entire interpolation segment near the bottom without assuming that the arbitrary chart source is convex. Successful containment is proved here, not injected as an assumption.

The cutoff is exactly `χ(v)=Real.smoothTransition (2*(v+η)/η)`: it is smooth, lies in [0,1], equals one for v≥−η/2 and zero for v≤−η. The extension is `baseline + χ(v) • (patch-baseline)`, and its possible difference from baseline is confined to the compact coordinate support `[1/4,3/4]×[-η,1]`.

[ExtensionDomain.lean](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_global_boundary_twist_insertion/source/ExtensionDomain.lean:32) defines open D as V intersected with the chart-source preimages of both extensions. It separately proves that D contains the full closed rectangle and the entire compact support: nonnegative v uses fitting; negative v uses the uniform interpolation strip with λ=χ(v). Thus defining D does not conceal the required support-containment proof.

## Global smoothness, rank and exact derivative

[PastingCore.lean](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_global_boundary_twist_insertion/source/PastingCore.lean:32) uses the chart extension where the inverse source point lies in D and the original `B.beta` otherwise. [PastingCore.lean](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_global_boundary_twist_insertion/source/PastingCore.lean:43) proves equality to the original beta at every point outside transported compact support, including points still lying inside D, by using the original baseline identity on OPEN V and the exact source inverse.

[PastingCore.lean](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_global_boundary_twist_insertion/source/PastingCore.lean:56) then proves genuine GLOBAL `ContMDiff IPlane JFour ∞` on all ℂ. At points in D the chart formula is smooth on an open neighborhood. At points outside D, support containment implies the point lies in the open complement of compact support; the replacement equals the original smooth beta throughout this neighborhood, even where that neighborhood meets D. This handles the bottom exterior and the gluing boundary, rather than making an abrupt half-plane paste or proving only within-lens smoothness.

[ReplacementGeometry.lean](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_global_boundary_twist_insertion/source/ReplacementGeometry.lean:40) proves that at every q with v≥0, including v=0, χ is identically one on a genuine open neighborhood because v>−η/2. Hence the new derivative there is the actual patch derivative. [ChartCore.lean](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_global_boundary_twist_insertion/source/ChartCore.lean:32) uses the genuine smooth inverse of the room chart, the injective affine derivative, and actual patch rank. The lens inverse-side theorem and inverse-source derivative then prove rank at every lens point; outside D the original open beta germ supplies it. Native interior follows from the chart's full Euclidean source; no `Boundaryless X` hypothesis is added.

[DerivativeCore.lean](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_global_boundary_twist_insertion/source/DerivativeCore.lean:42) proves the displayed rectangle derivative with the actual inverse-source derivative and an explicit tangent-fiber cast. The actual point equality is established before the cast is simplified; unrelated tangent basepoints are not identified by assumption.

## Whole boundary and retained germs

[ReplacementGeometry.lean](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_global_boundary_twist_insertion/source/ReplacementGeometry.lean:98) treats every point of `planeCoordinates ⁻¹' frontier lens`, including vertices. Closedness first puts frontier points in the lens, so inverse v≥0. Inside D, v>0 together with the original fitting bounds would imply that the source point lies in the lens interior, a contradiction. Therefore v=0 and the actual patch-bottom plus open baseline formulas recover `B.beta`. Outside D the replacement is literally the original map.

The left/right/top equality set is the source-homeomorphism image of `D ∩ {q | q.1<1/4 ∨ 3/4<q.1 ∨ 1<q.2}`, an actual open set. Compact support and all rectangle point/derivative formulas hold for both signs.

This preserves boundary point values, not the old inward boundary derivative. No new `ProtectedGenericDisk` or `OpenWholeCollar` is returned, and the old `eq_open` / `native_plane` fields are not silently inherited.

## Exact compilation and provenance

The frozen target hash is `21ceb0f471571cd7387ad21f973c31f36bf4aa2d2c3d13a6d5ffd4f4d6df59ef`. Its freeze records `core_exists=false` at 2026-10-22T13:54:53.232489+00:00; `InsertionTarget-001` finished at 13:55:06 UTC before the core implementation. The fixed commit, current source, accepted snapshots, receipts, logs and current proof objects agree for all **14 current modules** (11 mathematical modules plus 3 declaration-free audit modules). Every selected receipt reports actual exit 0 and matching environment/archive/wrapper hashes. `REVIEW.json` records full pins.

| Module | Accepted receipt | Source SHA-256 | Object SHA-256 |
| --- | --- | --- | --- |
| `InsertionTarget` | `InsertionTarget-001.json` | `21ceb0f471571cd7387ad21f973c31f36bf4aa2d2c3d13a6d5ffd4f4d6df59ef` | `4ae0c38dd2970c56e79f804b309fb0d17f94daffcb758b804332a70116c295bd` |
| `InsertionFinal` | `InsertionFinal-001.json` | `c7d5a08b478cccf86e5f676bab22ffe03353ba9bb4d5cc52923d559a3776a262` | `bc56e71b52b739b1c6a4000619534234905f0b2f3670434b6c57bc5660358eb5` |
| `RawInsertionConsumer` | `RawInsertionConsumer-002.json` | `9f7bab538a029f01af12fb0ba1041f28224303e0ec73af1692101c31d40161fe` | `32c7633c6f32e10e18c1fa6dd63c3706862cb319c30a9814df491c827278ba44` |
| `AuditInsertionCP3` | `AuditInsertionCP3-001.json` | `bbe55238c8a97b3fdd017c4eb1d741423bb87974810018ea9b6090d18d92f478` | `8ba4e450dcb3693b3ffc60fdd1b35e0ab2cdac5f7958e5308658ab7891d6b894` |

The final existing official Lean 4.35.0 gate is **ALL81**, including **29 generated/internal and 0 private declarations**, with transitive axioms restricted to `propext`, `Classical.choice`, `Quot.sound` and the recorded safety checks. The three audit modules add zero declarations. This author gate does **not** contain a separate `Meta.isDefEq` theorem-type loop; exact raw use is evidenced by the final typed theorem and the compiled expanded literal consumer. No stronger gate is claimed here.

Accepted current logs contain **11 actual style/deprecation/unused-simp diagnostics**: SourceCore 6, ReplacementGeometry 2, DerivativeCore 3, all other current modules zero. There is no zero-warning claim. All 25 attempt receipts, snapshots and logs are retained in the fixed commit: 14 successes, 11 failures, no watchdog failures. Maximum recorded sampled compiler RSS was 4,435,361,792 bytes under the 5 GiB / 240-second bounds. The initial expanded-consumer telescope failure remains preserved; its corrected `002` receipt is the accepted result.

Selected direct suppliers `FullRoomConsumer` and `RawNativeFittingConsumer` have matching current source/object hashes, frozen copied successful receipt bytes, and the stated first-resolution object paths. Their exact paths/hashes are in `REVIEW.json`. The other supplier closure and the preceding 133-entry fitting manifest were not rehashed or re-reviewed in this bounded review.

## Scope limits

- The map is globally smooth; rank is asserted on the lens. Rank in the negative off-lens interpolation band is not asserted.
- U-containment is the fitting law for the original baseline/rectangle patches. The negative off-lens extension is proved to remain inside the chart source; this packet does not assert that all of it lies inside U.
- The helper gives global equality off compact support; the frozen final laws export the corresponding lens equality.
- Self-pair and cross-pair control, another sheet's avoidance, a new compatible collar/normal section, framing-integer change and excision, correction of an arbitrary integer, Whitney moves, geometric cancellation and DET remain separate obligations.
- Human certification of the entire original Freedman semantics: **NOT_REVIEWED**. Full original theorem: **INCOMPLETE**.

No substantive defect was found in the scoped global insertion statement. This review accepts precisely that statement and its actual original-input consumer.
