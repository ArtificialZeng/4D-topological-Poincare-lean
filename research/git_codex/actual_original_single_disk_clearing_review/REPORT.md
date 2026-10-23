# Independent bounded review: actual original single-disk regular clearing

**Verdict: PASS for the exact frozen clearing target. Full Freedman/Poincaré remains INCOMPLETE.**

Reviewer: `/root/original_clearing_milestone_review`, independent of the examined mathematical source authors. Review performed on 2026-10-23 UTC. Machine-readable source/receipt bindings are in `EVIDENCE.json`.

This is a semantic review of the actual assembly and its immediately consumed definitions and proofs, using existing successful author compilation. No mathematical source was changed; no full-library recompilation, full historical dependency audit or independent foundational reproduction is claimed.

## Exact result and retained premises

The proved declarations are:

- `Poincare4D.ActualOriginalSingleDiskClearing.nativePreparedClearingTarget_holds`.
- `Poincare4D.ActualOriginalSingleDiskClearing.originalSingleDiskClearingTarget_holds`.
- Their literal expanded consumers `actual_native_prepared_clearing` and `actual_original_single_disk_clearing`.

The final target takes the existing original `X`, normal-product maps `T/S`, normal slices `a/b`, `TubeArcData`, matched edges, whole collar `W`, filling `F`, protection set `N`, `B : ProtectedGenericDisk W.collar F N`, `RichBoundaryGeometry W`, and the original sphere-arc conclusion. Its entire premise telescope, up to the first output existential, is **byte-identical after surrounding whitespace trimming** to the already proved `nativeRoundPreparedPositionTarget` telescope. This review independently compared those source strings.

The result retains the producer's same `Bnew`, same `α`, and `δ := roundDiskMap Bnew.beta α`, and adds a continuous map `g` on the original `CellBoundary 3` into the original `X` such that:

1. `range g` is disjoint from `δ '' ball 0 1`.
2. There is a homotopy relative to **all** original source points mapping to `δ '' sphere 0 1`.
3. Those points are fixed pointwise.
4. `BoundaryAgreement` gives equality of every complete boundary-point fibre and equality germs on the source at every old boundary preimage.
5. `RegularStep` gives one jointly smooth real-time family, immersive and proper at each time, with the actual original map at time 0 and `g` at time 1, compact source support, and all protected points fixed throughout.

`Bnew` is the actual output of the relative preparation theorem; the assertion is **not** that the whole old `B.beta` was never modified. The target retains the explicit equality near the original whole lens frontier and the relative-replacement statement away from it. `RichBoundaryGeometry` and `ProtectedGenericDisk` remain substantial original premises; this assembly does not prove their existence from an arbitrary homotopy four-sphere.

## Interface audit

Paths below are relative to `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/`, unless explicitly marked otherwise.

| # | Interface / question | Verdict | Actual inspected evidence |
|---|---|---|---|
| 1 | Same original premise telescope, no new clearing assumption | PASS | `actual_original_single_disk_clearing/source/OriginalSingleClearingTarget.lean:48`, mechanically compared with `actual_native_round_position_producer/source/NativeRoundPositionTarget.lean`. No `Position`, cleared map, interior work region or metric is a new final premise. |
| 2 | Fixed original source sphere and ambient `X` | PASS | `originalSphereMap` is literally `normalSlice O T a` as a continuous map. `OriginalSingleClearingMain.lean:34` supplies that same map to the clearing core; final `g` has type `C(CellBoundary 3, X)`. |
| 3 | Same producer output `Bnew/α/δ` | PASS | The main proof destructures one `nativeRoundPreparedPositionTarget_holds` witness, proves clearing for that witness and returns it unchanged in the output tuple. No unrelated favourable disk is substituted. |
| 4 | Whole original sphere is interior-valued | PASS | `actual_native_interior_working_region_next_spec/source/OriginalInteriorMaps.lean:18`, `native_normalSlice_interior`: boundaryless normal-product source plus actual diffeomorphism implies native interiority; this is not an added success premise. |
| 5 | Whole closed prepared disk is interior-valued | PASS | `OriginalInteriorMaps.lean:31`, `protected_round_disk_interior`: consumes `Bnew.interior_target`, the actual round-lens homeomorphism and the exact closed-disk formula for `α`. No assertion about all exterior disk parameters is needed. |
| 6 | Real working region; no invented global second countability | PASS | `NativeFiniteWorkingCore.lean:39` selects a finite genuine chart subcover of the compact union of original disk and sphere images. `finite_chart_union_secondCountable` proves countability of this region. The final target has no `SecondCountableTopology X` input. |
| 7 | Real metric, coherent topology and full-space atlas | PASS | Same finite chart union is locally compact, second countable and hence sigma compact; the existing smooth metric theorem supplies the metric. `nativeInteriorAtlas` uses the intrinsic interior with its induced topology; its inclusion is proved a local diffeomorphism. No `JFour.Boundaryless` instance is fabricated. |
| 8 | Auxiliary global disk extension preserves actual closed disk | PASS | `NativeCompactDiskWorkingCore.lean:39`: the region is chosen before saturation; an open preimage gives `R > 1`; the proved smooth saturation fixes a ball of radius `1 + ε`. Thus inclusion composed with `δV` equals the original `δ` on the entire closed disk and as an open germ at each of its points. |
| 9 | No new exceptional values created by saturation | PASS | Same proof uses `saturation_preimage_exceptional`, finite `E ⊆ closedBall 0 1`, and the saturation's exterior inequality. It derives `ContMDiffOn ... δV Eᶜ`; it does not assume it. |
| 10 | Rank and whole closed-disk fibres | PASS | Final clauses of `nativeCompactDiskWorkingTarget_holds`: injective derivative equivalence uses the local-diffeomorphism derivative and explicit tangent-space casts; fibre equivalence uses the actual subtype inclusion. Both run over the full closed disk. |
| 11 | Source smoothness after lifting | PASS | `NativeWorkingMapSmooth.lean:14` uses the actual native composite and the interior atlas diffeomorphism; root Core derives composite smoothness from the original `Position.smooth`. |
| 12 | Actual `Position` transported, not presumed | PASS | `actual_interior_position_transport/source/InteriorPositionMain.lean:22` constructs all fields. Finite-hit sets are equal; immersion and properness descend along an injective local diffeomorphism; the original embedded sphere gives an empty normal multiple-point set. |
| 13 | StartData with unchanged source charts | PASS | `InteriorStartTransport.lean:20` uses `β := f' ∘ d.chart.symm`, returns `d'.chart = d.chart`, and transports centre, whole-source uniqueness, regularity and derivative-range disjointness. |
| 14 | ExitData with literal boundary clock | PASS | `InteriorExitTransport.lean:21` transports the same chart and uses the actual germ along `boundaryCurve q`. Its imaginary-direction transversality is proved by applying the original condition after the target derivative. |
| 15 | Correct disk-clearing domain and four-dimensional requirement | PASS | Root `NativePreparedClearingCore.lean:22` invokes singleton clearing with genuine full model `IFour`, actual finrank 4, constructed metric/coherence and all transferred hypotheses. It never invokes the boundaryless theorem directly on `JFour`. |
| 16 | Unit-indexed specialization is genuine | PASS | `actual_single_disk_regular_clearing/source/SingleDiskClearingMain.lean:13` applies the existing noncompact finite regular-clearing theorem. `singleton_otherDisks` and `singleton_cross` use absence of distinct Unit indices, not absence of self-intersections of the disk. |
| 17 | All original protected points included | PASS | Root Core's `hP'` transports the exact boundary preimage using inclusion injectivity and closed-disk equality. Main applies the core with `P` equal to the full original sphere preimage of the prepared disk boundary, not a selected subset. |
| 18 | Clearing returns to original target | PASS | `actual_interior_clearing_pushforward/source/ClearingPushforwardMain.lean:35` uses `e ∘ gV`; the initial composite is equated pointwise with the original map. Disjointness transfers by injectivity and original closed-disk equality. |
| 19 | All-time properness has a valid reason | PASS | `ClearingPushforwardCore.lean:23`: each composite is continuous from the compact original source into Hausdorff `X`, hence proper. The proof does not assume that the open inclusion is proper. The same time family and compact source support are retained. |
| 20 | Full boundary fibres and source germs survive pushforward | PASS | `ClearingPushforwardCore.lean:88`: image equality identifies original disk boundaries, injectivity gives the whole-fibre iff, and applying `e` preserves the source equality germ. This is more than setwise image equality. |
| 21 | Frozen target, raw consumer and terminal audit match | PASS | Five current source files equal their successful recorded snapshots; frozen target SHA is unchanged. Gate compares both main types to their frozen target and to expanded raw consumer types. |
| 22 | Standard axioms and owned declaration safety | PASS | `AuditOriginalSingleClearing-001.log`: ALL 13, PRIVATE 0, GENERATED 5; allowed transitive axioms are exactly within `propext`, `Classical.choice`, `Quot.sound`. Gate rejects owned axioms, unsafe, partial and implementedBy declarations. Both terminal `#print axioms` outputs show std3 only. |
| 23 | Embedded output sphere or embedded Whitney disk | MISSING | Neither is in the result. `RegularStep` requires immersion at every time, not injectivity. The prepared disk retains possible isolated transverse double points. |
| 24 | Preserved global sphere-pair intersections / geometric duality | MISSING | Only first-sphere versus prepared-disk interior disjointness is proved. There is no conclusion preserving all intersections with the second original sphere, or supplying algebraic/geometric dual spheres. |
| 25 | Ambient isotopy / framed Whitney move / DET / Casson standardness / actual handle cancellation | MISSING | These are not consequences delivered by this target. No such claim is accepted by this review. |

## Definition-level checks

The consumed `Position`, `StartData`, `ExitData` and `RegularStep` definitions were read from the actual baseline file:

`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/manifold_arc_realization/ManifoldDiskPosition.lean`.

`BoundaryAgreement` was read from `ManifoldFiniteFamilyDiskClearing.lean:31` in the same directory. It quantifies every boundary value and every source point, then separately requires source-neighborhood equality at old boundary preimages. This does not assert a common boundary neighbourhood fixed uniformly for every real time; the target only promises pointwise protection throughout time and endpoint germs.

`RegularStep` gives properness of each time slice. The review does not reinterpret it as properness of the map on all of `ℝ × N` (the time axis is noncompact).

`RichBoundaryGeometry` and `ProtectedGenericDisk` were read from `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/same_rich_collar_generic_disk/source/SameRichTarget.lean:43` and `:68`. Their definitions retain actual tangent-line conditions, nonzero upper normal class, smooth immersed disk with finite transverse doubles, and boundary protection. They contain no ready-made final clearing, embedded disk or DET certificate. Their production from earlier geometric data is outside this review.

The older noncompact finite-clearing theorem was read at its exact signature and finite-chain assembly (`NoncompactFiniteRegularClearing.lean:28`), with the first actual-decreasing-step proof in `NoncompactFiniteFamilyDiskClearing.lean`. Its entire historical geometric implementation was not re-audited here.

## Compilation evidence reused

All of these actual author receipts have exit 0, current source matching the recorded before/after hash and exact source snapshot, and zero warnings:

- `build/OriginalSingleClearingTarget-003.json`.
- `build/NativePreparedClearingCore-002.json`.
- `build/OriginalSingleClearingMain-002.json`.
- `build/OriginalSingleClearingRaw-001.json`.
- `build/AuditOriginalSingleClearing-001.json`.

The commands use the pinned official Lean 4.35.0 executable, `-DautoImplicit=false`, finite heartbeat protection and ordinary `.olean` output. No trust-level bypass is present. Earlier failed receipts remain historical failures and were not counted as accepted proofs.

The reviewed producer/dependency commits are recorded fully in `EVIDENCE.json`: native Position `2bc872667`, finite interior work region `6e0b9a397`, Position transport `57c43c8ac`, singleton clearing `5fc3ca158`, pushforward `2984c6cc6`. Their existing successful owned-audit logs were inspected. That is not a fresh rebuild of the entire dependency closure.

## Acceptance boundary

No defect was found in this bounded assembly review. Accept the **same-original-geometry, boundary-preserving single-disk regular clearing** result under its unchanged original premises. Do not count it as embedded Whitney/DET, an unchanged entire old disk, preservation of the full pair of spheres, arbitrary Casson standardness, or completion of the original topological Poincaré theorem.

No Git staging or commit was performed during review. Root may seal this report with its exact evidence after mathematical source freeze; any change to the reviewed mathematical bytes requires reconsidering the affected checks.

## Candidate seal

After the source-bound review, root sealed the examined proof as `8a08e78afe6a98e14f65c0870abd397640debc08` (handoff `b8c121cec`) and explicitly authorized a separate review commit containing only this `REPORT.md` and `EVIDENCE.json`. No mathematical source was modified.
