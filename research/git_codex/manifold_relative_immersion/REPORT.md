# Manifold-relative immersion: genuine local proof, full raw target open

Task: CX-CODEX2-MANIFOLD-RELATIVE-IMMERSION, dispatch `455c99d59` as reported by the user. Exclusive scope: `research/git_codex/manifold_relative_immersion/`. The preceding mixed packet, reported host commit `902672ebb`, was preserved. No Git, model dispatch, push, integration edit or other-author write was performed.

**Result: CP1 is author-compiled and std3/safety checked. An actual finite native source cover and replacement-composition infrastructure also pass. The finite analytic induction and the full frozen raw target remain OPEN.** There is no full raw Final theorem in this packet.

## Frozen contract and procedural record

`source/ManifoldRelativeTarget.lean` freezes source domain ℂ and the actual target X with `ChartedSpace (EuclideanHalfSpace 4) X`, `IsManifold (𝓡∂ 4) ∞ X`, and T2. The full target retains the original continuous δ, compact S,N, open U, N⊆U⊆S, smoothness outside N, native derivative injectivity on S\U, and genuine interior membership of δ(S). It asks for an actual globally smooth d immersed on S, compact support C⊆U, genuine source germ equality off C and an actual continuous relative homotopy.

The initial Target001 and Target002 attempts failed on notation for `ContinuousMap (unitInterval × ℂ) X`; Target003 passed after notation repairs. The source was then frozen and never edited again. One premature `ChartCoordinateExtension-001` attempt failed importing the unavailable target object, before the successful freeze. This is a procedural deviation, preserved rather than hidden. All substantive proof elaboration attempts followed the passing Target003. `TARGET_FREEZE.json` records the exact source hash, receipt hash and premature failed import attempt.

The full raw target is a definition, not an assumption or proved theorem. There is no global Boundaryless instance/hypothesis for X. The only boundaryless space used for interior transport is the Euclidean coordinate space ℂ×ℂ.

## Proved local analytic work

* `ChartCoordinateExtension`: an actual smooth cutoff supported in δ⁻¹(chart.source) gives the continuous zero extension θ·e∘δ; it is smooth where δ is smooth and has the actual chart germ near the compact buffer. Compactness of the coordinate image gives a positive uniform target-range margin. The native mfderiv/fderiv comparison explicitly uses the tangent-space continuous linear equivalences.
* `CompactImmersionStability.euclidean_repair_preserving_compact`: repairs new compact K and retains an arbitrary old compact immersed A. It calls the actual `RelativeWhitneyImmersion.exists_small_preserving_compact` with OLD A and uses its stability estimate on the same small affine parameters selected by `exists_relative_immersion`. A second smallness bound gives actual uniform C0 control. This is not an assumed stability predicate.
* `ChartRelativePasting`: chart-inverse output is pasted to δ on an open source patch. Actual coordinate-range control is proved before applying the inverse. Genuine germs prove continuity and smoothness at the seam. The continuous homotopy uses straight segments only in the verified chart target. Native injective derivatives transport through the real local diffeomorphism.
* `ChartSupportedReplacement`: both frozen LOCAL targets are proved. Local smoothing reuses `ContinuousWhitneyFilling.exists_smooth_relative_filling`. Local immersion retains an arbitrary old compact native-immersed A, including portions outside the selected chart; inside the compact buffer A∩B is protected by the actual C1 supplier, and outside the support its germs are unchanged.
* `ChartPatchSmoothing.chart_patch_smoothing`: additionally handles a merely continuous map whose OTHER unsmoothed patches need not lie in this chart. It smooths a chosen compact K, retains smoothness at EVERY previously smooth point, and produces a true relative manifold-valued replacement. It approximates the continuous zero extension in Euclidean coordinates, blends with a chosen cutoff, proves range control, then pastes. It does not claim that the support annulus is already smooth where the old map was not.

The local chart and nested-source hypotheses are explicit LOCAL inputs. No desired map, successful approximation, stability certificate or desired homotopy is an input. These local statements do not assume a chart for the whole original working image, but neither do they internally construct the local Euclidean chart from the native halfspace atlas.

## Proved finite-cover and assembly infrastructure

`FiniteNativeChartCover.finite_native_chart_cover` derives a genuine finite source cover from the original continuous δ, compact N, open U containing N, and interior image δ(N). It chooses positive radii and a finite subset of N; the radius-one open balls cover N, and every radius-three closed ball is compact, contained in U, and maps into an actual native chart source AND the genuine manifold interior. `nested_source_balls` supplies strict room K=closedBall(r) ⊆ ball(2r) ⊆ closedBall(2r) ⊆ ball(3r). No Nonempty hypothesis is used, so N=∅ is admitted.

`RelativeReplacementComposition` proves identity replacement with empty support, binary concatenation of actual continuous homotopies and compact supports, enlargement of the allowed modification set, and actual finite-chain composition including zero steps. It does not assume an already constructed chain in a raw analytic Final. `ChartInteriorControl` proves that a verified local chart homotopy preserves genuine interior membership of the working image at every time.

`ManifoldRelativeConsumer` exposes expanded raw LOCAL smoothing/immersion consumers, a native-cover consumer directly from original raw working-image hypotheses, and the actual U=∅ branch of the full raw contract. The empty branch chooses d=δ with empty support and constant homotopy. It is not a proof for arbitrary U.

## Exact remaining analytic DAG

`source/RemainingManifoldTasks.lean` defines three OPEN propositions without axioms or proof claims: `nativeInteriorChartTarget`, `finiteManifoldSmoothingTarget`, and `finiteManifoldImmersionTarget`. `REMAINING_DAG.json` records their dependencies and the missing final assembly.

1. Construct Euclidean partial diffeomorphisms at genuine interior points from the actual halfspace4 atlas, including the explicit real dimension-four identification with ℂ×ℂ. The native source-cover theorem does not perform this conversion.
2. Refine the native source cover into those Euclidean charts and choose quantitative smallness preserving EVERY future chart-domain condition. The current compact range margin protects its own chart only. A compact buffer for one patch does not justify a later chart after earlier perturbations.
3. Execute finite smoothing using `chart_patch_smoothing`, retaining processed smooth cores, all old smooth points and the interior working image. This full raw finite induction is not proved.
4. For the now smooth manifold map, prove the native rank-failure locus in compact S is compact inside U, choose compact repair cores and protected old immersed loci, and execute finite immersion repair using the actual C1-preserving local theorem. Do not assume S∩U is compact.
5. Use the proved finite homotopy/support composition to expose one actual globally smooth d immersed on S from the ORIGINAL raw hypotheses. No full raw consumer is claimed until these constructions are complete.

This analytic gap is separate from C3's whole two-corner collar/source comparison and C4's signed smooth geometry, which were not duplicated. Rank-two differential does not assert transverse double points, finite self-pairs, Whitney-section extension, framing correction, locally flat embedded disks, DET, geometric 2/3 cancellation or full Poincare. All remain separate.

## Compilation and evidence

Official compiler: Lean 4.35.0 Release, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Every local invocation used `environment/build.py`, an 8,000,000 heartbeat bound, a 240-second time bound and a 5 GiB RSS watchdog. No attempt was killed; the largest selected RSS was approximately 3201 MiB. All 12 selected modules have zero warnings.

Final gate: `build/AuditManifoldRelativeImmersion-001.json` and `.log`: **ALL56 std3/safety PASS**. Enumeration is by all owned module origins with exporting disabled, so generated/private declarations are included (8 generated; no private declarations present). Every owned declaration rejects axioms, unsafe, partial and implementedBy, and its recursively collected axioms lie in `{propext, Classical.choice, Quot.sound}`. The gate checks original supplier module origins and direct use of the actual approximation, rank-stability, pasting, homotopy and consumer producers. It explicitly prints that the full raw target remains open.

Nine failed attempts are preserved with source snapshots, full logs and JSON receipts: Target001–002; ChartCoordinateExtension001–005; ChartRelativePasting001; ChartSupportedReplacement001. No failed log was replaced by a later pass.

`provenance/ACTUAL_SUPPLIERS.json` pins the three actual imported existing Euclidean objects, their original sources, and identical integration-source copies. Their preexisting author logs are empty, so no structured source-bound prior receipt is invented. These dependencies were not rebuilt. Local source-bound receipts bind the exact new sources, command/environment/wrapper, logs and output objects; `environment/verify_delivery.py` checks their hashes, preserved failures, target freeze, final gate, dependency pins, checkpoints and immutable manifest.

Handoff: `HANDOFF.md`. Sealed artifact inventory: `MANIFEST.json`. Selected passing builds, all-owned counts and every failure receipt: `RECEIPT.json`. Recheck with `python3 research/git_codex/manifold_relative_immersion/environment/verify_delivery.py`.
