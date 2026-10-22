# Identical manifold-relative analytic target proved

**The assigned full raw target is proved and author-compiled: ALL87 std3/safety PASS.** This packet closes the three preceding analytic open propositions and their full original consumer. It does not claim an actual Whitney collar/disk construction, generic transverse double points, framing, DET, geometric cancellation or Poincare.

Task: CX-CODEX2-MANIFOLD-RELATIVE-COMPLETION, root contract `a943507ec` as reported by the user. Exclusive scope: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/manifold_relative_completion/`. Predecessor host commit `7c2d9c597686c96de1292dd2c044befc277e5e67` is recorded from the task, without Git access. Every predecessor manifest artifact and selected source/object was checked unchanged. No Git, models, push or foreign writes were performed.

## Actual exact theorem and raw consumer

Namespace `Poincare4D.ManifoldRelativeCompletion`:

- `nativeChartTarget_holds` proves the preceding `nativeInteriorChartTarget`.
- `finiteSmoothingTarget_holds` proves the preceding `finiteManifoldSmoothingTarget` from its original raw hypotheses.
- `finiteImmersionTarget_holds` proves the preceding `finiteManifoldImmersionTarget` from its original raw hypotheses.
- `rawTarget_holds` proves the IDENTICAL preceding full `ManifoldRelativeImmersion.manifoldRelativeImmersionTarget`.
- `exact_original_target` has literally that original target as its theorem type. The executed Lean gate checks this exact constant, rejecting any changed contract or added hypotheses.
- `exact_expanded_raw_consumer` exposes all original hypotheses and every conclusion, including compact support, genuine source germs and the actual continuous fixed-outside-U homotopy.

Inputs remain the original continuous δ:ℂ→X into a genuine smooth halfspace4 four-manifold X, compact S,N, open U with N⊆U⊆S, smoothness outside N, native derivative injectivity on S\U, and genuine interior membership of δ(S). The output is a globally smooth d with native derivative injective on S, compact C⊆U, true germ equality d=δ off C, and the actual relative homotopy. No desired map, successful chain, single chart for δ(S), Boundaryless X, framing, or DET is an input.

`ManifoldCompletionTarget-001` passed before any new proof compilation. `source/ManifoldCompletionTarget.lean` was then frozen unchanged. Its `rawTarget` is definitionally the imported original full raw target, not a copied weakened version. `TARGET_FREEZE.json` pins the exact new source, Target001 receipt, and original target source hash.

## CP1: native charts and compact native rank failure

`NativeInteriorCharts` composes the actual existing `DifferentialGeometry.Manifold.interiorChart JFour ∞ x` with a genuine real continuous linear equivalence `EuclideanSpace ℝ (Fin 4) ≃L[ℝ] Ambient`, where Ambient=ℂ×ℂ and the real finranks are four. The original API proves source membership at every genuine interior x. No new general atlas theory or boundarylessness of X is assumed.

`finite_euclidean_chart_cover` and `choose_chart_patches` select actual source balls from the original continuous map, compact core and open modification room. Radius-one open balls cover the core; closed radius-one repair cores, open radius-two modification patches, closed radius-two buffers, open radius-three domains and compact radius-three control sets have the required strict nesting. Each whole control set maps into its actual Euclidean chart source. The finite index may be empty.

`NativeRankCore` proves native rank equivalence with the derivative in a genuine local Euclidean chart. Around each interior immersed point it chooses an actual smooth cutoff/coordinate zero extension, transports rank to that globally smooth Euclidean map, and uses continuity of its Euclidean derivative plus openness of linear injectivity. Genuine coordinate germs transport this condition back nearby. There is no unsupported assertion that the global native derivative is a continuous map between varying fibres.

Consequently the native rank-failure subset of compact S is compact and lies inside U whenever the original map is immersed on S\U and its working image is interior. This is the actual `compact_native_bad_rank` theorem.

## Finite range control and actual local steps

The named collaborator's finite range helper became author-compiled during this run. `provenance/FINITE_RANGE_SUPPLIER.json` pins its actual passing receipts, source snapshots, objects and `FINAL_VERIFICATION.json`. At observation its commit field was null; no helper commit SHA is invented. It was read only and not rebuilt.

`FiniteConstraintReplacements` consumes the actual `FiniteRangeControl.chartPath_preserves_finite_constraints`. At EACH current map it derives a positive common coordinate margin from the compact current buffer and all compact future chart constraints. The new local smoothing and immersion proofs choose their actual perturbations below that margin, preserving all future chart sources, their own inverse-chart range and the genuine interior working image. Range-margin work is not duplicated.

The smoothing step uses actual coordinate zero extension, Euclidean smooth approximation and cutoff blending. It smooths the selected compact core and retains every previously smooth point, without requiring an already smooth support annulus or placing other nonsmooth patches in this chart. The immersion step calls the predecessor's actual `euclidean_repair_preserving_compact`, which consumes the real C1-stability supplier on the OLD compact immersed set. It preserves rank there, including parts outside this chart, rather than assuming a successful rank-preserving map.

## CP2: executed finite smoothing

`finite_family_smoothing` is an actual `Finset.induction_on` construction, not a successful-chain interface. Its state contains the current actual map, all processed smooth cores, retention of every initially smooth point, ALL future chart-source constraints, interior image on S, and the composed compact-support relative homotopy. Every successor invokes the proved local smoothing step and updates that state. The empty-family base is the original map and empty-support constant homotopy.

`finiteSmoothingTarget_holds` internally constructs this family from the original raw N⊆U and original interior image, executes the induction, and proves global smoothness by the selected cover of N plus the retained original smooth complement. The original caller supplies neither the family nor a chain. Source support and the actual homotopy are composed using the sealed predecessor's proven replacement-composition lemmas.

## CP3: executed finite immersion and full Final

For the now smooth map, the actual compact bad-rank core is covered by the chosen open inner source balls. Set W equal to their open union and A0=S\W. A0 is COMPACT and already immersed. The proof does not assert compactness of S∩U.

`finite_family_immersion` actually inducts over the selected family. Its protected compact set at stage J is A0 union the previously repaired compact cores. Each step recomputes the real old-compact C1 estimate and the finite future-chart margin for the current map. The resulting map remains globally smooth, preserves all old rank, gains rank on the next core, and retains all future chart constraints, the interior image, supports and homotopies. A0 together with the repaired cores covers S. Empty families are included.

`rawTarget_holds` first invokes actual finite smoothing. It derives preservation of the original immersed collar from the produced fixed germs outside compact C⊆U, invokes actual finite immersion on that smooth output, then concatenates the real homotopies and compact supports. `exact_original_target` and `exact_expanded_raw_consumer` are actual unconditional consumers of this proof.

`exact_empty_unsmoothed_core` invokes the full raw theorem with N=∅ and arbitrary permitted U, so the rank-repair stage remains meaningful. `actual_empty_family_immersion` genuinely instantiates the finite induction with a concrete Empty-index chart family. Neither proof adds a Nonempty hypothesis.

## Kernel evidence and preserved attempts

Official compiler: Lean 4.35.0 Release, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. All ten selected local modules compile with zero warnings. Every invocation used the bounded official wrapper: 8,000,000 heartbeats, 240 seconds and a 5 GiB RSS watchdog. No build was killed; the largest selected RSS was approximately 3211 MiB.

Final gate: `build/AuditManifoldCompletion-002.json` and `.log`. It enumerates **87** owned declarations by module provenance with exporting disabled, including **29 generated declarations** (no private declaration was present). Every owned declaration rejects axioms, unsafe, partial and implementedBy; recursively collected axioms lie in `{propext, Classical.choice, Quot.sound}`. The gate checks exact original supplier origins, direct actual producer use through both inductions and Final, the literal original target type, and the expanded and empty-family consumers.

Four failed attempts are preserved in full: `NativeRankCore-001` (composition elaboration); `NativeRankCore-002` (ambiguous set/filter simplifier name); `FiniteChartPatches-001` (structure field syntax); `AuditManifoldCompletion-001` (opaque theorem-body inspection API). The first audit had already enumerated all 87 declarations but correctly did not claim final success. The inspection was corrected and Audit002 passed. The earlier successful smoothing attempt with one style warning is also preserved; its selected successor has zero warnings. No target was altered to fix a proof failure.

The environment was extended once with the actual finite-range supplier object path after its passing receipt was available. Both environment snapshots are preserved; no environment/source changed during an invocation. The frozen Target and native-chart receipts bind the initial environment, and subsequent receipts bind the extended environment. Existing dependencies were not rebuilt.

`CHECKPOINT1.json`, `CHECKPOINT2.json`, and `CHECKPOINT3.json` record the actual author-compiled checkpoints. `RECEIPT.json` binds the selected source/snapshot/log/object hashes, final gate and failures. `MANIFEST.json` seals the complete packet. `environment/verify_delivery.py` verifies these, the target freeze, actual dependency receipts/pins, immutable predecessor artifacts and the remaining DAG.

## Honest residual scope

There is **no open analytic leaf within this identical frozen raw target**. `REMAINING_DAG.json` maps every preceding analytic node N1–N7 to an actual compiled producer.

The geometric caller still has to construct the original map and raw support-room/interior/smooth-immersed-collar hypotheses from its actual Whitney geometry, including the whole two-corner collar, faithful source comparison and global extension into the specified source domain. This packet does not produce that geometry or duplicate C3/C4. Native rank two does not imply transverse double points, finite self-pairs, Whitney-section/framing extension, embedded disks, DET, geometric Whitney moves, 2/3 cancellation, a final product or Poincare. Those downstream nodes remain explicitly open in the DAG.
