# Infinite nullity / standardness: bounded next-producer diagnosis

**Result: no honest small independent metric producer selected from the inspected chain.** The current junction-atlas work has a real finite consumer, but it does not supply the missing infinite control. Do not dispatch a new abstract shrinking wrapper on the evidence below. This is a source-interface diagnosis, not a new theorem, an audit of Claude's active proof, or a global absence claim.

Observation time: 2026-10-22T15:57:16.321172+00:00. Claude HEAD observed: `63a3f1bbd8013aa43e40bf9fdc5880adfac3267c`. Current atlas bytes were read without changing them; their hashes and mtimes are in `SOURCE_PINS.json`. No compile, object-bank scan, model call, author message, Git/index mutation, or foreign write was performed. Full original Freedman semantic certification: **NOT_REVIEWED**.

## Exact original target and first mismatch

[CandidateTargets.lean](/Users/zeng/Lean4D-worktrees/integration/research/core_casson_target/CandidateTargets.lean:88) defines

```lean
candidate_cassonHandle_standard : Prop :=
  ∀ T : Tree, NoTerminalVertices T → CandidatePairStandard T
```

Its source is the subtype of the **raw** `InfiniteBranchingPlumbingTower.Limit T` obtained by deleting `physicalBoundaryLimit T` and adding back the actual root marking with an **open** normal disk (lines 41–63). Its target is a closed source disk times an open normal disk. The entire attaching region must map onto the standard attaching region; the separately defined pointwise marked version is stronger (lines 65–83). The source already labels this a candidate and retains the geometric zero-framing/model comparison as an obligation.

The current Claude working space is a different literal type: [ThreeStageMeridianTarget.lean](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_meridian/source/ThreeStageMeridianTarget.lean:97) defines

```lean
ThreeStageLowSpineComplement T := ↥(threeStagePrefix T \ lowSpine T)
```

inside the **corrected** `BlockUnion T`. The prefix consists of depths 0, 1 and 2; the low spine includes depths 0 and 1 cores and the actual attaching-cylinder tracks. A native atlas or nullhomotopy there is not yet a theorem about the raw infinite retained pair.

This difference is mathematically visible on nonzero normal parameters. `raw_attachment_on_corrected_mark` in CandidateTargets lines 115–125 says that using the corrected child mark in the existing raw attachment introduces `FiniteCorrectedOuterMark.markingTwist` in the parent attaching parameter. Agreement of the central loop does not remove this full solid-torus twist. A faithful comparison must also identify the appropriate physical-boundary deletion and open root region; these cannot be silently transported by changing a type alias.

## Existing infinite and finite geometry that must not be discarded

There is already a genuine **infinite corrected** quotient theorem, not merely a finite atlas. [InfiniteCorrectedBlockQuotient.lean](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/Freedman/Casson/TreeRealization/InfiniteCorrectedBlockQuotient.lean:77), namespace `Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected`, proves

```lean
homeomorph (T : LevelTree) : BlockUnion T ≃ₜ Complement T
-- Complement T = ((actualRegions T).limitSetᶜ : Set (RootHandle T))
```

`homeomorph_block` gives the actual block formula and `homeomorph_root_outer` (line 88) preserves every point of the full corrected root outer solid torus. This theorem removes the actual cap limit from a compact four-dimensional root handle; it does not itself perform the raw-candidate boundary deletion, remove the marking mismatch, or identify the remaining residual complement with the standard open handle.

[ActualTreeRegions.lean](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/Freedman/Casson/TreeRealization/ActualTreeRegions.lean:99) already constructs arbitrary-tree compact nonempty nested pairwise disjoint regions from actual cap embeddings, with actual traces and layer covers. `InfiniteCorrectedBlockCover.locallyFinite_blocks` (line 119) already gives the locally finite block cover off the residual set. [QuotientEnds.lean](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/Freedman/Casson/TreeRealization/QuotientEnds.lean:91) already supplies branch/end homeomorphism and quotient-region neighborhood control in its nonshrinking decomposition setting. A new abstract compact-escape or quotient-end wrapper would duplicate these results. Older notes saying arbitrary finite cap realization is wholly absent are superseded by these current sources.

The frozen original finite assembly `bdfb2af8d43ce507190618f456ef263b1a3f28fb`, [FullMarkedCoreTarget.lean](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_marked_original_core_assembly/source/FullMarkedCoreTarget.lean:33), really starts with original `R/hr/A/D`. It produces one finite model, one comparison `C`, the exact core-image equality `range(core realization) = B.beta '' complexLens`, and the full old `G.H` outer marking while using normalized `G'` internally. This is useful finite input, with its earlier review reused rather than repeated.

Its `∀ rmax > 0, ∃ r ...` controls normal-thickening radius around the same finite core. It **does not** imply decay of the diameter of the core or of all future block images. Its finite kink count may be zero; it does not automatically produce a nonterminal infinite tree, compatible successive immersed fillings, or controlled reembeddings at every level.

## Current junction task: preserve its genuine finite consumer

The shared [CL-ACTUAL-SEAM-JUNCTION-ATLAS task](/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks/CL-ACTUAL-SEAM-JUNCTION-ATLAS/TASK.md) targets the two missing concatenation junctions and then the unchanged `seamAtlasTarget`: one open working manifold containing the actual parent interior off the spine, all child interiors, and every corrected attached seam point with the full open normal disk and the same marked annulus.

The current [JunctionTarget.lean](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_smooth_atlas/source/JunctionTarget.lean:136) has actual quotient values, half-coordinate maps and inverse/overlap requirements. The old piecewise marking has a real speed mismatch at the junctions; the author is not merely attaching a desired atlas as input. This diagnosis neither claims that active target is now proved nor rechecks it.

After that task, nullhomotopy in the entire three-stage complement must still be retained or pushed into the same working open manifold used by the native immersed-cap theorem. The earlier smooth-atlas task explicitly recognizes this distinction. That is a meaningful **finite** geometric consumer, not an independent infinite-control leaf; it remains outside this packet to avoid overlapping the active atlas/next-cap work.

## Why the current design comparison does not supply four-dimensional control

The source type [ActualSignedCofaceContract.Parameters](/Users/zeng/Lean4D-worktrees/integration/research/git_codex/actual_signed_ramified_design_bridge/ActualSignedCofaceContract.lean:23) is `Real.Angle × closedBall (0 : ℂ) 2`, a three-dimensional solid torus. `DepthActualInputs`, `DepthDesignContract`, and `DepthTubes` supply actual finite-depth framed child patterns, support, nesting/disjointness and the appropriate earlier-boundary retention. Requiring all earlier tube interiors to remain pointwise fixed would force a false strengthening of the pattern equation; the existing contract correctly distinguishes setwise retention from the prescribed boundary values.

[DesignComplement.lean](/Users/zeng/Lean4D-worktrees/integration/research/git_claude/design_complement/DesignComplement.lean:107) proves `designExteriorHomeomorph` by eventual stabilization off the residual sets. Its `rootExteriorHomeomorph` at line 295 is the corresponding comparison in the **root boundary sphere**. These are actual results, but the inspected construction does not give a map on the residual sets or a four-dimensional interior design/controlled reembedding theorem. Nor was a quantitative diameter-contraction estimate found in this named chain. This is a bounded source finding, not a claim that a particular pattern cannot shrink.

In particular, no automatic coercion identifies this 3D complement homeomorphism with a complement map between four-dimensional `RootHandle` or raw-candidate spaces. Doing so would erase the hardest geometric input.

## Exact existing metric consumer and missing producer data

The reusable [ShrinkingEnds.Scheme](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/Freedman/Casson/TreeRealization/ShrinkingEnds.lean:36) has genuine compact, nonempty, nested, disjoint regions, but also the explicit field

```lean
shrinking : ∀ ε > 0, ∃ n, ∀ v,
  ∀ x ∈ region n v, ∀ y ∈ region n v, dist x y < ε
```

[ControlledEndExtension.lean](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/Freedman/Casson/TreeRealization/ControlledEndExtension.lean:96) already proves `ShrinkingEnds.Scheme.extensionHomeomorph`. For metric spaces and two such schemes `S,T` with common parent map, its additional inputs are

```lean
[CompactSpace X]
hstrict : ∀ n i, S.region (n+1) i ⊆ interior (S.region n (parent n i))
d : (S.limitSetᶜ : Set X) ≃ₜ (T.limitSetᶜ : Set Y)
hmatch : ∀ (x : (S.limitSetᶜ : Set X)) n i,
  (d x : Y) ∈ T.region n i ↔ (x : X) ∈ S.region n i
```

It returns `X ≃ₜ Y`, extends `d`, and handles approach to the ends from the complement. Thus a new general extension lemma is unnecessary. The missing task is a **faithful geometric producer** of applicable control and the same-region complement comparison. One must not assume the original nested continua already have singleton fibers or uniform shrinking: the current actual-region construction deliberately does not make that claim, and quotient-end control is a different statement.

The alternative shrinking API also has real hypotheses: `nearHomeomorphism_of_flat_singularValues` in [AlternatingShrinking.lean](/Users/zeng/Lean4D-worktrees/integration/formal435/Poincare4D/AlternatingShrinking.lean:129) needs an actual continuous surjective sphere map, flat cell neighborhoods of its singular values, and nowhere-dense singular values. The existing finite admissible shrinking theorem does not itself construct those data from this Casson model. The inspected chain does not provide the missing actual four-dimensional holes/gaps/decomposition comparison; adding those conclusions as certificate fields would not be a producer.

`NoTerminalVertices` supplies positive child counts at each vertex. It is necessary combinatorial information for the intended infinite model; it is not any of the metric, topology, framing, or retained-boundary inputs above.

## Decision

No new Lean target or task is proposed here. A small proof would be defensible only after choosing a concrete geometric construction whose measurable contraction/flatness/strict-nesting claim can be proved and whose output types match the actual infinite consumer. On the named current evidence, the gap is substantial geometric realization and model compatibility, not a missing elementary metric lemma. Keep the genuine current junction → working-interior nullity → immersed-cap chain progressing, and keep the full raw/corrected marked-pair comparison and four-dimensional controlled standardness obligations visible.

`SPEC.json` records the exact consumer inputs and nonvacuity checks; `SOURCE_PINS.json` binds the selected current sources and the immutable finite target bytes. No claim is made of infinite Casson standardness, prescribed Whitney framing, DET, or full Poincaré completion.
