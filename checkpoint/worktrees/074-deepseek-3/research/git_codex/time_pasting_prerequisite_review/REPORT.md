# Codex internal nonauthor review: PASS, reciprocal review still pending

All three frozen mathematical sources were independently read in full, including every private proof (374 lines). Official Lean 4.35.0 freshly compiled the **actual files in `/Users/zeng/Lean4D-worktrees/codex`**, and all48 target-owned constants passed native transitive-axiom and safety checks. No source was edited and no Git commit was made.

This is a Codex-team internal nonauthor check of geometry_replacement's three targets. The reviewer authored some older regular-family operations; those dependencies retain their separate accepted review. This result is **not Claude's reciprocal review, external human review, or root acceptance**. It is suitable evidence for a scoped submission to Claude, with the exact unchanged source hashes below.

## Exact verified interfaces

For arbitrary independently universe-polymorphic topological spaces P,P′,M,Q:

```lean
RegularFamily.reparam (f : RegularFamily P M Q) (r : C(P′,P)) :
  RegularFamily P′ M Q
RegularFamily.atTime (f : RegularFamily (P × unitInterval) M Q) (t : unitInterval) :
  RegularFamily P M Q
RegularFamily.concatAt (f g : RegularFamily (P × unitInterval) M Q)
  (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1)
  (hjoin : ∀ p x, f.eval ((p,1),x) = g.eval ((p,0),x)) :
  RegularFamily (P × unitInterval) M Q
```

All these declarations are in `LashofHandleContract.RegularFamily`. The compiled `signatures.log` records their full types. No manifold, Hausdorff, compactness, spatial global-injectivity, local invertibility of r, or desired-pasted-regularity assumption is added. “Regular” here is the original definition: `(parameter,x) ↦ (parameter,eval(parameter,x))` is actually a local homeomorphism on the total space.

`concatAt_eval_of_le` and `concatAt_eval_of_ge` hold on the two **closed** time pieces, so both include the seam. Their times are literally t/c and (t−c)/(1−c) there. `concatAt_zero` and `concatAt_one` preserve every point of the whole front/end faces. The cut must be genuinely interior. A consumer with epsilon=1 must return the first family separately, as its existing task contract specifies.

## Proof checks

ParameterBaseChange constructs actual open neighborhoods for the new total map from product rectangles and the old total open map. Equality of new output parameters, followed by old local injectivity, proves new local injectivity. It does not infer regularity from continuity alone or assume r is itself locally invertible.

ClosedCoverLocalHomeomorph uses two closed TARGET pieces covering the target and the exact preimages of those pieces in the source. Relative-open images have relative-closed complements whose closed inclusion yields ambient closed sets; the finite union proves global openness. Local branch neighborhoods are intersected. Two equal outputs belong to one common target piece, hence both source points belong to that branch. This checks the essential cross-piece collision issue and is stronger than an invalid arbitrary closed-source-cover shortcut.

RegularFamilyTimePasting constructs globally continuous clamped time maps. At t=c they are exactly1 and0; the supplied equality on the entire joining face proves continuity. Explicit subtype/product homeomorphisms identify both closed time restrictions with genuine continuous parameter pullbacks. The preceding closed-TARGET-cover theorem then proves total local-homeomorphism regularity at the seam. Pasted regularity and local inverses are outputs of this argument, not hypotheses.

## Mechanical scope and dependencies

Native census: ParameterBaseChange8, ClosedCoverLocalHomeomorph6, RegularFamilyTimePasting34, total48. There are18 noninternal/nonprivate public constants,30 internal names, and24 private names (the latter categories overlap). Native `setExporting false` includes private/generated constants. Only propext, Classical.choice and Quot.sound occur transitively; own axioms, unsafe/partial declarations and implemented_by replacements are rejected. All three complete source logs are empty.

The actual loader and recursive source-header inventory agree on5179 modules:3 freshly compiled targets plus5176 exactly matched read-only accepted source/main-object pairs. The accepted old provenance is `periodic_lift/resume-016/root-acceptance.json`, checked against its exact verification/report/freeze hashes. Old raw research modules selected are only LashofHandleContract, ParameterFibers and RegularFamilyOperations. The exact per-module physical paths and source/object SHA values are in `evidence/accepted-prerequisite-pairs.json`; the final environment is `evidence/environment.json`. No target author/development object is a fallback. No previous proof library was rebuilt or its declarations re-enumerated. Native companion digests retain their prior accepted authentication; selected research companions were rechecked.10450 tracked source/main-object/config/control hashes were unchanged, and all new compiler artifacts were fixed at completion.

The full historical author freeze was checked read-only at the legacy root; the migrated worktree target files match it exactly. Existing absolute legacy paths in the environment are **dependency** paths. New target source commands point to this Codex worktree and new target object paths point only to this review's initially empty prefix.

## Frozen source hashes and consumer boundary

| Module | SHA256 |
|---|---|
| ParameterBaseChange | `022023640ff0e131041285aec0daf0893f317cc1ae50d750aca657b123c4e3df` |
| ClosedCoverLocalHomeomorph | `ef12382e6e340d3d63bdedfc1af37d69746eabea89a0c250402ba332516a07c1` |
| RegularFamilyTimePasting | `dac96287f6bd999e29125e2d543cfcfb037158f5bc06e64a9152974f7e61b7d5` |


This package supplies endpoint slices, arbitrary continuous parameter pullback and arbitrary-interior-cut total-regular time pasting. It does not construct the initial spatial patch, good-position geometry, a general relative handle extension, full Lashof B/S2, or the original Poincare theorem. No semantic blocker was found within its exact stated scope.
