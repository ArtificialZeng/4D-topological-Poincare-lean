# Exact next consumer and the original-tower gap

Read-only contract check, 2026-10-18. The arbitrary finite marked pair and arbitrary-child replacement are now proved and independently accepted. No new Lean theorem is claimed in this note.

## Three actual diagrams, not interchangeable names

1. **Original raw tower.** `BranchingTower.presentation T (d+1)` is the ordinary adjunction of the raw child outer maps `FiniteKinkMarkedAttachment.childMark (childSign T d)` to `Stage T d` along `frontierInclusion T d ∘ attachingFamily T d`. `BranchingData.frontierPort` uses **`FiniteKinkGeneratorTubes.tube/radius`**, and `FiniteKinkActualChildren.Next` uses the same older tube through `attachMap`. `BranchingModel.modelHomeomorph` already regroups a complete frontier step into the sigma-family of these actual one-parent `Next` quotients, with exact whole-child and whole-parent formulas. That regrouping is available; it is not the missing geometry.
2. **New explicit/corrected filling.** `CoreFramedTubeBridge.CorrectedNext` uses the later literal **`ExplicitFiniteGeneratorTubes.tube/radius`** and the corrected child outer map. `Filled sign` is its zero-kink-child case. The new pair theorem is on this object, not on the original `FiniteKinkActualChildren.Next`.
3. **New capped-child replacement.** `CassonMarkedFamily.Arbitrary.CappedChildrenSource parentSign count childSign` is literally the old generic `FamilySource` whose children are **already filled** child quotients, attached by their corrected outer maps to the later explicit parent tubes. Its actual replacement to `Filled parentSign` fixes the whole parent and every full trace. It is not definitionally a raw `Stage T d`: raw stages have unfilled frontier children.

All torus domains are the actual circle of radius `outerRadius count` times the original **closed** normal disk. The new radius rescaling preserves `circleCoordinate` and every complex normal parameter; the actual chosen parent generator radius is retained. Equal core curves or nullhomotopic generators alone do not compare whole solid tori.

## The twist direction is exact and already exposed

Write `τ_k := FiniteCorrectedOuterMark.markingTwist (childSign k)`. In a raw-child adjunction with parent leg `f_k`, evaluating its child on the corrected mark gives the parent point **`f_k (τ_k a)`**, as proved in `CoreCassonTarget.raw_attachment_on_corrected_mark`.

Conversely the existing `CoreFramedTubeBridge.reparamHomeomorph` is exactly

```lean
CorrectedNext parentSign count childSign ≃ₜ
  FiniteKinkMarkedAttachment.Space childSign
    (fun k => explicitAttachMap parentSign count k ∘ τ_k.symm)
```

(with the continuous-map compositions used in the actual source). It fixes every entire parent and child point. Thus replacing `childMark` by `correctedChildMark` does **not** leave the parent leg unchanged. An identity-on-all-pieces comparison from the original raw `Next` to `CorrectedNext` would force the unproved full equation `oldAttach_k (τ_k a) = explicitAttach_k a`.

A completely available small comparison is `explicitZeroChildComparison`: for zero-kink children `τ=id`, the explicit raw-child filling and `Filled sign` are actually homeomorphic, fixing the entire parent and children. Composing its inverse with the new general `finitePair` immediately gives the stronger all-n parameter-preserving version of the older Fin1 explicit-raw finite-pair statement. This still concerns **explicit** tubes, not `CoreCassonTarget.FilledParent` using the older chosen tubes.

## The older chosen tube has a genuinely weaker published contract

`BoundaryPeriodicTube.tube` chooses `G` from `exists_closedDisk_tube`. That proposition records an actual closed embedding, exact **central** circle, and open embedded restriction on the normal interior; it does **not** record the whole formula `G(z,w)=periodicFamily(z,(Re w,Im w))`. Its proof constructs a particular such restriction via `planeCoordinates`, but proof inspection does not strengthen the theorem's chosen-map specification. `BoundaryProtectedTube` and the original finite tubes inherit this chosen map.

The explicit tube does retain the full formula (`ExplicitProtectedTube.tube_apply`, `ExplicitFiniteGeneratorTubes.coordinateLift_re_im`). Their selected radii are also independent choices. Neither numerical radius equality nor fixed longitude/normal framing of their transition follows from their central-circle equality. In particular, the old API does not rule out a transition normal gauge that winds around the circle. A literal ambient comparison fixing the root torus and prescribed full parameters therefore remains a real geometric obligation; it must not be supplied as a diagram certificate and counted solved.

One can safely construct a smaller **actual open-chart transition** from one tube to the other by compact-core containment and the two proved open embeddings, fixing the central circle. That is executable, but it does not by itself prove the required normal/longitude marking equation or extend the transition to the attached whole child. It should not be mistaken for the missing framed diagram comparison. Strengthening the old choice predicate to retain the literal map would instead be a controlled model revision requiring rebuilding its consumers, not a theorem equating the historical choices.

## Recommended next actual producer: arbitrary-branch cap regions

The next provable target uses the **existing actual `LevelTree` and `Regions` types**, rather than redefining a finite tree to be a ball:

```lean
-- Proposed producer; not claimed implemented in this note.
def actualTreeRegions (T : FiniteBranchingPlumbingTower.LevelTree) :
    CassonDecompositionEnds.Regions (CassonGeometricControl.parent T)
      (CompactHandle (T.kinkCount 0 (rootVertex T)))
```

Every region must be **defined as the range of a literal composed actual cap embedding**, and every `Regions` field then proved. For a parent sign function `σ : Fin m → Bool`, edge `k : Fin m` and next-node kink count `q`, the concrete edge map is

```text
CompactHandle q
  -- base radius Rq→R0, normal unchanged
→ CompactHandle 0
  -- zeroParentCoordinates.symm
→ literal zero-kink child
  -- actual childrenInclusion σ ... at k
→ Filled σ
  -- proved finitePair σ
→ CompactHandle m.
```

The root map is identity. For child `v` at depth `d+1`, the existing `T.children d v = ⟨parent,k⟩` selects this actual edge map; compose it with the parent's already constructed embedding. This gives genuine arbitrary finite branching, not a width-one surrogate. Its whole trace equation is forced by `childReplacement_mark`/`explicitAttachMap_rescale` and actual quotient coherence. Compactness, connectedness, same-level disjointness, nesting, complete layer cover and parent/cap overlap then follow from the actual finite filling maps. No diameter decay or singleton branch-intersection field is added.

For finite-depth windows, use the **literal recursive corrected adjunction**, with zero-kink caps only on the final frontier. The newly proved replacement cancels the last capped layer while fixing the entire preceding host. Iteration should prove a relative marked window comparison and compatible embeddings of every earlier raw block. No window should be defined to be `CompactHandle`; that is a theorem after constructing its quotient. The exact same-prefix equations are essential if these finite embeddings are subsequently sent to the infinite quotient.

This producer directly instantiates the accepted nonshrinking decomposition/branch-component machinery. It is a concrete next geometric output, while honestly remaining a realization of the explicit/corrected model until the original raw diagram is compared.

## Conditions still needed before claiming an original infinite consumer

To transfer a new realization to the existing `Stage/OpenStage/Limit`, one needs actual finite-stage homeomorphisms `e_d` with **both** full attachment-leg equations and `e_(d+1)(step_raw x)=step_explicit(e_d x)`, including the reindexing `T.children`. They must carry the whole next attaching ranges, not merely the core circles, so that the deleted-trace `OpenStage` systems correspond. Compatible inverses and the native final/direct-limit topology then give the whole limit comparison; independently chosen finite ball pairs do not.

One must also transport the literal physical boundary and the original root mark. `CandidateCassonSpace` deletes all physical boundary except the root circle times the **open** normal disk. Preserving the closed normal rim and its norm is necessary to obtain the correct restriction; the entire raw limit is not the Casson pair. Finally Freedman's printed pp.393–395 require zero-framed standard generators and ramified Whitehead/slice certification, and Theorem5.1 additionally requires actual mitosis/reembedding/engulfing. None follows merely from cap-region nesting or an abstract component quotient.

Read sources: `BranchingData`, `BranchingTower`, `BranchingModel`, `InfiniteBranchingTower`, `InfiniteBranchingBoundary`, `FiniteKinkChildrenAttachment`, old/explicit generator and protected-tube definitions, `BoundaryPeriodicDiskRestriction`, `ExplicitCorrectedAttachment`, `ExplicitZeroChildComparison`, both actual-cap sources, `CandidateTargets`, and Freedman §5 printed pp.393–396 (local text lines1535–1675). All frozen Lean sources remained unchanged.
