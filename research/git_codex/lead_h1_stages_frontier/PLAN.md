# H1F plan and source diagnosis

The original theorem is INCOMPLETE. All changes stay in this scope.

## Frozen sources
- OriginalRealization: codex/actual_original_countable_morse_decomposition/OriginalCountableMorseDecomposition.lean:22–77.
  R.contractible makes the actual W connected; R.bottom_retracts and R.top_retracts make the continuous retractions onto P and U surjective.
  Therefore connectedness of both side parameter spaces is derivable. R.cap_euclidean separately supplies connectedness of U.
- ProtectedTails: claude-q/lead_h1_exchanges/source/H1Target.lean:105.
  Fields: zero, closed, provenance, neat. BandProvenance.outside identifies a positive tail outside its own band with the original superlevel set.
  A point on a side with f(w) <= level(lo m) is outside both the band and the original tail at src m, hence outside T.tail m.
- sideSet: claude-q/lead_h1_handle_leaf/source/H1HandleTargetR2.lean:50.
  The sides are precisely the ranges of the continuous bottom:P→W and top:U→W maps.
  Both domains are locally connected 4-manifolds by ChartedSpace.locallyPathConnectedSpace.
- MorseInputs (printed in probe H1FNames): level, buffer, lower, upper, cofinal, families, regularity.
  No initial low-point or nonempty initial sublevel field is present. R.original_exhaustion_inside only covers its own potentially empty early compact sets.
  Cofinality gives low points at sufficiently large levels, not at every prescribed positive stage.

## Proof
1. In a connected locally connected space, a component C of a proper closed F meets frontier F.
   If it misses the frontier, every point of C is in interior F; connectedComponentIn_mem_nhds makes C open.
   C is closed as the image of a closed component under the closed subtype inclusion F→Y.
   C is nonempty and clopen, so it equals Y, contradicting properness of F.
2. Apply this in each side domain to the preimage of T.tail m.
   Continuous images of components sit inside the appropriate ambient component, and frontier(preimage X) maps into frontier X.
   No local connectedness of the tail or neatness is needed.
3. Derive connectedness of P and U from R; retain only named side non-containment if no low-point supplier exists.
4. Supply a level-based sufficient criterion using provenance (and a fixed level-0 low-point corollary).
5. Probe each exact source successfully before its official build; then throwing H1FAudit and a 40–70-line REPORT.

## Intended deliverables
H1FTopology, H1FStages, H1FAudit; HANDOFF updated after each module.
No unconditional stagesMeetFrontier_holds claim without a proved low-point/non-containment supplier.

## Continuation 3 (2026-11-16)
Try the unchanged unconditional SideNonContainment target using actual side data.
Found the exact existing bound: BandProvenance.above (H1Band.lean:68), derived from outside.
OriginalMorseData.bottom_form/top_form describe f0+t and f1+(1-t); side values themselves are f0/f1 by R.bottom_baseline/top_baseline.
These fields specify no side-value normalization relative to an initial selected level.
Strengthen lo m ≥ 3*m, giving sufficient fixed side anchors at level 3 (top) and 6 (bottom).
Prove named-field supplier sideNonContainment_of_sideSublevelAnchors and full stages corollary.
Use canonical stage0 to certify necessary top<level4 / bottom<level7, and conditional obstructions.
Also test what cofinality actually supplies: low points uniformly at sufficiently deep stages.
An initial original-exhaustion-meets-both-ends field is an alternative sufficient upstream field.
All previously accepted modules remain unchanged.
