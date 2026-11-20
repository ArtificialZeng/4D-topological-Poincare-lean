# LEAD-R16-CX-H1-I5 continuation 2 handoff

The exact frozen target is still open. The strongest compiled continuation is
`Poincare4D.H1.Handle.I5X.i5GeometryW_of_disk_approximation_and_smoothPlaneSchoenflies`
in [I5XPlanarSmoothing](source/I5XPlanarSmoothing.lean). Its two hypotheses are
`I5C.TransverseDiskApproximationLeaf U` and `I5X.smoothPlaneSchoenfliesLeaf`.
The canonical seven-hypothesis theorem `i5GeometryW_of_disk_trade_leaves` remains
available with its accepted type. The direct continuation from the canonical
initial-disk supply is `i5GeometryW_of_initial_disks_and_innermost_subdisk`
in [I5XCompactProgram](source/I5XCompactProgram.lean).

## Continuation deliverables

- T1 completed inside the first 15 minutes. [PREMISES.md](PREMISES.md) maps the seven premises to paired sources or NONE and records the shared I3 and I4 inputs, exact reductions, and non-vacuity.
- T2 compiled the split larger rank and the adapter from the paired subdisk selection. `rankCostAtLeastTwo_of_smoothPlaneSchoenflies` reduces the exact premise to the boundary-image conclusion of smooth planar Schoenflies. [I5XPlanarSmoothing-001](build/I5XPlanarSmoothing-001.json).
- T3 proved the two adjunctions, relative triple, and low trace homology without extra hypotheses. [I5XTwoDiskAdjunction-001](build/I5XTwoDiskAdjunction-001.json), [I5XThreeDiskAdjunction-001](build/I5XThreeDiskAdjunction-001.json), [I5XRelativeTriple-001](build/I5XRelativeTriple-001.json), [I5XTraceLowHomology-001](build/I5XTraceLowHomology-001.json).
- T3 proves excision on every trade in the actual compact bands. Both frontier compactness and parity preservation are checked at every result. The larger universal `tradeExcisionTarget U` is open. [I5XCompactExcision-001](build/I5XCompactExcision-001.json), [I5XCompactProgram-001](build/I5XCompactProgram-001.json).
- T3 leaves the embedded disk approximation open. The exact canonical condition includes elementwise retention of transported marks. The whole-program paired adapter needs only the generating family that its rank induction consumes. It uses the original end bands and the actual disk family. [I5XMarkedDisks-001](build/I5XMarkedDisks-001.json), [I5XSeparateDisks-001](build/I5XSeparateDisks-001.json), [I5XPairedProgram-001](build/I5XPairedProgram-001.json).
- The paired pointwise disk-filling subleaf has an incompatible derivative requirement. The standard cylinder counterexample is the compiled theorem `not_smoothEmbeddedDisksLeaf_on_standard_cylinder`. [I5XBoundaryWitness-001](build/I5XBoundaryWitness-001.json), [counterexample details](PREMISES.md).
- T4 audited the exact frozen geometry conclusion and the continuation reductions. `I5XAudit2` also checks all imported lane declarations and the upstream consumer. Official exit 0 with 654 roots and 81,273 closure constants. Only `propext`, `Classical.choice`, and `Quot.sound` occur. [I5XAudit2-003](build/I5XAudit2-003.json).

## Remaining proof inputs

1. `I5C.TransverseDiskApproximationLeaf U` needs global relative smooth general position in the actual 5-dimensional bands. The four-dimensional chart-level packet and finite I3 subfamilies do not supply that exact theorem. `boundary_disk_scalar_regularization` proves the relative Sard calculation on the disk. The remaining transversality lift must preserve the boundary map, closed-disk embedding, and band support. [I5XRelativeScalarSard-001](build/I5XRelativeScalarSard-001.json). The separate paired pointwise filling interface needs circle immersion along the boundary before it can serve this route.
2. `I5X.smoothPlaneSchoenfliesLeaf` is the boundary-image consequence of the library source theorem `DifferentialGeometry.Topology.PlanarJordan.smooth_schoenflies`. The official environment has the smooth classification of compact regular contour components and the topological innermost construction. It lacks the smooth rounding dependency closure. The lead can supply an accepted compiled provider of the exact smooth theorem.

The actual producers are `actual_marked_frontier_input`, `actual_disk_family_of_initial`, `TradeMove.result_nonempty`, `actualDiskAttachment`, and `planar_innermost_topological_disk`. The last gives the literal smooth embedded input to the planar replacement. No original frozen proposition was edited.

---

## Run 1 record

The literal `Poincare4D.H1.Handle.i5GeometryW R` remains open. This scope contains a source-bound Lean reduction and proved leaves for the exact target. The upstream consumer remains `Poincare4D.H1.Handle.H1I2.improveTargets_of_geometry`.

## Evidence

- T1. [CHAIN.md](CHAIN.md) gives exact statements, target fields, sizes, and available library results. [LANE_STATUS.md](LANE_STATUS.md) gives the current lane status. The first draft was recorded in the first 20 minutes.
- T2. [I5XStatements-001](build/I5XStatements-001.json) freezes the first-level leaves. [I5XReduction-001](build/I5XReduction-001.json) proves `i5GeometryW_of_leaves` and `i5Program_of_rankedTrade`, both exit 0. The assembly uses margin 1 and a single upper bound from the finite family of contractions. The adaptive continuation has an exact common natural budget, with zero-site empty-support padding after completion.
- T3. `ambientContractionsTarget_holds` in [I5XEndControl-001](build/I5XEndControl-001.json), `compactFrontierFGTarget_holds` in [I5XFrontierFG-001](build/I5XFrontierFG-001.json), `interiorLoopFamilyTarget_holds` in [I5XInteriorLoops-001](build/I5XInteriorLoops-001.json), and `inv123TradeTarget_holds` in [I5XNoncompact-001](build/I5XNoncompact-001.json) are proved with no further hypotheses beyond the frozen leaf types. Each has official exit 0.
- T3. [I5XRankOne-001](build/I5XRankOne-001.json), [I5XInteriorFill-001](build/I5XInteriorFill-001.json), [I5XDiskAdjunction-001](build/I5XDiskAdjunction-001.json), [I5XTailAdjunction-001](build/I5XTailAdjunction-001.json), and [I5XRelativeH2-001](build/I5XRelativeH2-001.json) give narrower compiled reductions. [I5XClearContours-001](build/I5XClearContours-001.json), [I5XContourRank-002](build/I5XContourRank-002.json), and [I5XBoundaryTransport-001](build/I5XBoundaryTransport-001.json) give all-results contour clearance, strict contour-count decrease, and normal generator transport.
- [I5XAssembly-002](build/I5XAssembly-002.json) proves `i5GeometryW_of_disk_trade_leaves`, exit 0. Its hypotheses are the exact open propositions below.
- [I5XAudit-003](build/I5XAudit-003.json), exit 0, checks the root reductions, core leaves, and the upstream consumer against the exact types. It traverses 358 roots and 62,838 closure constants. The only axioms are `propext`, `Classical.choice`, and `Quot.sound`.

## Exact open propositions for the assembly

| Proposition | Missing supply |
| --- | --- |
| `interiorInitialDiskFamilyTarget U` | Global relative general position from the already controlled interior contractions, including representation of the transported generator classes, disjoint embedded disks, and regular frontier intersections. |
| `rankedTradeCostAtLeastTwoTarget U` | A rank decrease for all results in the nontrivial case. The proof uses singleton sites and geometric isolation of the chosen contour, with protected compact images of the other disks. |
| `twoDiskAdjunctionTarget` | Natural fundamental-group quotient for an embedded closed 2-ball glued along its boundary, including the normal closure kernel at every basepoint and the component clauses. |
| `threeDiskAdjunctionTarget` | Natural π₁ isomorphism for the literal product-norm 3-ball cocore, including component clauses. |
| `relativeTripleVanishingTarget` | Two low-degree implications from the relative homology exact sequence of a triple. |
| `tradeExcisionTarget U` | Relative (H_2) identification after excising the actual trace with the fixed parity side included. |
| `tradeTraceLowHomologyTarget U` | Relative (H_2) for the dual 3-cell on attach and relative (H_1) for the 2-cell on subtract, both with the parity side. |

## Implementation choices

Singleton moves avoid the need for disjoint cocores from a batch result. Every continuation quantifies the actual `HandleResultR2`. The band is fixed before the first step. For a selected isolated contour, the core and nesting fields enforce clearance without choosing a preferred handle result. The normal generator proof uses the actual old and new frontier maps to the same trace, with conjugation tracked by paths.

The lead can use the exact disk and homology interfaces independently of the geometric selector. The two-disk adjunction should use the based van Kampen pushout or full groupoid component reduction. The three-disk adjunction has a connected standard Euclidean cell theorem in the tree and still needs the actual product-norm cocore identification and component adapter. No route decision is required to reuse the compiled leaves.

All writes and builds are in this scope. [PROGRESS.md](PROGRESS.md) records UTC times and exits.

## Highest-risk trial at the time boundary

[I5XRegularGerms-001](build/I5XRegularGerms-001.json) compiled the regularity transfer for untouched points of a marked disk under the actual `Res.neat` function. The larger rank assembly is preserved in [dev/wip](dev/wip). The latest `I5XUncutFamily` probe reached the 240-second limit. `I5XIsolatedContour` consumes that draft and has no official receipt. The exact rank hypothesis in the delivered assembly remains `rankedTradeCostAtLeastTwoTarget U`.

The chosen proof route uses the full `CoreDone` field to delete a selected region and then transfers surviving regularity and transported boundary classes. The remaining geometric selection requires a controlled smooth bounded disk for an innermost planar contour, plus the continued rank assembly recorded in the draft. The separately open initial relative general-position and homology leaves remain in the table above.
