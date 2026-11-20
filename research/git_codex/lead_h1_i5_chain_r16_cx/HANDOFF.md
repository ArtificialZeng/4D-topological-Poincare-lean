# LEAD-R16-CX-H1-I5 handoff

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
