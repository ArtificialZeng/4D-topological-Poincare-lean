# Independent semantic review: original incoming orientation

**PASS, within the bounded scope below. No material mathematical or semantic defect found.**

Reviewed assembly proof `5128333c1823e1c2b29ce88513a6148baeb85207`, physical factory
`3de23e2358a360e959b841f3b408cb19b62d3911`, and generic native bridge
`5035bb1355741a43b89b86e7beccd7458bdec5ae`. The reviewer authored none of these
proofs or their block/cross-parent/analytic suppliers, started no other model,
and changed only this review directory. Exact source comparisons and inspected
source hashes are recorded in `EVIDENCE.json`.

## Exact original statement and same native structure

`actual_original_incoming_orientation/source/OriginalIncomingOrientationTarget.lean:14–18`
is byte-identical to freeze `02274239d8875ea70cc25bd64c0d732a7831fc45`:

```lean
∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  Nonempty (DifferentialGeometry.ManifoldOrientation JFour
    (ieSet T (T.children 1 w).1) 4)
```

Assembly `source/OriginalIncomingOrientationAssemblyCore.lean:15–20` applies the
generic theorem to **these exact** `ieSet`, `FIndex`, `fSrc`, `fMap`, `ieFamily`,
`lChartedSpace`, and `lIsManifold`. Its helper exposes a physical-positivity
premise. `source/OriginalIncomingOrientationMain.lean:10–13` eliminates that premise
with the proved actual whole-family factory. Thus the final theorem has only
T/hT/w; no orientation, orientability, successful transition, frame, FullLevel
comparison, cover, or simple-connectivity premise is inserted. The unused hT is
harmless: the physical producer proves the stronger assertion for every T/v.

## Every physical chart and overlap

The original definitions were read directly in the effective existing Claude
providers, without editing them. `IncomingAtlas.lean:407–418,461–516,585–618`
defines the exact old-plus-new family, the actual low-spine source restriction,
and its subtype maps. Existing `OutsideSeamAtlas.lean:261–278`,
`LocalArcCrossingAtlas.lean:423–434`, and `SeamAtlas.lean:171–184` identify the
old nested indices. The new factory follows all of them:

| Layer | Exhaustive proof and evidence |
| --- | --- |
| os: old depth-one CP3, every depth-two child's CP3, every child's outside seam | `OutsideSeamPositiveAssembly.lean:13–53` handles all nine ordered kind pairs, distinguishing same and different children. |
| las: os plus every local crossing chart | `LocalArcPositiveAssembly.lean:15–55` handles both mixed directions and all crossing pairs. |
| sa: las plus both junctions of every child | `SeamPositiveAssembly.lean:17–64` handles all mixed directions; `OldJunctionJunctionPositiveCore.lean:13–45` includes different children, not just different junctions of one child. |
| new: root CP3, incoming outside seam, crossing, junction | `IncomingNewPositiveAssembly.lean:20–45` covers all sixteen ordered kind pairs. |
| old/new | `IncomingNewPositiveAssembly.lean:47–82` retains the genuine depth-one child-CP3 intersections with the incoming seam/cross/junction and excludes every other old kind using the actual `OldKind`/`NewKind` separation. |
| literal ie family | `IncomingPositivePhysicalChangesMain.lean:11–33` combines all four old/new ordered pairs, both source restrictions, and the exact `fMap` lifting. |

The supplied `positiveCompatOn` is the same actual-overlap, full-real-fderiv
predicate as `PositivePhysicalChanges` (respective target definitions, lines
12–17 and 21–26). Its smoothness and positivity quantify over the entire actual
overlap, with the actual equal-chart-value equation. It is not merely a sign at
a center or on a selected subcover. Empty cases require a proof that the actual
chart values cannot coincide.

`PositiveCompatibilityCompositionCore.lean:45–53` keeps the same transition
function when restricting sources and proves the required overlap inclusion.
`PhysicalFamilyAssemblyTools.lean:14–23` pulls the same witness back along actual
value equations, with the correct inclusion direction for smoothness and strict
positivity. The final `fVal` lifting uses `congrArg` on equality of the actual
subtype maps; it needs no unjustified converse or inverse. `IncomingAtlas`'s
`nRsrc_sub` is exactly the inclusion used, and empty restricted indices are
already removed by the original `NIndex` definition.

## Physical signs are supplied, including seam depth zero

The new proofs compute the genuine four-dimensional parent and child Jacobians
in `IncomingParentDeterminantCore.lean:15–127` and
`IncomingChildDeterminantCore.lean:22–127`. The child formula retains every
integer twist. The actual source inequalities supply all radial/phase guards.
Inverse signs follow by differentiating actual left-inverse germs on true open
domains (`IncomingSeamInverseCalculusCore.lean:10–21`), with smoothness used only
on the actual inverse image. Invertibility alone is never promoted to positivity.

The incoming and old junction parent proofs use a continuous nonzero determinant
on their actual convex negative halves, plus a proved positive outside-cone seed
(`IncomingJunctionParentCore.lean:23–103`, `OldJunctionParentCore.lean:12–92`).
Seam/junction and cross/junction proofs separately treat negative, zero, and
positive depth in both directions. At depth zero they establish genuine open
translation/identity germs from the exact chart equations, rather than inferring
a full derivative from equality on the seam alone
(`IncomingJunctionSeamPositiveCore.lean:27–125`,
`IncomingJunctionCrossPositiveCore.lean:25–135`; the old proofs use their own
literal depth-two providers).

The CP3 block supplier uses the same `Option Label` maps: actual affine
`plumbSwap` and its inverse have the native signed-swap linear part and real
determinant one (`actual_block_positive_physical_changes/source/BlockSignedSwapDerivativeCore.lean:16–76`,
`BlockPositivePhysicalCore.lean:14–62`). The cross-parent supplier factors the
literal original map into four differentiated stages, whose signs multiply
positively under the primitive inward-strip bounds
(`actual_cross_parent_positive_determinant/source/CrossParentPositiveMain.lean:13–47`).
`CrossParentInversePhysicalCore.lean:35–71` discharges those bounds from each
actual old/incoming crossing source. No successful native orientation is consumed
by this physical chain, and no circular proof dependency was found.

## Full determinant to the original ManifoldOrientation

The prior independent generic review `a7bbac1b18f5b0a304a63fd49a984d23f9e2a2f5`
was consulted, and the semantic bridge was also read directly. In
`LocalFamilyNativePositiveCore.lean:22–83`, chosen indices are definitionally the
preferred charts of the literal `lChartedSpace h`. The actual overlap equation
becomes the exp/ambient/physical/ambient-inverse/log germ. Strict positivity of
the first half-space coordinate is proved before converting `fderivWithin` to
ordinary `fderiv`; there is no unsupported boundary conversion.
`NativeTangentCoordinateCore.lean:16–39` identifies the exact native
`tangentChartEquiv` determinant and correct chart order. Ambient conjugation
preserves the determinant without a sign premise on the ambient equivalence;
exp/log contribute positive factors at the actual evaluation points
(`HalfModelPositiveMain.lean:13–54`).

`LocalFamilyOrientationCore.lean:19–36` uses the proved positive native
determinants and `Orientation.map_eq_iff_det_pos` to construct the **actual**
library orientation section and its locally-constant-in-trivialization law.
The existing DG `Orientation.lean:21–36` definition was inspected. A constant
model orientation is justified by those native transition laws; this does not
assert a global tangent frame or select a different oriented atlas.

## Verification responsibility and limits

This is an independent bounded semantic acceptance of the physical factory and
its application to the frozen original orientation target. The root owns the
complete kernel, transitive closure, and receipt gates; no full-library build or
duplicate all-owned audit was run here. Root proof `5128333c1` records final
Audit001 ALL138/private0/generated17/closure84070/std3/no-unsafe, 73 bound clean
modules, 39 supplier edges, and three exact raw types. Those gate totals are
identified as root evidence, not newly executed reviewer results. The reviewer
independently checked the frozen/fixed mathematical source comparisons.

This does not accept an equality with an old prescribed Whitney frame, oriented
canonical standard-handle identification, DET, infinite Casson/shrinking,
actual marked handle cancellation, SAME-W product, or the original Poincare
theorem. All remain outside this conclusion. Model agreement or report labels
are not used as mathematical evidence; the verdict follows the inspected exact
statements, formulas, domain arguments, and proof composition.
