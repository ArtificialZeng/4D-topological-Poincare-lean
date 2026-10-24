# Whole ORIGINAL child disk: finite smooth image cover

Contract integration `1928219cc`, task `CX-RESUME-WHOLE-CHILD-IMAGE-COVER`.
Target freeze commit `5cc4334c5`. Author implementation and official Lean
verification only; independent semantic review/human acceptance are not claimed.

## Exact supplied consumer

Import `WholeChildImageCoverMain`. Namespace
`Poincare4D.ActualWholeChildImageCover`:

- `wholeChildImageCoverTarget_holds : wholeChildImageCoverTarget` has exactly
  the frozen target type, with only original `T`, `hT`, and `w` inputs.
- `wholeChildImageCover_raw` gives its literal quantified conclusion.
- `wholeChildImageCover_range` supplies the exact range-cover form separately.

For the SAME native `lChartedSpace (ieFamily T (parent w))`, finitely many
GLOBALLY `ContMDiff IPlane JFour ∞` maps `e i : ℂ → ieSet T (parent w)` with
compact parameter sets `L i` cover every literal original
`truncC3Map T w (Sum.inl z)`, `z : FiniteKinkCore.SourceDisk (T.kinkCount 2 w)`.
The SAME family has both exact pointwise labels and
`range (fun z => truncC3Map T w (Sum.inl z)) ⊆ ⋃ i, e i '' L i`.
There are no supplied cover, chart, radius, smoothness, or rank hypotheses.

## Actual two-producer assembly

The proof consumes exactly the completed geometric producers:

1. Codex child OUTER COLLAR: proof `fe23e48e9`, handoff `d5e514a3b`, import
   `ChildBoundaryPieceCoverMain`, theorem
   `ActualChildBoundaryPieceCover.childBoundaryPieceCoverTarget_holds`.
   It produces uniform `η>0` and covers `R-η≤‖z‖≤R`, including the whole
   boundary circle and both junctions.
2. Claude child COMPACT INTERIOR: proof `576796998`, import `ChildPieceCover`,
   theorem `ActualChildCompactPieceCover.childCompactPieceCoverTarget_holds`.
   It covers every compact `K⊆ball 0 R`, including kink and port-circle points.

Set `K=closedBall 0 (R-η/2)`. It is compact and lies strictly in `ball 0 R`
because `η>0`. Every original child source point either belongs to this `K`
or satisfies the actual collar inequality. The two finite families are joined
using a finite sum and reindexed by `Fin`. All global smoothness, compactness,
and original pointwise identities are retained. No geometry or library was
rebuilt, and no original parent-track formula was substituted.

## Verification and provenance

Official final receipts: Target001, Core001, Main001, Audit001. Each exits zero
with zero warnings. The exact-source receipts include immutable snapshots,
log/object hashes, the pinned official toolchain and reused LEAN_PATH. The
bounded gate checks every declaration owned by the four modules (including
private/generated declarations), permits only `propext`, `Classical.choice`,
`Quot.sound`, rejects owned axioms/unsafe/partial/implementedBy, and checks the
producer dependency closure for unsafe constants. It checks actual dependency
on BOTH completed geometric producer constants. Both the main producer and
literal raw statement discharge the frozen target; the range theorem is also
in the audited dependency roots. Final counts and hashes are in
`VERIFICATION.json`. No failed builds occurred in this assembly scope.

The predecessor boundary proof, its history, and other existing WIP remain
untouched. All new source and artifacts are in `actual_whole_child_image_cover`.

## Remaining original scope

The ENTIRE original child disk image is now covered, including its boundary.
The original parent cylinder/track and local time-zero/junction coverage remain
root's separate work. This result does not prove a whole original C3 immersion,
full C3 image cover, cap genericity, Whitney/DET, or the global topological
Poincaré theorem. The global theorem remains incomplete.
