# Continuation 8 handoff

## The half bridge

`HalfToInteriorBridgeLeaf R` is false for linked states. A bottom
attachment along the selected flat arc in a one-contour state can leave
an old bottom relative obstruction and create a new top obstruction.
Any linked intermediate state then needs at least two contours.
`half_bridge_conflicts_with_opposite_side_obstruction` has official
exit 0 in `I3UHalfBridgeObstruction-001`. It uses every possible handle
result and the exact prescribed flat arc. The premise data are
constructed geometrically in [HALF_BRIDGE_TRUTH.md](HALF_BRIDGE_TRUTH.md).
A complete Lean term for the coordinate model remains outstanding.

## Canonical scheduler

`i3GeometryW_of_linked_leaves` has official exit 0 in
`I3ULinkedLeaves-001`. The scheduler threads the link from the actual
initial state through the proved interior update and any direct half
update. It consumes the existing `LinkedHalfCutUpdateLeaf R`, whose
strict decrease is measured after the pair. The half bridge's
intermediate bound cannot serve as its proof.

The three open leaves and ownership are in
[LEAVES_I3_LINKED.md](LEAVES_I3_LINKED.md). Boundary extension keeps
its original type. A proof of the unlinked encounter leaf can be
reused through `linked_boundary_encounter_of_unlinked`. Lean checks
that changing presentation paths while fixing the reads and upper
parametrizations leaves every hypothesis and the conclusion of the
unlinked selection assertion unchanged. The unrelated-mark examples
supply their own geometric cut, so they do not refute selection.

## Initial state

`anchoredBatchLinkedState` uses the exact actual batch geometry.
`original_singleton_produces_initial_linked_state` goes from the
original disks to the state with the same one-mark presentation and
`MarkedReads`, using the actual collar and disk general-position
providers. The code also gives the full family construction from the
boundary extension premise. See `I3UActualLinkedInitial-001`, exit 0.

## Audit

`I3UAudit8-001` finished with official exit 0 at 04:11:36 UTC. It checked
exact types and walked 344 proof roots and 78,298 constants from 48
owned imported modules. It reached the I3 disk general-position
theorem, the staged smooth Schoenflies theorem, the obstruction, and
the linked scheduler. The closure axioms were `Quot.sound`,
`Classical.choice`, and `propext`. Each of the 49 current source
modules, including the audit, matches a successful official receipt
in the same environment.

## Lead decision

Use the direct two-move half leaf as the remaining half premise.
The linked presentation is already threaded through the other
branches. Completion estimate for this brief is 90%.

---

# Continuation 7 archive

## The frozen interfaces

The frozen `I3C.InteriorCutUpdateLeaf R` and `I3C.HalfCutUpdateLeaf R`
are false for arbitrary `ExchangeState`. The shared state has no
comparison between a disk's lower edge and the presentation mark it is
indexed by. The retained-disk implication imposes no restriction on a
state with any disk outside the tail.

Put an essential meridian outside the compact band and give the state
unrelated disk reads with exactly one contour. The interior and half cuts
both have actual sites and handle results. A strict decrease from one
would force all side-to-side paths to have side representatives, while
the original meridian still has nonzero winding. The full geometric
construction and the distinction between the Lean obstruction theorem
and the coordinate counter-instances are in [CUT_TRUTH.md](CUT_TRUTH.md).
The original frozen source was preserved.

## Linked interface

`DiskMarkComparison` gives an in-tail homotopy from a whiskered mark to
the literal lower edge. Both whiskers lie on the mark's physical side.
The actual anchored embedded batch supplies this comparison. The next
state keeps it, so the scheduler can use it again.

- [I3UMarkComparison.lean](source/I3UMarkComparison.lean) proves the comparison on the actual embedded batch.
- [I3URetainedMarkedRead.lean](source/I3URetainedMarkedRead.lean) reads the disk square to get the physical-side relation after retention.
- [I3ULinkedInitial.lean](source/I3ULinkedInitial.lean) connects the existing actual initial producer and the exact cut request to the amended state.
- [I3ULinkedRouting.lean](source/I3ULinkedRouting.lean) uses the existing scheduler with linked states and the same move programs.

## Interior

The exact signed exchange can avoid the physical sides, all observed
disk boundaries, and every surviving frontier point in the reads.
The selected contour is deleted as one whole connected component.
A disk's intersection with the tail can disconnect without affecting
this count. The regular defining functions have the same tangent kernel
at surviving crossings, including a crossing on a physical side. Thus
all disk reads and boundary markings survive.

The marked presentation can be rebuilt from the literal lower edges.
For attachment, the old tail maps onto the new based path classes by
the two-disk adjunction. For subtraction, the new tail has the same based
path classes as the old tail by the three-disk cocore adjunction. In both
modes the side slices are identical and the lower edges remain in the
tail. The new presentation can therefore use those same lower edges.

- [I3UInteriorIsolation.lean](source/I3UInteriorIsolation.lean) locates the exact signed site and support.
- [I3UInteriorCount.lean](source/I3UInteriorCount.lean) proves the literal preimage calculation and strict finite count drop.
- [I3UInteriorRepack.lean](source/I3UInteriorRepack.lean) rebuilds every disk and boundary mark once the new presentation is supplied.
- [I3UInteriorPi1.lean](source/I3UInteriorPi1.lean) proves the two statements for the entire tails.
- [I3UInteriorRebase.lean](source/I3UInteriorRebase.lean) contains the linked interior closure.

## Half move

The exact flat-arc support can miss every other disk and the entire
lower edge of the selected disk. For each result, every untouched disk has
the identical frontier preimage and all its crossings remain regular.
The selected lower edge remains strictly in the new tail. The support
can also preserve any specified compact subarc of the old curved edge
away from its tips. This supplies a literal frontier arc for the
remaining geometric bridge. An injection from the changed disk's new
contours into its old contours suffices for the family's finite
nonincreasing count. See
[half_patch_contours_finite_and_le](source/I3UHalfCount.lean#L60).

The remaining statement is `I3U.HalfToInteriorBridgeLeaf R`, with the
exact quantifiers frozen in [I3UHalfUpdate.lean](source/I3UHalfUpdate.lean).
For a linked exchange state and a chosen boundary cut, choose a half
exchange at the literal flat arc with the stated support disjointness.
For **each** result with `InvUpTo 2`, construct a linked intermediate
state of at most the old contour count and an actual strictly interior
cut and request with the **same mode**. The compiled composition applies
the linked interior update to that intermediate state. An unchanged
read need not remain a regular read where it crosses the half support.
The missing proof must supply the new affected read and its rebased
marked presentation there.

## Non-vacuity

The actual anchored batch supplies the linked marking and the exact
request when an isolated contour is selected. The linked initial
producer uses the actual disk-general-position theorem and the same
collar and finiteness premises as the original route.

The cylinder proofs exercise the precise interior disk, verify that
its read has exactly one contour, and produce a genuine result. They
also construct a nonconstant bottom half arc and a genuine result for
its exact half-handle site. The cylinder checks package the geometric
cut and moves. A full marked `ExchangeState` on that cylinder remains
unbundled.

| Proof group | Non-vacuity evidence |
| --- | --- |
| Actual band and original counter-instances | `actual_band_meets_faces_and_omits_far_top` gives the required location data. The full meridian constructions are geometric. The Lean refutations take the explicit one-contour state and loop obstruction as inputs. |
| Interior location, regularity, count, and tail topology | The cylinder has a literal one-contour disk, an exact site, and a genuine result exercised by the full-tail topology proof. Regularity and state reassembly apply to the actual anchored producer once it supplies a linked state and an isolated cut. |
| Half support and surviving reads | NON-VACUOUS for the exact flat arc and handle result on the cylinder. The half-support lemmas use a full `BoundaryCut` and are exercised by the geometric half example. Its complete marked state remains unbundled in Lean. |
| Linked initial state, interior update, and I3 routing | The actual embedded-batch producer supplies the comparison. Full routing is conditional on its three upstream premises and the open half bridge. |

## Environment and audit

The scope uses the lead-created single environment based on accepted
I5 `r6/environment/environment.json`, with the I3 objects added read-only.
Every official receipt is in `build/` and identifies that environment.
The source-side policy scan and the throwing kernel closure audit inspect
all owned declarations. See [PROGRESS.md](PROGRESS.md) for receipt exit
codes and timing.

`I3UAudit-002` finished with official exit 0 at 03:24:48 UTC.
It checked the exact types, 234 proof roots from 35 imported owned
modules, and 73,329 constants. Its only closure axioms were
`Quot.sound`, `Classical.choice`, and `propext`. The walk passed
through the I3 disk general-position theorem and the staged smooth
Schoenflies theorem. The receipt check matched all 36 current source
files, including the audit, to successful builds in the same environment.

The linked interior update is closed. The revised I3 reduction still
takes the three upstream leaves and the single cut-update premise
`HalfToInteriorBridgeLeaf R`. The lead decision is whether to adopt the
linked state in I3's canonical reduction. Completion estimate for this
brief is 80%.
