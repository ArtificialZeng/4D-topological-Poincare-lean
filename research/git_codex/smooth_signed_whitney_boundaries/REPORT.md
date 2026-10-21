# Smooth signed Whitney boundaries — author completion report

Exact dispatch: `CX-CODEX4-SMOOTH-SIGNED-WHITNEY-BOUNDARIES`, reported task
`e116ca283`. All writes are confined to this new scope. No Git, model dispatch,
push, or other-scope edits were used. The predecessor ALL98 packet's existing
manifest was rechecked: all **130** listed files remain byte-identical.

## Completed mathematical contracts

**CP1, ALL58:** `smoothSignedBoundaryTarget_holds` consumes the original smooth
injective immersions, their finite actual intersection, fixed original
`SheetWhiskers`, supplied signs in `{1,-1}`, and the zero group-ring sum using
C3's actual `actualIntersectionLabel`. DS204's existing pairing theorem produces
the label-preserving, sign-reversing fixed-point-free involution. C3's existing
positive-representative and endpoint-enumeration theorems give exactly one
positively oriented representative per orbit and a bijective endpoint list.
Those combinatorial and label proofs are not repeated here.

The existing ALL98 `smooth_sphere_network` produces the source networks. The
new `LiftedSheetNetwork` retains their actual smooth source curves and the
factorizations of their ambient extensions through the original maps. This is
necessary because the predecessor's selected-pair interface did not expose
those source witnesses. No smooth point pushes, finite-transitivity induction,
stereographic smoothness, or generic label/nullhomotopy argument is re-proved.
The predecessor's abstract endpoint-uniqueness lemma supplies the clean-pair
assembly for these retained networks. All interiors avoid the ENTIRE actual
intersection, with the same original endpoints and sheet membership.

C3's `fill_chosen_actual_arcs` fills precisely that selected family. No second
continuous arc producer is called and no old continuous arcs are declared
smooth. The outputs retain the smooth real extensions, injective derivatives
on the closed unit interval, and exact agreement with the constituent clean
arcs. Every actual Circle map is a closed embedding, all whole Circle ranges
are pairwise disjoint, and the continuous disk has the literal boundary formula

```lean
D p ⟨z.val, sphere_subset_closedBall z.property⟩ = circleMap (A p) z
```

for every original `z : Circle`. No matching, selected arcs, label equality,
disk success, or whole-ambient simple connectivity is a raw input.

**CP2, ALL66:** `transverseSmoothSignedBoundaryTarget_holds` invokes CP1 once
and appends actual corner data while retaining the same matching, smooth
extensions, clean pairs and continuous disks. Its additional geometric input is
`SphereMeetTransverseAt`: complementarity of the two original sheet derivative
ranges, with the second derivative equality-transported into the first actual
tangent fiber, at every original meeting. The ambient model is `𝓡∂ 4`; there
is no global boundaryless assumption or extra local interior-chart premise.

Regularity of each selected extension makes its actual derivative evaluated at
the real tangent vector `1` nonzero. The retained source factorizations and the
chain rule place these velocities in the original sheet tangent ranges.
Mathlib's existing `LinearIndependent.pair_iff'` criterion and the disjointness
part of complementarity give independence. There is no new two-vector
coefficient argument. Both velocities are then equality-transported into
`TangentSpace (𝓡∂ 4) p.val.val` at time zero and into the tangent space at the
original matched intersection at time one. The base-point equality proofs are
part of the output; fibers at different points are never identified arbitrarily.

The raw consumers `actualSmoothSignedBoundaryConsumer` and
`actualTransverseSmoothSignedBoundaryConsumer` expose the selected continuous
arcs, smooth regular extensions, actual source lifts, all original geometry,
exact disk boundaries, full Circle disjointness, and both endpoint velocity
conclusions. They do not merely return the names of output structures.

## Exact DS100 source-interface finding

DS100 `transverse_curve_velocities_independent` and `MeetTransverseAt` are
specialized to the norm-sphere subtype `CellBoundary 3`. C3 and ALL98 use the
metric subtype `SphereTwo`. These sets have a proved equality and a transported
atlas in the reference library, but the two Lean source types are not
definitionally interchangeable. The first target attempt exposed this precise
type mismatch and is preserved.

Before Main, `target-freeze-002.json` recorded the well-typed repair: the SAME
actual tangent-range complementarity formula is stated directly for the
original metric sphere. The proof reuses the equality-certified tangent-fiber
transport used by DS100 and Mathlib's established two-vector criterion. It does
not silently coerce the norm-sphere signature or claim direct application of
DS100's specialized curve theorem. No desired corner-independence premise was
inserted. The successful frozen target bytes remain unchanged.

## Compilation and safety

Official **Lean 4.35.0 Release**, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, compiled all **10 owned modules**
through the source-bound wrapper. All builds were sequential; no watchdog kill
occurred. Every attempt preserves its exact source, environment snapshot,
command, log, exit code and hashes, plus object hashes on successful builds.

- `CP1.json`: actual signed smooth boundary/filling checkpoint, ALL58.
- `CP2.json`: actual transverse-corner checkpoint, ALL66.
- `build/AuditSmoothSignedWhitneyBoundaries-001.json` and `.log`: final gate.
- `verification.json`: receipt, source, object, environment, dependency and
  predecessor-preservation verification.
- `MANIFEST.json` and `MANIFEST.sha256`: delivered-file hashes and manifest SHA.

The final gate checks all **66** owned declarations, including **10 internal
detail/generated declarations**, all constructors/projections/recursors and
**0 private declarations**. Both gate modules have zero declarations. Every
transitive axiom set is contained in `{propext, Classical.choice, Quot.sound}`;
owned axioms, unsafe/partial declarations and `implementedBy` are rejected.

All **four failed attempts** remain: the source-type mismatch in the initial
target, a nested-record indentation error, and two tangent-copy/rewrite
elaboration attempts. Failed elaborations printing `sorryAx` are failure
evidence; the successful final source-bound gate excludes it.

## Honest remaining scope

Both mandatory targets are proved with no temporary Core producer left. The
optional CP3 working-component specialization was not packaged. No manifold
instance on a merely continuous working component is invented; any such
component restriction and ambient smoothness must remain distinct downstream.

The original geometric orientation/sign convention, its relation to the supplied
sign function, actual labelled vanishing, and actual sheet transversality remain
inputs. Assigned plus/minus signs are not a proof of original geometric signs.
The disks are continuous and may be singular or intersect. Independent smooth
constituent arc velocities do not give corner rounding of the whole closed
circle, a smooth/immersed/framed/embedded Whitney disk, a framing extension,
disk disjointness, DET, Whitney moves, geometric 2/3 cancellation, the same-W
product or the original Poincaré theorem. Sheet framing is not disk framing.
