# Actual full-plumbing child attachment

Frozen source: `formal435/Poincare4D/ActualPlumbingAttachment.lean`.

SHA-256: `390ea4eba3f42c21022f0e8d7ef3f71d21d7f46ecd31356968370396d3b6ec8f`.
171 lines; 21 public declarations, including two explicitly named instances.

## Concrete space and genuine compact separation

For independent Boolean parent and child signs, the actual new space is

```
Next parent child =
  AdjunctionSpace (GlobalSelfPlumbing.outerMark child)
    (BoundaryTubeMarking.attachMap parent).
```

The attaching region is the actual child's radius-three complex sphere
times its radius-r normal disk. Its map to the parent is the actually
constructed protected boundary tube marking, including the whole normal
disk and the exact normalized central circle. No embedding, tube, core,
or generator property is supplied as a new hypothesis or structure field.

Both actual spaces are compact Hausdorff and both attaching maps are
proved closed embeddings. The existing actual adjunction separation
theorem therefore gives a Hausdorff quotient. Compactness follows from
the continuous surjective quotient of the compact sum of the two actual
spaces. The explicit named instances are `instT2SpaceNext` and
`instCompactSpaceNext` in namespace `Poincare4D.ActualPlumbingAttachment`.

`childInclusion` and `parentInclusion` are the actual continuous quotient
inclusions; both are proved closed embeddings. `attaching_coherence` is
the actual quotient identification for every point of the full solid
torus, not just its central circle.

## Retained actual outer marking

`retainedOuterMark` is the old parent's actual outer marking followed by
the actual parent inclusion. It remains closedly embedded. Its entire
range is disjoint from the entire included child: an actual mixed
adjunction collision would identify an attaching-map point with an old
outer-mark point, which the actually constructed protected marking has
already proved impossible.

This is a genuine retained marked subset. No unproved collar or manifold
property of the newly attached quotient is inserted as an extra field.

## Actual disk filling and exact central parameter

`childCoreFilling` is precisely the frozen
`GlobalPlumbingFilling.attachedCoreFilling`: the actual child's global
singular core disk followed by the actual child quotient inclusion. Its
value formula identifies that actual composite pointwise.

`childCoreFilling_boundary` proves that on the actual closed-cell boundary
it equals

```
parentInclusion parent child
  (BoundaryPeriodicGenerator.spaceCircle parent
    (BoundaryTubeMarking.boundaryCircleHomeomorph s)).
```

The boundary-circle homeomorphism is the actual normalization previously
proved to equal the radius-three boundary parametrization followed by the
actual sphere-to-quotient-circle coordinate. Thus this statement uses the
exact attaching circle parameter, rather than assuming a boundary
generator or replacing it by a homotopic loop.

The frozen actual child-core filling module already supplies its explicit
radial disk nullhomotopy. `attachedBoundary_eq_parentCoreCircle` identifies
its actual boundary map with the included parent circle precomposed with
the actual boundary-circle homeomorphism. Composing with the genuine
inverse homeomorphism and using its exact inverse identity proves
`parentCoreCircle_nullhomotopic`.

## Whole-parent nullhomotopy, without a finite-stage SC claim

The actual parent periodic central circle has already been proved to be
the exact forward map of a homotopy equivalence with the whole actual
compact parent plumbing space. Applying its actual nullhomotopy consumer
to the actual parent inclusion proves

```
parentInclusion_nullhomotopic (parent child : Bool) :
  (parentInclusion parent child).Nullhomotopic.
```

No generation or nullity input is used: generation comes from the proved
actual homotopy equivalence, and nullity comes from the actual child core
disk and quotient relation. `parentInclusion_kills_fundamentalGroup`
derives that the induced map kills every actual parent fundamental-group
class, at every parent base point.

This does not assert that the next space is simply connected. The
included child may carry its new kink generator; only the actual parent
inclusion is proved nullhomotopic.

## Verification

- `lake build Poincare4D.ActualPlumbingAttachment`: exit 0, 3464 jobs,
  no warnings (`build.log`).
- Fresh direct source elaboration with Lean 4.35.0-rc3: exit 0, empty
  `direct-source.log`.
- All 21 public declarations, including both named instances, queried by
  `#print axioms`: exit 0; only `propext`, `Classical.choice`, and
  `Quot.sound` (`AxiomAudit.lean`, `axioms.log`, `declarations.json`).
- Frozen new source and five actual marking/filling/generator dependencies
  have unchanged before/after hashes.
- No previously frozen Lean module, aggregate, or aggregate audit was
  edited by this development.

## Remaining scope

The construction is an actual compact Hausdorff attachment of the full
two plumbing spaces, retaining an actual outer mark and killing the whole
included parent by an actual core filling. It does not prove that this
new quotient is a four-manifold with the required attaching collar,
identify a prescribed zero framing, classify a handle pair, or identify
an infinite Casson-handle limit with Euclidean four-space. Those results
are not hidden in any definition or assumption of this module.
