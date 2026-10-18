# Actual p=2 collar chart and full transverse-disk escape — AUTHOR PASS

The two complete new sources (273 lines) prove real four-dimensional p=2
geometry. They are not a contract containing the desired extension. Namespace
is `LashofTwoHandleGeometry`; Plane is Euclidean2 and Space is Plane×Plane.
`finrank_space` actually proves real dimension4. Side and free coordinates
are both physical Plane vectors, not external embedding-family parameters.
The expanded/core/attaching/collar sets are genuine products of norm balls
and the side sphere. No square is identified with a circle.

| Actual public producer | What is proved |
|---|---|
| `isCompact_core`, `isCompact_attaching`, `attaching_nonempty` | Real closed product disk / sphere×disk compactness and a concrete unit-vector attaching point |
| `identity_handle_data k` | Actual inclusion RegularFamily f/g with a single common physical attaching germ for every k, including0 |
| `collarCoordinates` | Physical collar ≃ side annulus × entire free ball radius2, preserving each actual Plane vector |
| `axisPolar` | Actual side annulus ≃ sphere(0:Plane)1 × Ioo(1/2,2), by restricting native polar coordinates |
| `collarPolar` and its radius/free/inverse/reconstruction lemmas | Whole collar ≃ unit circle × (radial interval × free ball), explicit inverse `(r • direction,free)`, both actual inverse laws and joint continuity |
| `fiberChart` | Entire free open ball radius2 ≃ actual Plane, produced from native `univBall`, not supplied |
| `isCompact_innerDisk` | Entire closed free disk norm≤5/4, including its rim, compact inside the actual free ball |
| `exists_collar_displacement K hK` | Actual total I×collar homeomorphism with all-time whole-side-vector preservation and full closed-disk escape |

The original inclusion data are not vacuous: `attaching_nonempty` uses the
unit basis vector in the side Plane and zero free vector. The entire core is
in expanded and attaching in collar. The actual identity family proves its
front/common-germ equations, rather than just giving empty witness types.
Also outerAttaching⊂collar follows immediately from1<side norm and expanded;
no new source was added merely for that projection.

The polar chart reuses real `homeomorphUnitSphereProd` from native Mathlib
`Analysis/Normed/Module/Ball/RadialEquiv`. Its direction is the actual
normalized side vector, its radius equals the actual side norm, and its
radius-times-direction reconstructs that same vector. The free vector is
unaltered by these charts. `fiberChart` uses the positive-radius
`OpenPartialHomeomorph.univBall` source/target laws. This avoids requiring
one global Euclidean chart of the side circle or replacing it by square sides.

The final displacement takes only an arbitrary compact K in the actual
collar. A radial cutoff is1 at side norm3/4 and0 on both full radial regions
side norm≤11/16 or≥13/16. The accepted generic transferred displacement
uses a real nonzero vector in the two-dimensional free Plane and compactness
to **produce** one positive translation amount. Conjugating its total
forward/inverse maps by the actual physical collar chart constructs q.
The compiled result proves, for all t,x:

- time is preserved;
- the **entire** side Plane vector is preserved;
- q at time0 is identity;
- both full protected radial regions are fixed for all time;
- every actual x with side norm3/4 and free norm≤5/4 has q(1,x) outside K.

Thus all angular points and the complete closed transverse disk, including
the5/4 rim, are covered by one q. No desired chart, isotopy, inverse,
avoidance, output openness or regularity certificate is an input. The
geometric q is deliberately vertical; no original arbitrary mixing
embedding/family is assumed to preserve side coordinates. No compact
support of q is claimed. These are exactly the physical data for the next
p=2 initial-patch/good-position consumer, not its final extension theorem.

Official Lean4.35.0 (commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc) freshly
compiled both whole sources in dependency order into an initially absent
`evidence/objects` prefix. Both source logs are empty. Actual native ownership
with exporting false measures82 declarations:67 in TwoHandleGeometry and15
in TwoHandleCollarDisplacement,38 public. Every owned declaration including
private/generated names passes recursive collectAxioms using only propext,
Classical.choice and Quot.sound. Own axioms, unsafe, partial and implemented_by
are rejected. Exact rows and types are in the native logs/JSON.

The actual audited loader (including native Lean audit APIs) contains6382
modules:2 fresh targets and6380 reused old modules. Every reused main object
hash matches the prior frozen binding bank and remains unchanged after this
run; the two new target loaders select only this empty-prefix output. No
sample/initial-patch/normalized-sample/model-assembly theorem is imported.
One original flat Contract supplies the actual regular-family vocabulary;
its canonical-qualified duplicate is absent. The exact direct source/main
hashes of that Contract, native ball/polar tools and generic vertical2 are
recorded. The generic vertical2 ROOT_ACCEPTED receipt, its32 frozen regular
artifacts, source hashes and actual independent peer objects were checked.
This gate does not rebuild the old library, recensus all its declarations,
or comprehensively rehash old companion objects. It is not6382 fresh sources.

The first development source attempt had ordinary norm/subtype/polar
elaboration issues and is preserved in `development/attempt-01`. The literal
native polar inverse and explicit subtype membership fixed those proofs;
a later closed-disk coercion required an explicit norm inequality. The final
fresh gate needed no source repair, emitted no warnings, and kept mathematical
source hashes fixed. This is author verification pending root's independent
source/fresh review, not a nonauthor or Claude acceptance. No Git, canonical,
shared-contract, old-source or old-cache edit was performed.

The full arbitrary-Q factorization, p=2 collar-region/J patch, good-position
consumer, arbitrary-germ compression, finite parameter assembly and final
p=2 Cubical handle extension remain later work. Full B/S2/Poincare are not
claimed. Exact source hashes are fixed by SOURCE_FREEZE and all new artifacts
by FINAL_FREEZE. The new dependency/object prefix is `evidence/objects`.
