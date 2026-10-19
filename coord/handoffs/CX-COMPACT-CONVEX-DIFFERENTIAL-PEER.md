# CX-COMPACT-CONVEX-DIFFERENTIAL — bounded semantic review

Date: 2026-10-19. Reviewer: Codex `boundary_consumer_packet`, separate from the
author of this assembly. Result: **PASS for the stated compact-convex absolute
comparison and its three literal one-handle carrier instances.** No concrete
semantic defect was found in the inspected chain. This is not acceptance of
the full relative handle theorem, global smoothing, DET or the original
Freedman/Poincare target.

## Frozen evidence and scope

- Proof: `0bbffcd63e164f161fc89c5331168d5b4d71e9db`.
- Author handoff: `0197943d030cd3724f14805641c608cb0c1f3e2f`.
- Actual geometric compression: `55ec5092cb83fe9c1c3d0652e1a2f3ef1161fbaf`.
- DeepSeek DS043 original carrier geometry:
  `8ae24b5298355c25b3bc47bdf5af288df88dc46a`.
- Previously reviewed original disk differential assembly:
  `731d993df7aa91ce76bc14e865d21196ed3f8b74`, with its peer record copied to
  integration in `a15fd588`. Its underlying strict boundary identification is
  `77d2532bf15c4141d594105f271a1fa5dd60c11b`.

Read in full for this review: `CompactConvexPointRLP.lean`,
`ActualCompactConvexDifferential.lean`, `OneHandleDifferential.lean` in
`research/git_codex/compact_convex_differential/`; the actual producer files
`CompactConvexCompression.lean`, `CenteredConvexCompression.lean`,
`CompactConvexBoundary.lean`; DS043 `OneHandleConvex.lean` and its imported
DS042 `OneHandleTraces.lean` at the recorded commit. Checked the relevant
`LashofHandleContract` original carrier definitions, regular/formal source
isomorphisms and `SourceChartDifferential.differential_square` with its
representative-level proof. Read the contracts, README, handoff, verification
manifest, all three final build JSON records and their complete short logs.

Reused the preceding bounded review of the actual regular/formal definitions,
microbundle differential, original point comparison, full-boundary adapters,
relative cylinder, Kan homotopies and `HomotopySquareComparison`. This was not
a fresh audit of every transitive library file. The source-isomorphism
transport retains DS030's already established two-homotopy transport theorem.

Independence disclosure: this reviewer previously supplied three small
boundary-identification helper templates (`yonedaEquiv_face_boundaryMap`,
`boundaryMap_of_faces`, `boundaryMap_reparam_inclusion`) to the coordinator.
The reviewer did not author this compact-convex compression, RLP or terminal
differential assembly. Thus the present check is independent of the assembly,
but is not an independent re-derivation of every transitive helper.

## Semantic checks

### 1. Original compact set and center are preserved

The terminal theorem quantifies the original `K : Set E`, `p : E`, actual
`IsCompact K`, `Convex ℝ K`, `p ∈ K`, and `Module.finrank ℝ E = 4`.
It returns an inverse to the original map
`LashofFormalGermSSet.differential (E := E) E E K` and the two literal
composites' homotopies to identity. No equivalence, inverse, lifting property,
realization or geometric compatibility witness is requested from the caller.

The centered geometric producer uses positive radial scale throughout its
isotopy. Convexity and the chosen center ensure preservation of `K`; compactness
and the actual tube lemma yield a common open neighborhood of the whole `K`
on which all times are defined. It does not require `K` to have nonempty
ambient interior, and does not treat a thin endpoint disk as a four-ball.
Its point-stationary neighborhood is an actual open ambient neighborhood
intersected with the original representative domains.

For general `p`, the translation `T := Homeomorph.addLeft p` and
`K0 := T ⁻¹' K` are intermediate constructions only. The actual regular
`chartIso` and formal `sourceIsoTo` run from original `K` to `K0` and have
proved inverse identities. `differential_square` is proved on representatives
using both actual source neighborhoods and their intersection; no equality of
arbitrarily chosen sources is assumed. DS030 transports the inverse and both
homotopies back to the original `K`. The terminal statement is not about a
replacement carrier.

### 2. All original boundary maps are filled

`exists_positive_boundary_lift` begins with an arbitrary original morphism
`f : boundary (m+1) ⟶ regular E E K`, original `g`, and their actual commuting
square. All coface compatibility comes from `f`; all face restrictions over
the point come from that square. The geometric producer supplies an extension
up to a homotopy on the whole original boundary, stationary over the original
point germ. The exact Yoneda/boundary identifications turn this into the
required simplicial homotopy. The actual relative-cylinder theorem then
corrects it to a strict lift preserving both `f` and `g`.

DS035's previously proved arbitrary-`K`/`p` point-restriction fibration is
installed internally from the dimension-four hypothesis. It is not an
unproved instance supplied by the terminal caller.

The positive-boundary case includes `m = 0`: the two original endpoints
remain prescribed, and the existing `original_boundary_faces_compatible`
handles the empty double-face parameter explicitly. The separate `n = 0`
branch constructs an actual extension of the original point germ and uses
only the empty boundary's unique-map property for its boundary equation.
The extension producer constructs an empty-parameter auxiliary family rather
than presupposing a regular family on `K`; the resulting nonempty parameter
family is the genuine pullback of the given point representative by the
constructed ambient homeomorphism. Consequently the zero-dimensional case
is not a vacuous substitute for the required extension.

The resulting RLP quantifies all generating simplex boundary inclusions,
not merely horns or selected faces. `exists_point_restriction_homotopy_equivalence`
then consumes that proved RLP to give an actual inverse and both homotopies.

### 3. The differential and both homotopies are genuine, with limited scope

Here `differential` is the original topological **tangent microbundle** map
induced by a regular local-homeomorphism family. Its representative evaluates
the same original family at the two physical points in an actual neighborhood
of the diagonal. It is not a Fréchet/smooth derivative, nor does this theorem
construct a smooth atlas.

The centered assembly supplies the actual regular restriction equivalence,
actual formal compact-convex restriction equivalence, actual point differential
equivalence, and the proved differential/restriction square to
`exists_inverse_of_square`. The constructed inverse is the composite through
the original point complexes; the two output homotopies have precisely
`differential K ≫ r` and `r ≫ differential K` as their respective sources.
The unused second formal-restriction homotopy is harmless: the generic square
lemma already proves the stated conclusion from the one it takes, along with
the two regular and point homotopies.

The absolute comparison is for source and target `E`, a finite-dimensional
real inner-product space of dimension four. No unmentioned arbitrary manifold
target, global smoothing or relative boundary condition is inferred. The
`Euclidean4` instances discharge the four-dimensional hypothesis explicitly.

### 4. Literal DS043 carriers are used

The three instances retain the original ambient four-dimensional germ
complexes on:

- `handleCore = {x | |x 0| ≤ 1 ∧ ‖transverse x‖ ≤ 1}`;
- `negativeTrace = {x | x 0 = -1 ∧ ‖transverse x‖ ≤ 1}`;
- `positiveTrace = {x | x 0 = 1 ∧ ‖transverse x‖ ≤ 1}`.

DS043 derives compactness, convexity and the actual centers of these sets.
Its core compactness deliberately reuses the existing `one_core`/
`oneCoordinates` theorem; this is appropriate reuse, not a new independent
compactness result. The transverse convexity argument uses the actual norm
and linear projection. The endpoint compactness arguments use their genuine
closedness inside the original core. DS042 proves their disjoint union is
the original `attaching` set. None of these facts identifies that union with
one of its components, or makes the union convex.

## Verification classification

**Author kernel evidence:** the three frozen source modules have final
`-001` receipts for official Lean 4.35.0, with exit code 0; the complete short
logs contain no warnings. All nine public declarations printed in those
logs have only `propext`, `Classical.choice`, `Quot.sound` as axioms. Exact
commands, source SHA-256 values, dependency commits and inherited object-bank
paths are preserved in the author's records. This is scoped successful
compilation against those recorded dependencies, not a clean rebuild of the
entire project.

**Independent work in this review:** source-level semantic inspection and
cross-checking of the recorded author outputs, as scoped above. No new Lean
compile or all-library axiom/hash census was run: no concrete defect warranted
one. This report is not a claim that a human expert has certified the full
Freedman theorem's semantic correspondence.

## Exact remaining consumer and disposition

The original core and each individual endpoint disk now have their actual
absolute differential equivalences. The original full attaching set still
requires the actual **formal whole-trace assembly**, with the actual
differential compatibility. The corresponding regular whole-trace gluing
is already supplied by `d44dfd73`; it should be consumed rather than repeated.
After the formal assembly and compatibility, use the existing
`GeneralComparison.exists_comparison_of_homotopy_equivalences` with the true
regular/formal restriction maps to establish the full index-one relative
comparison. Do not count the present component theorems as that relative
comparison or silently assume the formal union decomposition.

The author-completed compact-convex chain is suitable for downstream use and
this scoped semantic milestone. Full relative handles, global S2/smoothing,
Casson standardness, DET, proper handle cancellation and final recognition
remain outside its closure. No mathematical sources, existing evidence,
task queue or Git index were modified by this review; this new handoff is
left for the coordinator to commit.
