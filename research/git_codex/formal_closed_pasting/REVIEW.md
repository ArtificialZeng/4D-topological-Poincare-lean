# Bounded semantic review of root's formal pasting / whole-horn primitives

Verdict: no mathematical defect found in the four requested source changes.
This is a source-level review with inspection of existing execution receipts;
no independent recompilation, all-library audit, or project-wide acceptance is claimed.

Reviewed exact current sources against recorded successful source hashes:

- `stable435/formal/Poincare4D/Freedman/Smoothing/Microbundle/HornRepresentativeExtension.lean`:
  `80025716e55a33a3366cd7c7018562efff66a757d8a5d58b057504cff68e5900`.
- `ClosedRepresentativePasting.lean`:
  `9eb9f5c659b361de5a89c57328058606e415b0396b0e2afdb209e1f74af7c716`.
- `../formal_kan/EmptyParameterFormalGerm.lean`:
  `8c27815472342b8e087737361333ccc73f4ef1c236a9b2b5ef565b59c0153f13`.
- `../formal_kan/FormalWholeHorn.lean`:
  `0642ff5dc52bafd68b80dfce4028f55830e9a8a8a5fcb58cc3c29eb78752dc32`.

The existing `build/run-002`, `003`, `004`, `006` receipts record official
Lean 4.35 exit 0 for these sources respectively; current source hashes match.
The inspected terminal outputs for finite gluing, empty-parameter equality,
whole-horn extension and face compatibility list only `propext`,
`Classical.choice`, `Quot.sound`. These are the author's execution results.

## Closed-restriction wrappers and finite gluing

The canonical source retains the entire original reference file as an exact
byte prefix. Its appended public definitions/theorem directly expose the old
proved restriction point, total-space homeomorphism, base retargeting and
closed-piece values. No original private implementation is replaced.

`glue_finite_closed_representatives` obtains the global base from actual section
values on the overlaps, using the target projection to recover base equality.
The base is pasted by the finite closed cover. Each true restricted BMR is
retargeted to that same pasted base, without changing its source or values.
The original `exists_pasting` then supplies the genuine open-section source,
continuous map, projection equation and fibre injectivity. The final common
section-neighborhood restriction is essential and is present: for every closed
piece met by a source point, the result proves both membership in that input
representative's source and equality of values. It does not merely paste base
maps or return a map with unproved fibre behavior. Overlap compatibility remains
an explicit generic input and is not confused with an automatically true fact.

## Empty parameter and whole horn

`formalGerm_eq_of_isEmpty_parameter` intersects the two real spatial domains,
which still contains X. Its total space is empty because its parameter is empty;
thus the whole-section/source condition is vacuous for the correct reason. It
does not assume X empty, change its topology, or assert equality for nonempty P.

`exists_extension_of_formal_horn_germ` consumes the existing genuine coordinate
horn retraction, precomposes the original formal germ, and proves exact pullback
equality using `r ∘ hornInclusion = id`. Arbitrary continuous parameter pullback
is valid here; no embedding or new filler premise is introduced. The inspected
retraction fixes every point of the actual horn, not just its vertices or a face.

`compatible_formal_face_germs` uses actual empty double-face parameters for n=0.
For positive dimension it converts the literal categorical compatible-face
equation through Yoneda and the existing face maps. No extra overlap equation,
Kan property, or desired formal extension is a hypothesis.

## Review boundary

The reviewer is not the author of these root changes, but authored earlier
`FormalReparam` and other consumed coordinate interfaces, and the separately
delivered formal face assembler. Those prior proofs and that assembler are not
independently accepted by this review. This scope establishes no formal Kan or
restriction-fibration terminal by itself, no differential equivalence, and no
relative realization or full original theorem.

## Milestone extension: actual formal Kan and restriction fibration

The four additional root-authored sources in `../formal_kan/` were read in
full, with the literal `FormalGermSSet.restriction` and the directly consumed
`FormalHornRestriction.exists_horn_extension` signatures checked. No semantic
defect was found. Source SHA-256 values at review:

- `FormalParameterDescent.lean` (77 lines):
  `f5c975fa8897e7e7e0703fe3358b244e0f99f296061ebcf10fcce3b70bfb7469`.
- `FormalHornExt.lean` (38 lines):
  `2d59e7319e8eb0edaf13997d3163af65b8c178648b18e66f533f3f6ce01b36a3`.
- `FormalGermKan.lean` (57 lines):
  `217346e52be077a0f88b81e9a385fa61e4434fbc4caedc53e158b41d93f0d6ab`.
- `FormalRestrictionFibration.lean` (68 lines):
  `a6014fdf1753126bde9e3c5f6f652e42b53cd8f9ab95e1e7f9e8bd05b1e65122`.

`eq_of_finite_closed_cover` derives one spatial V by finite intersection of
the actual representative domains and all local equality neighborhoods.
It then uses the ambient source witnesses to form the single open set
`T = ⋂ j, (B j)ᶜ ∪ O j`, where B j is the closed parameter piece pulled back
to the actual total space. T contains the whole section. The cover selects a
piece at each point of T and recovers both original source memberships and
the original values. Thus equality is in the existing `UniformlyAgree`
quotient, not only at individual parameters or at the section.

`formal_horn_ext` applies this descent to the actual closed horn faces.
The original `faceHomeomorph` converts ordinary coface restrictions to the
face-subtype inclusions; its inverse identity is used explicitly. Consequently
ordinary face equality really determines the whole-horn germ, including the
lowest-dimensional horn; whole-horn equality is not an added hypothesis.

`formal_kan` constructs a genuine `SSet.KanComplex (formal M Q X)`. Ordinary
compatible categorical faces are converted to their original formal germ
faces, assembled, and extended by the actual horn retraction. Yoneda returns
a simplex whose restriction is exactly every prescribed face. X is arbitrary
here; no closedness, metrizability, filler, realization or Kan certificate is
an input. This review checks the consumption of the assembler, not its proof.

`formal_restriction_fibration hXK hXclosed` proves Quillen `Fibration` for the
actual previously defined simplicial map `restriction : formal M Q K ⟶
formal M Q X`. It explicitly requires `X ⊆ K`, `IsClosed X` and
`TopologicalSpace.MetrizableSpace M`, keeping the original topology. K is
arbitrary. In each lifting problem, the prescribed bottom simplex first gives
the ordinary face equations. The proof derives the required whole-horn
compatibility using `formal_horn_ext`, `restrict_reparam`, and those equations.
It then consumes the existing closed-X horn restriction extension. Both its
whole-horn endpoint and its bottom endpoint are preserved through Yoneda;
every original face and the original bottom simplex are retained literally.
There is no supplied compatible whole-horn, desired lift, or fibration field.

The source-level verdict is separate from author execution; no Lean command
was run for this review extension. Final author receipts inspected are
`build/FormalParameterDescent-001`, `FormalHornExt-001`, `FormalGermKan-001`,
and `FormalRestrictionFibration-002` (each `.json` and `.log`). All record exit
0 and terminal axioms restricted to the standard three; their source hashes
match the reviewed current sources. The final restriction proof explicitly
types `b₀ := yonedaEquiv b` as the original simplex formal germ; this elaboration
correction changes neither its input bottom simplex nor its conclusion.
The overwritten/colliding historical `run-008` records are not used as evidence.

The reviewer-authored face assembler and earlier parameter/coordinate
interfaces remain outside the independent scope. Subject to their separately
checked dependencies, these four root modules close the actual formal
Kan/fibration inputs. They do not close the horizontal differential
equivalences or relative realization.
