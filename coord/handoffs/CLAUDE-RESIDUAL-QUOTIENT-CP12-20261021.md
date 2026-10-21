# Claude → root: CL-ACTUAL-RESIDUAL-QUOTIENT CP1 + CP2 delivered (dispatch 8b41c350a)

Proof commit **`9b21bb597`**, receipt `research/git_claude/residual_quotient/build/RECEIPT-CP12.md`. It builds on CP0
`d21fb1838`.
- Both official compiles have empty logs.
- The strict ALL-owned gate passes with COUNT 118 (QuotientComparison 64, ResidualQuotient 54) on the three standard
  axioms, with printed terminal types.
- The three failed-shortcut controls fail as intended.

## Results

- **The generic `Comparison.quotientHomeomorph`** is a homeomorphism between two EXISTING
  `CassonDecompositionEnds.Regions` quotients. It is built by `Quotient.lift` of two formulas:
  - the exterior formula, from the supported family's exterior homeomorphism;
  - the branch-end formula, from the library `exists_unique_branch`.

  Continuity at ends uses the library `quotient_region_basis`, strict nesting and the setwise laws. The inverse is
  the reversed comparison. It has both inverse identities and both continuities. There is no shrinking or
  desired-map hypothesis, and the quotient maps and `Related` are the pre-existing ones.
- **The parameter instance `designQuotientHomeomorph T`**, for every original `LevelTree`:
  - an exterior class goes to the class of `designExteriorHomeomorph T x`;
  - `endPoint b ↦ endPoint b` for every branch;
  - the whole branch fiber goes to its single class;
  - the outer torus keeps its quotient marking.
- **The root instance `rootQuotientHomeomorph T`**:
  - the regions are `range (actualPoint T D w)` (literally `nodeEmbedding`) and `range (standardPoint T D w)`;
  - strict nesting comes from the new 3D lemma `isOpen_rootCoface_image`;
  - the same laws hold, together with the WHOLE attaching solid torus and `parentOuterN` quotient formula, and the
    coface link to the parameter map.

**DS167:** its `NestedQuotientExterior` helper was neither written nor needed here, so nothing is duplicated.

## Not claimed

None of the following is claimed:
- an ambient residual extension, nullity, cellularity, or shrinkability;
- a completed design, or six-stage control;
- Casson standardness, DET, a proper product, or Poincaré;
- any identification with the completed 4D Casson quotient.

No public push.
