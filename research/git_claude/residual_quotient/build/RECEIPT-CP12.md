# Receipt RQ-CP1+CP2 — CL-ACTUAL-RESIDUAL-QUOTIENT: the actual decomposition quotients are homeomorphic

- Root dispatch `8b41c350a`. Builds on CP0 `d21fb1838` (handoff `a496a8026`).
- Reuse:
  - the library `CassonDecompositionEnds.Regions` quotient (`NestedDecomposition`), and `endPoint`,
    `quotient_region_basis` (`QuotientEnds`);
  - the frozen design-complement `SupportedFamily.exteriorHomeomorph`.
- DS167's `NestedQuotientExterior` helper is not written or used here; this comparison does not need it.
- Sources:
  - `QuotientComparison.lean`: 288 lines, sha256 `3e2afc4299da78f22459db9bf5343037494d1ffc2d417c113d8ddfb914b74f92`;
  - `ResidualQuotient.lean`: 326 lines, sha256 `0813ca1ea10effea8a65c1e133c982465a9c6a1622a3c3eaf270748c75d5c6ee`.
- Official Lean 4.35.0 (`compile-rq.sh`): both exit 0 with empty logs (`build/compile-*.txt`).
- **Strict ALL-owned gate** (`build/GateCP12.lean.txt`, `build/gate-CP12.txt`; exit 0).
  - It throws on a nonstandard axiom set, an owned axiom, unsafe, partial or implementedBy.
  - It passes with `COUNT 118`: QuotientComparison 64 and ResidualQuotient 54.
  - All are on the standard three axioms.
  - The terminal types are printed with `#check`, and `#print axioms` gives `[propext, Classical.choice, Quot.sound]`
    for the 11 terminal declarations.
- Controls (`build/ControlCP12.lean.txt`, `build/control-CP12.txt`; exit 1). All three are failed shortcuts:
  1. The quotient homeomorphism is claimed as an AMBIENT homeomorphism across the residual sets.
  2. An end is claimed to go to the end of a DIFFERENT branch.
  3. Plain nesting is claimed to be strict nesting.

## The generic comparison (`QuotientComparison.lean`)

A `Comparison` consists of:
- two EXISTING `Regions` with the same parent;
- a `SupportedFamily` whose sets are their level unions;
- the same-label setwise law at every depth `≤ D`;
- strict nesting of both.

There is no shrinking, nullity, or desired-map field. The construction:
- `fwdFun` is defined by the exterior formula and the branch-end formula. It uses the library `exists_unique_branch`
  and respects the library `Related`.
- **`continuous_fwdFun`**: on the exterior it is locally `quotientMap ∘ G D`. At a residual point the argument is:
  - `quotient_region_basis` gives a finite standard region inside any open neighbourhood of the end;
  - strict nesting puts the point in the interior of the actual region with the same label and depth;
  - exterior points of that interior land in the standard region by the setwise law at an escape depth `≥ n`;
  - residual points land there by same-level disjointness of the branch labels.
- `toQuot := Quotient.lift fwdFun` is defined on the PRE-EXISTING quotient. The inverse is `toQuot` of the reversed
  comparison (`reverseFamily`, `reverse`), so continuity is not proved twice.
- **`quotientHomeomorph`** has both inverse identities and both continuities, and these laws:
  - `quotientHomeomorph_exterior`;
  - `quotientHomeomorph_endPoint`, for EVERY branch;
  - `quotientHomeomorph_branchFiber`: the WHOLE fiber goes to one class;
  - `_symm_exterior` and `_symm_endPoint`.

## CP1: parameters (`ResidualQuotient.lean`)

**`designQuotientHomeomorph T : (actualRegions T).Space ≃ₜ (standardRegions T).Space`**, for every original
`LevelTree T`, has these laws:
- `designQuotient_exterior`: an actual exterior class goes to the class of `designExteriorHomeomorph T x`;
- `designQuotient_endPoint`: `endPoint b ↦ endPoint b` for every original branch;
- `designQuotient_branchFiber`;
- the inverse laws;
- `designQuotient_outer`: the complete outer torus keeps its exact quotient class.

## CP2: root boundary sphere (`ResidualQuotient.lean`)

- `rootActualRegions T` has regions `range (actualPoint T D w)`, literally `nodeEmbedding T D w (cofaceParam _ a)`.
  `rootStdRegions T` has regions `range (standardPoint T D w)`. All `Regions` fields are proved: disjointness by
  injectivity of the root coface parametrization, and nesting from the parameter regions.
- `rootMap_setwise` gives the lifted setwise law.
- **`isOpen_rootCoface_image`** (3D): the root coface parametrization maps open subsets of the open solid torus onto
  open subsets of the boundary sphere. It goes through the explicit inverse `sphereParam`, continuous on
  `{‖base‖ < outerRadius}` (`arg` away from `0`).
- `rootStdRegions_strict` follows from that lemma together with CP1 invariance of domain, and `rootActualRegions_strict`
  is transported by `rootMap`.
- **`rootQuotientHomeomorph T`**, by the SAME generic lemma, has these laws:
  - the exterior and end laws;
  - **`rootQuotient_attach` / `rootQuotient_parentOuter`**: the WHOLE root attaching solid torus, including every
    `parentOuterN p` with its normal rim, keeps its quotient formula;
  - `rootQuotient_coface`: on coface classes it is the parameter exterior homeomorphism, transported.

## Not claimed

None of the following is claimed:
- an ambient residual-set extension, a null decomposition, cellularity, or Edwards/Bing shrinkability;
- a completed design or gaps⁺, six-stage mitosis or control;
- arbitrary Casson standardness, Whitney/DET, a proper product, or Poincaré;
- any identification of this boundary-design quotient with the completed Freedman α/4D Casson quotient.
