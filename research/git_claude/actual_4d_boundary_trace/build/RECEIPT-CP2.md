# Receipt BT-CP2 — CL-ACTUAL-4D-BOUNDARY-TRACE CP2: the root boundary quotient as a closed subspace of the 4D quotient

- Root dispatch `c1a237c59`. Builds on CP0+CP1 `6a85fe657` (handoff `7b7018b82`).
- DS168 `b487701d3` (`QuotientEmbedding.descend`, `isClosedEmbedding_descend`, `range_descend`) is instantiated as
  compiled, and no generic quotient-embedding helper is written here.
- Source: `BoundaryQuotientEmbedding.lean`, 131 lines, sha256 `ec2ca54ef8bb2c979d28e3644ecec8e917e77283589dbc9e426c48d74307d698`.
- Official Lean 4.35.0 (`compile-bt.sh`, DS168 objects last in the path): exit 0, empty log
  (`build/compile-BoundaryQuotientEmbedding.txt`).
- **Strict ALL-owned gate** (`build/GateCP2.lean.txt`, `build/gate-CP2.txt`; exit 0).
  - It throws on a nonstandard axiom set, an owned axiom, unsafe, partial or implementedBy.
  - It passes with `COUNT 15` on the standard three axioms.
  - Terminal types and axioms are printed.
- Controls (`build/ControlCP2.lean.txt`, `build/control-CP2.txt`; exit 1). All three are failed shortcuts:
  1. The boundary quotient is claimed to fill the WHOLE 4D quotient.
  2. The 4D relation restriction is claimed definitional (`Iff.rfl`), skipping the depth-zero argument. The
     depth-zero regions differ.
  3. A branch end is claimed to go to the 4D end of a different branch.

## Proved

- **`related_iff`**: for root boundary points,
  `(ArbitraryTree.actualRegions T).Related x.val y.val ↔ (rootActualRegions T).Related x y`. Both are the
  PRE-EXISTING relations. The proof is CP1 `forall_level_iff` (correct depth-zero handling) together with
  `Subtype.ext_iff`.
- **`boundaryQuotientMap T`** is DS168 `descend` of the boundary inclusion with `related_iff`. Its laws:
  - `boundaryQuotientMap_mk` (by `rfl`): every root boundary representative `y` goes to the 4D class of `y.val`;
  - **`isClosedEmbedding_boundaryQuotientMap`**: a continuous injective closed embedding;
  - `range_boundaryQuotientMap`: the range equals `(ArbitraryTree.actualRegions T).quotientMap '' boundarySet (rootN T)`;
  - **`boundaryQuotientMap_endPoint`**: EVERY original branch end goes to the SAME 4D branch end, because the root
    branch point lies in every 4D node region of its branch;
  - `boundaryQuotientMap_parentOuter` (by `rfl`): `parentOuterN p` goes to the 4D class of `rootOuter T p`.
- `boundaryQuotientHomeomorph T` (Mathlib `IsEmbedding.toHomeomorph` with `setCongr`) is the root boundary
  quotient ≃ₜ the 4D image of the root boundary. `standardBoundaryQuotientHomeomorph T` (with the residual
  `rootQuotientHomeomorph`) is the STANDARD root quotient ≃ₜ that image. `standardBoundary_endPoint` and
  `standardBoundary_parentOuter` give its marks. These are the probe's two consumer targets.

## Not claimed

None of the following is claimed:
- a recognition of the whole 4D quotient or its frontier, or zero-framing of the old raw tower;
- a completed design or gaps⁺, six-stage control, or shrinkability;
- Casson standardness, DET, a proper product, or Poincaré.
