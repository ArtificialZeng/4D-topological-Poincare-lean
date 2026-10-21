# Receipt RQ-CP0 — CL-ACTUAL-RESIDUAL-QUOTIENT CP0: the EXISTING nonshrinking Regions for the original design

- Root dispatch `8b41c350a`, ACK `d997318c2`. Scope: `research/git_claude/residual_quotient/`.
- The library `CassonDecompositionEnds.Regions` (`NestedDecomposition`, `QuotientEnds`) is reused as compiled. No
  generic branch/quotient infrastructure is re-created, and `ShrinkingEnds.Scheme` is not used.
- Source: `ResidualRegions.lean`, 152 lines, sha256 `68bc222e46ac922946bd228194b33e4a4528e3dea8749d74a804d5133cd93a70`.
- Official Lean 4.35.0 (`compile-rq.sh`): exit 0, empty log (`build/compile-CP0-ResidualRegions.txt`).
- **Strict ALL-owned gate** (`build/GateCP0.lean.txt`, `build/gate-CP0.txt`; exit 0). It throws on a nonstandard
  axiom set, an owned axiom, unsafe, partial or implementedBy, and passes with `COUNT 24` on the standard three axioms.
  Terminal types are printed with `#check` and axioms with `#print axioms`.
- Controls (`build/ControlCP0.lean.txt`, `build/control-CP0.txt`; exit 1). These are failed shortcuts:
  1. The actual and standard regions are claimed literally equal.
  2. Strict nesting is claimed at the same depth.
  3. Actual disjointness is claimed for equal labels.

## Proved

- `treeParent T n w = (T.children n w).1` is the original parent map, with the original widths.
- **`actualRegions T`** and **`standardRegions T`** are EXISTING `Regions` with regions `range (actPath T D w)` and
  `range (stdPath T D w)`. All fields are proved:
  - compactness and nonemptiness;
  - nesting along the original ports;
  - same-level disjointness. For the actual regions it is derived through the actual image law of `designMap`
    (`disjoint_actPath`); for the standard ones it is CP1 `disjoint_stdPath`.
- The library `limitSet` is `actualEnds T` (resp. `standardEnds T`), by definition. The branch fibers are the nested
  tubes along the branch. **`rootCoface_branchFiber`**: in the root boundary sphere the actual branch fiber is the
  intersection of the ORIGINAL nested coface regions `range (actualPoint T n (b n))`, where `actualPoint` is literally
  `nodeEmbedding`.
- **Strict nesting.**
  - `standardRegions_strict` follows from `stdPattern_interior` and the CP1 3D invariance of domain
    (`isOpen_image_interiorP`).
  - `actualRegions_strict` is transported through the homeomorphism `designMap T (n+1)`, using
    `Homeomorph.image_interior` and the two setwise laws. No new certificate is used.

## Coordination

No exterior-restriction helper `limitSetᶜ ≃ₜ endSetᶜ` is written or compiled in this scope. That is DS167's assigned
`NestedQuotientExterior`, which is not duplicated. The planned quotient comparison is built directly by `Quotient.lift`
and does not need it.

## Not claimed

None of the following is claimed: the quotient comparison (CP1, CP2), any ambient residual-set extension, nullity,
cellularity, shrinkability, Casson standardness, DET or Poincaré.
