# Independent review: actual two-kink whole-space core retraction

Result: **PASS**, with no source edits or repair request. Reviewer
`cell_stretching` did not author these two sources. This review includes a
fresh complete-source kernel check, a query for every explicit public
constant and a separate mathematical reading.

Frozen inputs:

- `research/two_kink_retraction/TwoKinkCoreRange.lean`:
  `1b5addd7a24e102bfce11292336f8cce8a03824c9813b1aa59091fb6a2112111`
- `research/two_kink_retraction/TwoKinkRetraction.lean`:
  `8301f63b867eb88e5667e0ead6387ed8aa270a361b1ecaf86ac9c1f1e3403120`

## Mathematical reading

`range_coreDisk` proves both inclusions of an exact image theorem. Its
forward direction uses the already proved complete five-piece cover and
actual formulas of the radius-three source disk. Its reverse direction
covers every outside zero-section point and every axis point of both local
patches. The translated source point `center label + z` is proved to lie
in the closed source disk and the designated closed hole. Translation back
gives exactly `z`. Thus no supplied abstract-spine equality replaces the
actual image calculation.

The whole-space homotopy is the original signed local axes homotopy on
each of the two patches, and the outside normal contraction with the base
fixed. The local patch index is retained. At all four ports the entire
normal disk contracts by `1-t`, with exactly the same label and circle
coordinate as the outside branch. The proof checks both orientations of
the actual generating quotient relation. In particular it does not only
check the central loop or disregard the signed right-hand port.

Continuity is joint in time and the actual quotient point. First the
sigma/product homeomorphism proves continuity of the pair of local
homotopies. Product/sum distribution then combines this with the outside
homotopy. The quotient product-lifting theorem descends it with the compact
interval time factor. A mere family of separately continuous maps is not
used in place of this argument.

Time zero is identity on every representative; time one lies in the union
of outside zero section and both local axes. The homotopy fixes every point
of that union for every time. After rewriting by the exact image theorem,
`strongDeformationRetractActualCore` is therefore an actual strong
deformation retract onto `range (TwoKinkCore.coreDisk sign)`, for either
sign independently at each kink. `homotopyFun_actualCore` explicitly fixes
every actual disk point. The complete retained outer marking has its base
fixed and its full normal disk contracted, as its exact formula states.

The final `homotopyEquivActualCore` is consequently composable with the
separately developed `TwoKinkCoreGraph.homotopyEquivGraph` or explicit
interval quotient equivalence: their intermediate type is definitionally
the same actual range. This report does not certify the independent graph
branch authored by this reviewer.

There is no fundamental-group-rank conclusion, generator-tube construction,
framing comparison, general Casson-tree or standardness theorem in these
two sources. Their conclusion is the proved topology of this actual
compact two-kink quotient, not a four-dimensional recognition theorem.

## Reproducible kernel gate

Run from the workspace:

```text
python3 research/two_kink_retraction_peer_review/verify.py
```

Official Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) freshly
compiled both entire sources to this independent directory's `objects/`.
The second file and the audit use those fresh objects before the author's
objects. Both complete-source logs are empty. All **26** public constants
(**7 + 19**) were queried, in declaration order, and use only `propext`,
`Classical.choice`, `Quot.sound`. There are no warnings, unresolved imports,
forbidden proof tokens or `sorryAx`.

The independently parsed import-header closure has **4,077** sources. Its
union with the author's frozen dependency manifest has **10,430** sources;
all were hashed before and after and remained identical, including both
expected source hashes. This source-level stability check is not a fresh
rebuild of every dependency. Exact commands, environments, all query names,
raw logs and manifests are recorded beside `verification.json`.
