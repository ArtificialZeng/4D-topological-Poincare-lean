# Receipt FC-CP3 — CL-ACTUAL-4D-FIBER-COMPACTIFICATION CP3: explicit ambient-neighborhood nullhomotopies

- Root dispatch `eefee34ab`. Builds on CP0–CP2 `54421ae9c` (handoff `5d84a70ac`).
- Source: `FiberContraction.lean`, 184 lines, sha256 `0fef0297853636ee840d21de70f07a28ce14896516487460bea019611fa9369b`.
- Official Lean 4.35.0 (`compile-fc.sh`): exit 0, empty log (`build/compile-FiberContraction.txt`).
- **Strict ALL-owned gate** (`build/GateCP3.lean.txt`, `build/gate-CP3.txt`; exit 0). It throws on a nonstandard
  axiom set, an owned axiom, unsafe, partial or implementedBy. It passes with `COUNT 36` on the standard three axioms,
  with terminal types and axioms printed.
- Controls (`build/ControlCP3.lean.txt`, `build/control-CP3.txt`; exit 1). All three are failed shortcuts:
  1. INTRINSIC `ContractibleSpace` of a branch fiber is claimed; no instance exists, and none is asserted.
  2. The region nullhomotopy is used without the region lying inside `U`.
  3. The straight-line contraction is claimed to end at the identity.

## Proved

`S` is `ArbitraryTree.actualRegions T`, the full 4D regions.

- `contractMap k` is the explicit straight-line contraction `(t, p) ↦ (1 - t) • p` of the ORIGINAL
  `CompactHandle k` (two closed disks), with `contractMap_zero` and `contractMap_one`.
- `nodeCoordinates T n v : region T n v ≃ₜ NodeHandle T n v` comes from `isClosedEmbedding_nodeEmbedding` and
  `IsEmbedding.toHomeomorph`.
- **`regionContraction`** is the explicit `ContinuousMap.Homotopy`, inside a GIVEN ambient open `U ⊇ region T n v`,
  from the inclusion of any subset of that whole region into `U` to a constant. The constant value is
  `nodeEmbedding` of the handle centre. `region_inclusion_nullhomotopic` is the whole-region case.
- **`branchFiber_inclusion_nullhomotopic`**: for every branch `b` and every open `U ⊇ S.branchFiber b` there is
  `n` with the WHOLE region `region T n (b n) ⊆ U` (old `exists_region_subset_of_open`, no strict nesting needed).
  The inclusion of the whole branch fiber into `U` is then nullhomotopic, explicitly.
- `quotientFiber_classification`: every quotient fiber `{x | q x = z}` is either a singleton off `L` (old
  `singleton_off_limit`) or a whole branch fiber (`exists_unique_branch`, `quotient_branch_fiber`).
  **`quotientFiber_inclusion_nullhomotopic`**: its inclusion into every ambient open set containing it is
  nullhomotopic.

**Precise strength.** These are explicit inclusion nullhomotopies (Mathlib `ContinuousMap.Nullhomotopic`) inside each
GIVEN ambient open set. No `CellLike` predicate exists in Mathlib or the project, so none is defined or advertised.

## Not asserted

None of the following is asserted:
- `ContractibleSpace (branchFiber b)`, ambient cellularity, or a neighborhood contraction without the neighborhood;
- target-manifold recognition, the cell-like approximation theorem, or recognition of `K_Q`;
- a complete design, six-stage control, Casson standardness, DET, a proper product, or Poincaré.
