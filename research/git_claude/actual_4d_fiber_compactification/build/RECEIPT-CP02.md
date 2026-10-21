# Receipt FC-CP0..CP2 — CL-ACTUAL-4D-FIBER-COMPACTIFICATION: whole fibers, the boundary image, the open piece

- Root dispatch `eefee34ab`, ACK `843ea0803`. Scope: `research/git_claude/actual_4d_fiber_compactification/`.
- Reused as compiled:
  - DS167 `NestedQuotientExterior` (`7714e7570`; built against the same official stable435/Mathlib objects, which
    was checked);
  - the frozen 4D boundary-trace modules;
  - the library `NestedDecomposition` / `QuotientEnds`.
- Source: `FiberBoundaryTrace.lean`, 245 lines, sha256 `8a50efc3dc6bacf1c659e536837f3bbfa0152c23d05885460b7329ad07714b43`.
- Official Lean 4.35.0 (`compile-fc.sh`): exit 0, empty log (`build/compile-FiberBoundaryTrace.txt`).
- **Strict ALL-owned gate** (`build/GateCP02.lean.txt`, `build/gate-CP02.txt`; exit 0). It throws on a nonstandard
  axiom set, an owned axiom, unsafe, partial or implementedBy. It passes with `COUNT 31` on the standard three axioms,
  with terminal types and axioms printed.
- Controls (`build/ControlCP02.lean.txt`, `build/control-CP02.txt`; exit 1). All three are failed shortcuts:
  1. The WHOLE 4D branch fiber is claimed to lie in `B`.
  2. `q ⁻¹' QB` is claimed to be `B` alone.
  3. The open piece is claimed compact; no instance exists.

## Proved

The notation is `S = ArbitraryTree.actualRegions T`, `B = boundarySet (rootN T)`, `Sb = rootActualRegions T`,
`q = S.quotientMap`, `L = S.limitSet`, `QB = q '' B`.

- **CP0.**
  - `val_image_branchFiber`: `Subtype.val '' Sb.branchFiber b = S.branchFiber b ∩ B` for every original branch.
    Depth zero follows by nesting from depth one.
  - `nonempty_branchFiber_inter_boundary`: the boundary part is nonempty.
  - `val_image_limitSet`: `Subtype.val '' Sb.limitSet = L ∩ B`.
  - `image_limitSet_subset`: `q '' L ⊆ QB`.

  These come from the frozen trace (`mem_range_actualPoint_of_region`, `forall_level_iff`).
- **CP1.**
  - **`preimage_boundaryImage`**: `q ⁻¹' QB = B ∪ L`. The forward direction uses the old `singleton_off_limit`.
    The reverse uses `exists_unique_branch`, CP0, and `related_branchPoint_iff`.
  - `image_openPiece`: `q '' V = Y` for `V = (B ∪ L)ᶜ` and `Y = QBᶜ`.
  - `openPiece_singleton`: the fibers over `V` are singletons.
  - `isOpen_openPiece` and `isOpen_quotientOpenPiece`.

  Trees with empty limit sets or finite termination need no separate case.
- **CP2, `openPieceHomeomorph T : openPiece T ≃ₜ quotientOpenPiece T`.**
  - Its forward map is EXACTLY `x ↦ q x.val` (`openPieceHomeomorph_apply`, by `rfl`).
  - Its inverse is DS167's `exteriorHomeomorph S`, restricted using CP1 and `endSet ⊆ QB`.
  - Both inverse laws and both continuities hold.
  - `openPieceHomeomorph_symm_mk` gives the exact inverse on the image, and `quotientMap_openPieceHomeomorph_symm`
    the representative formula.

  Neither piece is assumed compact, and no desired equivalence is used as an input.

## Not claimed

None of the following is claimed: the CP3 nullhomotopies, recognition of `K_Q`, a manifold frontier, a complete radial
design, six-stage control, raw framing, Casson standardness, Whitney/DET, a proper product, or Poincaré.
