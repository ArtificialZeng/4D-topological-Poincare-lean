# Receipt BT-CP0+CP1 — CL-ACTUAL-4D-BOUNDARY-TRACE: the original one-cap boundary iff and the all-depth trace

- Root dispatch `c1a237c59`, ACK `b2abccd2a`. Scope: `research/git_claude/actual_4d_boundary_trace/`.
- Sources:
  - `CapBoundaryTrace.lean`: 129 lines, sha256 `2a4f7c82877f4a04d3c63b8ea7221f20a1bcb70f9fff4926d7ff55b59e07beae`;
  - `NodeBoundaryTrace.lean`: 145 lines, sha256 `71e38817e4e63143c3e6f8c31916b6eca884e9fbe9c80b9f8d184f76a15782c3`.
- Official Lean 4.35.0 (`compile-bt.sh`): both exit 0 with empty logs (`build/compile-*.txt`).
- **Strict ALL-owned gate** (`build/GateCP01.lean.txt`, `build/gate-CP01.txt`; exit 0).
  - It throws on a nonstandard axiom set, an owned axiom, unsafe, partial or implementedBy.
  - It passes with `COUNT 21`: CapBoundaryTrace 9 and NodeBoundaryTrace 12, all on the standard three axioms.
  - Terminal types and axioms are printed.
- Controls (`build/ControlCP01.lean.txt`, `build/control-CP01.txt`; exit 1). All three are failed shortcuts:
  1. The cap is claimed to preserve the WHOLE boundary.
  2. The depth-zero slice is claimed like the deeper ones.
  3. The local pair is claimed to preserve the normal coordinate of the cap cell. That is not definitional, and it
     was never used.

## CP0 (`CapBoundaryTrace.lean`)

**`cap_mem_boundary_iff`**: `cap sign k m x ∈ boundarySet n ↔ x ∈ range (cofaceParam m)`. It holds for every `n`,
sign, `k` and `m` (including `m = 0`) and for every `x`, child seam rim included.
- The coface ⟹ boundary direction is `cap_cofaceParam` with `multiCoface_mem_boundary`.
- The reverse direction:
  1. `cap_eq_block` (original `capCoordinates`, `localChildCoordinates`, `filledBlock_child`) gives
     `cap x = finitePair (filledBlock k (capCell x))`.
  2. `block_mem_boundary_iff` puts the point on `boundarySet 1`.
  3. `localPair_mem_boundary_iff` (invariance of domain, library `homeomorph_mem_bidiskBoundary_iff`) puts the cell
     on the filled boundary.
  4. `cell_mem_filledBoundary_iff` puts the child normal on its circle.
  5. `capCell_normal` and `zeroHomeomorph_capCoordinates_snd` (for arbitrary `m`) give `‖x.2‖ = normalRadius`, so
     `x` is in the range of `cofaceParam m`.

  No `Classical.choose` witness is evaluated, and `localPair` is never assumed to preserve the normal.
- **`cap_mem_coface_iff`** is the coface form, via `cap_base_ne` (library `outer_not_mem_cap`).

## CP1 (`NodeBoundaryTrace.lean`)

- **`nodeEmbedding_mem_boundary_iff`** and `_of_pos`: for all `d ≥ 1`,
  `nodeEmbedding T d v x ∈ boundarySet (rootN T) ↔ x ∈ range (cofaceParam (T.kinkCount d v))`. The proof is by
  induction along the original `nodeEmbedding` recursion.
- **`region_inter_boundary`**: `region T (d+1) w ∩ boundarySet (rootN T) = Subtype.val '' range (actualPoint T (d+1) w)`,
  the original coface slice.
- **Depth zero is separate.**
  - `region_zero_inter_boundary`: the full root region meets the boundary in the WHOLE boundary.
  - `depth_zero_differs`: the depth-zero root coface region misses an attaching-torus point with normal `0`.
- **`forall_level_iff`**: for boundary points, sharing a 4D node region at every depth is equivalent to sharing an
  original coface region at every depth. The depth-zero condition is automatic on both sides. This was proved, not
  asserted.

## Not claimed

None of the following is claimed: the quotient embedding (CP2), a recognition of the whole 4D quotient,
zero-framing, a completed design, six-stage control, shrinkability, Casson standardness, DET or Poincaré.
