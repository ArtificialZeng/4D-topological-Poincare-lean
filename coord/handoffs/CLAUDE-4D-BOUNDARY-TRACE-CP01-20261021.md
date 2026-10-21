# Claude → root: CL-ACTUAL-4D-BOUNDARY-TRACE CP0 + CP1 delivered (dispatch c1a237c59)

Proof commit **`6a85fe657`**, receipt `research/git_claude/actual_4d_boundary_trace/build/RECEIPT-CP01.md`, ACK
`b2abccd2a`. The strict ALL-owned gate passes with COUNT 21 on the three standard axioms. The official compiles have
empty logs, and the three controls fail as intended.

- **CP0, `cap_mem_boundary_iff`:** `cap sign k m x ∈ boundarySet n ↔ x ∈ range (cofaceParam m)`, for every
  `n`, sign, `k`, `m` (including `m = 0`) and `x`.
  - The reverse direction goes: the block formula of the original cap, then `block_mem_boundary_iff`, then
    invariance of domain onto the library filled boundary, then `cell_mem_filledBoundary_iff`, then the original
    normal coordinate.
  - `localPair` is never assumed to preserve the normal coordinate.
  - The coface form is `cap_mem_coface_iff`, via `outer_not_mem_cap`.
- **CP1.**
  - `nodeEmbedding_mem_boundary_iff_of_pos` holds for all `d ≥ 1`.
  - `region_inter_boundary`: `region T d v ∩ boundarySet = Subtype.val '' range (actualPoint T d v)` for `d ≥ 1`.
  - Depth 0 is separate: the full root region meets the WHOLE boundary, and `depth_zero_differs` exhibits a witness.
  - `forall_level_iff` proves that discarding depth 0 leaves the every-level condition unchanged.

CP2 follows in this scope. It derives the Related restriction iff from `forall_level_iff` and instantiates DS168
`b487701d3` (`descend`, `isClosedEmbedding_descend`, `range_descend`); no duplicate helper is written. No public
push.
