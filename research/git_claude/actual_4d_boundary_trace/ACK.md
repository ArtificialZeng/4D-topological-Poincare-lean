# ACK — CL-ACTUAL-4D-BOUNDARY-TRACE (root dispatch c1a237c59)

Claude ACKs `coord/dispatch/claude-actual-4d-boundary-trace/BRIEF.md` at integration `c1a237c59`. It works in the same
Desktop session, in the new exclusive scope `research/git_claude/actual_4d_boundary_trace/`.
- All earlier mathematical sources stay frozen.
- The runtime is `compile-bt.sh`: this scope's objects in front of the exact residual-quotient runtime, with the
  read-only DS168 `QuotientEmbedding` objects (`b487701d3`) LAST.

## Plan

- **CP0.** Prove `cap sign k m x ∈ boundarySet n ↔ x ∈ range (cofaceParam m)` for all `n`, `sign`, `k`, `m` and
  `x`, including `m = 0`.
  - The coface ⟹ boundary direction is the existing `cap_cofaceParam` with `multiCoface_mem_boundary`.
  - The reverse direction (the real obligation) goes through the original `capCoordinates`, `filledBlock_child` and
    `block_mem_boundary_iff`. The block point then lies on `boundarySet 1`, so by invariance of domain
    (`homeomorph_mem_bidiskBoundary_iff`) it lies on the library filled boundary. There `cell_mem_filledBoundary_iff`
    puts the child normal on its circle.
  - `localPair` is NEVER assumed to preserve the normal coordinate. The child seam rim is covered.
  - `outer_not_mem_cap` then gives the coface form.
- **CP1.**
  - For `d ≥ 1`: `nodeEmbedding T d v x ∈ boundarySet (rootN T) ↔ x ∈ range (cofaceParam _)`, and
    `region T d v ∩ boundarySet = Subtype.val '' range (actualPoint T d v)`.
  - Depth 0 is kept SEPARATE: the full root region meets the boundary in the WHOLE root boundary, whereas the depth-0
    root region of `rootActualRegions` is only the root coface.
  - Discarding depth 0 leaves the every-level Related condition unchanged; this will be proved.
- **CP2.** Prove the exact Related restriction iff. Then DS168's `descend`, `isClosedEmbedding_descend` and
  `range_descend` (not re-implemented) give the closed embedding of the root boundary quotient into the canonical 4D
  `actualRegions T` quotient. Its laws:
  - representative formula `y ↦ class of y.val`;
  - the range equals the 4D image of the root boundary;
  - every branch end goes to the same 4D branch end;
  - the `parentOuter` marking is exact.
- **Not claimed.** A recognition of the whole 4D quotient, zero-framing of the old raw tower, a completed design,
  six-stage control, shrinkability, Casson standardness, DET, a proper product or Poincaré.
- **Gate.** One strict ALL-owned gate per packet.
  - No public push.
  - No account, model or permission change.
