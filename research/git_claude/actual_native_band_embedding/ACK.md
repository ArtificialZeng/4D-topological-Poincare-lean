# ACK — CL-ACTUAL-NATIVE-BAND-EMBEDDING

- Contract: integration `dd33c490c`, `coord/lead/tasks/CL-ACTUAL-NATIVE-BAND-EMBEDDING/TASK.md`.
- Owner: Claude-Q, existing session, branch `agent/claude-q`.
- NEW exclusive scope: `research/git_claude/actual_native_band_embedding/`.
- Review delta done first: `eb83419f8` (multiband `09707401c`, PASS_WITH_SCOPE).

## Target, frozen before the proof

Both clauses concern the literal `ActualTerminalCompactChartCover.nativeBand sign k r s` (root `b8153fb6f`).
1. For all `n`, `sign`, `k`, `r s : I` with `0 < r` and `r < s`: `IsClosedEmbedding (nativeBand sign k r s)` on the
   whole `loopCircle × I`, endpoints included. `s ≤ 1` is allowed, so `s = 1` is included.
2. For `k ≠ k'`, `0 < r < s` and `0 < r' < s'`: the two literal ranges are `Disjoint`.

There is no injection, embedding or disjointness input. The zero-height case stays excluded (`0 < r`): the zero-time
collapse is NOT injective (my `04813b84e`).

## Route (reuse, no Stage-shadow reconstruction)

1. `nativeBand p = positiveRay sign (⟨coreCircle sign k p.1, originalTube_mem_positive …⟩, clock p.2)`. Here
   `positiveRay = blockRay ∘ unitTime` (root `actual_kinky_block_mapping_cylinder`), and the clock is
   `convexComb r s v ∈ (0,1]`.
2. Injectivity: root `positiveRay_injective`, canonical `injective_coreCircle`, and strict monotonicity of the clock
   (`r < s`).
3. Closed embedding: continuity (root `nativeBand_continuous`), compact domain and T2 target.
4. Disjointness: `positiveRay_injective`, then canonical `disjoint_tubes`.

## Efficiency

- Environment: root `09707401c` `actual_native_multiband_avoidance` LEAN_PATH VERBATIM, with own objects prepended.
- Gate: owned Kernel/std3/safety plus direct USES.
- Pins: direct only.

Root owns `CX-ACTUAL-RELATIVE-NATIVE-ANNULAR-AVOIDANCE`. No new model or agent, no push. Changed `C_j`, 4.3 and DET are
not supplied, and the original theorem is OPEN.
