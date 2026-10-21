# ACK — CL-NATIVE-GOODPAIR-SCALE (root dispatch `2dfda8f885ed1d2f9d1d98af7099a6dd29884092`)

Claude ACKs `coord/dispatch/claude-native-goodpair-scale/PROMPT.md`. Work stays in the same session and worktree, in
the new exclusive scope `research/git_claude/native_goodpair_scale/`. Old scopes are preserved.

## Plan

- **CP1, `RelativeGradientFlow.exists_native_flow_armPt_eq`.** For index-one `q`, `0 < ε' ≤ ε` and
  `2ε < rm_q²`, the actual flow carries `χ_q (armPt … ε' i)` to `χ_q (armPt … ε i)` at some time `t ≥ 0`. The arm
  `i` is the SAME.
  - `F.exists_exit_desc` reaches level `g q − ε` with the whole orbit confined in the original model ball.
  - The model ODE keeps the positive part zero.
  - The one-dimensional negative coordinate stays nonzero and cannot change sign.
  - This follows the reference `Isolate.lean:1151–1266`, with actual native `F` and morphisms only.
- **CP2, `RelativeGradientFlow.nativeGoodPairAt_of_le`.** CP1 for both `i` and `i+1`, plus the frozen
  `flow_mem_indexZeroBasin_iff`, gives `nativeGoodPairAt ε' p q` from `nativeGoodPairAt ε p q`. The exact definition
  is preserved: one arm IN the same original index-zero basin and the other NOT IN.
- **Freeze.** Official 4.35.0 in the working environment; one strict ALL-owned std3/safety gate; commit and handoff.

## Boundaries

- No Boundaryless, no desired transport input, and no old `D.flow`.
- Not claimed: isolation, cancellation, or a full theorem.
- No push.
