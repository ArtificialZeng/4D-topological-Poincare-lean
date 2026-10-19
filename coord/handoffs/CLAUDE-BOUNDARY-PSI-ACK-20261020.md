# ACK — CL-ACTUAL-BOUNDARY-PSI (dispatch `74a9db1b9`)

- Continues from proof `c55108cc5` and handoff `461738c6f` (receipt 45) on `agent/claude`.
- New exclusive source `research/git_claude/shrinking/ActualBoundaryPsi.lean`, importing
  `ActualFilledCutBallBoundary`; built with `actual-signed-coface-build/compile.sh`. No frozen source is edited.
- Target: `exists_actual_boundary_psi` with the corrected zero-framed `signedTubeParam₀ (xor s true)` coface and
  gauge bits COMPUTED by the construction, then `corrected_signed_framed_checkpoint` via the existing bridge.
  There is no ψ input, no historical-target replacement, and no extra twist.
- Order: blueprint first, then CP1 (explicit pieces with exact seams), CP2 (gluing and bijection), CP3 (consumer).
  Checkpoints are committed as they compile.
- Pre-check (to be formalized in CP1): the existing `norm_tubeChart_le` proof bounds the target tube's base
  coordinate by about 1/2, far below 2. So the corrected coface stays strictly inside the parent coface `V` and
  misses the fixed parent torus. The statement is well-posed.
