# ACK — CL-WHITEHEAD-COLLAR-TRUNCATION (continuation in the existing session)

2026-10-19, Claude (Desktop, `agent/claude`). Live update in `TUBE-INTERSECTION-TASK.md` (integration `705def68`) read.
The collar annulus that this consumer was waiting for is already delivered: proof `2a82ee1a`, handoff `e43f3dd8`
(`WhiteheadSpanningDiskTubeCollar.lean`, root's typed contract proved for `0 < R ≤ 2`).

Module: new `research/git_claude/shrinking/WhiteheadSpanningDiskCollarTrunc.lean` (evidence in
`whitehead-spanning-disk-build/`). Plan, with no new hypothesis as input:
- truncation `truncDisk R = spanDomain \ (the four OPEN collars)`, the open collars being the four proved collar
  inequalities with `<`; explicit description `truncDisk R = {s ∈ [a', b'], |t| ≤ truncHalf R s}`, `truncHalf` continuous,
  positive inside, zero at `a' = spanA - wtε·ρ₀`, `b' = spanB + wtε·ρ₀`, `ρ₀ = 1/4 - R·wtr` (for `0 < R ≤ 2`);
- a homeomorphism from `closedBall (0 : ℂ) 1` onto it, fiberwise linear in `t`, carrying the unit circle onto the
  parameter boundary `{|t| = truncHalf R s}` and the open ball onto the truncated interior;
- the boundary equals the collar's inner circle `collarMap R '' {v = 1}` and maps onto the original tube's normal
  radius-`R` longitude `tubeChart '' (collarTau R '' {v = 1})`;
- the residual preimage `truncDisk R ∩ spanMap⁻¹' spanClosedTube R = boundary ∪ spanHatchLow R ∪ spanHatchHigh R`; the
  hatched disks compact, inside the truncated interior, disjoint from each other and from the boundary; and the
  truncated interior meets the tube only in the hatched disks.
DS047/DS048 results are not reproved. The box-avoiding height on the hatched disks stays a separate obligation.
