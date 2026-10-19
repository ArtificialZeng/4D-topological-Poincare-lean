# ACK — CL-WHITEHEAD-TUBE-PREIMAGE (successor in CL-WHITEHEAD-LONGITUDE-DISK scope)

2026-10-19, Claude (Desktop, `agent/claude`). Task file integration `a48b3bed`
(`coord/dispatch/claude-whitehead-longitude/TUBE-INTERSECTION-TASK.md`) and `NEXT-CONSUMER-PROPOSAL.md` read.

Already delivered before this dispatch was seen: proof `d2563b1d` (handoff `45ece57d`),
`WhiteheadSpanningDiskTube.lean`: the EXACT preimage `spanMap p ∈ tubeChart '' (univ ×ˢ closedBall 0 R) ↔ p ∈ collarI R ∪
collarIII R ∪ collarA R ∪ collarB R ∪ hatchA R ∪ hatchB R` for `p ∈ spanDomain`, `0 ≤ R ≤ 2` (covers root's `0 < R ≤ 1`), with
no tube/collar hypothesis. Its collar sets are exactly the proposal's radial candidates (arc I/III: `t = ±(1 - wtr·R·v/‖WI s‖)`;
hooks: elliptic radius `1/4 - wtr·R·v`), and `hatchA R`, `hatchB R` are the proposal's `spanHatchLow R`, `spanHatchHigh R`.

Remaining here (scope `WhiteheadSpanningDiskTube*.lean`, `whitehead-spanning-disk-build/`): (1) the hatched disks in root's
literal parametrized form, their equality with `hatchA/hatchB`, closedness, nonemptiness, interiority, mutual disjointness and
disjointness from `spanEdge` and the collars, and their exact images = the original hook-tip normal cross-sections
`tubeChart '' ({cA} ×ˢ closedBall 0 R)`, `tubeChart '' ({cB} ×ˢ closedBall 0 R)`; (2) a compiled typed contract, then a proof,
of the embedded collar annulus `c : Real.Angle × Icc 0 1 → ℝ × ℝ` with `τ` (outer circle = `spanEdge` over the original core,
inner circle at normal radius `R`, exact pattern `= range c ∪ hatches`, disjointness). DS047/DS048 modules not duplicated.
