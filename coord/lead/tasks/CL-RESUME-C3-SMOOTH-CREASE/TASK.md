# CL-RESUME-C3-SMOOTH-CREASE

Owner Claude-Q in existing /Users/zeng/Lean4D-worktrees/claude-q, agent/claude-q. Only new `research/git_claude/actual_c3_smooth_crease/`. Do not reread project or edit previous scopes/other worktrees. Actual consumer: root's relative negative C3 image rounding with nonzero differential, using the proved original native readout156b155e9 (freeze4e09c31da). Read only this task and the direct source definitions below. No extra model.

## Freeze and prove these exact obligations

Import root `NegativeNativeMain` (objects absolute /Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_c3_negative_native_readout/objects) plus your NegativeCorner. Namespace `Poincare4D.ActualC3SmoothCrease`.

1. Define `smoothCrease (eps q : ℝ) : ℝ := q * Real.smoothTransition ((q + eps)/(2*eps))`. For every eps>0 prove `ContDiff ℝ ∞ (smoothCrease eps)`; equality to0 for q≤-eps and toq for eps≤q; equality to max q0 if eps≤|q|; `|smoothCrease eps q|≤|q|` and `|q-smoothCrease eps q|≤|q|` everywhere. Prove actual two-sided witness eps=1/1024 >0. No monotonicity or derivative bound is assumed or required; smoothCrease may be negative for negative q.

2. For arbitrary β:ℝ→ℝ define
`creaseMap β (x:ℝ×ℝ) : ℂ×ℂ := let a:ℝ:=(1-x.1)/8; let q:=x.2-1/8; let δ:=q-β q; let u:ℂ:=Circle.exp (3*Real.pi/2+δ); (a • u,(a+(1+x.1)*β q) • u)`.
Prove for EVERY x that `creaseMap (fun q => max q 0) x = ActualC3NegativeNativeReadout.negativePhysical x` (reuse exact original branch definition; no geometric assumptions).
For eps>0 and eps≤|x.2-1/8| prove `creaseMap (smoothCrease eps) x = negativePhysical x`.
Prove `ContDiff ℝ ∞ (creaseMap (smoothCrease eps))` (as real map to ℂ×ℂ).

Freeze exact target BEFORE proving, run actual official source-bound builds and all-owned std3/safety/exact consumer gate, commit/handoff. ReadoutRect may be imported, no need to reprove native producer or atlas. Root handles quantitative port containment and injective derivative; Codex-3 only read-only relative-assembly specification, so no conflicting code.

Math source: explicit smoothing of the already proved negative original C3 producer (Freedman finite-stage context pp385/388). This local formula and bounds are derived here, not attributed verbatim to Freedman. Supplier `Mathlib/Analysis/SpecialFunctions/SmoothTransition.lean`: Real.smoothTransition.contDiff, nonneg, le_one, zero_of_nonpos, one_of_one_le. No need integration/convolution.

This proves a candidate local smooth replacement equal to the ORIGINAL map outside the narrow angular strip; it does NOT prove preservation of time ends/seams/global C3, ambient isotopy, full immersion, Whitney/DET or original theorem. Do not claim any of those. If exact target fails, give concrete error/counter-calculation, not a stronger hidden hypothesis.
