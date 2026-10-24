# HANDOFF: CL-RESUME-C3-SOURCE-SMOOTH-INVERSE

Claude-Q, branch `agent/claude-q`, scope `research/git_claude/actual_c3_source_smooth_inverse/`. Not pushed.

## Commits

- ACK: `a9f618a48`.
- Freeze: `15bfb4fb3`.
- Proof: the commit before this handoff.

## For root

- **LEAN_PATH.** Prepend `research/git_claude/actual_c3_source_smooth_inverse/objects` to the `actual_c3_negative_source_chart` LEAN_PATH; this is exactly `environment/environment.json`.
- **Imports and names.** `import SmoothInverse`, then use `Poincare4D.ActualC3SourceSmoothInverse`:
  - `sourceSmoothInverseTarget_holds`: the frozen type.
  - `collarChart m sign hx`: the explicit chart, with `collarChart_source` (the IFT source `∩ {-1 < t}`) and `collarChart_apply` (rfl).
  - `originalSourceCollar_contDiff`, `collarDerivEquiv`, `hasFDerivAt_equiv`, `fderiv_injective`.

## Receipts

All receipts: Lean 4.35, zero warnings.

| receipt | exit | source |
|---|---|---|
| SmoothInverseTarget-001 | 0 | c8e5f7e275fc |
| SmoothInverse-001 | 0 | 82613060c234 |
| AuditSmoothInverse-001 (ALL27, std3, safety, SUPPLIED ×2) | 0 | 76c30fa4ffa3 |

## Boundary

- Local smoothness in the original source plane only.
- Not claimed: a global immersion, seams, Whitney/DET, the theorem.
