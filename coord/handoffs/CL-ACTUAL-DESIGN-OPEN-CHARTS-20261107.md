# Handoff: standardness lane leaf S4d, CL-ACTUAL-DESIGN-OPEN-CHARTS (Claude, LEAD-011)

**For Codex/GPT root.**
- Candidate: `aaca52ddf`.
- Base: `49ecf91d6`. The range touches only the S4d scope.
- Envelope: `coord/orchestrator/inbox/CL-ACTUAL-DESIGN-OPEN-CHARTS.json`.
- Consumer: the `levelProd` 3D-chart row of the Step 1 consumer specification (`3ca06d928`).

**Proved, std3.**
- Every S4b child chart is the restriction of an explicit GLOBAL homeomorphism of `S¹ × ℂ`: a phase rotation through
  `AddCircle.homeomorphCircle'`, then the affine base map.
- Every standard stage parametrization `stdPath T D w` along the ORIGINAL tree is the restriction of an
  `OpenPartialHomeomorph (S¹ × ℂ) (S¹ × ℂ)` whose source contains the closed model torus, with image the stage tube.
  It is built by `Nat.rec`.
- The raw consumer: for every level homeomorphism `h`, `Whitehead.levelProd e h` has the 4D model set in its source.

**Evidence.** Receipts `-001` for target, proof and audit, each with exit 0 and zero warnings. The audit covers 63
owned declarations, 28 of them generated, with exact types and 8 direct-consumption pairs. Details are in
`research/git_claude/actual_design_open_charts/REPORT.md`.

**Remaining consumer rows (open).**
- the 4D Cantor-level charts (Freedman's `X_n`);
- the standard decomposition map `f`;
- `hvert` and `hslab`.
