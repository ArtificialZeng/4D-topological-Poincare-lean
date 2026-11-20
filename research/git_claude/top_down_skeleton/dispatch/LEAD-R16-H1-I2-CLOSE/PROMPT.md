# LEAD-R16-H1-I2-CLOSE (time box: 100 minutes) — close H1 improvement 2: `ArcSiteLeaf U`, then `i2GeometryW R`

Read `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R16.md` first; it is binding.
Scope (write only here): `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h1_i2_close_r16` (module prefix `I2C`).

Targets, in this order:
T1. `connectorTarget_holds` and `assemblyTarget_holds` for the frozen `ConnectorTarget`, `AssemblyTarget`
    (namespace `Poincare4D.H1.Handle.H1I2.ARCTransport`; statements in the arc scope's `ARCTransportStatements.lean`).
T2. `arcSiteLeaf_holds : ArcSiteLeaf U` with NO hypotheses (via the accepted consumer: `arcSiteLeaf_of_neat_transport` /
    `arcSiteLeaf_of_transportTargets` and the proved `seedTarget_holds`, `neatMoveTarget_holds`, `JoinedTipsTarget`, `EndTarget`).
T3. `i2GeometryW_holds (R : OriginalRealization U) : i2GeometryW R` with NO hypotheses (via `i2GeometryW_of_arc` /
    `i2GeometryW_of_arc_network`, `disjointPaths_holds`, `networkLeaf_holds'`, `graphReplacementLeaf_holds`,
    `componentTransferLeaf_holds_unconditional`).
First 15 minutes: write `LANE_STATUS.md` — for each of the six transport statements and for T2, T3: the theorem that proves it
(name, file, integration commit) or the exact residual; look in `integration/research/git_codex/lead_h1_arc_*`,
`lead_h1_i2_geometry`, the task records `integration/coord/resumptions/20261118-return/20261118T141003Z/H1-arc-connector` and
`…T141409Z/H1-arc-assembly`, and unintegrated work in `/Users/zeng/Lean4D-worktrees/codex-arc-assembly` and `codex`.
Route recorded by the previous lead for `ConnectorTarget` (verify before relying on it): the axial height identity of the supplied
`TargetCollar` gives axial derivative −1 of `N.ρ ∘ chart.symm`, including the one-sided endpoint at depth 0; compactness gives one
uniform small tangential offset keeping the height derivative negative on the whole interval (strict exterior, immersion, terminal
transversality for the same cut-off graph); endpoint compact separation and the middle avoidance lemma give intersection with the
prepared seed exactly at its tip. For `AssemblyTarget`: two positive affine speed changes meeting at the fraction
`D.d / (D.d + connector.d)`; the shared germ has the same axial depth from both halves.
If T1 is already integrated, go straight to T2 and T3. Done = T3 compiled officially plus a throwing audit module `I2CAudit`
(exact types of T2, T3; closure axioms). If a target cannot be closed, deliver the compiled reduction with the residual frozen.
