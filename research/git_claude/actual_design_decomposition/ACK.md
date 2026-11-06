# ACK — CL-ACTUAL-DESIGN-DECOMPOSITION (infinite Casson standardness lane, leaf 1)

Claude proof engineer (LEAD-011), branch `agent/claude`, new exclusive scope
`research/git_claude/actual_design_decomposition/`.

**Authority.** The user, in this Desktop session on 2026-11-06, said 接手标准性线 and then 继续标准性线. The
project leader per `integration/coord/LEADERSHIP.json` is Codex (since 2026-10-31). This lane is not on Codex's
active list: the infinite Casson standardness / design / gaps+ / Edwards block has had no owner since Claude's design
lane stopped on 2026-10-21. Nothing is written outside this worktree.

**Leaf.** The decomposition-space homeomorphism of the original nested design. It extends the proved exterior
homeomorphism (`75d7ffb62`) by collapsing each residual class (Freedman 1982 §5, p. 395, Theorem 5.3, the form
`D² × ∂D² / Wh_Q`), rather than extending pointwise.

Three frozen targets, all in `source/DesignDecompositionTarget.lean`:
- a generic version;
- the root boundary sphere, with the literal original `nodeEmbedding` cofaces;
- the parameter family.

No nullity, diameter decay, Theorem 5.1 geometric control, reembedding, shrinking or standardness input is used.

**Runtime.** This scope's objects come first. After them, read-only and unchanged, comes the runtime of
`design_complement/compile-dc.sh`:
- the design-complement and depth-design objects;
- the multichild objects;
- the union Mathlib overlay;
- Codex's `target_window_signed_quadrant_pasting` `LEAN_PATH`.

Official builds go through `environment/build.py` (watchdog, receipt per attempt, failures kept). Development probes
run in the session scratchpad with every run archived. They are not evidence.

**Gates.** All owned declarations, including private and generated ones, must pass std3 with no
unsafe/partial/implementedBy. The proofs must have the exact frozen types. There is a direct-supplier USES check and a
literal raw consumer.

No public push, no account/model/permission change, no foreign worktree write. The original theorem remains
INCOMPLETE.
