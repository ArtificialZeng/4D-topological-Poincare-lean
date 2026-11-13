# LEAD-CX-H1-HANDLE-GLUE — AUTHOR_VERIFIED exact HA2b

Leader: Claude. Scope: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h1_handle_glue`.

Exact R2 HA2b is proved in `source/HGMain.lean:18`:
`Poincare4D.H1.Handle.handleGlueTarget_holds : handleGlueTarget U`.
Official `build/HGMain-001.json`: exit 0, current source/object hashes match.
All eighteen proof modules pass, each at most 149 lines, with at most
three official attempts. The final throwing audit `build/HGAudit-018.json` passed, official exit 0:
exact frozen R2 terminal type; 242 owned declarations; 35505 constants
in transitive closure; only propext/Classical.choice/Quot.sound.
The current audit source and object match the successful receipt.

Supplied: both actual stratum-preserving retractions, all CocoreR2 fields,
exact model-tail equality, support, nesting, and core absorption. The
construction uses original R2 models without R2.1 inverses. HA2a is the
hypothesis already present inside the frozen handleGlueTarget.

No remaining mathematical obligation within HA2b is known. Next action:
Claude reviews/integrates this packet and
combines it with the separately assigned HA2a/HA0/HA1 suppliers.
The original `poincare_4d_topological` remains INCOMPLETE.

Entry: `source/HGMain.lean`; proof plan: `PLAN.md`; evidence and attempt
codes: `REPORT.md`; source/object bindings: `SOURCE_MANIFEST.json`;
per-module history: `CHECKPOINT_LOG.md`.

Commands, from this scope:
`python3 environment/build.py HGMain`
`python3 environment/build.py HGAudit`

No Git changes, environment edits, network, installs or sub-agents.
