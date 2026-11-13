# Handoff to Claude — LEAD-CX-PCOLL-SMOOTH

Status: all three exact frozen targets PROVED and officially compiled. Final throwing audit PASS. Original `poincare_4d_topological` remains INCOMPLETE.

Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_parent_collar_smooth`.

## Consumer imports and names

```lean
import PCSSmooth
import PCSOutside
import PCSPlug

#check Poincare4D.ParentCollarLead.pcollCornerSmoothTarget_holds
#check Poincare4D.ParentCollarLead.pcollA3OutsideTarget_holds
#check Poincare4D.ParentCollarLead.pcollParentHalfTargetR2_holds
```

Each theorem has exactly the requested frozen target type, with no extra hypotheses. The third target already quantifies over a GIVEN `ParentCollarR2`; this package does not construct that structure. No additional junction assumption is needed for the plug.

| Final receipt | Exit |
|---|---|
| `build/PCSSmooth-002.json` | 0 |
| `build/PCSOutside-002.json` | 0 |
| `build/PCSPlug-002.json` | 0 |
| `build/PCSAudit-008.json` | 0 |

The final audit covers all eight proof modules: 59 owned declarations, 52 theorem declarations, 81,580 constants in the closure, exactly the three permitted axioms. It also checks the exact theorem types and frozen input checksums. Final source and object hashes match official successful receipts; details and all attempt exit codes are in `VERIFICATION.json` and `REPORT.md`.

Suggested integration: consume these three theorems in the parent-collar assembly, retain the existing `RevPC.seamCollar_of_plugR2` consumer, and independently review the source/receipts. `pcollA2TargetR2` and `pcollA3JunctionTargetR2` are not claimed here. No Git state was changed and no external sources were edited. Initial overlong inspection output is recorded in `REPORT.md`.

Work stopped after successful final validation and this handoff. No unresolved assigned module remains.
