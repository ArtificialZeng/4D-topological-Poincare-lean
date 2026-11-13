# HANDOFF — LEAD-CL-H2-EXPORT-R5, revision 2.1 (§10 H2 export on triad contract R5.1)

Status: **REVISION 2.1 COMPLETE** (2026-11-13). Design package only. The original theorem is INCOMPLETE; `H2TargetR21` is OPEN; no chunk is built.
Directory: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h2_export_r5`

## Read in this order
1. `REPORT.md` §0 — what revision 2.1 changed, per review item, with evidence and limits. §1–8 describe revision 1.
2. `SPEC.md` §6 (revision 2.1), and the R3 paragraph after D1 in §2.
3. `source/H2R5TargetR21.lean` — the current frozen statements. `source/H2R5Target.lean` is the revision 1 freeze, unchanged (sha256 `a247ee73e771…`).
4. `REINDEX.md` (§3 has the two added lines, §7 the R2.1 names); `PROOF_DAG.md` (last section).

## Official builds (all exit 0; receipts in `build/`)
Revision 1: `H2R5Target-001`, `H2R5Lemmas-001`, `H2R5Sanity-001`, twelve `H2R5Port*-001`, `H2R5Reindex-002`, `H2R5Audit-002`, `H2R5PortAudit-001`.
Revision 2.1: `H2R5TargetR21-001`, `H2R5LemmasR21-001`, `H2R5SanityR21-001`, `H2R5ReindexR21-001`, `H2R5AuditR21-001`.
Every latest receipt matches its current source. Build order for 2.1 (after revision 1): TargetR21, LemmasR21, SanityR21, ReindexR21, AuditR21.
The audits take about 80 s each; give the shell at least 5 minutes.

## Needs a decision or action by the lead
- **Should the slab Props be load-bearing?** `H2TargetR21` = class-to-tail ∧ provenance, as reviewed. `slabConventionR21`, `slabFacesTargetR21`,
  `inTailTarget5R21`, `middleLevelRegularTarget` are separate. Conjoin them in a later revision if wanted.
- **`middleLevelRegularTarget` is supplier work** (R5.1 triad owner): freeze it with the one-handle sided instance (PROOF_DAG leaves B3a, F1). The sign
  convention for intersections must be fixed first.
- **Supplier defect, unchanged:** `PlacementGeometryR2` refers to three undefined constants of `Poincare4D.PlacementContract` (REPORT §6). When fixed,
  `H2R5PortAudit` throws on purpose; delete its exception.
- **Consumer edit not applied:** the consumer packages are read-only for me. A worker applies `REINDEX.md`, including the two lines of review R1
  (`Section10SkeletonAuditR3.lean:103`, probe `RegressionGuardsR3.lean:37`).

## Not done / open
- No instance with handles; none of `SmoothRealizationR5`, `PresentationExportR21`, `BlueprintR21`, or of the Props that need a blueprint.
- `MiddleLevelRegular` does not state orientation agreement of the signs.
- Revision 2.1 has not been reviewed.

## Housekeeping
- `dev/port/gen.py source` regenerates `source/H2R5Port*.lean` byte for byte. `FILES.sha256` lists all sources and documents (written before this file).
- Probe runs in `dev/probe/runs/` (56 runs; 033 and 044 were killed and are not evidence). `dev/probe/objs` holds no objects of this package.
