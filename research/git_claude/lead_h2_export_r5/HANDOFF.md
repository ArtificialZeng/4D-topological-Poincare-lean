# HANDOFF — LEAD-CL-H2-EXPORT-R5 (§10 H2 export on triad contract R5.1)

Status: **COMPLETE as a design package** (2026-11-13). The original theorem is INCOMPLETE; `H2TargetR5` is OPEN; nothing here constructs a chunk.
Directory: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h2_export_r5`

## Read in this order
1. `REPORT.md` — result, answers to the earlier reviews, limits, supplier finding.
2. `SPEC.md` — Freedman's blueprint (page/line) and the field-by-field representation on R5.1.
3. `source/H2R5Target.lean` — the frozen statements.
4. `REINDEX.md` — the edit for every consumer file; `PROOF_DAG.md` — leaves of `H2TargetR5`.

## Official builds (all exit 0; receipts in `build/`)
`H2R5Target-001`, `H2R5Lemmas-001`, `H2R5Sanity-001`, twelve `H2R5Port*-001`, `H2R5Reindex-001/-002`, `H2R5Audit-001/-002`, `H2R5PortAudit-001`.
Current sources match the latest receipt of every module. Rebuild order: Target, Lemmas, Sanity, PortPhases, PortAction, PortTarget, PortSkeleton,
PortPostPassRaw, PortPostPassTower, PortBridgeTarget, PortBridge, PortTransport, PortOneChunk, PortTrajectory, PortReductions, Reindex, Audit, PortAudit.
The two audits take about 80 s each; give the shell at least 5 minutes.

## Needs a decision by the lead
- **Supplier defect.** `PlacementGeometryR2` refers to three constants of `Poincare4D.PlacementContract` (`EdgeFilled`, `EdgeFillSource`,
  `edgeFillRel`) that no loaded module defines (REPORT §6, probe run 042). The request bridge and H6 closures cannot be walked until it is rebuilt.
  When it is fixed, `H2R5PortAudit` throws on purpose ("Pinned supplier defect no longer reached"): delete the exception there.
- **Convention.** The export forces the legacy chunks to have disjoint faces (opened junction). See REPORT §5 item 3.
- **Slab convention** (PROOF_DAG leaf A2) must be decided before H2 work starts; `inTailTarget5` and `slabFacesTarget5` depend on it.
- **Consumer edit.** The consumer packages are unchanged. A worker must apply `REINDEX.md` (one binder token per line listed) and re-pin the audit.

## Not done / open
- No instance with handles; no instance of `SmoothRealizationR5`, `PresentationExportR5`, `BlueprintR5`.
- No adapter into the OLD `BlueprintR3` (impossible by the corner obstruction); the adapter is against the re-indexed `H2TargetR3`.
- Review of this package has not happened.

## Housekeeping
- `dev/port/gen.py source` regenerates `source/H2R5Port*.lean` byte for byte from the read-only supplier sources.
- `FILES.sha256` lists the hashes of all sources and documents (written before this file's final edit).
- Probe runs are archived in `dev/probe/runs/` (45 runs; 033 and 044 were killed and are not evidence).
