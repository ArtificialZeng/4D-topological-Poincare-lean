# HANDOFF — LEAD-CL-H3-DESIGN, revision 2 (answer to review R1–R8)

Status: **REVISION 2 COMPLETE as a design package, R7 PARTIAL** (2026-11-13). The original theorem is INCOMPLETE; `H3.H3TargetR2` is OPEN.
Directory: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h3_design`. Revision 1 handoff: `HANDOFF_R1.md`.

## Read in this order
1. `REPORT.md` §1 (status per item) and §3 (six points to check).
2. `SPEC_R2.md` (per item: stated / proved / argued / open; corrected citations in §0; changed leaves in §9).
3. `source/H3TargetR2.lean` (frozen, sha256 `00bddfb059d4…`), `source/H3AssemblyR2.lean`, `source/H3SanityR2.lean`.

## Official builds (receipts in `build/`), all exit 0
`H3TargetR2-002`, `H3AssemblyR2-002`, `H3SanityR2-002`, `H3AuditR2-002` (current). The `-001` receipts of the four are a superseded
first freeze. Build order: H3TargetR2, H3AssemblyR2, H3SanityR2, H3AuditR2 (the audit takes about 80 s).
Revision 1: unchanged (`H3Target-001`, `H3Assembly-001`, `H3Sanity-002`, `H3Audit-001`).

## Needs a decision or action by the lead
- **R7:** `exchangedChainTarget` enforces Q3(1) and Q3(3); Q3(2) is only the conclusion `Excision`. A cellular complex of `(W,V)` is
  missing. See the parity question in `SPEC_R2.md` §7 before commissioning B1.
- **Owner edits:** bridge (`K⁻` slot), H4 (`MinusReturned`), H5 (`BsupportR2`, `Bcoordinate_action` for the `K⁻` charts),
  H2 (`EvenConvention`, oriented signs in `MiddleLevelRegular`).
- **Check two readings:** tower images are disjoint from the sheets; odd `i` is upright.

## Not done
- No blueprint-dependent instance. Orientation data are not derived from `W`. `KIsSurgery` is necessary-only.
- `PROOF_DAG.md` not rewritten (citations corrected; new leaves in `SPEC_R2.md` §9).
- Not reviewed.

## Housekeeping
- `FILES.sha256` lists all sources and documents except this file.
- `dev/SPEC_R1_before_R8.md`, `dev/PROOF_DAG_R1_before_R8.md`: revision-1 documents before the citation fix.
- Probe copies and probe objects are in `dev/probe/`; not evidence.
