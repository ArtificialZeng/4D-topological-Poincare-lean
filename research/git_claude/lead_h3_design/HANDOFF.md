# HANDOFF — LEAD-CL-H3-DESIGN, revision 3 (re-review RR1–RR5 with decisions D-RR1..D-RR5)

Status: **REVISION 3 COMPLETE as a design package** (2026-11-13). The original theorem is INCOMPLETE; `H3.H3StatementR3` is OPEN.
No lead decision is overridden. Directory: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h3_design`.
Earlier handoffs: `HANDOFF_R1.md`, `HANDOFF_R2.md`.

## Read in this order
1. `REPORT.md` §2 (decisions applied) and §3 (six points to check).
2. `SPEC_R3.md` (§0 decisions and reservations; §1–5 per RR item).
3. `OWNER_EDITS_R3.md` (H2, bridge, H4, H5, H6).
4. `source/H3TargetR3.lean` (frozen, `STATEMENT_FREEZE_R3.sha256`), `source/H3AssemblyR3.lean`, `source/H3SanityR3.lean`.
5. `PROOF_DAG.md`, last section.

## Official builds (receipts in `build/`), all exit 0
`H3TargetR3-002` (current; `-001` superseded by a rename), `H3AssemblyR3-001`, `H3SanityR3-001`, `H3AuditR3-001`.
Build order: H3Target, H3Assembly, H3Sanity, H3TargetR2, H3AssemblyR2, H3SanityR2, H3TargetR3, H3AssemblyR3, H3SanityR3, H3AuditR3
(the audit takes about 110 s). Revisions 1 and 2 are unchanged.

## Needs a decision or action by the lead
- `plus_transport` (D-RR4a): frozen as decided; its satisfiability for a real Whitney motion is unchecked (REPORT §3.1).
- Chunk `0`: towers of `B_0` moved by the K⁺ handle; three-handles of `B_0` in no exchanged block.
- `excisionTargetR3`: needs a paper proof from the fields of `CellularExportR3` before it is given to a prover; the fields may have to
  be strengthened (triangularity).
- Owner edits (not applied): `OWNER_EDITS_R3.md`.
- The frozen top statement is named `H3StatementR3`, not `H3TargetR3` (name clash with the skeleton port).

## Not done
- No blueprint-dependent instance; all checks are conditional.
- Not reviewed.

## Housekeeping
- `FILES.sha256` lists all sources and documents except this file.
- Probe copies and objects are in `dev/probe/`; not evidence.
