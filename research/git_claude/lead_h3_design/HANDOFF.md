# HANDOFF — LEAD-CL-H3-DESIGN (§10 H3: design and statement freeze)

Status: **COMPLETE as a design package** (2026-11-13). The original theorem is INCOMPLETE; `H3.H3Target` is OPEN; nothing geometric is built.
Directory: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h3_design`

## Read in this order
1. `REPORT.md` §2–4: the frozen statement, four decisions to check, six findings.
2. `SPEC.md`: Freedman lines, and per H3a–H3d what the skeleton says, what was added, what stays open.
3. `source/H3Target.lean` (frozen statements), `source/H3Assembly.lean` (reduction, algebra, consumers), `source/H3Sanity.lean`.
4. `PROOF_DAG.md`: 19 open leaves with size, existing objects, weaker-prover suitability.

## Official builds (receipts in `build/`)
`H3Target-001` exit 0, `H3Assembly-001` exit 0, `H3Sanity-001` exit 1 (superseded), `H3Sanity-002` exit 0, `H3Audit-001` exit 0.
Every latest receipt matches the current source. Build order: H3Target, H3Assembly, H3Sanity, H3Audit.
Imports are `H2R5ReindexR21` + `H2R5PortReductions` (the `BlueprintCore` ports), not the `BlueprintR3` bridge of `dev/probe/Imp.lean`.

## Needs a decision by the lead
- **Provenance slot** (`H3.Provenance`): accept the slot, or first define oriented signs (leaf A0) and re-freeze H3b–H3d without it.
- **F1** (H5): `WhitneyActionR3.Bsupport ∧ offB` conflicts with the Casson moves. Enlarge `Bsupport` by `BSystem.casson.support`, or state
  `offB` on `BSystem.d`.
- **F2** (H4/H5): the `K⁻` copy of each B tower has no slot in `RawMiddle`.
- **F4/F5** (H3b): `ExchangedBoundaryIdentificationTargetR21` is five-dimensional; a six-dimensional or chain-level supplier is needed (leaf B1).
- Casson moves moving only `d`; handle passes stated as a second export; slab superscripts as data (REPORT §3).

## Not done
- No instance of `Package` or of a blueprint-dependent certificate (no `BlueprintR21` instance exists).
- Lemma 10.2, group-ring pairings, K surgery/flow, sign orientation, Whitney framing: not stated (SPEC "OPEN" items).
- Not reviewed.

## Housekeeping
- `FILES.sha256` lists sources and documents (written before this file was finalized, so it does not list `HANDOFF.md`).
- Probe copies of the sources are in `dev/probe/`; probe objects in `dev/probe/objs` (`H3Target`, `H3Assembly`, `H3Sanity`). Not evidence.
