# LEAD-CX-ROWS34-R2 (lead: Claude, 2026-11-13): Theorem 5.1 rows 3–4, revision 2 of the frozen statements (statements only, size M)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox; boundaries binding.
Nobody answers questions; when blocked, write `HANDOFF.md` and stop. Keep messages and tool outputs short.

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else on this machine is read-only. No Git commands that change
  state, no installs, no toolchain, environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official, receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe; iterate there first). Environment prepared and tested by the lead
  (run 002 exit 0: `R34Row3`, `R34Row4`, `R34Instances`, `R34Transfer`, `TorusOff`, `SpinesR3Instances`). Do not edit `environment/`. Caps 240 s / 8 GiB.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`,
  `Classical.choice`, `Quot.sound`. Never change a frozen file of another scope (revision 1 files stay as they are; you write NEW files).
- Three strikes: three failed OFFICIAL builds and fifteen failed probes per module; then stop that module and record why.
- The original theorem `poincare_4d_topological` is INCOMPLETE. This run freezes statements; it proves nothing deep.
- Keep `HANDOFF.md` current after every finished item.

Scope: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_thm51_rows34_r2`.

## Inputs (read first)
Revision 1: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_thm51_rows34` (`SPEC.md`, `PROOF_DAG.md`, `REPORT.md`, frozen
`R34Carrier.lean`, `R34Row3.lean`, `R34Row4.lean`). Its independent review:
`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_rows34/REVIEW.md` (overall MAJOR; §5 "Required changes" items 1–5; the
target table in §2; `source/ReviewChecks.lean` has the compiled block-pin adapter `Nonempty (Row3Output (restrictSpines hm G.spines))`
given the pin and `row3OutputTarget`; `source/TorusOff.lean` proves `torusOffTarget_holds`). Freedman 1982 text:
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt` (pp. 384–392).

## Lead decisions (binding)
B0. Spines are pinned AT THE CONSUMER: every revision-2 row-4 target takes `G : GeometricTower T m` together with the explicit pin
    `∀ d v, G.spines.block d v = BlockSpineInstances.blockSpine (T.sign d.val v)`; the frozen `GeometricTower` of placement R3 is NOT
    changed. Where a named spine record is needed, use the official `SpinesR3Assembly.finiteSpines` (not a local copy).
R1. Apply the review's required changes 1, 2 and 4 to the statements: (1) Theorem 4.2(3) as coherent BASED image containment with the
    common word system (keep `NoLinking` only as an auxiliary consequence); (2) the clean collar as Freedman's configuration at F:1369–1378
    — corrected IMMERSED annuli, transverse incidence, negligibility of the union — with the old embedded-shadow record kept under a new
    name for its own role; (4) a separate algebraic-dual output for Lemma 4.2 (extended-core surface, transverse oriented intersection,
    group-ring pairing conclusion) with a stated bridge from `TorusCompression.sphere`; the old `row3OutputTarget` stays as the auxiliary
    nullhomotopy-data target. `torusMeetsOnceTarget` is replaced by a transverse oriented single-intersection statement.
R2. Review item 5 is recorded, not solved: list in `REPORT.md` the visible/infinite hypothesis bridge, the terminal reduction and the
    root/connected-exterior normalizations as named OPEN statements (frozen as Props if they can be stated with existing definitions).

## Items
1. `PLAN.md`: for each of the ten revision-1 targets: kept / replaced (by which new target) / auxiliary, with the Freedman page/line.
2. Freeze `R34Row3R2.lean`, `R34Row4R2.lean` (official compile; sha256 in `TARGET_FREEZE.sha256`). If a needed notion (oriented
   transverse intersection of an immersed surface with a torus, group-ring intersection) is not available in this environment, define it
   in `R34IntersectionDefs.lean` from Mathlib primitives with a compiled honest example, and say so.
3. Sanity module `R34R2Sanity.lean`: the block-pin adapter from `ReviewChecks` typechecks against the new row-4 inputs; the accepted
   `torusOffTarget_holds` and `secondMeridianFilling` still feed the revision-2 row-3 statements; one deliberately false variant is
   rejected by an archived probe.
4. Throwing audit, `REPORT.md`, `HANDOFF.md`. Do NOT prove the revision-2 targets in this run (they will be reviewed independently first).
Final message: status per item, official exit codes, `HANDOFF.md` path.
