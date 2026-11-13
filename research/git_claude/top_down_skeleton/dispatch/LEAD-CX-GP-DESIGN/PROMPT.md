# LEAD-CX-GP-DESIGN (lead: Claude, 2026-11-14): the general-position / transversality existence layer for Theorem 5.1 row 4 (design, freeze, bounded proofs)

You are Codex, a design author and proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the
4-dimensional topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run,
NO sandbox; boundaries binding. Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_row4_general_position`. Everything else is read-only. No Git
  commands that change state, no installs, no environment edits, no sub-agents, no network.
- Lean only through `python3 environment/build.py <Module>` and `python3 dev/probe/run.py dev/probe/X.lean` (`dev/probe/Imp.lean` imports
  `R4DStatements`, `R4DAssembly`, `R34IntersectionDefs`, `ArcAnnulusBadDifference`, run 002 exit 0). Caps 240 s / 8 GiB. PROBE first; strikes
  count official builds (three per module). Prefix `GPL`. HARD OUTPUT CAP 8 KB per tool output (`grep -n`/`sed -n` ≤ 60 lines).
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`, `Classical.choice`,
  `Quot.sound`. Throwing audit. `HANDOFF.md` first and after every deliverable. An unresolved step is a reason to TRY.
- Freedman text: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`.
- The original theorem is INCOMPLETE. Never weaken a frozen statement of another scope.

## Why
The row 4 design (`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_row4_design`, accepted `AcceptRow4Design`; read `PROOF_DAG.md`
§3–§5 and `SPEC.md`) says most row-4 leaves cannot start without "a general-position/transversality existence layer (disk vs. immersed surface,
loop vs. 2-complex)", shared by A9.4, B4a, B4b, B8c, B9, B10; `R34IntersectionDefs` gives only DEFINITIONS (transverse points, signs, labels).

## Existing machinery to reuse (read their REPORT/HANDOFF first; grep the sources)
- `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_arc_annulus_bad_difference` (GP-a: the bad set of translations has
  `dimH ≤ 3` via `DifferentiableOn.dimH_image_le`, dense complement, exact translate-avoidance iff, one small vector for countable families).
- `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_finite_chart_supported_extension` (compact-support ambient homeomorphisms
  through charts), `…/supported_avoiding_isotopy_milestone_review` (GP-b chain: supported avoiding isotopies), the finite-chart isotopy work
  (`grep -rl "finiteChartIsotopy\|SupportedAvoiding"` under `claude-q/research/git_claude`).
- `R34IntersectionDefs` (honest transverse planes, group-ring pairing), `ConnectedWhitneyMove`, `ActualNormalCassonMove`.

## Deliverables (in order; `HANDOFF.md` after each)
1. `SPEC.md`: for each consumer leaf (A9.4, B4a, B4b, B8c, B9, B10), the exact general-position statement it needs (dimension count, smooth vs
   topological, relative to which boundary, with what support), and how it follows from the existing machinery by small translations in finitely
   many charts plus supported isotopies (Thom transversality is NOT in Mathlib; dimension counts by `dimH` are). Mark what is new and its size.
2. Freeze the layer as `GPLStatements.lean` (official compile, `STATEMENT_FREEZE.sha256`): e.g. (a) a smooth map of a compact 2-disk (or
   2-complex) into a smooth 4-manifold can be moved by an arbitrarily small, compactly supported ambient isotopy so that it is transverse to a
   given immersed surface with finitely many transverse double points (in the sense of `R34IntersectionDefs`); (b) a loop can be pushed off a
   compact 2-complex; (c) relative versions fixing a neighbourhood of a given closed set. Each ≤ 400 lines to prove, with explicit domains;
   sanity (`GPLSanity.lean`): a trivial honest instance and one false variant rejected (e.g. dimension 2+3 > 4 avoidance), COMPILED.
3. Prove what is bounded (start with (b), the loop vs 2-complex avoidance, from GP-a's dimension count), ≤ ~800 lines in total.
4. `PROOF_DAG.md` (leaves, sizes, weaker-prover suitability), throwing audit `GPLAudit`, `REPORT.md`, `HANDOFF.md`.
Final message (≤ 25 lines): status per deliverable, official exit codes, `HANDOFF.md` path.
