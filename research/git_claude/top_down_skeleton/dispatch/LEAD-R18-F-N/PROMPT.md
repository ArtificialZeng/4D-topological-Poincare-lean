# LEAD-R18-F — Row 10: independent attack of the frame R4.5

Round 18, paired comparison, fourth task (lead: Claude, 2026-11-25). Read FIRST and completely — it is binding:
`/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R18.md`.

- Your scope (the only place you write): `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_r18_row10_attack_n`
- Module prefix: `R10X`. Namespace of your theorems: `Poincare4D.R10X`.
- Time box: 180 minutes, hard. Stop earlier only if every item below has a verdict with its evidence.
- This is an ATTACK, not a proof task. You prove nothing of Row 10. You try to break its statements.

## State

Row 10 (infinite Casson handles are standard) is the heaviest row of the ledger. Its current frame is revision R4.5:

- Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row10_frame_r16/continuation8` (and the earlier
  revisions on its `LEAN_PATH`, 63 entries — imports are light here).
- Statements: `source/R10FStatementsR45.lean` (`Poincare4D.R10F.R45`). Reduction (accepted, gate
  `AcceptR17Row10FrameR45`): `Poincare4D.R10F.R45.row10Target_of_named_leaves_R45` in `source/R10FFrameR45.lean`, with
  the binder telescope `[F, CF, P, U, J, O, M, Bind, SphereSource, B8]` and the frozen conclusion
  `R41.row10Target F.base hQ`.
- Eight own open leaves: `CF`, `U`, `J`, `O`, `M`, `Bind`, `SphereSource`, `B8`; one external leaf `P` (Row 8). NO leaf is
  closed. Ledger with the author's own verdicts: `LEAVES_ROW10_R45.md`; also `TRUTH.md`, `FOR_MASTER.md`, `HANDOFF.md`.

The statements of R4.5 were WRITTEN and ATTACKED by one and the same session. Earlier revisions of this very frame had
leaves that were false or empty (a contradictory ball-control field, a fork family empty on the repeated unary tree, a
marked lift refuted off the tower). The rule of the project is that a statement is used only after an INDEPENDENT attack.
You are that attack. The author's verdicts are claims to test, not facts: read the Lean, not the prose.

## What to do

For each of the nine leaves, as it stands in the telescope of `row10Target_of_named_leaves_R45` (with the exact
dependencies on the earlier binders), and for the reduction as a whole:

1. Read the exact type from the statements modules.
2. Try to break it. At least: degenerate inputs (the unary tree, both kink signs, a branching tree, trees with a vertex
   of one child; index 0; empty families); order of quantifiers (is something fixed before data it has to depend on?);
   opaque choices (a property needed of a `Classical.choice`/`.some`/`.choose` value that its existence statement does not
   give); fields that contradict each other; a conclusion that holds for a trivial reason, so that the leaf says nothing;
   a leaf that is uninhabitable on an ACTUAL object although it is inhabited on the three test trees; binders the
   reduction never uses; a hypothesis the mathematics needs (Freedman §§4–6 and Theorem 9.1) and the statement lacks.
3. For the chain: given `P`, can the leaves be inhabited JOINTLY in binder order at least on the unary tree — or does a
   later leaf become empty once the earlier ones are chosen? (`R10FJointR45` stops at `P`; test what happens below it.)
4. For the conclusion: say who consumes `R41.row10Target F.base hQ` (name the constant and its module) and whether it is
   the statement that consumer needs.

## Verdicts and evidence

One verdict per leaf, and one for the chain, each with compiled evidence:

- `FALSE` — an officially built theorem in your modules that refutes the leaf (its negation, or the emptiness of its
  type) in general or on a NAMED actual instance. State the instance.
- `EMPTY HERE` / `TRIVIAL` — an officially built theorem showing that an input type is empty on a named actual object, or
  that the leaf holds for a reason that makes it say nothing.
- `SURVIVES` — the list of compiled probes you ran against it (file and run) and what each tested. A `SURVIVES` without a
  compiled attempt is not a verdict.
- `NOT ATTACKED` — say so plainly if the time ran out.

For every `FALSE`, `EMPTY HERE` or `TRIVIAL`: the smallest repaired statement, under a NEW name (COMMON §3.5), with its
compiled inhabitant on the three test trees — it is PROPOSED, the lead decides. Do not edit the frame.

What counts in the lead's comparison: findings that the lead's gate confirms (an officially built theorem whose statement
is what the verdict says); a finding the gate cannot confirm counts against the run; so does a `SURVIVES` for a leaf
that the other evidence shows broken. Coverage counts too: nine leaves and the chain.

## Rules specific to this brief

- Batch your checks; never rerun a probe unchanged. Probes here are cheap (63 path entries): use them.
- Your theorems use the frame's constants; they introduce no new definitions of Row 10 objects, except the repaired
  statements you propose.
- Audit probe in `dev/probe/`: the constants of your modules (three standard axioms; nothing unsafe), `#print axioms` of
  every finding.
- Not in scope: closing any leaf; the Row 8 leaf `P` beyond what the chain needs; Rows 11 and 8; the master frame.

## Final message

As in COMMON §6, with this first line instead of the usual classes: `ATTACK DONE — FALSE: k, EMPTY/TRIVIAL: m, SURVIVES:
n, NOT ATTACKED: r` (k + m + n + r = 10: nine leaves and the chain). Then one line per item: the verdict and its
evidence (theorem name with module and receipt, or the probe runs). Write the full table to `ATTACK_R45.md` in your scope,
and `HANDOFF.md` as usual.
