# LEAD-R17-A9 — continuation 3: build the tail, deliver the two closed terms

Your continuation 2 ended with neither inhabitant built; the 12 modules you did build are being gated by the lead as they
stand. The common rules still bind (re-read rule 2 on recursive definitions — it was corrected today):
`/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R17.md`.

- Scope (the only place you write): `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_a9/c2` — the SAME scope;
  do not modify the 12 modules already in `source/` (they have receipts and are in the lead's gate); add the tail modules.
- HARD TIME BOX: 100 minutes; final message by minute 95.

## Decisions of the lead

1. **The derived support is ADOPTED**: `joinSupportR2 a = joinSupport a ∪ {z | outerRadius (childCount Q 1 a) ≤ ‖z‖}` — one
   closed definition for every tree, port and sign, leaving the open child disk fixed. Your `SUPPORT.md` answer is recorded:
   nothing downstream in R3.2, R3 or R3.1 constrains `B`.
2. Your note on the old record's `core_image` (used in `R3CB4Initial`, `R3CB4InitialCrossings`, `R3CB5LowerGerm`) is the
   kind of fact the lead needs: keep it, and extend it in T3 below.

## Targets, in order

**T1 — the tail.** Move the ten drafts from `dev/unbuilt/` into `source/` one at a time, in dependency order
(`A9ZCollarSeam` first — you logged five one-line tactic fixes for it — then regularity, injectivity, the torus modules),
probe, fix, build officially. A draft is NOT BUILT until its receipt exists; do not report the count of drafts as progress.

**T2 — the two gate roots, CLOSED TERMS:**
`Poincare4D.A9Y.negativePinnedGeometryR2 : Row3GeometryR32 negativeUnaryTower negativePinnedR2.smoothStage joinSupportR2`
`Poincare4D.A9Y.positivePinnedGeometryR2 : Row3GeometryR32 unaryTower positivePinnedR2.smoothStage joinSupportR2`
If one field of the record cannot be supplied on a pin (for example `crossings`, `single`, or `core_regular` at a point
you had not met), say exactly which field and at which point, compile what you can prove about it, and deliver the term
with that ONE field as an explicit named hypothesis — class REDUCED, the hypothesis named in the first line.

**T3 — `GENERAL.md`** (one page, no proof; write it even if T2 is only REDUCED): (a) what of the collar construction is
per-port and carries over to an arbitrary low-nonterminal tree with several ports of both signs, and which clauses stop
being vacuous there (`core_disjoint`, `other_core`); (b) for the later port of B4/B5 from the old record to R3.2: for each of
the three old uses of `core_image` you found, the field or lemma of the new record and of your construction that replaces
it — or "nothing replaces it yet".

## Boundary conditions

Unchanged from continuation 2: frozen record and stage; one support, one pin per sign; an inhabitant counts only as a
closed term with an official exit 0; no B4/B5 work. Your own audit walks the constants of every module (rule 2).
Final message, first line: `CLOSED` only if BOTH terms are closed; otherwise `REDUCED` (name the hypotheses) or `NOT DONE`,
with, per sign, "inhabitant: yes/no" and the number of tail modules built / not built.
