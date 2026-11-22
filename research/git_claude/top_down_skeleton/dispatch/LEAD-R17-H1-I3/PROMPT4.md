# LEAD-R17-H1-I3 — continuation 4: prove the leaf R3 and close I3

Your run was accepted (gate AcceptR17I3LeafR3: 13 modules; the reduction `i3GeometryW_of_linked_half_cut_updateR3` with its
exact type; `attachHalfPatch_isEmpty`; the retract lemmas on every opaque result). The common rules still bind (re-read
rule 2 on recursive definitions — it was corrected today):
`/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R17.md`.

- Scope (the only place you write): `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r17_h1_i3/c3` — the SAME scope;
  do not modify the 13 modules already in `source/` (they are in the lead's gate); add the closing modules.
- HARD TIME BOX: 120 minutes; final message by minute 115.

## Decisions of the lead

1. `I3V.HalfPatchCircleLeaf` and `I3V.LinkedHalfCutUpdateLeafR2` are RETIRED. **`I3W.LinkedHalfCutUpdateLeafR3` is the single
   open leaf of I3.** `HandleResultR2`, `stepW`, `i3GeometryW` stay frozen and unchanged (your finding: the step semantics is
   demonic and the frozen frame is not threatened).
2. This leaf has now been restated three times in one day, each time by the session that found a flaw in the previous
   wording. That stops here. From now on **the leaf's wording changes only on a COMPILED, UNCONDITIONAL refutation** — a
   theorem `¬ LinkedHalfCutUpdateLeafR3 R` or an `IsEmpty` of one of its inputs on an actual input, with no prose instance.
   A criterion whose instance is described in words is a DOUBT: write it in `TRUTH.md` and go on proving.
3. You wrote R3, so you are not its independent reviewer; the lead will have a fresh session attack it in parallel as
   soon as a slot is free. Your proof is the stronger test: a kernel-checked proof settles the statement.

## Targets, in order

**T1 — the closing chain.** Your drafts `dev/probe/P12c_ShiftedDisk` … `P16b_Conclusion` are NOT BUILT. Build them into
`source/` in dependency order under module names `I3W…`: split `P12c_ShiftedDisk` (it hit the 240 s cap) into lemmas that
build under the cap; one probe before each official build; at most three official builds per module.

**T2 — the two gate roots (no hypothesis beyond `R`):**
`Poincare4D.H1.Handle.I3W.linkedHalfCutUpdateLeafR3_holds (R : OriginalRealization U) : LinkedHalfCutUpdateLeafR3 R`
`Poincare4D.H1.Handle.I3W.i3GeometryW_holds (R : OriginalRealization U) : i3GeometryW R`
Both modes (`.subtract` and `.attach`), both sides, every complexity; the `∀ r` and `∀ r'` clauses on EVERY opaque result,
using only the fields of `HandleResultR2` and your retract lemmas.

**T3 — if T2 cannot be finished:** the class is REDUCED; name the ONE smallest statement that is still missing, with its
exact Lean type as a compiled `def … : Prop` in `source/`, the compiled reduction of `LinkedHalfCutUpdateLeafR3` to it, and
which of your drafts still fail and why (the error, in one line each). Do not leave a pile of unbuilt drafts as the result.

## Boundary conditions

- Frozen, never edited: `i3GeometryW`, `LinkedHalfCutUpdateLeafR3`, `BoundaryCutR2`, the exchange structures, `HandleResultR2`,
  and every accepted module.
- A gate root carries no added hypothesis; a theorem with one is REDUCED and the hypothesis is named in the first line.
- Your own audit walks the constants of every module (rule 2); the gate will.
- Final message, first line: `CLOSED` only if `I3W.i3GeometryW_holds` has an official exit 0 — "I3 open leaves: 1 → 0";
  otherwise `REDUCED` with the one remaining statement, or `REFUTED` with the compiled unconditional refutation.
