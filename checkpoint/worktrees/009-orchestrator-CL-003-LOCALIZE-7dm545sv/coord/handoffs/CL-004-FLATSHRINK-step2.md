# CL-004-FLATSHRINK handoff — Theorem 7.2 for null families of flat 2-cells (§8 Step 2 form)

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18.

| item | value |
|---|---|
| proof commit (candidate) | `c05f1aec8ee1f26ae6f97b58d56972c32b0b0c2c` |
| base | `755e6af3295cd81e30ffa411ba5101db31fbc39d` |
| contract | `coord/tasks/CL-004-FLATSHRINK.md` (in the proof commit) |
| inbox envelope | `coord/orchestrator/inbox/CL-004-FLATSHRINK.json` (`proof_submission`, dependencies `["CL-003-STARLIKE", "CL-004-STARCELL"]`) |
| new source | `research/git_claude/shrinking/FlatCellShrinking.lean` sha256 `c840404b389d…` (full value in the envelope) |
| unchanged dependencies listed for the gate | the ten files of CL-003-STARLIKE and CL-004-STARCELL |
| audit module | `coord/milestones/CL-004-FLATSHRINK/20261018T075950Z/AllOwned.lean` sha256 `9d7742f105e29781ca4dac003e1fc1a64c6447dc4c7eac42bc4386b1a2b6ace8` |

## Verification (author gate, not peer acceptance)

`python3 tools/lean_check.py --task CL-004-FLATSHRINK` on the eleven files in dependency order →
`AUTHOR_KERNEL_PASS_PENDING_PEER`, 400 owned declarations, all on subsets of `[propext, Classical.choice, Quot.sound]`,
no `sorry`, zero diagnostics, Lean 4.35.0, pinned read-only caches. Status: **author_verified only**.

## What is proved

`shrinkable_of_countableNull_of_flatTwoCells` and `nearHomeomorphism_of_countableNull_of_flatTwoCells`: for a
continuous (surjective) `π` between compact metric spaces with finitely many fibres of diameter `≥ δ` for every `δ`
and every nondegenerate fibre a flat 2-cell (`IsFlatTwoCell`), `π` is shrinkable / approximable by homeomorphisms.
This is Freedman's Step 2 sentence ("apply Theorem 7.2 … a flat cell is certainly a star-like equivalent set … the
collection is null") in the compact constant-ε form; two-line composition of the merged CL-003-STARLIKE and
CL-004-STARCELL.

## Not claimed

Lemma 8.1 (flatness of `α₁(d)` after Step 1), the design D6, Steps 1 and 3 of §8.
