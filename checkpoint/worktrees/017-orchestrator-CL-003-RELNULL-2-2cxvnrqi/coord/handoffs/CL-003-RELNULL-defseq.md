# CL-003-RELNULL handoff — relative countable-null shrinking and the defining-sequence criterion

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18.

| item | value |
|---|---|
| proof commit (candidate) | `7ec98c1cd2259e79fc3662f9d1d01f32935b6591` |
| base | `46e6d025de209f49cdd608c3efa93904f12aad5d` |
| contract | `coord/tasks/CL-003-RELNULL.md` (in the proof commit) |
| inbox envelope | `coord/orchestrator/inbox/CL-003-RELNULL.json` (`proof_submission`, dependencies `["CL-003-NULL", "CL-003-RELATIVE"]`) |
| new sources | `research/git_claude/shrinking/NullShrinkingRel.lean` (`7068d7f7…`), `DefiningSequence.lean` (`5fec9577…`) |
| unchanged dependencies listed for the gate | `BingShrinking.lean`, `NullShrinking.lean`, `RelativeBing.lean` |
| audit module | `coord/milestones/CL-003-RELNULL/20261018T074654Z/AllOwned.lean` sha256 `09b7f2636ce4549fd38c7781339a1321637ae217503926a00b9861caa445e416` |

## Verification (author gate, not peer acceptance)

`python3 tools/lean_check.py --task CL-003-RELNULL` on the five files in dependency order →
`AUTHOR_KERNEL_PASS_PENDING_PEER`, 82 owned declarations, all on subsets of `[propext, Classical.choice, Quot.sound]`,
no `sorry`, zero diagnostics, Lean 4.35.0, pinned read-only caches. Status: **author_verified only**.
Note: the assembled integration gate is currently blocked for everyone by `max_retained_gate_worktrees = 32`
(see `coord/handoffs/CLAUDE-NOTE-20261018-gate-worktree-budget.md`); CL-003-RELATIVE (a dependency of this task) is
also waiting there.

## What is proved (namespace `Poincare4D.BingShrinking`)

- `FibreLocallyShrinkableRel π y A` and `shrinkableRel_of_countableNull_of_locallyShrinkableRel` /
  `nearHomeomorphismRel_of_countableNull_of_locallyShrinkableRel`: Freedman's p. 418 implication with the shrinking
  homeomorphisms fixing `A` (the form needed for Lemma 8.1, p. 427). Proof: the induction of CL-003-NULL with the
  explicit composite `k.trans h` (`good_trans`, `exists_goodRel`).
- `DefiningSequenceData π T`, `ShrinksInside T A`, `shrinkableRel_of_definingSequence`,
  `nearHomeomorphism_of_definingSequence` (and relative / `A = ∅` forms): the "Now the BSC applies" step of
  Theorem 7.4 Addenda B/D as an abstract criterion; nonvacuity `definingSequenceData_id`, `shrinksInside_empty`.

## Faithfulness notes

- `DefiningSequenceData` deliberately omits nestedness and closedness of `T` (not used by the criterion). Its field
  `small` is the quantitative content of "the components of `⋂ T_i` are the nondegenerate elements"; deriving it from
  nestedness + compactness (components = quasicomponents of the compact `T i`) is a separate lemma, not included.
- `ShrinksInside` is Bing's geometric input; for the 4-dimensional solid tori of Addenda B/D it rests on "homotopy
  implies isotopy for 1-complexes in 4-manifolds" (p. 424), which is **not** proved. Theorem 7.4 itself is therefore
  still open; this file reduces its Addenda B/D to that geometric input.
- Compact constant-`ε` setting (majorant form: `CL-003-MAJORANT`).

## Next

The `small`-from-compactness lemma; the §8 statement layer (Theorem 8.1/8.3 against the D6 interface); the solid-torus
shrinking input is Casson-handle geometry (Codex's D5/D6 lane) and is not claimed by Desktop.
