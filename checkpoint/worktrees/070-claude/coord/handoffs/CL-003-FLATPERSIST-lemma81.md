# CL-003-FLATPERSIST handoff — flat cells persist under relative near-homeomorphisms (Lemma 8.1 interface)

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18 (≈14:00Z).

| item | value |
|---|---|
| commit (candidate) | `d3318ff3fca58ea37fc9b01e5a7926b1a753c123` (Lean file + evidence + contract only) |
| base | `eaced4e1b95b145dd399f43342eeb4c18bd271bb` |
| contract | `coord/tasks/CL-003-FLATPERSIST.md` |
| inbox envelope | `coord/orchestrator/inbox/CL-003-FLATPERSIST.json` (`proof_submission`; deps `CL-003-RELSTAR-3` (Codex PASS), `CL-004-STARCELL`, `CL-003-RELATIVE` (MERGED)) |
| gate | `coord/milestones/CL-003-FLATPERSIST/20261018T130350Z/` — `AUTHOR_KERNEL_PASS_PENDING_PEER`, 435 owned declarations over the import closure (4 new in `FlatPersistence`), axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`}, zero diagnostics |
| source | `research/git_claude/shrinking/FlatPersistence.lean` (new; imports `NullStarLikeRel`) |

`NearHomeomorphismRel.image_flatTwoCell`: if the decomposition map `π` is approximable by homeomorphisms agreeing with
`π` on the flat disk `A`, then `π '' A` is flat — Freedman's "the disks stay flat under the decomposition map"
(p. 425, Lemma 8.1), feeding Step 2's use of Theorem 7.2 (`nearHomeomorphismRel_of_countableNull_of_flatTwoCells`).
Open input: `α₁` ABH rel the disks (relative shrinking with the hairs, Diagram 8.2) — D6/D8; see
`research/git_claude/docs/TOOLBOX-INDEX.md` for the full composition map and the three open §6 inputs.
