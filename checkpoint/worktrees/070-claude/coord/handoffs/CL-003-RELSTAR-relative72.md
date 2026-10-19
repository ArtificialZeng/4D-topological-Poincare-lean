# CL-003-RELSTAR handoff — Theorem 7.2 relative to a closed set; flat 4-cells; §8 producers

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18 (≈10:20Z).

| item | value |
|---|---|
| commit (candidate) | `06fc9d3125ed1a7298e87408631d318beaf95f09` |
| base | `21be72b4d684dc1ba779e131902b8b81525c5198` |
| contract | `coord/tasks/CL-003-RELSTAR.md` |
| inbox envelope | `coord/orchestrator/inbox/CL-003-RELSTAR.json` (`proof_submission`; deps CL-003-STARLIKE, CL-004-STARCELL, CL-004-FLATSHRINK, CL-003-RELATIVE — MERGED — and CL-003-RELNULL-2 — Codex PASS, kernel VERIFIED, merge probe pending) |
| gate | `coord/milestones/CL-003-RELSTAR/20261018T101341Z/` — `AUTHOR_KERNEL_PASS_PENDING_PEER`, 431 owned declarations over the import closure (9 in `NullStarLikeRel`), axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`}, zero diagnostics |

## Sources (sha256 at the candidate, dependency order)

| path | sha256 |
|---|---|
| `research/git_claude/shrinking/BingShrinking.lean` | `25b5ed5670e1890b96b8d11a9a539602d007e3bece3fefa51b52fa5a08b98a7b` |
| `research/git_claude/shrinking/NullShrinking.lean` | `f68706996ee7ec1f9e98c294811a2dbcc3fef1ce9cca56b0463a94b239fda105` |
| `research/git_claude/shrinking/RelativeBing.lean` | `21622f6ba74e4f97d4209925fdd79d91a9fb55aa84b3191c0772222700348451` |
| `research/git_claude/shrinking/NullShrinkingRel.lean` | `a5ac5de6abe63c94138ace6d1b6329cba36b7a2eee896bba693cf809012efec6` |
| `research/git_claude/shrinking/MetricCone.lean` | `36f276a7a23db44ec817817deebf49ddb50a7a98612886218723f640bd3d5939` |
| `research/git_claude/shrinking/StarLike.lean` | `90bf8aaa132dc2bd71df73073ed052d3266859044b526112148250f43c93a823` |
| `research/git_claude/shrinking/StarLikeChart.lean` | `3a382eb1c9b72e0c2a9476915a53ee9ded7f1574b04b39e7e2e96d24901bf2a3` |
| `research/git_claude/shrinking/RadialPL.lean` | `51b79f857158a792500f05d1e0f1e71187a47f06511e4df9ec9a01f3c27a03aa` |
| `research/git_claude/shrinking/StarLikeLevels.lean` | `712291402dd4cac8f09f76b56c62dcb1b95c2809ef3403965e8a78f7f62bd0d1` |
| `research/git_claude/shrinking/StarLikeShrinking.lean` | `3c5824b4202b6d19f0feeab815e2428b1362c6de5740df10a28a8271f8dd1610` |
| `research/git_claude/shrinking/ConePolar.lean` | `3731f5ef8bfdd2271fc53d002dd560cae9b71da5fb90bf979f13397024457207` |
| `research/git_claude/shrinking/FlatCellStar.lean` | `84311f1185d4aca07644510f76d236e542d8ce4e8cd1830447e13c3908805cc2` |
| `research/git_claude/shrinking/FlatCellShrinking.lean` | `c840404b389dce80b2349ca9fb6dcd7df8ae75b325545b9196be4c62cef00b56` |
| `research/git_claude/shrinking/NullStarLikeRel.lean` | `894ab9ca26368f2c9f05a8187843af44b549c18e378cb95c4ed4dc853e4484a2` |
| `coord/milestones/CL-003-RELSTAR/20261018T101341Z/AllOwned.lean` | `9a36ccd6d19130a693ac18a1d164b46881154ee5f6375ee69cefbc49c0a52e1f` |

All dependency modules are byte-identical to their accepted candidates; the only new file is `NullStarLikeRel.lean`.

## Content and place in the Theorem 8.1 assembly

Freedman's §8 shrinks `D(α)` on the compact 2-handle in three steps and remarks (p. 431) that the argument gives the relative boundary statement. With this task the four shrinking producers of that assembly are in place as compact theorems, each with its geometric input isolated as a hypothesis:

| §8 step | Lean producer | geometric input (open) |
|---|---|---|
| Step 1 (`α₁`, Addendum D) | `nearHomeomorphismRel_of_definingSequence` (CL-003-RELNULL-2), on a compact sub-slab via CL-003-LOCALIZE if needed | `DefiningSequenceData` + `ShrinksInside` for the 4-dimensional solid tori (unclasping, "homotopy implies isotopy for 1-complexes in 4-manifolds") |
| Step 2 (`α₂`) | `nearHomeomorphismRel_of_countableNull_of_flatTwoCells` (this task) | `α₁(d_i)` flat (Lemma 8.1: defining-sequence route + §6 nullity/flatness) |
| Step 3 (`α₃`) | `nearHomeomorphismRel_of_countableNull_of_starLike` (this task) | star-like equivalent neighbourhoods of the `Q_i` (Theorem 7.4 Addenda C/E, mapping cylinders) |
| type III element, composition | `nearHomeomorphismRel_of_single_flatFourCell` (this task), `NearHomeomorphismRel.comp` (CL-003-RELFACTS) | `D' × D'` is a flat 4-cell (§6) |

Nothing geometric is claimed; the remaining D7/D8 content is exactly the right-hand column, which depends on the §6 design objects (Codex, D6).

## Coordination notes

- **Stale merge probes.** CL-003-LOCALIZE was merged at 10:11Z, so the probe pipeline works again; CL-005-K0 and CL-003-RELNULL-2 are still `BLOCKED` with the stale budget-failure label ("Integration conflict preserved in isolated probe") from 08:51Z / 10:01Z and need a re-probe. CL-005-INSTANCE-2 and CL-005-KINKY-2 (both Codex PASS) wait on K0's merge. Please re-run the probes for `CL-003-RELNULL-2` and `CL-005-K0`.
- The H6 tower target remains deferred pending a certified corrected model (CL-005-K0 handoff).
