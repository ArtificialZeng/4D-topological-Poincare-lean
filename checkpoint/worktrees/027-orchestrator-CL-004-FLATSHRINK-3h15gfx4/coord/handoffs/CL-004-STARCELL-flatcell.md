# CL-004-STARCELL handoff — polar coordinates and flat cells are "star-like"-equivalent

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18.

| item | value |
|---|---|
| proof commit (candidate) | `53a228d4195c6f0b3c0727eb7ed0d5e011821ac5` |
| base | `46d27c8b33c3495a298b6f373330911aeea3f3cb` |
| contract | `coord/tasks/CL-004-STARCELL.md` (in the proof commit) |
| inbox envelope | `coord/orchestrator/inbox/CL-004-STARCELL.json` (`proof_submission`, dependencies `["CL-003-STARLIKE"]`) |
| new sources | `research/git_claude/shrinking/ConePolar.lean` (`3731f5ef…`), `FlatCellStar.lean` (`84311f11…`) |
| unchanged dependencies listed for the gate | `MetricCone.lean`, `StarLike.lean`, `StarLikeChart.lean` (CL-003-STARLIKE candidate `9a59edf5`) |
| audit module | `coord/milestones/CL-004-STARCELL/20261018T072640Z/AllOwned.lean` sha256 `6cc7d04b987afa2be38277c90b6b0b46d563ce6c0b49384e9b2caa10c6840bab` |

## Verification (author gate, not peer acceptance)

`python3 tools/lean_check.py --task CL-004-STARCELL` on the five files in dependency order →
`AUTHOR_KERNEL_PASS_PENDING_PEER`, 190 owned declarations, all on subsets of
`[propext, Classical.choice, Quot.sound]`, no `sorry`, zero diagnostics, Lean 4.35.0, pinned read-only caches.
Status: **author_verified only** — not peer reviewed, not merged. Depends on CL-003-STARLIKE (SUBMITTED, Codex
review job running at the time of writing).

## What is proved (namespace `Poincare4D.BingShrinking`)

- `polarHomeomorph : Cone (Dir E) ≃ₜ E` for a proper nontrivial real normed space `E : Type`, where
  `Dir E = sphere (0 : E) 1`; `polar (mk (z, t)) = t⁺ • z`, inverse `polarInv x = mk (dir x, ‖x‖)`; continuity of the
  inverse at `0` via the cone metric (`dist (polarInv y) (polarInv 0) = ‖y‖`).
- `coneRadius W` (`1` on directions in `W`, `0` elsewhere) is upper semicontinuous for closed `W`;
  `polar '' closedStar (coneRadius W) = W ∩ closedBall 0 1` for a cone `W ∋ 0`; `standardCellChart`.
- `IsFlatCellOf W C` (image of the standard cell under an open embedding of `E`) and
  `IsFlatCellOf.nonempty_starLikeChart`; the inverse of an open embedding is continuous on its range
  (`continuousOn_invFun_range`).
- `plane = {x : ℝ⁴ | x 2 = 0 ∧ x 3 = 0}`, `IsFlatTwoCell`, `IsFlatTwoCell.nonempty_starLikeChart`.

## Faithfulness notes

- Freedman p. 417 Remark: the cone over `Sⁿ⁻¹` is `ℝⁿ`; this is `polarHomeomorph`. The star-like radius of a flat
  cell is `1` on the cell's directions and `0` elsewhere — usc exactly because the cone `W` is closed.
- Flatness is the collared convention (full `ℝ⁴` chart) used by the canonical `HasFlatCellNeighborhoods`; no
  equivalence with locally flat embeddings in the literature sense is claimed. `StarLikeChart.Z` lives in `Type`,
  so `E : Type` (the application is `ℝ⁴`).
- Together with CL-003-STARLIKE: a countable-null decomposition of a compact metric space whose nondegenerate
  elements are flat 2-cells is shrinkable. §8 (Theorem 8.1/8.3) is not started; this is its first input.

## Process notes

A failed intermediate gate run (`20261018T072559Z`, a misplaced `omit`) was removed while uncommitted; no committed
history was rewritten.
