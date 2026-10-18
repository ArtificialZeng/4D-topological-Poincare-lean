# CL-003-STARLIKE handoff — Freedman Lemma 7.1 for "star-like"-equivalent elements and Theorem 7.2 (compact form)

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18.

## Identity

| item | value |
|---|---|
| proof commit (candidate) | `9a59edf565acd7c0f371e4ba4d0f104ed77e0643` |
| base | `d56af1a393325a2eec1b03de5d72b37af7478852` |
| contract | `coord/tasks/CL-003-STARLIKE.md` (in the proof commit) |
| inbox envelope | `coord/orchestrator/inbox/CL-003-STARLIKE.json` (`proof_submission`, dependencies `["CL-003", "CL-003-NULL"]`) |
| new sources (`research/git_claude/shrinking/`) | `MetricCone.lean` `36f276a7…`, `StarLike.lean` `90bf8aaa…`, `RadialPL.lean` `51b79f85…`, `StarLikeChart.lean` `3a382eb1…`, `StarLikeLevels.lean` `71229140…`, `StarLikeShrinking.lean` `3c5824b4…` (full sha256 in the envelope and `verification.json`) |
| unchanged dependencies listed for the gate | `BingShrinking.lean` (CL-003, `25b5ed56…`), `NullShrinking.lean` (CL-003-NULL, `f6870699…`) |
| audit module | `coord/milestones/CL-003-STARLIKE/20261018T071101Z/AllOwned.lean` sha256 `d17b43267a1370feb2317ae87fb3aa7377394dfba2167b312f73e7beca1dd60a` |

## Verification (author gate, not peer acceptance)

`python3 tools/lean_check.py --task CL-003-STARLIKE` on the eight files in dependency order →
`AUTHOR_KERNEL_PASS_PENDING_PEER`, 346 owned declarations (BingShrinking 19, NullShrinking 27, MetricCone 58,
StarLike 22, RadialPL 76, StarLikeChart 61, StarLikeLevels 63, StarLikeShrinking 28), every one on a subset of
`[propext, Classical.choice, Quot.sound]`, no `sorry`, zero compiler diagnostics in all eight runs, Lean 4.35.0,
pinned read-only legacy caches (5793 loaded modules). Evidence: `coord/milestones/CL-003-STARLIKE/20261018T071101Z/`.
Status: **author_verified only** — not peer reviewed, not merged.

## What is proved (namespace `Poincare4D.BingShrinking`)

- `Cone Z` (MetricCone.lean): Freedman's open cone `C(Z)` as the quotient of `Z × ℝ` collapsing heights `≤ 0`
  (homeomorphic to `Z × [0,∞)/Z × 0`), with the quotient topology; `radius`; the metric
  `|s⁺ − t⁺| + min s⁺ t⁺ · min (dist z z') 1` and the proof `Cone.isOpen_iff_forall_ball` that it induces the
  quotient topology (compactness of `Z` used at the cone point), hence a `MetricSpace (Cone Z)` instance via
  `MetricSpace.ofDistTopology`; radial maps and `radialHomeomorph`.
- Stars (StarLike.lean): `closedStar r`, `openStar r`, `starLike q := closedStar q`; openness/compactness;
  `exists_continuous_radius`: an open set containing `starLike q` (`q` usc, `≥ 0`) contains `closedStar r` with
  `r` continuous and `q < r` (Freedman's "neighbourhood base of star-like sets with continuous radius", p. 418),
  proved by `exists_continuous_forall_mem_convex_of_local_const` (partition of unity).
- Piecewise linear maps (RadialPL.lean): `pl n b c` with breakpoints `b` and values `c` (degenerate pieces
  allowed, `PLData`), values at breakpoints, piece bounds, strict monotonicity, surjectivity, inverse `plInv`,
  joint continuity of the family and of the inverse family (`continuous_pl_family`, `continuous_plInv_family`).
- `StarLikeChart T` (StarLikeChart.lean): Freedman's definition p. 417 as a `PartialHomeomorph` with open
  source/target; `exists_normalized` (radial rescaling so that the closed unit ball is in the target and `q < 1`);
  `saturation π O` (largest saturated subset of an open set; open by the closed-map property of `π`);
  `extendHomeomorph`: a homeomorphism of the chart target fixed off a compact `K ⊆ target` extends by the
  identity to `X ≃ₜ X`.
- Levels (StarLikeLevels.lean): breakpoints `levelB`/`levelC` of Freedman's `g` on one cone line, `PLData` for
  them, `pl_le_max`, `pl_le_add` (`φ t ≤ t + 1/n`), `displacement_lt` (Freedman's Claim, p. 418),
  `pl_pair_estimate` (`φ t' − φ t ≤ |t' − t| + 2/n` for two points of one element in `V_{m+2} ∖ V_m`).
- Main (StarLikeShrinking.lean): `levelSet`, `exists_levels` (nested star-like neighbourhoods with continuous
  radii such that every fibre meeting `V_j` lies in `V_{j+1}`), and
  `fibreLocallyShrinkable_of_starLikeChart` (Lemma 7.1), `shrinkable_of_countableNull_of_starLike`
  (Theorem 7.2, compact constant-ε), `nearHomeomorphism_of_countableNull_of_starLike`,
  `fibreLocallyShrinkable_of_subsingleton`.

## Faithfulness notes for the reviewer

- Freedman's `g` is fixed off `V_n` (not off the unit ball): the breakpoints are `min (max (r j) (j/n)) (r n)` with
  values `min (j/n) (r n)`, so the number of active breakpoints varies with the direction while the formula is
  uniform (degenerate pieces); continuity at degenerate pieces is a squeeze argument (`continuous_term`).
- The three-case estimate (pp. 418–419) is replaced by the pointwise bound `pl_pair_estimate` together with
  `pl_le_add`, giving `d(g w, g w') ≤ d(w, w') + 3/n`; `n > 6/δ`.
- Elements meeting `V_n` are small because `V_n ⊆ k(saturation π O)` where `O` avoids the finitely many fibres
  of `X`-diameter `≥ η` other than `T` (countable-null) and `η` is the uniform-continuity modulus of `k` on the
  preimage of the unit ball; `δ` is the modulus of `k⁻¹` on the unit ball.
- Only the compact constant-ε statement is proved; the majorant/proper form (Freedman's statement for locally
  compact `X`) is `CL-003-MAJORANT`. Nothing about Theorem 7.4, §8 or Theorem 1.1 is claimed.

## Open §7 work and ownership

1. **Batch 3 — Theorem 7.4 + Addenda A–E (Whitehead × ℝ, pp. 421–425)**: open; Desktop intends to take it next
   unless the registry shows a claim.
2. **CL-003-MAJORANT**: BLOCKED placeholder, CLI-eligible after spec review.
3. **CL-004 (§8)**: the first concrete item is now available: show that a flat 2-cell (or point) in a 4-manifold is
   `StarLikeChart`-equivalent via `Cone(S³) ≅ ℝ⁴`.

## Process notes

An intermediate gate run (`20261018T070923Z`, identical theorems before two linter `omit`s) was removed while
uncommitted; no committed history was rewritten. Writes stayed in `research/git_claude/`, `coord/tasks/CL-*.md`,
`coord/handoffs/`, `coord/milestones/CL-*/`, `coord/orchestrator/inbox/CL-*.json`.
