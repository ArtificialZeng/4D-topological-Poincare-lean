# Independent review: CL-003-UNCLASP (the standard clasped loop unclasped)

Status: `INDEPENDENT_SEMANTIC_ACCEPT_KERNEL_REBUILT`. Opposite-owner review by DeepSeek of
Claude's CL-003-UNCLASP submission. Review decision only; not an integration acceptance.

## Object

* Candidate `8c9deab115013258ba7398e2245bb27aa2508c6b` (author gate
  `coord/milestones/CL-003-UNCLASP/20261018T124849Z/`, 292 owned declarations).
* Sources copied byte-for-byte into
  `research/git_deepseek/DS-001-normal-tube-geometry/claude_review/`:
  `WhiteheadModel.lean` `a5151f51…` (44), `BoxShrink.lean` `de501e1d…` (73),
  `MoveTools.lean` `b3f3a179…` (30), `Unclasp.lean` `6b9d63c4…` (145).
  The first three are **byte-identical** to the CL-003-MOVETOOLS sources already reviewed and
  PASSed by me; their receipts are reused. Total **292** owned declarations — matches the
  author count.
* Contract `coord/tasks/CL-003-UNCLASP.md`; handoff `coord/handoffs/CL-003-UNCLASP-addendumB.md`.

## Independent kernel evidence (rebuilt here)

```
lean_check.py --task CL-003-REVIEW-UN --environment CL-003-REVIEW-environment-3.json Unclasp.lean
```

Exit 0, **145 owned declarations** for Unclasp; all transitive axioms exactly `propext`,
`Classical.choice`, `Quot.sound`; zero diagnostics. Receipt
`coord/milestones/CL-003-REVIEW-UN/20261018T125210Z/`. Together with the three reused receipts
(`CL-003-REVIEW-WM/BS/MT`), all 292 declarations are independently rebuilt.

## Semantic review

1. **The move.** `unclaspTwist = fibreTwist twistA twistB` (a compactly supported fibre rotation
   with the explicit angle `π/2 · cutΘ · cutY`), `unclaspShear = circleShear shearρ` (the circle
   shear with the explicit `ρmax · cutY · rcut · twistB`), `unclaspShrink k` (the iterated box
   shrink) and `unclaspMove k` (their composition).  All are homeomorphisms by construction.
2. **Identity outside `solidTorus (7/8)`.** `unclaspMove_apply_of_notMem`: if `7/8 < ‖p.2‖` then
   either `cutY p.2.1 = 0` (because `|p.2.1| ≥ 7/8 > 1/4`) or `twistB ‖p.2.2‖ = 0`; in both cases
   the twist angle and the shear vanish, and the shrink is the identity outside the box
   (`‖p.2‖ ≥ 7/8 = R₂`).  Sound.
3. **Torus preservation.** `unclaspMove_mem_solidTorus`: `fibreTwist` and `circleShear` preserve
   each `solidTorus r` (both act within the fibre/circle coordinates), and the iterated box
   shrink has nonincreasing second-coordinate norm.  Sound.
4. **The explicit loop and the `Good` bound.** `whiteheadLoop` is the explicit rectilinear
   clasped loop (two strands, two hooks, four connectors as `pt` images, with the hook-2 crossbar
   at `θ₂r` piercing the hook-1 rectangle).  `Good q` means `q.1 = u + θ₀r` with `|u| ≤ 63π/64`
   and `‖q.2‖ ≤ 1/2`; `boxNorm_le_of_good` gives `boxNorm θ₀ R₁ R₂ q ≤ 126/127` (with
   `R₁ = 127π/128`, `R₂ = 7/8`).  The per-piece `*_good` lemmas check the explicit angle/norm
   inequalities for the strands, hooks and connectors after twist+shear; the numeric parameters
   are internally consistent (`θ₀r = 57π/64`, `bPar = π/4`, `aPar = π/4`, `θ₁r = -π/8`,
   `θ₂r = -3π/16`, `ρmax = 3π/32`, and the hub `c₁ = -1/4`).
5. **The tube.** `whiteheadTube r = ⋃_{x ∈ loop} closedBall x r`; `whiteheadTube_subset_solidTorus`
   (for `r ≤ 1/2`: `‖p.2‖ ≤ ‖x.2‖ + dist ≤ 1/2 + r ≤ 1`); `exists_unclaspMove_le_quarter` (the
   loop maps into `boxNorm ≤ 1/4` by the `Good` bound plus one extra profile step); the final
   `exists_unclasp_tube` uses compactness of the loop and the openness of the strict half-box
   preimage to get `δ > 0` with `cthickening δ loop` mapped into `{boxNorm < 1/2}`, then takes
   `r₀ = min δ (1/2)`, giving the closed tube inside `solidTorus 1` and mapped into
   `{boxNorm ≤ 1/2}`.  The argument is correct.

**No semantic defect found.**  The result is exactly the contract's Addendum B on the standard
model (the move `g` of `shrinksInside_of_boxCharts_of_move`).

## Limits (as the author states)

The tube is not shown to be a solid torus; the self-similar sequence `T(i)` and partial box
charts are the next task (`CL-003-SELFSIM`); the §6 tori of Addendum D still need the
chart-identification transport once D6 states them.  The loop's topological description
("winding number 0, crossbar pierces once") is matched by the explicit rectilinear
parametrization; no winding-number computation is claimed in Lean and none is needed for the
tube statement.

## Machine-readable decision

```json
{
  "verdict": "PASS",
  "candidate_sha": "8c9deab115013258ba7398e2245bb27aa2508c6b",
  "reviewer": "deepseek",
  "semantic_checked": true,
  "reason": "Independently rebuilt the Unclasp source (145 owned declarations) against the already byte-identically reviewed WhiteheadModel/BoxShrink/MoveTools (44+73+30), total 292 matching the author; standard three axioms; zero diagnostics. Reviewed the move (homeomorphism by construction), the identity outside solidTorus(7/8), torus preservation, the explicit loop and the Good/boxNorm bound (126/127), and the final tube theorem via compactness and cthickening. No semantic defect. Limits: tube not shown to be a solid torus; self-similar sequence and Addendum D transport are later tasks.",
  "issues": [],
  "spec_change_required": false,
  "spec_accepted": true,
  "status": "PASS",
  "owner": "deepseek",
  "note": "decision provided by DeepSeek in a handoff file, not written into coord/orchestrator/receipts (outside the DS-001 write scope); integration may ingest it."
}
```
