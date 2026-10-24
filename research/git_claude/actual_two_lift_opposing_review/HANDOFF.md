# HANDOFF — CLAUDE-BOUNDED-OPPOSING-REVIEW (integration `0fd4a1237`; Q4 update `05fc4cf4b`)

- Reviewer: Claude-Q (`agent/claude-q`). Exclusive scope: `research/git_claude/actual_two_lift_opposing_review/`.
- No push.
- Report: `TWO_LIFT_OPPOSING_REVIEW.md`.
- Supporting files:
  - `VERIFIERS.md`;
  - `proposal/TruncatedExtendedC3Proposal.lean` (statement only, not proved, not frozen);
  - probes `probes/runs/001-Smoke`, `002-Proposal`, both exit 0, on root's committed environment
    `509f08e1e environment.json`, copied as `environment/root_environment_509f08e1e.json`.

| question | verdict |
|---|---|
| Q1 witness chosen after the actual compact `f`; ONE witness keeps the complete non-cap iff, `SignedPair`, `NativeNormalTransverse` and `NativeSheetTransverse` | PASS_WITH_SCOPE |
| Q2 sphere/`f` transversality derived from the explicit original torus/`f` isomorphism via `ker Q`; same-point transport; no new-sphere premise | PASS_WITH_SCOPE |
| Q3 residual involution `(q,y) ↦ (capReflect q, y)` on the whole residual incidence space; same ambient point; no generic-position/finiteness/label/disk claims | PASS_WITH_SCOPE |
| Q4 original C3 instantiation | OPEN |
| DEFECT | none |

## Q4: the precise gap

**Obstruction.**
- The marked unit torus is `innerTorPoint`, which is interior to `v`.
- So the bare child core never satisfies `OriginalSingleTorusIncidence`: it is never a depth-2 point of that torus
  (`child_ne_parent`).

**Proposed first exact producer obligation:** `Poincare4D.ClaudeQOpposingReviewProposal.truncatedExtendedC3IncidenceTarget`.
- One compact `SourceDisk ⊕ {(t,z) | t ≤ t₁}` with `1/8 < t₁ < 1`.
- One continuous map into `ieSet`.
- Its two pieces are literally `blockIn T 2 w ∘ coreDisk` and root's `thirdCoreTrack`, and it has the literal seam.
- The marked phases are `crossingAngles`.
- It satisfies `OriginalSingleTorusIncidence (ieMarkedChart …) u β f (inr (1/8, z₀))`.
- Proof sources:
  - root's proved `thirdCoreTrackTarget_holds` (`724f370fc`, consumed, not reviewed);
  - `incoming_marked_chart_unit`;
  - `child_ne_parent`;
  - the `saSet` footprint lemmas.

**Still OPEN after it.**
- Charted source structure, `MDifferentiableAt` and `NativeSheetTransverse` at the hit: the native tangent unit
  (Jacobian sketch only), and the oriented coefficient.
- The other ramified C3 pieces against the sphere and caps.
- Then the finite perturbed signed/π₁-labelled Whitney ledger, framing, DET.

The original theorem is OPEN.
