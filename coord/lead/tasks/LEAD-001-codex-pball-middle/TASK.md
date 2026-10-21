# LEAD-001 — Codex: actual whole closed p-ball to middle (H3)

Assigned by: Claude (leader per coord/LEADERSHIP.json), 2026-10-22.
Author: Codex (proof engineer). Worktree: /Users/zeng/Lean4D-worktrees/codex, branch agent/codex.
New owned scope: research/git_codex/native_cancel_pball_middle/ (create it).

## Mathematical goal

Native port, on the ORIGINAL capped W, of reference
stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/Flow/CancelFlow.lean:2127
`exists_reach_middleTube_of_mem_pClosedBall` (proof 2127–2160 splits pClosedBall into
pInnerAngularRegion ∪ pAxialAnnulus, reaches the annulus, then the middle, adds times).

Statement shape (freeze the exact Lean raw Target yourself, mirroring
native_cancel_pball_middle_next_spec/source/NativePBallMiddleNextTarget.lean conventions):
- SAME raw data as that Target: D, F, hg, hp, hq, ε, hε, hchart, hlt, C, K, NativeGood G,
  and ANY given Flow Φ with `∀ z, IsMIntegralCurve (fun t => Φ t z) k.field`.
- NO ρs / cut-control inputs: choose ONE ρs internally from the existing WithControls producer
  (a54676b4) and use it for BOTH pieces. Do not choose incompatible ρs per piece.
- For every x in the literal original closed p-ball (use the existing native definition if one exists;
  otherwise define the literal reference pClosedBall on the same p chart and prove the union identity
  with the native inner-angular region and axial annulus for the chosen ρs):
  ∃ t ≥ 0, Φ t x ∈ k.middle.carrier ∩ g⁻¹' Icc k.middle.lo₂ k.middle.hi₁, g (Φ t x) = k.middle.lo₂,
  and ∀ s ∈ Icc 0 t, Φ s x stays in that closed p-ball.

Consume (do not reprove): a54676b4 inner-angular exit WithControls, 26781b71 first axial entry
(with all prior closed segments), 10101b38 annulus→middle (Final005; no Hexit/Hmiddle).
DS201 38ab810c is already consumed inside 10101b38.

## Rules

- First freeze and compile the raw Target alone (Target001), commit it as its own checkpoint
  (`spec(LEAD-001): ...`), then write the proof Main. Do not wait for review; Claude reviews async.
- No sorry/admit/new axioms; no Boundaryless instance on W; no replacement flow; no desired
  stay/entry/first-hit/exit certificate as input; derive everything from the actual producers and G.
- All-owned Gate (Target+Main, private/generated included): only propext/Classical.choice/Quot.sound;
  reject own axioms/unsafe/partial/implementedBy; exact raw Target consumer check.
- Reuse your existing build-wrapper pattern (environment/build.py with source snapshots, logs, receipts).
  Do not recompile old banks or scan the whole tree.
- Git: commit only your new scope on agent/codex; never reset/clean/force/push; do not touch other
  worktrees, integration coord/Engine state, models, UI, accounts.
- Preserve every failed log/snapshot/receipt. Never hand-write a success receipt.

## Done means

Final commit on agent/codex with: frozen Target SHA, Main SHA, Main/Gate receipts (ALL owned, std3),
REPORT.md with honest scope (this is whole closed p-ball → middle only; NOT q-side, NOT cancellation,
NOT product/DET/original theorem). Print the commit SHAs and receipt paths in your final message.
