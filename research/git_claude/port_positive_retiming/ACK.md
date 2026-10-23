# ACK — CL-PORT-POSITIVE-RETIMING

- Contract: integration `f88bee801`, `coord/lead/tasks/CL-PORT-POSITIVE-RETIMING/TASK.md`, as relayed by the user.
- Predecessor: CL-ACTUAL-STAGE-POSITIVE-BOUNDARY-SUCCESSOR is sealed (proof `277c1cada`, handoff `c3eae2d35`). It is
  not reproved or edited.
- Owner: Claude-Q, same session, branch `agent/claude-q`. NEW exclusive scope `research/git_claude/port_positive_retiming/`.
- Supplier, read-only: root commit `f1a2c6b0b`, `PortRaySquare` and `PortRaySquareHomeomorph`
  (`ActualPortRaySquare.homeomorph`/`toSquare`, fully proved). These come from root's EXISTING MC objects and
  environment (37 entries).
  - Latest successful receipts match the live sources and objects: PortRaySquare-003, PortRaySquareHomeomorph-002,
    StageMappingCylinderGeometry-002, StageMappingCylinderTarget-001.
  - Root's live `OriginalPortRay` is NOT imported. No root edits, no dependency rebuild.

## Target (to freeze FIRST, full raw)
For every `R > 0` and `0 < a < 1`:
```
∃ Φ : (Direction × (I × PosTime)) ≃ₜ (PuncturedClosedDisk R × PosTime),
  ∀ p = (θ,(u,t)), with (x,s) := toSquare a ha ha1 (u, ⟨t.val, t.property.1.le, t.property.2⟩),
    ((Φ p).1 : Plane) = (R * x.val) • θ.val  ∧  ((Φ p).2 : ℝ) = s.val
```
- `Direction = sphere (0:Plane) 1`, `PosTime = Ioc (0:ℝ) 1`, `PuncturedClosedDisk R = {w // 0 < ‖w‖ ∧ ‖w‖ ≤ R}`.
- The endpoints `u = 0`, `u = 1` and `t = 1` are included; only new time 0 is excluded.
- No injectivity, surjectivity, homeomorphism or continuity input. The homeomorphism is not left unspecified: its
  forward formula is fixed pointwise.

## Route
1. Restrict the PROVED square homeomorphism to `{t > 0} ↔ {x > 0 ∧ s > 0}`. Forward: `positive_coordinates`. Reverse:
   at `t = 0`, `time_zero` gives a zero coordinate. I prove this rather than assume it.
2. An explicit polar homeomorphism `Direction × (0,1] ↔ PuncturedClosedDisk R`, `(θ,x) ↦ (R x)•θ`, with inverse
   `w ↦ (w/‖w‖, ‖w‖/R)`.
3. Product reassociation.

Not claimed: original block rays (root), full Stage MC, DET, Casson standardness. No push, no agents or models.
