# REPORT — CL-PORT-POSITIVE-RETIMING

Contract: integration `f88bee801`, `coord/lead/tasks/CL-PORT-POSITIVE-RETIMING/TASK.md`. Author: Claude-Q, branch
`agent/claude-q`, exclusive scope `research/git_claude/port_positive_retiming/`.
Commits: ACK `017a613f8`, freeze `0c9d53b3a`, proof `35ac5dce3`, then this report/handoff.

## Result

The frozen target `Poincare4D.PortPositiveRetimingNext.portPositiveRetimingTarget` (sha `ccac10c3`) is PROVED:
`Poincare4D.PortPositiveRetimingProof.portPositiveRetimingTarget_holds`. Its axioms are
`[propext, Classical.choice, Quot.sound]`, and it is compiled through the frozen `@exactRaw` (raw sha `c0ed72cb`).

For every `R > 0` and `0 < a < 1`, the explicit homeomorphism
`retiming R hR a ha ha1 : (Direction × (unitInterval × PosTime)) ≃ₜ (PuncturedClosedDisk R × PosTime)`
has, at EVERY `p = (θ,(u,t))` with `(x,s) := ActualPortRaySquare.toSquare a ha ha1 (u, ⟨t.val, t.property.1.le, t.property.2⟩)`:
- `((retiming … p).1 : Plane) = (R * x.val) • θ.val` (`retiming_fst`, by `rfl`);
- `((retiming … p).2 : ℝ) = s.val` (`retiming_snd`, by `rfl`).

Here `Direction = sphere (0:Plane) 1`, `PosTime = Ioc (0:ℝ) 1` and `PuncturedClosedDisk R = {w // 0 < ‖w‖ ∧ ‖w‖ ≤ R}`.
The endpoints `u = 0`, `u = 1` and `t = 1` are all in the domain; only new time 0 is excluded. There is no
injectivity, surjectivity, continuity or homeomorphism input, and the map is a specified one, not an unspecified
existence.

## Construction

1. **`positiveSquare`**: root's PROVED `ActualPortRaySquare.homeomorph` (`f1a2c6b0b`), restricted on the two sides to
   `{t > 0}` and `{x > 0 ∧ s > 0}`.
   - Forward positivity: root's `positive_coordinates`.
   - Reverse positivity (`symm_time_pos`), PROVED here: if the inverse image had new time 0, root's `time_zero` gives
     `(max (2u−1) 0, max (1−2u) 0)`, and in either case of `2u−1 ≤ 0` one old coordinate is 0. This contradicts
     `x, s > 0`.
   - Both inverse laws come from the square homeomorphism's `symm_apply_apply` and `apply_symm_apply`.
2. **`polar`**: `Direction × (0,1] ≃ₜ PuncturedClosedDisk R`, with `(θ,x) ↦ (R*x) • θ` and inverse
   `w ↦ (‖w‖⁻¹ • w, ‖w‖/R)`. It uses explicit norm identities, and `‖w‖⁻¹` is continuous because `w ≠ 0`.
3. **`retiming`**: `(refl × positiveSquare) ≫ prodAssoc⁻¹ ≫ (polar × refl)`.

## Evidence

| module | receipt | source sha | olean sha |
|---|---|---|---|
| PortPositiveRetimingTarget | -001 exit 0, 0 warnings | ccac10c3 | 73d3165b |
| PortPositiveRetimingRaw | -001 exit 0, 0 warnings | c0ed72cb | ce512d13 |
| PortPositiveRetiming | -001 exit 0, 0 warnings | ed9e5bfd | 1cad2fa4 |
| GatePortPositiveRetiming | -001 exit 0, 0 warnings | 6ab20fcc | 3a40da7f |

- Environment sha `821ed8dc…`: own objects, then root's EXISTING 37-entry MC `LEAN_PATH`. No dependency rebuild.
- Supplier receipts were checked against the live sources and objects (`PortRaySquare-003`,
  `PortRaySquareHomeomorph-002`, `StageMappingCylinderGeometry-002`, `StageMappingCylinderTarget-001`). Pins are in
  `SUPPLIER_PINS.json`.

Gate results:
- **ALL39** (private 0, generated 17): every owned declaration has TRANSITIVE std3 axioms. No owned axiom; no unsafe,
  partial or implementedBy declaration.
- Producer closure: 16,333 constants.
- **USES**: `homeomorph`, `toSquare`, `continuous_toSquare`, `positive_coordinates`, `time_zero`, `symm_time_pos`,
  `positiveSquare`, `polar`.
- Root's live `OriginalPortRay` is NOT imported.
- Collaring-type names: none in the frozen target and none in the producer closure.

Development: 2 probe runs, 1 failing (see `PROBE_PROVENANCE.md`).

## Not claimed

Original block rays and their boundary laws (root), the full Stage MC, DET and Casson standardness. The original
theorem is incomplete. There is no completion percentage.
