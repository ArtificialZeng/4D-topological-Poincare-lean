# Freeze — CL-PORT-POSITIVE-RETIMING

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3 axioms. Hashes are in
`TARGET_FREEZE.json`; the generator is `spec/gen_target.py`.

`portPositiveRetimingTarget` holds for every `R > 0` and `0 < a < 1`:
```
∃ Φ : (Direction × (unitInterval × PosTime)) ≃ₜ (PuncturedClosedDisk R × PosTime),
  ∀ p, ((Φ p).1 : Plane) = (R * (toSquare a ha ha1 (p.2.1, ⟨p.2.2.val, _, _⟩)).1.val) • p.1.val
     ∧ ((Φ p).2 : ℝ) = (toSquare a ha ha1 (p.2.1, ⟨p.2.2.val, _, _⟩)).2.val
```
- `Direction = sphere (0:Plane) 1`, `PosTime = Ioc (0:ℝ) 1`, `PuncturedClosedDisk R = {w // 0 < ‖w‖ ∧ ‖w‖ ≤ R}`.
- `toSquare` is root's proved `ActualPortRaySquare.toSquare` (`f1a2c6b0b`).
- The homeomorphism and the two pointwise identities are frozen together.
- No bijectivity, continuity or homeomorphism input. The raw consumer is `exactRaw`.
