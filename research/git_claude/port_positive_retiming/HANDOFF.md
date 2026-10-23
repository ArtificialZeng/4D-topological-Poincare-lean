# HANDOFF — CL-PORT-POSITIVE-RETIMING

Status: **DONE (author-compiled).**
- ACK `017a613f8`, freeze `0c9d53b3a`, proof `35ac5dce3`; this handoff commit follows.
- Gate-001: ALL39, std3, `@exactRaw`, zero warnings.

## Consumer API (for root's original port rays: positive-time injection and coverage)

Import `PortPositiveRetiming` from this scope's `objects/`. `LEAN_PATH` = this scope's `objects`, then root's MC
environment (37); see `environment/environment.json`.

- `Poincare4D.PortPositiveRetimingProof.retiming R hR a ha ha1 : (Direction × (unitInterval × PosTime)) ≃ₜ (PuncturedClosedDisk R × PosTime)`.
- `retiming_fst`/`retiming_snd`: the exact forward formula, by `rfl`.
- `positiveSquare a ha ha1 : (unitInterval × PosTime) ≃ₜ (PosX × PosTime)` (square homeomorphism at positive times);
  `symm_time_pos` (reverse positivity).
- `polar R hR : (Direction × PosX) ≃ₜ PuncturedClosedDisk R`.
- Types (frozen): `PortPositiveRetimingNext.Direction`, `PosTime`, `PuncturedClosedDisk`.

## Open

Original block rays (root), the full Stage MC, DET, Casson standardness. No push. No agents or other models.
