# HANDOFF — CL-ACTUAL-TRUNCATED-C3-INCIDENCE (integration `69edef73b`)

- **Proof: `5f3988c1a3d505b08cb5d6fc71b1b85aafbce458`.**
- Freeze, committed before the proof: `516373f641537fab9703d18f38e025cf74941a33`.
- ACK `7b620ac9e`; report `42818f437`.
- Author: Claude-Q. Status AUTHOR_VERIFIED. No push.

## Consume

- Module `TruncatedC3Incidence`, namespace `Poincare4D.ActualTruncatedThirdCoreIncidence`, frozen targets in
  `TruncatedC3Target`.
- Objects: `research/git_claude/actual_truncated_third_core_incidence/objects/`.
- LEAN_PATH: exactly `environment/environment.json`, sha256
  `db3e560fab644f5597b06911d6188e2572d310f7afdc9cbe86501a8c11b2723d`. That is own objects, then root
  `actual_phase_lift_compression_repair`'s committed environment verbatim.

| theorem | content |
|---|---|
| `truncatedExtendedC3IncidenceTarget_holds` | ONE compact source `SourceDisk ⊕ {(t,z) \| t ≤ 1/4}`; ONE continuous `truncC3Map` into the SAME `ieSet T v`; literal child core disk and root's literal `thirdCoreTrack`; literal time-0 seam; phases `crossingAngles`; `OriginalSingleTorusIncidence (ieMarkedChart T v hT j) u β f (inr (1/8, z₀))` |
| `truncatedC3LedgerTarget_holds` | the same data, and root's complete opposing ledger (`twoLiftOpposingLedgerTarget_holds`) for THIS `f` |
| `truncC3Map`, `truncC3Map_inl`/`_inr` (rfl), `continuous_truncC3Map`, `compactSpace_source` | the map and its formulas |
| `track_zero_seam`, `core_mem_saSet`, `track_mem_saSet`, `track_mem` | the seam and the same-footprint membership |
| `…_exact_consumer` | the frozen raw consumers on the real producers |

## Receipts (exit 0, zero warnings, std3; current source/olean/environment)

| receipt | source sha256 | olean sha256 |
|---|---|---|
| `build/TruncatedC3Target-001.json` | `135b6370589f06a4f1bfabfa7b997baff4198e40751b04bbd4573dd46ffb4fed` | `8d4157a6090670847151c8a211e2e35d8b2e22e88993f6ab7dbfd07d98bfd850` |
| `build/TruncatedC3Incidence-001.json` | `3016d152418dcc41f8704679df46661e81535f5cbcf819d4d38cfca72d1ddbdd` | `20c8b09e3c0b055cd9d659398d3694261db096a085b50ac6bddddf7449daef86` |
| `build/GateTruncatedC3-001.json` | `f88fafb499cdc152e3d3dcb5f183e0e13cf210c070751529219fc089d9515ba5` | `a8906fca70cefac9a1395a9c44f7e5bfc6be2817e90d6c86ddf37048b83b0389` |

**Gate:**
- ALL49 (private 0, generated 16), std3/safety, closure 89,529;
- `SUPPLIED` exact frozen types for both targets;
- 17 direct USES.

**Consumed, not re-proved:**
- root `thirdCoreTrackTarget_holds` (`724f370fc`);
- root `twoLiftOpposingLedgerTarget_holds` (`cbcec10a7`).

Their live oleans equal their receipts (`SUPPLIER_PINS.json`).

## Remaining (OPEN)

- A native smooth source, `MDifferentiableAt` and `NativeSheetTransverse` at the hit, i.e. the tangent unit and
  orientation. This is root's moving-source/native atlas lane and is not duplicated here.
- The other ramified C3 pieces.
- Generic perturbation, a finite π₁-labelled Whitney ledger, framed embedded disks, DET.

This local result is not a full DET. The original theorem is OPEN.
