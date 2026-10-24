# CL-RESUME-C3-NATIVE-RADIUS-READOUT: report

## Header

- Contract: integration `ff96e3dae` (human resume). ACK `9c432d8d6`. Freeze `4edf51c79`.
- Owner: Claude-Q alone; no other model, no old-queue restart.
- Source: Freedman 1982, printed pp. 385 and 388, with the same original C3 producer.

## Result

`Poincare4D.ActualC3NativeRadiusReadout.nativeRadiusReadoutTarget_holds : nativeRadiusReadoutTarget` is PROVED. The raw consumer gives `nativeRadiusReadout_exact`.

- **Rectangle.** `readoutRect = (1/16, 3/16) × (31/256, 33/256)` is open and contains `(1/8, 1/8)`. It crosses `r = 1/8` on both radial sides.
- **One chart, one shift.** For every original `T`, `w` with plumbing sign `false`, there are ONE `i : FIndex T v` and ONE `c : ℂ × ℂ`, independent of `(t, r)`:
  - `i = readoutIndex T w hk`: the parent `v`'s ORIGINAL CP3 left-port disk chart of kink `j`, an `ieFamily` member through `WIndex`;
  - `c = readoutShift T w = (center (j, false), 0)`.
- **Readout.** For EVERY `x = (t, r) ∈ readoutRect`:
  - the subtype proofs `t ∈ I` and `t ≤ t₁` are DERIVED;
  - `physical x + c ∈ fSrc i`;
  - the SAME original `truncC3Map T w (Sum.inr ⟨(t, radialSource m s r), _⟩)` equals `fMap i ⟨physical x + c, _⟩`.
- `physical x` is `cornerRadii x` on the ORIGINAL `crossingAngles false`.
- `readout_explicit` states the same thing with the named `readoutIndex` and `readoutShift`, for root's composition with Codex-3's radius homeomorphism.

## Proof

1. **Stage 1 patch point.** The immutable `cornerFormulaTarget_holds` (`7dddb35fb`) is CONSUMED, not reproved. At `(t, r)` it gives the ORIGINAL patch point `p` with `closedRealization p = physical (t, r)`.
2. **Disk point.** A left port's `portMap` is the identity, so `diskPoint a p = physical x + c`.
3. **Actual port bounds.**
   - First coordinate: `≤ portRadius < 1/2`, by `diskPoint_dist`.
   - Second coordinate: `< normalRadius`. On `r ≤ 1/8` it is `(1-t)/8 < 1/8`. On `r ≥ 1/8` it uses `(1+t)(r-1/8) < 19/4096 < t/8`, via `(3/16-t)(r-1/8) ≥ 0` (`physical_norm_snd`).
4. **Chart value.** `diskChart_diskPoint` gives `blockIn T 1 v (localInclusion p)`, which is the ORIGINAL track; it is off the spine by `track_mem`, so the point is in `wSrc`.
5. **The map.** `truncC3Map_inr` (rfl) identifies the SAME original map with the track.

All bounds are derived from the rectangle: `t ∈ I`, `t ≤ 1/4`, `t < 1`, `0 < r < 1/4`.

## Specification note (logged before the freeze)

The contract's example rectangle `(1/16, 3/16) × (15/128, 17/128)` is NOT sufficient for this chart. At its corner `t → 1/16`, `r → 17/128`, the normal radius `(1-t)/8 + (1+t)(r-1/8) → 257/2048` exceeds `normalRadius = 256/2048`, so the point leaves the left-port disk-chart source. The r-interval was narrowed to `(31/256, 33/256)`; the t-interval is unchanged.

## Receipts

All receipts: Lean 4.35, environment `01d5b8ca6118…`, zero warnings, watchdog clear.

| receipt | exit | source | olean | peak RSS |
|---|---|---|---|---|
| RadiusReadoutTarget-001 (frozen) | 0 | 666feedea5f9 | 1d62745efe89 | 4.03 GB |
| RadiusReadout-001 | 0 | b58195cae7c8 | 106200822559 | 4.10 GB |
| AuditRadiusReadout-001 | 0 | b0e0110a264e | 507b68503d6b | 4.77 GB |

- **Gate.** ALL23 (10 + 12 + 1, 7 of them generated); std3; owned and transitive safety; closure 82234. The target is SUPPLIED twice with the exact frozen type.
- **USES.** `cornerFormulaTarget_holds`, `fSrc`, `fMap`, `wSrc`, `gMap`, `diskChart_diskPoint`, `diskPoint_dist`, `track_mem`, `truncC3Map`.
- **Pins.** The direct supplier oleans equal their committed receipts (`SUPPLIER_PINS.json`). The corner scope (`d0f565b1d`) sources and objects are unchanged.
- **Probes.** Run `001` (target) and run `002` (proof) both passed first time, and both are byte-identical to the official sources.

## Scope (OPEN)

- The positive sign only, on one local rectangle. The negative sign (graph branch) is OPEN.
- Not claimed: a global source atlas, seam or cylinder regularity, a smooth original parameter map, Whitney disks, DET.
- The radius homeomorphism (Codex-3) and the source-coordinate assembly (root) are NOT done here.
- The original theorem remains OPEN.
