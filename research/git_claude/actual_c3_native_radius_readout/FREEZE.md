# Freeze — CL-RESUME-C3-NATIVE-RADIUS-READOUT

- `source/RadiusReadoutTarget.lean`: built by `environment/build.py` into `build/RadiusReadoutTarget-001.json`, exit 0, zero warnings, std3. It is byte-identical to probe run `001`. Committed BEFORE any proof.
- Frozen: `Poincare4D.ActualC3NativeRadiusReadout.nativeRadiusReadoutTarget`, with its raw consumer `nativeRadiusReadoutExactRaw`.
- **Statement.**
  - `readoutRect` is open and contains `(1/8, 1/8)`.
  - For every original `T`, `w` with sign `false` there are ONE `i : FIndex` and ONE `c`, both independent of `(t, r)`.
  - For every `x ∈ readoutRect`, the subtype proofs `x.1 ∈ I` and `x.1 ≤ t₁` are DERIVED (`∃ h0 h1`). Also `physical x + c ∈ fSrc i`, and the SAME `truncC3Map T w (inr (x.1, radialSource x.2))` equals `fMap i ⟨physical x + c, _⟩`.
- **Rectangle (deviation from the contract's "e.g.", logged).**
  - The example `(1/16, 3/16) × (15/128, 17/128)` fails the actual left-port disk-chart source bound `‖second coordinate‖ < normalRadius = 1/8`: at `t → 1/16`, `r → 17/128`, `R₂ = (1-t)/8 + (1+t)(r-1/8) → 257/2048 > 256/2048`.
  - Chosen instead: `(1/16, 3/16) × (31/256, 33/256)`, where `(1+t)(r-1/8) < (19/16)(1/256) = 19/4096 < 32/4096 < t/8`.
