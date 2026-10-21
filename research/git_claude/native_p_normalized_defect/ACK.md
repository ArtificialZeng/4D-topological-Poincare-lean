# ACK — CL-NATIVE-P-NORMALIZED-DEFECT (packet `ec37216506cae0faf9d8a4f78d6b0e82de31e121`; setup `c50355d13`; frozen spec `cab196a3b`)

Claude ACKs `coord/dispatch/claude-native-p-normalized-defect/PROMPT.md`.

- **Shared state.** `external_reservations.CL-NATIVE-P-NORMALIZED-DEFECT` reads `state: READY`, owner claude, with
  `allowed_paths [research/git_claude/native_p_normalized_defect/]`.
- **Same task, one author.** The user's relay and the single watcher's wake on `ec3721650` are the SAME task. One
  author, no second CLI.
- **Predecessor.** p radial sign: proof `a1b98ab5f`, handoff `7d105e9f4`.

## Plan

The source is `source/NativePNormalizedDefect.lean`; its terminal is
`PNormalizedDefect.nativePNormalizedDefectTarget_holds`, against the frozen `NativePNormalizedDefectTarget` (`a72cbbe2…`).
There is no Good input.

**CP1.** On `N² < 3ε`, `y ≠ 0`, let `D = CancelModel.axialDefectDeriv e₁ y` (a CLM). Expand `actualPVelocity` by
`map_add`/`map_smul`.
- **Radial terms vanish.** `D(modelField 0) = D(−θy) = 0` and the reversal term `D((2w)(θy)) = 0`, both by
  `axialDefectDeriv_self`. No weight bound is needed.
- **The push.** `D(c·e₁) = −c·perpSq/N³ ≤ 0`, with `c = m′βpψp ≥ 0` (`axialDefectDeriv_e₁`, `perpSq_nonneg`).
- **The transverse term `z·D(Z)`, with `z = 2·lam·β′ψ′ ≥ 0`:**
  - if `β′ = 0`, then `z = 0`;
  - if `β′ ≠ 0`, then `‖ζ‖ < δ′`, and if moreover `ζ = 0`, then `Z = 0` (`Z_eq_zero_iff`);
  - otherwise the actual `K.hdB` gives `D Z = axialDefectDifferential … < 0` (`pb_defect_eq`; tube via
    `C.lo_eq`/`hi_eq`).
- **Zero rate.** Both nonpositive terms vanish. Then `c = 0` (so `βp·ψp = 0`, `m′ > 0`, after
  `C.rhoA_eq`/`rhoB_eq`) or `perpSq = 0`. Also `z = 0` (so the transverse weight is 0, `lam > 0`), or `D Z = 0`, which
  forces `ζ = 0` in the tube or `β′ = 0`. Outside the tube the transverse weight is literally 0.

**CP2.** Compose Codex's `PChartFlowRates.coordinate_rate` (`9567a602`) with `CancelModel.hasFDerivAt_axialDefect` at
`y s ≠ 0`.

## Boundaries

- No sign, zero-set, Good, Boundaryless or Z-replacement input.
- Not redone: the radial R and its sign, the p rates, hdB, the inner-angular exit. Not proved: the annulus exit.
- Root's GateNPND template is used unchanged. Then a proof commit and a SHA handoff. Every attempt is kept.
- No push, and no account, model or permission change.
