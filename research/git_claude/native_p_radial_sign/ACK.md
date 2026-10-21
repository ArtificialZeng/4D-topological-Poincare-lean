# ACK — CL-NATIVE-P-RADIAL-SIGN (packet `36673143fd4e5453cc9dd81e52ec66d6c81586ef`; setup `e44b20209`; frozen spec `ee44ff820`)

Claude ACKs `coord/dispatch/claude-native-p-radial-sign/PROMPT.md`.

- **Shared state.** `external_reservations.CL-NATIVE-P-RADIAL-SIGN` reads `IN_PROGRESS` /
  `ACTUAL_ORIGINAL_UI_DELIVERY_NEW_TURN_ACK_PENDING`, owner claude, with
  `allowed_paths [research/git_claude/native_p_radial_sign/]`.
- **Same task, one author.** The user's relay and the single watcher's wake on `36673143f` are the SAME task. One
  author, no second CLI.
- **Predecessor.** p-angular control: proof `8894c0912`, handoff `b9ee6e571`.

## Plan

The source is `source/NativePRadialSign.lean`; its terminal is `PRadialSign.nativePRadialSignTarget_holds`, against the
frozen `NativePRadialSignTarget` (`9e89bde2…`).

1. **ρs.** Take ρs and the weight bound `w ≤ 1/10` from my `PAngularControl.nativePAngularControlTarget_holds`
   (`8894c091`) on the SAME C/K/G. The whole inner-or-angular closed region is kept.
2. **Origin.** Codex's `radialDefectRate_zero` gives rate 0, and `radialDefect 0 = 0`.
3. **`y ≠ 0`.** The rate is linear in the velocity. With `v = actualPVelocity k y` (Codex `9567a602`, literal), it
   splits into three terms:
   - `modelField 0 rp y = −θ·y`, scaled by `(1 − 2w)`, gives `−2(1−2w)θN(N − A)`.
   - `pModel = (m′·βp·ψp)•e₁` gives `−c(N − A)²/N`.
   - The transverse term `z•Z` gives `−z·axial(Z)·N`. Here `⟨y, Z⟩ = 0` by my `CancelHdB.pChartZ_orth`. Also
     `axial Z > 0` when `0 < ‖ζ‖ < δ′`, from the actual `K.hdB` and `axialDefectDifferential_apply`. When `ζ = 0`,
     `Z = 0` (my `Z_eq_zero_iff`); when `‖ζ‖ ≥ δ′`, `z = 0` (literal `β′`).
4. **Sign.** `A ≤ N` by Cauchy–Schwarz with the unit axis, and `1 − 2w > 0`, so `rate ≤ 0`.
5. **Zero set.** `rate = 0` forces `N = A`, so `radialDefect = N(N − A) = 0`.

## Boundaries

- No rate or zero-set certificate, nonzero-`y` input, Boundaryless assumption, chart identity or replacement field.
- Not redone: the p rates, the scalar derivative, angular control or hdB. Not proved: finite exit or p escape.
- Root's GateNPRS template is used unchanged. Then a proof commit and a SHA handoff. Every attempt is kept.
- No push, and no account, model or permission change.
