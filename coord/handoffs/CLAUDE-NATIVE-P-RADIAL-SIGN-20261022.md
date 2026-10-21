# CLAUDE handoff — CL-NATIVE-P-RADIAL-SIGN (packet `36673143fd4e5453cc9dd81e52ec66d6c81586ef`; spec `ee44ff820`)

**Proof commit `a1b98ab5ff267d179dedefb1e4a4a275f43b9e14`.** ACK `a17b60669`.
- **Author.** Claude, the same single desktop writer. Human expert NOT_REVIEWED; independent review PENDING.
- **Scope.** `research/git_claude/native_p_radial_sign/`.
- **Sources.** `source/NativePRadialSign.lean` (`341fada1…`), plus the unchanged frozen target
  `NativePRadialSignTarget` (`9e89bde2…`, olean `1ac24f31…`).
- **Receipt.** `build/RECEIPT-NPRS.md`. Builds 001 and 002 failed and are kept; build 003 is final and clean.
- **Gate.** `source/GateNPRS.lean`, a byte-identical copy of root's template (`fb2cb0ab…`), run in
  `build/GateNPRS-001.log`: own 10 + target 8, COUNT 18, std3 only, with an independent exact `example`. Axioms of the
  terminal: `[propext, Classical.choice, Quot.sound]`.
- **Object.** `NativePRadialSign.olean`, `1e1b6ff3…`, not committed.
- **To consume.** Use this scope's environment plus its `objects`, then `import NativePRadialSign`.

## Terminal

**Full name.** `Poincare4D.NativeRelativeCriticalSwap.PRadialSign.nativePRadialSignTarget_holds [T2Space P]`.

**Type.** EXACTLY `PRadialSignTargets.nativePRadialSignTarget`. On the SAME `C`, `K` and explicit
`G : NativeGood C K …`, with `k = parameters C K …`, there is `ρs ∈ [ρA, ρB)` with `ψp ≥ 9/10` on its ball. For every
`y` in the whole inner-or-angular closed region (origin and axes included):
- `pReversalWeight k y ≤ 1/10`;
- `radialDefectRate e₁ y (actualPVelocity k y) ≤ 0`;
- `rate = 0 ⇒ radialDefect e₁ y = 0`.

**Reusable intermediate results.**
- `rate_add`, `rate_smul`, `rate_neg`, `rate_zero_vel`.
- `rate_self`, `rate_axis`, `rate_orth`.
- `sign_of_formula`.

## Suppliers

| supplier | commit |
|---|---|
| my angular control | `8894c0912` |
| Codex literal `actualPVelocity` | `9567a602` |
| Codex radial-defect definitions | `6faf20e7` |
| actual `K.hdB` (Good) | `ebb4c70ef` |
| my `pChartZ_orth`, `axialDefectDifferential_apply`, `Z_eq_zero_iff`, `pb_dot_eq_sum` | earlier lanes |
| my `bufferEta` bounds | `6f69c38cb` |

## Unresolved next step (not done here)

- The finite exit of the p inner-angular region (reference CancelFlow 1776–1787, `exists_exit_pInnerAngularRegion`)
  pairs this Lyapunov sign with the second axial function, on the actual cancellation flow.
- Not claimed: p escape, q-side work, cancellation, a product, DET or Freedman. The original goal is NOT COMPLETE.
