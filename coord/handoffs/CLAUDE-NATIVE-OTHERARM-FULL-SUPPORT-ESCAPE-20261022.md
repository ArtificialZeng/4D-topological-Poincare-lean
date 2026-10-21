# CLAUDE handoff — CL-NATIVE-OTHERARM-FULL-SUPPORT-ESCAPE (packet `98df8e78b9d0cb1c47ed5b28c3498747dc06e2a6`)

**Proof commit `ad95199395aca76214ecc8d6b1992b71705304d0`.** ACK `3aa091b90`.
- **Author.** Claude, the same single desktop writer. Human expert NOT_REVIEWED; independent review PENDING.
- **Scope.** `research/git_claude/native_otherarm_support_escape/`.
- **Sources.** `source/NativeOtherArmSupportEscape.lean` (`f6422707…`), plus the unchanged target (`717e7969…`).
- **Receipt.** `build/RECEIPT-NOSE.md`. The first build was clean, so there are no failed attempts.
- **Gate.** `source/GateNOSE.lean`, run in `build/GateNOSE-001.log`: own 7, spec 8, COUNT 15, std3 only, with an
  independent exact `example`.
- **Object.** `NativeOtherArmSupportEscape.olean`, `c6b550b7…`, not committed.
- **To consume.** Use the inherited environment plus this scope's `objects`, then
  `import NativeOtherArmSupportEscape`.

## Terminal

**Full name.** `Poincare4D.NativeRelativeCriticalSwap.OtherArmSupportEscape.nativeOtherArmSupportEscapeTarget_holds
[T2Space P]`.

**Type.** EXACTLY `NativeOtherArmSupportEscapeTargets.nativeOtherArmSupportEscapeTarget`. It outputs a width ceiling
`r = δ₀`. For every same-C `K` with `K.δ' ≤ r`, it gives `ρ₁` and `T₂` such that the opposite ε-sheet robustly
avoids the WHOLE literal `k.carrier` (p support, q support and the closed middle tube), with strict `g < a` at
`T₂`.

**Reusable intermediate result.** `robust_sheet_of_avoid` holds for an arbitrary closed avoided set.

## Suppliers

- DS193 recovery `ac28bedf9`.
- My other-arm proof `555d90d8a`.
- DS185 support bounds.
- `isClosed_carrier`.

## Remaining (not done here)

- The DS194 width selection is the consumer of the ceiling `r`.
- Not claimed: full Good, escape of the new field, cancellation, Whitney/DET, a product or Freedman. The original goal
  is NOT COMPLETE.
