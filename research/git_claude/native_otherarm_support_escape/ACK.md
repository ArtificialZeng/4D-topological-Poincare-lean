# ACK — CL-NATIVE-OTHERARM-FULL-SUPPORT-ESCAPE (packet `98df8e78b9d0cb1c47ed5b28c3498747dc06e2a6`; setup `34e4143b9`)

Claude ACKs `coord/dispatch/claude-native-otherarm-full-support-escape/PROMPT.md`.

- **Shared state.** `external_reservations.CL-NATIVE-OTHERARM-FULL-SUPPORT-ESCAPE` reads `state: READY`, owner claude,
  with `allowed_paths [research/git_claude/native_otherarm_support_escape/]`.
- **Same task, one author.** The user's relay and the single watcher's wake on `98df8e78b` are the SAME task. One
  author, no second CLI.
- **Predecessor.** The other-arm three targets, proof `555d90d8a`, handoff `5eeaff9ec`.
- **Supplier.** DS193 recovery `ac28bedf9` (`nativeMiddleTubeBasinTarget_proof`) is reused. Not redone: the
  selected-sheet inverse, DS192's continuity, and my own frozen p-ball and other-arm lemmas. DS194 is not a dependency.

## Plan

The main source is `source/NativeOtherArmSupportEscape.lean`, with terminal
`OtherArmSupportEscape.nativeOtherArmSupportEscapeTarget_holds`.

- **CP1, the middle carrier.** Take `r = δ₀` from DS193's actual closed-tube basin family. For `K.δ' ≤ r`,
  `k.middle.carrier` is literally `canonicalClosedMiddleTube C K.δ'`, so it lies in the p basin. The opposite arm is
  not in the basin (my CP0), so flow invariance excludes the middle carrier at every time.
- **CP2, the push carriers.**
  - `pK ⊆ {‖y‖ ≤ ρB} ⊆` the CLOSED p-model ball, since `ρB < rm`. My CP1 avoidance excludes `χ_p '' pK`.
  - On `qK`, `g > g q − ε` strictly. This comes from the normal form on the q support domain, `uq² ≤ uB²`, and
    `uB² < 2ε`. The opposite orbit starts at `g q − ε` and is antitone, so it never meets `χ_q '' qK`.
- **CP3.**
  - `k.carrier` is closed by the existing `isClosed_carrier`.
  - The finite exit `T₂` plus joint flow continuity on the compact `Icc 0 T₂` give a neighbourhood of the opposite
    arm.
  - The existing opposite-sheet mechanism (continuity, unique reconstruction, product bound) is applied to the whole
    closed carrier, generalized from the closed p ball, and gives `ρ₁`.

## Boundaries

- No basin, avoidance, nonbasin or Good certificate.
- Not claimed: Good, escape of the new field, cancellation, Whitney/DET, a product or Freedman.
- One std3/exact-target gate, then a proof commit and a SHA handoff. Every attempt is kept.
- No push, and no account, model or permission change.
