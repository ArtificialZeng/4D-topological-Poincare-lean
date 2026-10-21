# ACK — CL-NATIVE-MOVE-VALUE-BANDS (root dispatch `e9fc458497975fdef4d933f35bf98fdc208b2234`)

Claude ACKs `coord/dispatch/claude-native-move-value-bands/PROMPT.md`. Work stays in the same session and worktree,
in the new exclusive scope `research/git_claude/native_move_value_bands/`, using root's prepared official 4.35.0
`environment/build.py` and the 619-entry `LEAN_PATH`. `source/Target.lean` is byte-identical to the packet
`ExactTarget.lean.txt` (checked with `cmp`).

## Plan

Module `NativeMoveValueBands`, namespace `Poincare4D.NativeRelativeCriticalSwap.MoveValueBands`. It imports
`Target`. All three phases are on the same actual native `D : GradientLikeStrip fiveModel g a b crit`, with no
`Boundaryless` and no self-indexing.

- **Phase 1, `exists_native_value_levels`.** A faithful port of reference `Isolate.lean:1915–1964`
  `exists_value_levels`. The honest strict index-to-height `hidx` is an input. The extrema are taken over
  `crit.filter (morseIndex fiveModel g · = 0 / 1 ≤ · / 2 ≤ ·)` and converted by `(D.chart r hr).hkidx`. The empty
  index-≥2 case gives `w₂ = b`.
- **Phase 2, `native_lowering_band`.** The numeric, index, outside-model and `c`-gap premises of q-lowering, at
  `a₂ = v₀+G`, `b₂ = w₂−G`, `a₃ = v₀+5G/4`, `b₃ = w₂−5G/4`, `y₂ = v₀+8G`, `c = v₀+2G` (numeric blocks of
  `exists_moves`).
- **Phase 3, `native_post_lowering_zero_band`.** The zero band and model separation of p-raising, at `a₁ = a+G`,
  `b₁ = v₀+6G`, `a₃ = a+2G`, `b₃ = v₀+11G/2`, `y₁ = v₀+4G`. `rm ≤ R` comes from the genuine `D.hrm`, and is not
  added as an input.
- **Exact-target checks.** `nativeValueLevelsTarget_holds`, `nativeLoweringBandTarget_holds` and
  `nativePostLoweringZeroBandTarget_holds` prove the three `NextIsolationTargets` propositions exactly.

## Boundaries

- Not done here: the restriction / same-flow constructor (DS182), and q/p composition and full isolation (Codex).
- One own-declaration std3/safety/exact-target gate, then a proof commit and a SHA handoff.
- No push, and no account or model change.
