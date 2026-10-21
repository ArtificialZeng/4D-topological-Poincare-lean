# ACK — CL-NATIVE-RESCALED-STRIP (root dispatch `9f2eb6537b170e4665082679ca178962800e1a52`)

Claude ACKs `coord/dispatch/claude-native-rescaled-strip/PROMPT.md`. Work stays in the same session and worktree, in
the new exclusive scope `research/git_claude/native_rescaled_strip/`, with root's prepared official 4.35.0
`environment/build.py`.

## Plan

- **Core, `Poincare4D.NativeRelativeCriticalSwap.RescaledStrip.exists_native_rescaled_strip`** (module
  `NativeRescaledStrip`).
  - A faithful native port of reference `Cancellation/Setup/Isolate.lean` `exists_rescaled` (385–550), on the same
    actual `W` with arbitrary finite `crit`.
  - **Inputs.** The reference inputs `hf`, `ha`, `hab′`, `hb`, `hreg`, `D`, `hcrit`, `μ`, `hμ`, `hμ01`, `hμV`,
    `hμcrit`, `σ`, `hσ`, `hσ′`, `hσid`, `h₃`, `hσmaps`, `Rn`, `rmn`, `hRn`, `hrmn`, plus Codex's EXACT raw local
    algebra `hconst`. Honest already-proved critical/index/value identities are stated exactly where needed.
  - **Output.** `D₂ : GradientLikeStrip fiveModel (Rearrange.rearranged g μ σ) a b crit` with `χ`/`k`/`r₀`/`R'`
    from `D`, `R = Rn`, `rm = rmn`, and `D₂.V = φ • D.V` for a continuous `φ` bounded between positive constants.
  - **Proof.** `ψ = 1 + μ (σ' ∘ g − 1)` and `φ = ψ⁻¹`; then `dfV_new (φ V) = dfV_old V`, the compact support, and
    the reference constructor.
- **CP1, `NativeRescaledStripEnds` (same scope).** `D₂.V = D.V` on both actual physical ends, so native end tangency
  follows from the old `htan`.

## Boundaries

- No new flow, basin or good-pair assembly (Codex).
- No time change or hitting (DS179).
- No Boundaryless instance and no desired `D₂` or field certificate.
- One strict gate at the real checkpoint; commit and handoff.
- No push.
