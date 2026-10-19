# Compile and axiom receipt 47 — ActualBoundaryPsiE1.lean, E1 part 1 (exact coface-edge phase and gauge coorientation)

- Dispatch `74a9db1b9` (CL-ACTUAL-BOUNDARY-PSI); continuation `85ab3f9f6`; checkpoint note `c02ddb6f7`
  (`E1-CHECKPOINT.md`). CP1 part 1 `ab09cbe7e` is unchanged.
- Source: `research/git_claude/shrinking/ActualBoundaryPsiE1.lean`, 403 lines, sha256
  `a1d4c6d0ec69733eff0b95872e1fd5792eb70f3304bdfca183629880c8914fb9`. Imports `ActualBoundaryPsi` (CP1); same namespace
  `Poincare4D.ActualBoundaryPsi`.
- Compiler: official Lean 4.35.0 via `actual-signed-coface-build/compile.sh`. Exit 0, no errors, no warnings
  (`compile-psi-e1a.txt`).
- Owned audit (`AuditE1.lean.txt`, restricted to declarations whose module is `ActualBoundaryPsiE1`):
  `AUDIT-E1 owned declarations=29 nonstandard=0` (`audit-psi-e1a.txt`). Every one is
  `[propext, Classical.choice, Quot.sound]`. No sorry, admit or axiom.
- Controls (`ControlPsi-e1a.lean.txt`, log `control-psi-e1a.txt`; exit 1). Both fail semantically:
  1. The `rL = true` cap-zero angle claimed with the wrong sign `π - 3/4 - 4v`, using the identical proof script. It
     fails at the final `ring` with the residual goal `-3/4 + π + 4v = -3/4 + π - 4v`.
  2. The `rL = true` coorientation claimed with the reversed-gauge numbers. `nlinarith` fails with all hypotheses
     elaborated.

## Proved (exact equations on the original objects)

### Source

- `outsidePoint_normal`: the actual tube normal at transverse `(u, v)` is
  `normalRadius · e^{i·normalAngle(t,u,0)} · e^{i v}`. Relative to the tube's reference phase, the phase is exactly
  `v = Im w`.
- `outsidePoint_normal_surfacePhase`: for `|u| ≤ GeneratorOutsideRibbon.radius` the reference phase IS the library
  `surfacePhase`.
- `periodicFamily_first_quarter` / `_last_quarter`: the original circle pasting reads loop angle `3/4 + t` at outside
  time `1/2 - 2t` (for `t ≤ 1/4`) or `5/2 - 2t` (for `t > 3/4`).
- `ballFold_ballTube_first/last_quarter`: the corresponding folded cut-tube points are actual outside plumbing points.
- `sourceCoface_eq_lowerPoint`: the CP1 corner seam for ANY phase `t` reading `a.2/2`.
- **`sourceCoface_edge_first_quarter` / `_last_quarter` with `coface_edge_normal`, `coface_edge_base`** (the E1
  phase/cap-incidence equation). On `‖a.2‖ = 2`, the actual coface point is
  `adjunctionLower (outsideFamily (time, tq (r · a.1.toCircle)))`. Its base is `γ(time, r cos u)` and its normal is
  `normalRadius · e^{i·normalAngle(time, r cos u, 0)} · e^{i r sin u}`.

  So the coface collar's relative Seifert phase is `r sin u`. It is zero exactly at the caps `u = 0, π`; its slope is
  `+r` at `u = 0` and `-r` at `u = π`.

### Target

- `target_capZero_normal` / `target_capPi_normal` (`rL = true`): the normal angle is `π - 3/4 + 4v` at `u = v` and
  `π + 3/4 - 4v` at `u = π + v`.
- `target_capZero_normal_false` / `target_capPi_normal_false` (`rL = false`): `π - 3/4 - 4v` and `π + 3/4 + 4v`.
- `tubeChart_capZero_snd` (`-lq - wtr · conj ζ`, flat arc III) and `tubeChart_capPi_snd` (`lq + wtr · ζ`, flat
  arc I); `target_base` (the base read through the gauge and the `xor s true` conjugation).

### Gauge coorientation

- `coorient_true`: with `rL = true`, the source phase `r sin u` and the target angle offset from the flat cap level
  have the same sign at both caps.
- `coorient_false`: with `rL = false` they have opposite signs at both caps.

## Exposed premise (not assumed)

The library `surfacePhase` is only proved equal to the reference phase for `|u| ≤ GeneratorOutsideRibbon.radius`.
That radius is an independent `choose` (`exists_actual_closed_ribbon`), with no proved relation to
`FiniteSingleCancellation.tubeRadius`.

A capped-compression slab at the ACTUAL radius therefore needs a Seifert phase that equals the reference phase on the
whole tube footprint, `|u| ≤ ExplicitPeriodicTube.radius s`. The exact statement is in the handoff
`CLAUDE-BOUNDARY-PSI-E1A-20261020.md`.

## Not claimed

The slab maps, the local (port) quarters, the bit `rN`, E2, the gluing, ψ, CP3. The gauge table is NOT proved: only the
local coorientation that forces `rL = true` for a phase-slab construction is.
