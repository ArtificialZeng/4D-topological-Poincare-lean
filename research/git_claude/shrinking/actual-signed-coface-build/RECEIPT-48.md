# Compile and axiom receipt 48 — ActualBoundaryPsiSlab.lean, E1.1 (the target graph meridian disk against the coface)

- Same task (dispatch `74a9db1b9`, continuation `85ab3f9f6`, checkpoint note `c02ddb6f7`). Builds on E1 part 1
  (`1c512e661`, receipt 47).
- Source: `research/git_claude/shrinking/ActualBoundaryPsiSlab.lean`, 334 lines, sha256
  `dca869f9e10be90fed11f99b4c83c6125bf6eb08bf8d2d8a4000e9446e6eff83`. Imports `ActualBoundaryPsiE1`.
- Compiler: official Lean 4.35.0 via `compile.sh`. Exit 0, no errors, no warnings (`compile-psi-e1b.txt`).
- Owned audit (`AuditSlab.lean.txt`, module `ActualBoundaryPsiSlab`): `AUDIT-SLAB owned declarations=26 nonstandard=0`
  (`audit-psi-e1b.txt`), all `[propext, Classical.choice, Quot.sound]`.
- Controls (`ControlPsi-e1b.lean.txt`, `control-psi-e1b.txt`; exit 1). Both fail semantically:
  1. The cap-π flat level claimed as `π - 3/4`, with the same proof. It leaves `3/4 + π = -3/4 + π`.
  2. The cap-π slab offset claimed as `+4v`. It leaves `exp(π + 3/4 - 4v) = exp(π + 3/4 + 4v)`.

## Proved

- `graphLevel`: the explicit target meridian graph over `D(8)`.
  - It is continuous.
  - `π + 3/4` on `‖q - 1‖ ≤ 1/16` and `π - 3/4` on `‖q + 1‖ ≤ 1/16`.
  - It lies in `[π - 3/4, π + 3/4]` on `D(2)`.
  - It is `0` on `‖q‖ = 8`, the forced level of the source Seifert boundary under the parent map.
- `tubeChart_generic`: a chart point at a generic angle is at one of the two exact arc parameters. This uses
  `slice_generic` and `tubeChart.injOn`.
- `target_base_norm_sub`: the target base distance, through `xor s true`.
- **`target_graphSlab_caps`** (E1.1): with `rL = true`, if a target coface point is on the slab level
  `graphLevel(base) + τ` for some `|τ| ≤ 1/2`, then one of two things holds.
  - `a.1 = τ/4`, and the base is within `1/32` of `-1` (cap zero).
  - `a.1 = π - τ/4`, and the base is within `1/32` of `+1` (cap π).
- **`graphSlab_capZero`, `graphSlab_capPi`** (the converse): for `|v| ≤ 1/8`, the cap collars lie on the slab at
  offsets `+4v` and `-4v`, with bases within `1/32` of `∓1`.

  With `coface_edge_normal` (source phase `r sin u`), this is the slab level map on the two target cylinders.

## Not claimed

The slab parametrization and its frontier, the source slab (which needs the footprint-wide Seifert phase, handoff
`CLAUDE-BOUNDARY-PSI-E1A-20261020.md`), the slab map, rN, E2, ψ.
