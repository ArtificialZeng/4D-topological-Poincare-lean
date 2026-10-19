# Compile and axiom receipt 38 — WhiteheadBoundaryParametrization.lean, CP1 + CP2

- Packet: integration `ff18a400` (`claude-boundary-parametrization`), with frozen spec
  `codex/research/git_codex/longitude_next_contract/NEXT_PACKET.md`. ACK: `b8994339`.
- Source: `research/git_claude/shrinking/WhiteheadBoundaryParametrization.lean`, 427 lines, sha256 `39f3357f1e55dcfad0df688a677181b7eee3e0532e52aa90633f2442d4ee8f76`.
  The only import is `WhiteheadLongitudeIntersection`. Root's `BoundaryRadialSeed` (centre inside the capsule,
  centre off the edge, `radial ≠ 0` on the edge, continuity) is copied with attribution into namespace
  `BoundaryParam`; the literal `radial (x, y) = (x − π) + y·I` is unchanged.
- Compiler: official Lean 4.35.0 via `longitude-intersection-build/compile.sh`. Exit 0, with no warnings.
  `compile-boundary.txt` holds seven terminal queries, all `[propext, Classical.choice, Quot.sound]`. There is no
  `sorry`, `admit` or `axiom`. The exact terminal types are in `types-boundary.txt` (probe `TypesBoundary.lean.txt`).
- Control: `ControlBoundary-increment.lean.txt` claims the increment `+2π`. The compiler gives exit 1, and
  `sorryAx` appears (`control-boundary-increment.txt`).

## CP1 — an actual homeomorphism, with no parametrization as input

- `coreBoundaryParam : Real.Angle ≃ₜ {p // p ∈ spanEdge}` is the inverse of the chart angle
  `edgeAngle p = (tubeChart.symm (spanMap p)).1`:
  - it is continuous because `tubeChart.continuousOn_symm` applies on the target, by the boundary image law;
  - it is injective by `edgeAngle_spec` and `injOn_spanEdge`;
  - it is surjective by `tubeChart_zero_mem_image` and `left_inv`;
  - the literal edge is compact (`isCompact_spanEdge`: closed domain minus open interior, inside a box), so
    compact-to-T2 gives the homeomorphism.
- `spanMap_coreBoundaryParam`, and the four original piece laws `coreBoundaryParam_arcI/hookA/arcIII/hookB`. Each piece
  point is shown to lie in `spanEdge` (the hooks use `spanCap (sin φ) = spanD·cos φ`) and identified by injectivity
  from the original core formulas. This includes the endpoints, because the hook laws are closed. Nonvacuity:
  `coreBoundaryParam_cA = (spanB + spanD, 0)`.

## CP2 — global clockwise lift

`exists_clockwise_boundary_lift` holds with `β s = −s + cA + arg (radial (edge s) · e^{i(s − cA)})`.

- **Continuity.** The rotated coordinate stays in the slit plane (`twistedRadial_mem_slitPlane`). This is proved piece
  by piece on the ACTUAL boundary in `twisted_angle_ne_pi`:
  - arc I: `Im = 1`, so `arg ∈ [0, π]`;
  - hook A: `Re > 0`, so `|arg| < π/2`;
  - arc III: `Im = −1`, so `arg ∈ (−π, 0)`;
  - hook B: `Re < 0`, so `|arg| > π/2`, split by the sign of `Im` (k = 0 or 1).

  In every case `arg + σ − cA` has a representative strictly inside `(−π, π)`.
- **Lift property.** `(β s : Angle) = arg (radial (edge s))`, by `arg_mul_coe_angle` and `arg_exp_mul_I`.
- **Increment.** `β (s + 2π) = β s − 2π` comes from periodicity of the actual loop and `exp (2πI) = 1`. It is not an
  input.

## Not claimed

Singular-chain degree, the classical linking/intersection theorem, `fr = −2`, actual `fr = 0`, nonexistence of the
frozen CP2, or a corrected coface identification.
