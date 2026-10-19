# Compile and axiom receipt 46 — ActualBoundaryPsi.lean, CP1 part 1 (the forced pieces of ψ)

- Dispatch `74a9db1b9` (CL-ACTUAL-BOUNDARY-PSI); ACK `d10732f5d`; blueprint `PSI-BLUEPRINT.md` (`f141fb1a7`).
- Source: `research/git_claude/shrinking/ActualBoundaryPsi.lean`, 458 lines, sha256
  `dd22b5cace7d3ec0bca8a874e16a82361fccbbb01429cd7309c4890f00127176`. Imports `ActualFilledCutBallBoundary`.
- Compiler: official Lean 4.35.0 via `actual-signed-coface-build/compile.sh`. Exit 0, with no errors and no
  warnings. `compile-psi-cp1a.txt` holds 10 terminal queries, all `[propext, Classical.choice, Quot.sound]`.
- Full owned audit (`AuditPsi.lean.txt`): `AUDIT declarations=51 nonstandard=0` (`audit-psi-cp1a.txt`). No sorry,
  admit, axiom or `choose`.
- Control: `ControlPsi-cp1a.lean.txt` claims the target base norm is at most 1. That is false, since strand I
  reaches `1 + 1/32`. The compiler gives exit 1 and `linarith` fails at the false bound; `sorryAx` appears in
  dependents (`control-psi-cp1a.txt`).

## Proved

- **Well-posedness of the corrected target.**
  - `norm_tubeChart_le_half`: `‖tubeChart(u, ζ).2‖ ≤ 1/2` for `‖ζ‖ ≤ 2`.
  - `norm_target_base`: `‖(target s rL rN a).1‖ ≤ 2 < 8`.
  - `target_ne_parentOuter`: the corrected coface misses the WHOLE parent torus.
- **Target coface.** `isClosedEmbedding_target` holds for every gauge, via the continuity and injectivity of
  `signedTubeParam₀` (from `tubeChart`'s chart) and of `parameterGauge`. The target lies in `boundarySet 1`.
- **Source coface.**
  - `sourceCoface_val`: the whole coface is the actual child cell `(a.2/2, r · a.1.toCircle)`.
  - `sourceCoface_corner`: on `‖a.2‖ = 2` it IS the folded actual tube point
    `lowerPoint (ballTube (t, r · a.1.toCircle))`, with `phaseCoordinate (3/4 + t) = a.2/2`.
- **Source parent torus.**
  - `sourceOuter_val`: `= lowerPoint (ballPoint (sideOf q) q v)`.
  - `sourceOuter_q`: `q = (3/8)·a.1`.
  - `sourceOuter_v`: `v = phase(a.1)^{correction} · a.2`, where `correction = −2·(±1)` is the actual marking twist.
  - `norm_sourceOuter_v`: `‖v‖ = ‖a.2‖`, so the normal boundary lies on the roof's normal boundary.
- **Disjointness.** `sourceOuter_ne_sourceCoface` on the source side, using CP1 of the coface packet through
  `filledToSingle`/`finitePair`; `target_ne_parentOuter` on the target side.
- **The forced part of ψ.** `forcedHomeomorph s rL rN : range (forcedSource s) ≃ₜ range (forcedTarget s rL rN)`.
  - `forced_outer`: the whole parent torus maps to `parentOuter`.
  - `forced_coface`: the whole coface maps to `target`.

  Every ψ of `exists_actual_boundary_psi` restricts to this map for its gauge.

## Not claimed

The exterior map (Whitehead identification), the gluing and bijection (CP2), ψ, the computed gauge table, CP3.
