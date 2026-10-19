# Compile and axiom receipt 40 — WhiteheadLongitudeIntersectionTwisted.lean, packet `e3ba973b` complete

- Packet: integration `e3ba973b` (`claude-twisted-longitude`). ACK: `ca375bc1`. This supersedes receipt 39
  (`117bc2f6`), which is the same proofs under the old name `twistLongitude`.
- Source: `research/git_claude/shrinking/WhiteheadLongitudeIntersectionTwisted.lean`, 1013 lines, sha256 `a46678ef69405eafebb1c11a2f3c9f318f376c9eb7de8de129344e1c7bcdc29d`.
  The import is `WhiteheadBoundaryParametrization`, which brings in `WhiteheadLongitudeIntersection`,
  `WhiteheadSpanningDisk` and `WhiteheadTube`.
- Compiler: official Lean 4.35.0 via `longitude-intersection-build/compile.sh`. Exit 0, with no warnings.
  `compile-twist-final.txt` holds five terminal queries, all `[propext, Classical.choice, Quot.sound]`.
- Exact terminal types are in `types-twist.txt` (probe `TypesTwist.lean.txt`).
- Control: `ControlTwist-capSign.lean.txt` claims the hook-A cap volume is `+wtr/2`. The compiler gives exit 1, and
  `sorryAx` appears in `twist_boundary_bookkeeping` (`control-twist-capSign.txt`).

## CP1 — the prediction HOLDS literally (no counterconfiguration)

- `twistedLongitude u := tubeChart (u, (u.toCircle : ℂ)^2)` is the brief's exact curve.
- `twistedLongitude_source_law` is the brief's exact existential statement: the source angles are exactly `cA`,
  `cB`, `3π/2` and `5π/2`.
- `source_points_distinct`: these four are pairwise distinct as angles.
- Explicit witnesses `ptA … ptD`, with trigonometric coordinates and no `choose` (printed in `types-twist.txt`):
  - `ptA = (θA + wtε·dT cA, 4·wtr·sin(2cA))`, and `ptB` is the analogue at `cB`;
  - `ptC` and `ptD` have `d = dT(3π/2) = dT(5π/2) = 1/4 − wtr`.

  All four lie in `spanDomain` (`ptA_mem … ptD_mem`).
- The strengthened exhaustive (u, p) law is `twistedLongitude_eq_spanMap_iff`. It is built from the original piece
  laws, the collision structure through the winding `k`, and the original `int_mem_of_abs_lt`, sheets, `spanDomain`
  and `det3`.

## CP2 — actual local signs, compared with the boundary orientation

- `twist_crossing_certificates`: the real lifts equal the actual chart pieces, have actual `HasDerivAt`, and match the
  lifted sheets. The oriented volumes are `+κH·d/4`, `+κH·d/4`, `−wtr/2`, `−wtr/2`.
- `twist_boundary_bookkeeping` combines three things:
  - the actual `coreBoundaryParam` clockwise lift (`−2π` per period; `radial` is the orientation-compatible
    affine map `(s,t) ↦ (s−π)+t·i`, `radial_affine`);
  - the twisted local-sign sum `0`;
  - the ORIGINAL local-sign sum `2`, reusing `tipA_certificate` / `tipB_certificate` from receipt 36 without
    reproving them.

## Not claimed

The classical linking/intersection theorem, `lk` values, the chirality/sign convention, a corrected CP2, or any
change to the frozen contract or old stages.
