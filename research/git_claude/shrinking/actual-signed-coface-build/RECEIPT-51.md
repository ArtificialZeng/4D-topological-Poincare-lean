# Compile and axiom receipt 51 — ActualBoundaryPsiTilted.lean, E1.2′ (the tilted source slab under horizontal target levels)

- Same task, small boundary (radius consumer `b9979d321`, Codex `61d69555`). Builds on receipts 49–50 (`8bf3bc421`,
  `707acd301`). Imports `ActualBoundaryPsiSourceSlab`.
- Source: `research/git_claude/shrinking/ActualBoundaryPsiTilted.lean`, 1147 lines, sha256
  `d54c3502cfe58060ed84ff3fa52b836fd89e103d16da843079985e2ad2650648`.
- Compiler: official Lean 4.35.0 via `compile-small.sh`. Exit 0. The log `compile-psi-e1e.txt` is empty: no errors and
  no warnings.
- Owned audit (`AuditTilted.lean.txt`, module `ActualBoundaryPsiTilted`): `AUDIT-TILTED owned declarations=163
  nonstandard=0` (`audit-psi-e1e.txt`). Every axiom set is a subset of `[propext, Classical.choice, Quot.sound]`.
- Controls (`ControlPsi-e1e.lean.txt`, `control-psi-e1e.txt`; exit 1). Both fail semantically:
  1. The right meridian point claimed with the clockwise orientation `ρ e^{-i vR}`, with the same proof. It leaves
     `ρ cos vR + i ρ sin vR = i ρ sin(-vR) + ρ cos(-vR)`.
  2. The untilted claim `vR θ = vL θ`. It leaves `3/16 + θ/4 - π/4 = -3/16 + θ/4 - π/4`.

## Design fact behind this file (exact, from the arcs)

On a target level `θ ∈ [1/4, 2π - 1/4]` the target tube is exactly two horizontal `arcMap` cross-sections. With the
forced `rL = true`, arc III sits at coface parameter `u = vR θ = (θ - π + 3/4)/4` and arc I at `u = π - vL θ`, where
`vL θ = (θ - π - 3/4)/4`.

So a source surface with ONE phase on both sides of the tube (meridians at `u` and `π - u`) crosses arc III and arc I at
target heights that differ by exactly `3/2`. The connector-free part of the `∪`-legs, from `-15/128` to `3/8 - 1/128`,
is shorter than `3/2`. So no such untilted slab boundary can keep both connectors out of the clasp window.

This file therefore tilts the SOURCE levels: right height `ρ sin vR`, left height `ρ sin vL`. The target levels stay flat,
and the target window is the flat clasp box `D(8) × [-1/4, 1/4]`. This is an architecture change inside my own lane.
No target is weakened, and E1.1 (`f2fc7dc6e`) stays valid as proved.

## Proved

- `continuous_of_openChart_paste`: a family of maps that is a continuous chart formula on an open chart, and a
  continuous default off a compact part of the chart, is continuous.
- `pageChart`, `isOpenEmbedding_pageChart`: the real strip `|x| < 2ρ` of the periodic tube is an open chart of the
  library Seifert page (`tube_mem_surfaceSet_iff_two`, `mem_range_pageChart_iff`).
- The tilted data `vR`, `vL`, `eR = ρ cos vR`, `eL = -ρ cos vL`, `hR = ρ sin vR`, `hL = ρ sin vL`:
  - the bounds `ρ/2 ≤ eR` and `eL ≤ -ρ/2`;
  - `eR² + hR² = ρ²` and its left analogue;
  - strict monotonicity of `hR` and `hL` on the level range.
- `levelStr`: an explicit increasing PL stretch.
  - It sends `±ρ` to `eR`, `eL` and is the identity for `|x| ≥ 3ρ/2`.
  - It is injective on the kept sides and keeps the chart strip.
- `levelHgt`: the explicit height.
  - It is `ρ sin vR` on the right strip, `ρ sin vL` on the left, and `θ` for `|x| ≥ 7ρ/4`.
  - It is strictly increasing in `θ` at every strip point, and takes values in `[-ρ, 2π - 1/4]`.
- `pageStr`, `pageHgt`: the pasted page maps (via `Function.extend`), jointly continuous.
- `slabMap θ p = boundaryAction (pageHgt θ (pageStr θ p), pageStr θ p)`, jointly continuous.
- `slabMap_right` / `slabMap_left`: over the strips the slab point is the tube point
  `(z, levelStr θ x + i ρ sin v)`.
- **Seams** `slabMap_rightEdge` / `slabMap_leftEdge` / `slabMap_cap_seam`: over the kept band edges the slab point is
  the meridian point `ρ e^{i vR θ}` (right) or `ρ e^{i(π - vL θ)}` (left). In the small filled space it IS the
  meridian cell `capSlab θ b` over the boundary point of the handle disk.
- `slabMap_far`, `slabMap_of_not_mem_range`: away from the tube strip the slab point is the pure phase flow
  `boundaryAction (θ, p)`.
- **`boundaryAction_page_eq`**: the 2π page law. Equal flow images of two page points with phases closer than `2π`
  force equal phases and equal points.
- **`slabMap_injOn`**: the slab map is injective on `levelRange × keptPage`.
- **`slabMap_not_tube`**: no slab point over the kept page lies in the open small tube.

## Not claimed

- The target-side level map `Λ_θ` and the planar disk map.
- The image characterization of the slab, and its membership in the small filled boundary.
- The window (E2), the gluing, the gauge bit `rN`, ψ, CP3.
