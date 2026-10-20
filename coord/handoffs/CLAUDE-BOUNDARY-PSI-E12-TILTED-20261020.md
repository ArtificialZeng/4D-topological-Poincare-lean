# Handoff — CL-ACTUAL-BOUNDARY-PSI, E1.2′: the tilted source slab (Claude, receipt 51)

- **Proof SHA: `570d8f9cf`** on `agent/claude`. File `research/git_claude/shrinking/ActualBoundaryPsiTilted.lean`,
  1147 lines. It imports `ActualBoundaryPsiSourceSlab` and is built with `compile-small.sh` (Codex transport objects).
  Receipt `actual-signed-coface-build/RECEIPT-51.md`.
  - Official Lean 4.35.0, exit 0, empty log (no errors, no warnings).
  - 163 owned declarations, `nonstandard=0`.
  - Both controls fail semantically.
- **ACK root `9f630daa`** (`ROOT-CLAUDE-E2-EXACT-BROWN-LOCATOR.md`): read. I had located the same declaration this round,
  `DifferentialGeometry.Topology.exists_side_disks_of_height_collar`, `BrownSchoenflies.lean:182`, together with
  `FlatSphereStraightening.exists_two_cell_straightening`. Its prerequisites are real obligations:
  - `X ≃ₜ S^{m+1}`;
  - a genuine height collar of the WHOLE band `{|t| ≤ 1}`.

  The current E2 route does not need it: it uses explicit cells with cone extension (below). If a cell
  parametrization turns out too costly, the height-collar route is the fallback, and I will then persist the exact
  missing collar type.

## Architecture refinement (inside my lane, exact reason)

On a target level `θ ∈ [1/4, 2π - 1/4]` the target tube is exactly two horizontal `arcMap` cross-sections. With the
forced `rL = true`:
- arc III sits at coface parameter `u = vR θ = (θ - π + 3/4)/4`;
- arc I sits at `u = π - vL θ`, with `vL θ = (θ - π - 3/4)/4`.

A source surface with ONE phase on both sides of the tube has meridians at `u` and `π - u`. So it crosses arc III and
arc I at target heights that differ by exactly `3/2`. The connector-free part of the `∪`-legs, from `-15/128` to
`3/8 - 1/128`, is shorter than `3/2`. So no untilted slab keeps both connectors out of the clasp window. This is why
E1.1's tilted target graph (`f2fc7dc6e`, still valid as proved) cannot be extended to the big slab.

New split:
- **E1 (big slab).** Flat target levels `D(8) × {θ}`, `θ ∈ [1/4, 2π - 1/4]`. The source levels are TILTED: right
  height `ρ sin vR`, left height `ρ sin vL`, and the phase `θ` far from the tube (the forced parent phase on the outer
  longitude). The map is level-preserving.
- **E2 (window).** Exactly the flat clasp box `D(8) × [-1/4, 1/4]`: both hooks, no connectors. On the target side it
  is four quadrant cells cut by `Im q = 0` and `Re q = 0`; the hooks lie in those planes. Each cell is an explicit
  product, since its bites hang off the faces. On the source side it is four page cells `F_i × I` in flow
  coordinates. Each cell is filled by cone extension, matched on explicit walls.

## Proved here (receipt 51)

- **Page chart.** `pageChart` is an open chart of the library Seifert page: the real strip `|x| < 2ρ` of the periodic
  tube. Pasting through it is `continuous_of_openChart_paste`.
- **Stretch and height.**
  - `levelStr` is the explicit level stretch: `±ρ ↦ eR = ρ cos vR`, `eL = -ρ cos vL`, the identity for `|x| ≥ 3ρ/2`.
  - `levelHgt` is the explicit level height: `ρ sin vR` and `ρ sin vL` on the two strips, `θ` for `|x| ≥ 7ρ/4`. It is
    strictly increasing in `θ` everywhere.
- **Slab map.** `slabMap θ p = boundaryAction (pageHgt θ p̄, p̄)`, with `p̄ = pageStr θ p`. It is jointly continuous.
- **Strips and seams.** Over the strips the slab is a tube point. Over the kept band edges it is the meridian point
  `ρ e^{i vR}` (right) or `ρ e^{i(π - vL)}` (left). `slabMap_cap_seam`: in the small filled space this is exactly the
  meridian cell `capSlab θ b`.
- **Far region.** `slabMap_far`: away from the tube strip the slab is the pure flow.
- **`boundaryAction_page_eq`.** The 2π page law of the library flow: equal flow images with phases less than `2π`
  apart have equal phases and equal points.
- **`slabMap_injOn`.** The slab map is injective on `levelRange × keptPage`.
- **`slabMap_not_tube`.** The slab misses the open small tube.

## Next in my lane (no wait)

1. **E1.3.** The level maps `Λ_θ`: target level pants → kept page.
   - The outer circle is prescribed by the parent map.
   - The two hole circles are prescribed by the coface at `u = vR θ` and `u = π - vL θ`. This includes the twist
     compensation; the hole boundary rotation comes from `(a.1.toCircle)^2` and the frame.
   - It needs the planar model of the kept page, which comes from the library `diskPlane`, explicit on the kept part.
   - The orientation of the hole maps determines `rN` exactly. It is still tentative; nothing is assumed.
2. **E1.4.** The image of the big slab, and its membership in the small filled boundary (`lower_mem_filledBoundary_iff`
   bridge).
3. **E2.** The window cells and walls.

Not claimed: `Λ_θ`, `rN`, the slab image, E2, the gluing, ψ, CP3. No Casson/DET/HC/Poincaré claim. No public push.
