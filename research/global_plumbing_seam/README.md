# Actual seam-crossing coordinates: continuous and injective

Source: `formal435/Poincare4D/GlobalPlumbingSeam.lean`, namespace
`Poincare4D.GlobalPlumbingSeam`. No frozen plumbing source or aggregate
is changed. The source contains the actual map and its proved pasting
and injectivity properties, rather than taking an open chart as input.

## Exact open source

With `R=1/4`, `r=1/8`, and `width=1/32`, the source is the literal open
subset of `Ambient=ℂ×ℂ`

```text
R−width < norm(z), norm(z) < R+width, norm(w) < r.
```

`isOpen_source` proves its openness. In particular every source point
satisfies `norm(z)>r`, proved by `source_base_gt_normal`. There is no
angular restriction. Each port therefore has a full annular open
neighborhood in the base coordinate, crossing its inner/outer seam.

The two relatively closed pieces are `lowPiece` (`norm(z)≤R`) and
`highPiece` (`R≤norm(z)`). `pieces_cover` proves they cover this whole
open source. For a side `b : Bool` and sign `negative : Bool`:

- `lowMap` sends `(z,w)` into the actual `b`-th local tube, followed by
  the actual local-patch inclusion into the global quotient. Its physical
  local coordinates are `(z,w)` on the left and
  `signedSwap negative (z,w)` on the right.
- `highMap` sends `(z,w)` to the actual outside point
  `(center b+z,w)`, followed by the actual outside inclusion. The theorem
  `outsideBase_mem` proves membership in the specified planar two-hole
  region: the own-hole distance is at least `R`, the other center is at
  distance `2`, and the outer disk has radius `3`.

`lowMap_eq_highMap` proves actual agreement at `norm(z)=R` using
`innerPort_coherence`. `seamMap` chooses the low formula first and the
high formula otherwise. `seamMap_low` and `seamMap_high` prove both exact
restriction formulas, including their equality on the seam.
`continuous_seamMap` follows by actual finite closed-pasting; no
continuity property or topology is assigned by a model field.

## Exact collision control

Each individual tube and each shifted outside formula is injective.
`tubeMap_eq_port` addresses the nontrivial global collision: a local
tube point with base norm greater than `r` can equal a gluing port only
on its own marked side, with both base and normal coordinates unchanged.
An opposite-side port has first or second physical coordinate bounded
by `r`, contradicting the near-port base norm. The real signed coordinate
interchange is included in this calculation.

For a low/high collision, the actual global adjunction collision
criterion supplies a genuine port. The previous matching result and
the actual outside equality then force the same source `(z,w)`.
This is `lowMap_eq_highMap_imp`. The four possible low/high pairs yield
`injective_seamMap`, with no extra quotient-identification assumption.

## Actual port coverage

For any original `Torus` point `(z,w)` with `norm(w)<r`, `portSource`
is the actual source point `(z,w)` at `norm(z)=R`.
`seamMap_port` equals the canonical local image of that exact marked
port, and `seamMap_port_outside` equals its exact outside image.
`localPort_mem_range_seamMap` and `outsidePort_mem_range_seamMap` provide
the corresponding explicit range-membership endpoints. Thus these
coordinates cover every port point with interior normal coordinate,
with no restriction on the base-circle angle.

## Scope and verification

This module proves a continuous injective map with explicit seam
coordinates and an actual open four-dimensional source. Openness of the
image, hence `IsOpenEmbedding`, is a separate task in
`GlobalPlumbingSeamOpen.lean`; it is not inferred here from injectivity.
This module assumes no manifold atlas or framed-handle identification
for the raw global quotient, and proves no smoothing or zero framing.

The independent `lake build Poincare4D.GlobalPlumbingSeam` completed
2517 jobs with exit 0 and zero warnings on Lean 4.35.0-rc3. All 41 public
declarations are checked by `AxiomAudit.lean`; only `propext`,
`Classical.choice`, and `Quot.sound` occur, without `sorryAx`.
The frozen source hash is in `verification.json`, and raw logs are in
`build.log` and `axioms.log`.
