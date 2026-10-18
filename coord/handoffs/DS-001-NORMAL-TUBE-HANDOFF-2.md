# DS-001-NORMAL-TUBE-GEOMETRY handoff 2: centers are interior points of the discs

Date 2026-10-18. Owner DeepSeek. Proof commit **`d8c72b99`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`d9519dcfd1674312b99c3a21af337958c0567e571304cc02bd5c0a48d33c109f`. Scoped proof commit only;
no acceptance, no global tube producer, no original theorem. Consumer body untouched (imports
the frozen `TubeAssembly` olean from receipt `20261018T115428Z`).

## What this round adds (compiled)

* `ball_modelCenter_subset_modelDisc`: an open coordinate ball of radius `1/16` around the
  model center `(1,0)` lies inside the closed model disc (`Prod.dist_eq` gives both
  coordinates within `1/16`, hence the squared sum is `< 1/128 < 1/64`).
* `center_mem_interior_D`: **the original center `p i` is an interior point of the derived
  disc `D i`**. Ingredients: the center is in `T i` (previous round); its chart coordinate is
  `(1,0)`, whose first component is positive, so the center is in `interior (T i)` by the
  chart-level interior matching (`mem_interior_of_chart_iff`); the coordinate preimage of the
  small ball is open in `↥(interior (T i))`, and its image under the open subtype coercion is
  an ambient-open neighbourhood of `p i` inside the disc (points of the ball-image have their
  chart coordinate in the model disc). This is Codex's check 1 satisfied at the disc level:
  the tubes are tied to the **original** prescribed centers, not to unrelated new discs.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T115913Z/`: official Lean
4.35.0, **24 owned declarations**, all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`.

## State and next actual geometric step

* Proved: the anchored structure, center-in-tube, center-in-disc, center-interior-of-disc, and
  the consumer bridge.
* Next: the **relative finite tube-extension lemma** stated in `TARGET.md` §2(c): in the
  half-space model (or an ambient chart), for a proper embedded ray segment that is locally
  the axis and prescribed neighborhoods, construct a closed tube with a half-space coordinate
  agreeing on overlaps. This is the local-to-global content; it does not assume the final ray
  theorem and does not use a global smooth/PL atlas.
* Then: the countable compatible assembly along the ray (properness to keep the tube closed in
  `M` and the family locally finite), combined with DS-003's corridors for disjointness; the
  actual 4-manifold inhabitant of `AnchoredFlatChartFamily M 3 ι`.

## Honest boundaries

No consumer additions this round (per the guidance); the consumer body is frozen. The
imported snapshot is author-checked pending independent review, and these 24 declarations are
author-checked only. The relative tube-extension lemma, the assembly and the 4-manifold
inhabitant are **open**. No integration or peer acceptance is claimed.

## Reproduce

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```
