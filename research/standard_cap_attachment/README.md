# Marked coordinates on the independent radial cap

The two frozen sources construct a genuine homeomorphism from the independent radial body to a full interval times the prescribed complex closed disk, carrying the whole spherical dome disk pointwise to the upper face `(1,w)`. The natural parameters are `0<ε<1`, `0<r`, and `ε²+r²<1`. No marked homeomorphism, local flatness, disk-source inclusion, or omitted-pole hypothesis is supplied as an input field.

Namespace: `Poincare4D.StandardCapAttachment`. Source order/public counts: `CapDomeChart` 29, `StandardCapAttachment` 16 (45 total).

## The real chart and marked comparison

The open source is `domeDomain ε={w:ℂ | ε²+‖w‖²<1}`. Its graph is the actual Euclidean cap-boundary point `(sqrt(1−‖w‖²),w)` in the ordered real coordinates `CocoreBall.linearCoordinates`. `domeHomeomorph` proves a continuous two-sided inverse to the entire cap frontier with first coordinate strictly greater than ε. `frontier_cap_of_height` proves the necessary whole-frontier equality on that open halfspace from genuine open-set frontier locality.

The existing ambient `capStraightening` sends the entire actual cap frontier to S2. This yields a genuine partial sphere chart. The explicit omitted pole is the image of `(ε,0)`; `planeCenter_mem_frontier` proves that this plane-center point is on the cap frontier, and `domeSphere_ne_pole` proves avoidance on the entire open chart source.

`closedBall_subset_chart_source` proves that the complete Euclidean parameter disk of radius r is inside this actual chart whenever `ε²+r²<1`; the strict margin includes its full boundary circle. `domeDisk hε hr hεr` is the actual continuous map with value `(sqrt(1−‖w‖²),w)`. `chart_domeDisk` identifies every whole complex parameter with the image of this same disk under `radialBodyBall`.

The existing proved `SphereDiskExtension.exists_ball_homeomorph_between_charts` then compares this chart with the already explicit full-face chart `CocoreFlatFaceChart.chart hr`. The complete radial-body map

`markedCoordinates hε hε1 hr hεr : radialBody ε ≃ₜ I×closedBall (0:ℂ) r`

is constructed by composing the actual radial-body ball map, this genuine marked ball comparison, the existing co-core ball inverse, and the explicit interval-cylinder coordinates. The terminal exact formulas are:

- `markedCoordinates_domeDisk ... w = (1,w)` for every whole closed-disk parameter w.
- `markedCoordinates_symm_upper ... w = domeDisk ... w` for every such w.

No complex coordinate or boundary-circle parameter is discarded or changed.

## Verification and scope

Author fresh evidence is in `evidence/verification.json`: official Lean 4.35.0, both complete sources freshly compiled with empty diagnostics, every public declaration checked by `#print axioms`, actual import-header/configuration SHA manifests unchanged, no forbidden tokens or unresolved imports. The independent peer review is separately in `research/standard_cap_attachment_peer_review` and is not represented by the author objects.

Only this new research directory was written. Canonical/reference/configuration files and previous proof freezes were untouched. This batch supplies a real marked cap-cylinder input; it does not itself compare the complete cut-space/tube configuration with the actual parent, assert an ambient Kirby identification, or prove a preferred framing.
