# Freeze — CL-ACTUAL-SEAM-CORNER-LOCUS

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3 axioms. Hashes are in
`TARGET_FREEZE.json`; the generator is `spec/gen_target.py`. Before freezing, the formula path was probed in
`build/probes/runs/002-F` (exit 0).

Definitions, on the same original objects:
- `cornerTorus sign k := localInclusion sign k '' {p | ‖(closedRealization p).1‖ = normalRadius ∧
  ‖(closedRealization p).2‖ = normalRadius}`;
- `tubeCornerParams sign k := ExplicitFiniteGeneratorTubes.tube sign k ⁻¹' cornerTorus sign k`, over the FULL CLOSED
  normal disk.

`seamCornerLocusTarget`: for every `n`, `sign` and `k`,
1. for every `j ≠ k`, `Disjoint (range (tube sign k)) (cornerTorus sign j)`;
2. `tubeCornerParams sign k = {p | ∃ t : unitInterval, p.1 = ((t/2 : ℝ) : loopCircle) ∧
   (localCoordinates (sign k) (longitudinal (sign k) t, (p.2:Plane).re, (p.2:Plane).im)).1 = 0}`.

**Notation correction (types only).** The proposal's `(p.1 : _) = ((t:ℝ)/2 : ℝ)` is replaced by the actual
`loopCircle` (`UnitAddCircle`) coercion.

**Phase and endpoint identifications.**
- `z = t/2` for `t ∈ [0,1]` is the local arc (`periodicFamily_first_half`).
- `z = (1+t)/2` is the outside arc (`periodicFamily_second_half`).
- The port faces are `z = 0` (`t = 0`) and `z = 1/2` (`t = 1`), both covered by the first-half `t`.

No hypothesis, no interior-only restriction, no success input. The raw consumer is `exactRaw`.
