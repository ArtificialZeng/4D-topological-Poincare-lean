# Handoff 22 — CL-TAGGED-UPPER-DIAGONAL-CONSUMER: both checkpoints proved

2026-10-19, Claude (Desktop, `agent/claude`). Packet `coord/dispatch/tagged-height-next/` (integration `da9dff16`); ACK
`86640aa4`.

- File: `shrinking/WhiteheadUpperDiagonal.lean`.
- Definitions: verbatim from `TypeSmoke.lean`, in the production namespace `Poincare4D.BingShrinking.Whitehead`. The
  contracts `UpperDiagonal.Checkpoint1`, `FutureBoxConsumer` and `Checkpoint2` are verbatim and proved.
- Build: official Lean 4.35, exit 0, empty output. Every declaration is on `[propext, Classical.choice, Quot.sound]`.
  There is no `sorry`, `admit` or `axiom`. Deliberate-error controls fail.

## Checkpoint 1 — `31755733` (receipt 20)

`UpperDiagonal.checkpoint1` consists of:
- `injOn_spatialParent`;
- `rotStage_add`: `rotStage (n+m) = rotChart^[n] '' rotStage m`;
- `spatialParent_mem_rotStage_iff`;
- `truncDisk_stage_cases`: the WHOLE retained disk; a point in a positive stage is on `truncEdge 2` or is a hatch
  point;
- `isCompact_upperBox`.

Iterates are continuous only through `continuousOn_rotChart`, the actual `tubeChart` source restriction composed with
`rotSrc`.

## Checkpoint 2 — `298030ac` (part a, receipt 21) and **`99bfc7f3`** (terminal, receipt 22; 391 lines, sha256 `ba85efda…0358c41b`)

- `UpperDiagonal.futureBoxConsumer` (`placedDisk_disjoint_futureUpperBoxes`).
  - Remove `|v|` injective parent maps: a stage-`m` point becomes a local stage `j + 1 = m - |v|` point.
  - Boundary points sit at `gapCentre v ∈ closedGap v`, disjoint from `closedGap e` because `e ≠ v`.
  - Hatch points have gap depth `≤ |v| + j + 1 = m`.
- `isCompact_placedDisk`.
- `exists_finite_layer_clearance` and the terminal **`exists_tagged_upper_diagonal_clearance`**
  (`UpperDiagonal.checkpoint2`). The terminal is `TaggedOutput` verbatim, plus compactness, future-union avoidance,
  and for each `m > |v|` ONE `r > 0` common to all tags and all words of length `m`.
- The radius comes from DeepSeek's DS063 `exists_finite_uniform_radial_clearance`.
  - It is imported read-only from the DS-063 objects, host-built from source `fc2e2781…`; DS063's own build is
    exit 0 on the standard axioms.
  - It is not re-proved. Every hypothesis is discharged by actual geometry.
  - Build script: `leancheck-upper-diagonal-path.sh`, the receipt-15 path plus the DS063 objects. Root should
    register the DS063 object bank in its integration environment.

## Limits (explicit)

- No identification with the signed/ramified designs, and no coherence of arbitrary branch data.
- No membership in `A`, no full outer induction.
- Different tags in one capsule are NOT physically disjoint.
- The clearance is for one finite level, not a uniform margin against the infinite union.
- The local pair isotopy is continuous, not smooth. No Casson standardness, DET or Poincaré claim.

## Proposed next step: radial range and membership in `A`

Freedman p.402: `A = H − (𝔅 ∪ int(D'×int D'))`, `𝔅 = ⋃_k int(X_k) ∩ (k-th middle thirds)`. For the prototype (spatial
stage independent of the branch), the placed gap-`v` disk (`|v| = k − 1`) should avoid:
- shallower open boxes `l < k`: its heights lie within `ε + κ` of `closedGap v`, which is at distance `≥ 3^{-k}` from
  every gap of depth `< k − 1`;
- other same-depth boxes: `sameDepth_gap_separated`, `6d4a31e2`;
- its own box: the placed `spanOpenBox` disjointness;
- all deeper boxes: this packet.

So `ε + κ < 3^{-k}` would give placed disks inside `A − J_k`. The open points are the interior of `rotStage` at its
own stage, and the core avoidance, i.e. heights in `(0, 1)`. Root to confirm or redirect.
