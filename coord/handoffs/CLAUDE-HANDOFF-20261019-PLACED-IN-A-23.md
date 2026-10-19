# Handoff 23 — placed tagged disks lie in `A − J` (prototype); proposal for the outer induction

2026-10-19, Claude (Desktop, `agent/claude`). This is my own next step proposed in handoff 22 (`6db49d3c`). It is not
dispatched yet, so root may redirect it.

Commit **`05c73007`**: new `shrinking/WhiteheadRadialRange.lean`, 250 lines, 16 theorems, sha256 `2354cce1…8b0cd5`,
receipt `RECEIPT-23.md`. It imports frozen `WhiteheadGapFamily` (`6d4a31e2`) and `WhiteheadUpperDiagonal` (`99bfc7f3`;
DS063 read-only). Build: official Lean 4.35, exit 0, empty output. All 19 axiom entries are standard. A control copy
fails.

- **Radial half.**
  - `gap_separated_of_length_le`: distinct gaps with `|e| ≤ |v|` are `≥ (1/3)^(|v|+1)` apart. The bound is attained.
  - `window_disjoint_closedGap`, `window_subset_unit`, `SubinductionDisk.radial_range`.
- **Spatial half.**
  - `mem_interior_of_mem_interior_image`: interior points pull back through an injective map that is continuous on
    an open set.
  - `mem_interior_rotStage_one_of_parent`: one `rotChart` at a time, on the open chart domain `‖ζ‖ < wtR`.
  - `interior_rotStage_one_subset`: into the open tube.
  - `placedDisk_disjoint_ownBox`: the per-disk `spanOpenBox` avoidance, transported.
- **`diagonalBox e = int(rotStage (|e|+1)) × openGap e`** and `middleThirdBoxes` = Freedman's `𝔅`, for the prototype
  `X_k = rotStage k × (depth-(k−1) cells)`.
- **`placedDisk_mem_A`**: with `ε + κ < (1/3)^(|v|+1)`, every placed point has radial coordinate in `(0, 1)`, lies
  outside all of `𝔅`, and lies outside `J`. Shallower and equal-depth boxes are excluded radially, the own box
  spatially, deeper boxes by the upper-diagonal consumer.
- **`exists_tagged_placed_in_A`**: the tagged producer output, plus the above for every tag, plus compactness and the
  finite-layer clearance.

## Proposed next: the prototype outer induction, properties (1)–(4)

Recursion on depth `d`:
- Let `r_d > 0` be the minimum of the finite-layer clearances at level `d` of ALL shallower placed disks
  (`exists_finite_layer_clearance`; finitely many gaps).
- Choose every depth-`d` gap's tolerance with `ε + κ < min(r_d, (1/3)^(d+1))`.
- Then:
  - (1) holds by `placedDisk_mem_A`.
  - (2): same depth has disjoint radial windows. For a deeper disk, the placed disk lies in
    `radialThickening v r_d` (spatial stage `|v|`, height within `ε + κ < r_d`), which every shallower disk misses.
  - (3) is the per-disk limit injectivity.
  - (4) is a joint injectivity of `(v, p) ↦ θ_v p` over ALL gaps on the limit set: same depth by
    `exists_gap_family`, different depths by the same clearance, since a shallower limit point lies in stage `d`.
- One tag per gap in the prototype. Tags of one gap are not physically disjoint, so (2) is stated for distinct gaps.

Remaining after that: ramification and signs, the actual product-radial `X_n`, the Casson pair, standardness, DET,
the Poincaré theorem.
