# Compile and axiom receipt 23 — WhiteheadRadialRange.lean (placed disks in `A − J`, prototype)

- Source: `research/git_claude/shrinking/WhiteheadRadialRange.lean`, 250 lines, sha256
  `2354cce1eb2b9f785ab633ad641752ff6f8a1580b53b5a80a86330ce8e8b0cd5`. It has 16 theorems and the definitions
  `chartDomain`, `diagonalBox` and `middleThirdBoxes`.
- This is Claude's own proposal from handoff 22, the next step after `CL-TAGGED-UPPER-DIAGONAL-CONSUMER`. Root has
  not yet dispatched it; root may redirect.
- Imports: frozen `WhiteheadGapFamily` (`6d4a31e2`) and `WhiteheadUpperDiagonal` (`99bfc7f3`); the latter brings in
  DS063 read-only. No earlier file was edited.
- Compiler: official Lean 4.35.0, `leancheck-upper-diagonal-path.sh`. Result: exit 0, empty output. One repair before
  success: an implicit `x := rotSrc x` in a source-membership argument.
- Control: a copy with the interior pull-back's final step replaced fails with an error and exit 1.
- Axioms (`AxCheckWRRange.lean.txt`, output `axioms-run-23.txt`): 19 entries, each exactly
  `[propext, Classical.choice, Quot.sound]`. There is no `sorryAx`, and the source contains no `sorry`, `admit` or
  `axiom`.
- Content:
  - Radial half:
    - `gap_separated_of_length_le`: `e ≠ v` and `|e| ≤ |v|` give distance `≥ (1/3)^(|v|+1)`. The bound is attained,
      for example at `e = []`, `v = [false]`.
    - `window_disjoint_closedGap`, `window_subset_unit`, `SubinductionDisk.radial_range`.
  - Spatial half:
    - `mem_interior_of_mem_interior_image`: a general pull-back of interior points through an injective map that is
      continuous on an open set.
    - `mem_interior_rotStage_one_of_parent`: one `rotChart` at a time, on the open chart domain.
    - `interior_rotStage_one_subset`: the interior of stage 1 lies in the open tube.
    - `placedDisk_disjoint_ownBox`.
  - `diagonalBox e = int(rotStage (|e|+1)) × openGap e`. This is Freedman's `int(X_k) ∩ (k-th middle thirds)` with
    `k = |e| + 1`, for the prototype `X_k = rotStage k × (depth-(k-1) cells)`.
  - `placedDisk_mem_A`: with `ε + κ < (1/3)^(|v|+1)`, every placed point has radial coordinate in `(0, 1)`, lies
    outside all of `𝔅` (`middleThirdBoxes`), and lies outside the future upper boxes `J`.
  - `exists_tagged_placed_in_A`: the tagged producer output, plus the above for every tag, plus compactness and the
    finite-layer clearance.
