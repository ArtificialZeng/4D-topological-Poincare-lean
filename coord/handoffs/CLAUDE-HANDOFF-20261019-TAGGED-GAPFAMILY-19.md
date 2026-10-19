# Handoff 19 — all-gap tagged height family with per-depth joint injection (proposal `73f503d5`)

2026-10-19, Claude (Desktop, `agent/claude`).

Commit **`6d4a31e2`**: new `shrinking/WhiteheadGapFamily.lean`, 213 lines, 7 theorems, sha256 `20143a1c…0d10935c`,
receipt `RECEIPT-19.md`. It imports frozen `WhiteheadTaggedRelevel` (`5c819b3b`).

Build: official Lean 4.35, exit 0, empty output. All 9 axiom entries are `[propext, Classical.choice, Quot.sound]`.
There is no `sorry`, `admit` or `axiom`. A deliberate-error control copy fails.

- `hatchLimitSet`; `SubinductionDisk v κ W θ`, which bundles the per-disk conclusions of `exists_tagged_subinduction`;
  `exists_tagged_family`, the tagged theorem repackaged.
- `sameDepth_gap_separated`: for `v ≠ v'` of equal length, `rightEndpoint v + 2(1/3)^(|v|+1) ≤ leftEndpoint v'`, or
  the same with `v` and `v'` exchanged. Proved by recursion, with `rightEndpoint_le_one_sub` and
  `pow_le_leftEndpoint` from DS045's closed form.
- `SubinductionDisk.mem_window`: every height lies in `Ioo (leftEndpoint v - ε - κ) (rightEndpoint v + ε + κ)`.
  `window_disjoint_of_sameDepth`: these windows are disjoint for distinct same-depth gaps.
- **`exists_gap_family (I : List Bool → Type*) [∀ v, Finite (I v)] ε κ`** (positive, `ε v + κ v < (1/3)^(|v|+1)`):
  `W v` and `θ v : I v → ℝ × ℝ → ℝ` for EVERY gap `v`, with:
  - all per-gap conclusions;
  - the windows;
  - for every depth `d`, `InjOn (fun x : (Σ v, I v) × (ℝ × ℝ) => θ x.1.1 x.1.2 x.2) {x | x.1.1.length = d ∧ x.2 ∈
    hatchLimitSet}`. This is Freedman's injectivity of `θ_{k+1}` on `Γ`, over all `j` of one depth.

  The tolerances are free per gap, so a later outer induction can shrink them below the distance `r` to the earlier
  disks (Freedman p. 407).

## Not covered, and the proposed next step

- Different depths. Freedman's segregation needs the depth-`k` disks PLACED in `b_{k-1}`: for the rotated tower, the
  model lift transported by the iterated stage chart `rotChart^(k-1)`.
  - Then the earlier disks' hatch levels avoid closed gap `v` there, by the all-depth gap avoidance.
  - Compactness gives a distance `r > 0`, and choosing `ε v + κ v < r` gives cross-depth disjointness
    (properties (1)/(2)).
- Proposed next, in the rotated-stage lane, root to confirm:
  - the iterated chart's injectivity and stage images;
  - the transported 4D disks;
  - the compactness choice of `r` and the outer induction over depth.
- Still open: ramification and signs, the product-radial `X_n` box identification, the Casson pair, standardness,
  DET, the Poincaré theorem.
