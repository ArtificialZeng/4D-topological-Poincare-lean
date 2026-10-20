# Compile and axiom receipt 95 — CP2.2: the slab tiling over a page point

- Same task, CL-ACTUAL-BOUNDARY-PSI, CP2 design `CP2-GLUING-DESIGN.md`, step ST. Builds on receipts 51 (the tilted
  slab `slabMap`, `levelStr`, `levelHgt`), 60 (`floorH`, `ceilH`) and 94 (`orbitTiling`).
- Source: `research/git_claude/shrinking/ActualBoundaryPsiSlabTiling.lean`, 339 lines, sha256
  `1ced6ab6c044207b1e2b88e3234ba995dc94271ac368e2a9368da59e0389016b`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e3k-SlabTiling.txt`).
- Owned audit (`AuditSlabTiling.lean.txt`): `AUDIT-SLABTILING owned declarations=25 nonstandard=0`
  (`audit-psi-e3k.txt`). `#print axioms` for `slabPhase_cover` and `hidden_inside`:
  `[propext, Classical.choice, Quot.sound]`.
- Controls (`ControlPsi-e3k.lean.txt`, `control-psi-e3k.txt`; exit 1). All three fail semantically:
  1. Every point of a tilted level is claimed inside the tube. The hypotheses `eL < x < eR` cannot be produced.
  2. Every slab-phase point is claimed to be a slab point, with no tube alternative. The closed-tube case does not
     close.
  3. The ceiling level is claimed positive near the tube. `linarith` fails from `levelHgt θC x < 0`.

## Proved

- **`hidden_inside`**: the hidden part of every tilted level is strictly inside the tube. For `θ ∈ levelRange` and
  `eL θ < x < eR θ`, `x² + levelHgt θ x² < ρ²`.
  - On `[ρ/2, eR θ)` the level is `ρ sin vR` and `x < ρ cos vR`; on `(eL θ, −ρ/2]` symmetrically.
  - On `|x| < ρ/2` it is a convex combination of `hR`, `hL`. The bound `|v| ≤ (π + 1/2)/4 < π/3` gives
    `sin² ≤ 3/4` (`sq_hR_le`, `sq_hL_le`).
- `exists_level`: IVT for `θ ↦ levelHgt θ x`. `exists_levelStrR`, `exists_levelStrL`: IVT for the level stretch on
  the kept strip edges.
- Height facts near the tube:
  - `levelHgt_thC_neg`, `levelHgt_thF_pos`, `abs_levelHgt_near_le`;
  - `floorH_kept`, `ceilH_kept`: on the kept strip near the tube the floor and ceiling are the extreme levels;
  - `level_range_of_out`: a phase between the window ceiling and floor and outside the open tube lies between the
    extreme levels.
- **`slabPhase_cover`**: for every page point `p` and every `ceilAt p ≤ φ ≤ floorAt p`, `flow (φ, p)` is one of:
  - a slab point `slabMap θ k` with `θ ∈ levelRange` and `k` kept;
  - a point `tubeAt z w` of the closed small tube, `‖w‖ ≤ ρ`.

  The cases are:
  - far from the strip: the pure flow, `slabMap_far`;
  - `|x| ≥ ρ₁`: the level height, by IVT;
  - near the tube, in the tube chart: when `‖x + iφ‖ > ρ`, IVT in `θ` and visibility by `hidden_inside`, then IVT
    for the kept preimage and `slabMap_right/left`.

## Not claimed

None of the following is proved here:
- the assembled source cover with the small boundary pieces (parent, coface, slab, window);
- the target cover, `χ`, CP2 and CP3.
