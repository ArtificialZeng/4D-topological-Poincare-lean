# Compile and axiom receipt 100 — CP2.7: the seam data of the gluing

- Same task, CL-ACTUAL-BOUNDARY-PSI, CP2 (`CP2-GLUING-DESIGN.md`, seams). Builds on receipts 51–53 (E1 arcs and
  holes), 65–67 (floor surface, `bandPt`, `tubeChart_sym`), 70 (`bandPar`), 79 (`Achart_symm_page`), 98
  (target cover) and 99 (tools). Read-only Codex consumers: `windowInterval`, `windowR`, `holeI_floor`,
  `holeI_ceiling`, `bconj_I_sq`, `bconj_mul`, `exp_four_pi_sub`.
- Source: `research/git_claude/shrinking/ActualBoundaryPsiTargetSeams.lean`, 322 lines, sha256
  `247555b769f11c3bba6214e2ee6468e3753ff0ebe2f756d7e63f6ea1699496fc`.
- Official Lean 4.35.0 via `compile-small3.sh`: exit 0, empty log (`compile-psi-e3p-TargetSeams.txt`).
- Owned audit (`AuditTargetSeams.lean.txt`): `AUDIT-TARGETSEAMS owned declarations=22 nonstandard=0`
  (`audit-psi-e3p.txt`). `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for:
  - `level_window_coincide`, `target_floorBand`, `target_ceilBand`, `window_longitude`;
  - `levelPants_ceiling`, `lowerS_flow_outerPage`, `windowCol_outer`.
- Controls (`ControlPsi-e3p.lean.txt`, `control-psi-e3p.txt`; exit 1). All three fail semantically:
  1. A flat level and a window level with the same normal angle are claimed equal as reals. At the ceiling
     `1/4 ≠ 2π + 1/4`.
  2. The ceiling level pants is claimed to be the unrotated floor page. This would need `1/4 = 2π - 1/4`.
  3. An interior point of radius `4` is claimed to chart into the closed corner disk. Its chart radius is
     `1/20 > 1/40`.

## Proved

- **`level_window_coincide`**: let a flat level `θ ∈ [1/4, 2π - 1/4]` and a window level `θ' ∈ [2π - 1/4, 2π + 1/4]`
  have the same normal angle. Then either `θ = θ' = 2π - 1/4` (the floor) or `θ = 1/4`, `θ' = 2π + 1/4` (the
  ceiling). `normal_exp_eq`: equal normal values have equal angles.
- `target_true_base`, `target_true_normal`: the corrected coface (gauge `true, s`) in tube-chart terms.
- **`target_floorBand`**: on `Bpar`, the coface `(u, z)` is the floor-surface band point
  `bandPt (bandPar (u, z))`, both its base and its level.
- **`target_ceilBand`**: let `p ∈ Bpar` and `gaugeNormal z_C = e^{2i(σ+3/8)} ζ`. Then the coface `(σ + 3/8, z_C)`
  is `windowR (bandPt p)` (`tubeChart_sym`, `cA + cB = 4π - 3/8`).
- **`window_longitude`**: a corrected coface point at a window level has longitude `u ∈ [vR θF, π - vL θF]` (floor
  band) or `σ + 3/8` with `σ ∈ [sI, sIII]` (ceiling band). The arc III longitudes `vR θ` and the arc I longitudes
  `π - vL θ` of the flat levels reach the window only at the band ends (`level_window_coincide`).
- `levelPants_floor`: `levelPants θF = floorPage`. `levelPants_ceiling`: every `q ∈ levelPants (1/4)` is
  `Rq q₁` with `q₁ = -C(i) q ∈ floorPage`.
- `floorChart_outer_mem`: `‖q‖ = 8` charts into the closed corner disk. `outer_mem_floorPage`: such `q` is in
  `floorPage`.
- `Achart_symm_outer`: `A⁻¹ (floorChart q) = Λ_n q` on `‖q‖ = 8`.
- `lowerS_flow_outerPage`: the flow at phase `θ` over the outer page point is the small parent point
  `outerParam θ q`.
- **`windowCol_outer`**: the window column over an outer page point is the flow at phase `θF + t/2`
  (`pageTau_outsidePage`).

## Not claimed

None of the following is proved here:
- the gluing map `χ` of ψ and the separation of its pieces;
- ψ;
- Codex's window product `Φ` (`FullProductExists`, still OPEN);
- CP3.
