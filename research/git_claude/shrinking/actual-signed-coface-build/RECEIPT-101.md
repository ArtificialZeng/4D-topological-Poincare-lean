# Compile and axiom receipt 101 — CP2.8: the gluing map χ, all seams

- Same task, CL-ACTUAL-BOUNDARY-PSI, CP2 (`CP2-GLUING-DESIGN.md`, steps 5–6). Builds on:
  - receipts 53 (`slabPoint` seams), 79 and 82 (`floor_page`, `floor_band`, `ceil_page`, `ceil_band`);
  - receipt 93 (`exists_window_param`);
  - receipts 98–100 (target cover, gluing tools, seam data).

  Read-only Codex consumers: `FullProductExists`, `targetWindowCoord`, `actualWindowHomeo`, `windowR`,
  `rhoSurf`, `target_reparametrize`, `norm_parameterGauge_snd`, `circle_exp_injective_window`,
  `bandLev_mem_windowInterval`, `windowR_interval`.
- Source: `research/git_claude/shrinking/ActualBoundaryPsiChi.lean`, 477 lines, sha256
  `2dd6ff8f29ebbc820c54d3c44dcb4ffe81119e3a4ead182c3ed9557e73a99a69`.
- Official Lean 4.35.0 via `compile-small3.sh`: exit 0, empty log (`compile-psi-e3q-Chi.txt`).
- Owned audit (`AuditChi.lean.txt`): `AUDIT-CHI owned declarations=79 nonstandard=0` (`audit-psi-e3q.txt`).
  `#print axioms` for `compat`, `exists_chi`, `surjective_Etgt`, `compat_CB`, `compat_PB` and `compat_NB`:
  `[propext, Classical.choice, Quot.sound]`.
- Controls (`ControlPsi-e3q.lean.txt`, `control-psi-e3q.txt`; exit 1). All three fail semantically:
  1. A window point on the floor surface is claimed to be a column top. The parametrization gives level `0`, not `1`.
  2. The arc I hole seam is claimed at the interior coface parameter `z = 1`. The seam needs `‖z‖ = 2`.
  3. The outer window column is claimed to run at phase `θF + t`. It runs at `θF + t/2`.

## Status of the window product

**Every statement here takes Codex's window product `Φ` as data** (`WindowProduct s`: the homeomorphism
`torSurf × I ≃ₜ targetWindowCoord s` with the three contract equations). `nonempty_windowProduct` turns Codex's open
typed obligation `FullProductExists s` into this data. Nothing here proves, assumes as an axiom, or replaces
`FullProductExists`. The E2 parametrization `Ξ` is unconditional (`nonempty_windowParam`, from receipt 93).

## Proved

- The target cover of receipt 98, recast as the surjection `surjective_Etgt`. Its domain is the compact space
  `Piece s = OuterTorus 1 ⊕ Parameters ⊕ slabDomain s ⊕ (Page s × I)`, and its four maps are:
  - `parentOuter`;
  - `cofaceRealize` (`target s true s`, gauge `rL = true`, `rN = s`);
  - `slabRealize`;
  - `windowRealize = J ∘ Φ ∘ Ξ`.

  Each map is continuous (`continuous_Etgt`). The source values `Gsrc` are `smallSourceOuter`,
  `smallSourceCoface`, `slabPoint Λ_n` and `lower ∘ windowCol`, also continuous (`continuous_Gsrc`).
- **`compat`: all 16 seam cases**, `Etgt p = Etgt p' → Gsrc p = Gsrc p'`:
  - parent/coface: impossible (`target_ne_parentOuter`);
  - parent/slab: `slabPoint_outer` at `outerParam θ q`;
  - coface/slab (`compat_CN`): `target_level_classify` picks the arc. The level pants forces
    `‖z‖ = 2` through `4·wtr·‖z‖ ≥ 1/32`. Then `slabPoint_arcI/III` apply;
  - slab/window (`compat_NB`): `level_window_coincide` leaves the floor, handled by `levelPants_floor`,
    `Φ (m, 0) = Θ⁻¹ m`, `Ξ (p, 0) = (A p, 0)` and `floor_page`; or the ceiling, handled by
    `levelPants_ceiling`, `Φ (m, 1) = windowR (Θ⁻¹ (ρ m))`, `Ξ (p, 1) = (G1⁻¹ p, 1)` and `ceil_page`;
  - parent/window (`compat_PB`): Codex's outer equation, `Ξ` fixed over the closed corner
    (`floorChart_outer_mem`), `Achart_symm_outer`, `windowCol_outer` and `lowerS_flow_outerPage`;
  - coface/window (`compat_CB`): the interior exclusion of `targetWindowCoord` forces `‖z‖ = 2` (Codex's
    gauge reparametrization). `window_longitude` then leaves the floor band (`target_floorBand`, `floor_band`)
    or the ceiling band (`target_ceilBand`, `ceil_band`);
  - the diagonal cases: injectivity of each `Etgt` piece.
- **`exists_chi`**: there is a continuous `χ : BoundarySphere 1 → small filling` with `χ ∘ Etgt = Gsrc` (receipt 99
  `exists_glue`).

## Not claimed

None of the following is proved here:
- injectivity of `χ` (the source separation of the pieces);
- `χ` landing on the small boundary;
- ψ and CP3;
- `FullProductExists` (Codex's scope, still OPEN).
