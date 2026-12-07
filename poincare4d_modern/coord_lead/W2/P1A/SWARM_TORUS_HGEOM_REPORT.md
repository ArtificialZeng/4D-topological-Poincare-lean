# Frontier #3 Obligation 3 Report — Full 5-Field `hGeom` Discharge & Openness/Margin Helpers (AGY #26, 2026-12-06)

**STATUS: OBLIGATION 3 `hGeom` DISCHARGE ENGINE COMPLETE & GATED (Frontier #3 overall remains OPEN pending Obligations 1 & 2).**

This module pair discharges all five explicit geometric clearance fields of `hGeom` in `swarm_v4_freshDual_of_selected_germs` (`Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusFreshDualAssemble4D.lean`) from minimal Stage-1/Stage-2 avoidance properties and tight height-2 grope diameter control, and establishes the unconditional pre-Stage-1/2 prepared dual germ construction, dual-avoiding separated base family refinement, and simultaneous positive-margin normal-thinning lemmas for arbitrary (finite or locally-finite/infinite) Stage-1 torus/neck and Stage-2 cap families.

No claim of unconditional closure of `P1AStage4TorusAttachments_v4_canon` is made here: Obligations 1 (Stage-1 simultaneous controlled neck insertion) and 2 (Stage-2 controlled smooth surgery realizing `Stage2BasisAttachments` with tight grope diameter and avoiding `swarmV4DualObstacleAll`) remain the geometric producers feeding `swarm_v4_discharge_hGeom_of_stage12_clear` and `swarm_v4_freshDual_of_stage12_and_tight_from_hLift`.

---

## 1. New Modules & Architecture

### Module 1: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusFreshDualHGeom_PreparedGerm.lean`
Imports only `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusFreshDualAssemble4D`.

Constructs unconditionally from `(Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)` and `(hLift : SwarmCliffordModelLiftEq Qv)` — strictly **before** selecting `δ`, `B`, `ρ`, `t`, or `A` — a complete prepared dual germ packet `SwarmV4TwoRoundDualGerm Qv k` (`= SwarmV4PreparedDualGerm Qv k (swarmHGeomGropeTightRadius η_fill)`) for every `k : Qv.Q.S.κ`:

- **Control-radius ladder** (`swarmHGeomGropeTightRadius`, `swarmHGeomCoreRadius`, `swarmHGeomPieceRadius`, `swarmHGeom_twoRound_loopFill_le_pieceRadius`):
  - `swarmHGeomGropeTightRadius η_fill := chainControlRadius (stage4GropeTargetRadius_A3 η_fill) 3 _` leaves a full 3-link star-union step below the exact target radius `chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 _` of `hGeom` field (v).
  - `swarmHGeom_exists_controlled_open_nbhd` and `swarmHGeom_exists_point_small_open` construct controlled open neighborhoods around compact sets and points via `exists_disjoint_controlled_compact_nbhds`.
- **Automatic chart-radius localization & patch openness**:
  - `swarmHGeom_whitney_local_inj`: extracts a local injectivity radius `r_inj > 0` for `(Qv.Q.S.whitney k).extMap` around `euc2ProdToEuc4 (x.1, 0)` with `r_inj ≤ Qv.Q.bandStart k - ‖x.1‖` and `r_inj ≤ 1 - ‖x.1‖`.
  - `swarmHGeom_germ_R_chart_le`: proves that whenever `U` avoids the far own Whitney core `K_core_far k := (whitney k).core '' {y | r_loc ≤ ‖y.1 - x.1‖}` (`r_loc := r_inj / 4`), ANY straightening germ `L` inside `U` automatically satisfies `L.R_chart ≤ r_loc` (and hence `L.r_patch < L.R_chart ≤ r_loc`), eliminating any circularity between `L.R_chart` and `r_inj`.
  - `swarmHGeom_germ_patch_open_S2`: proves `IsOpen {q : SphereS2 | q.1 ∈ L.patch₀ '' ball 0 L.r_patch}` via `exists_straightened_sphere_from_germ`, giving compactness of `coreOffPatch`.
  - `swarmHGeom_exists_germ_for_fixed_sphere`: builds `SwarmGermStraighteningData` inside any open `U ∋ Qv.Q.q k` for an already-fixed `D : SwarmV4ContractionSphere Qv k`.
- **Unconditional germ constructor & derived clearances**:
  - `exists_swarmV4PreparedDualGerm_in` / `exists_swarmV4PreparedDualGerm`: builds `SwarmV4TwoRoundDualGerm Qv k` for every `k`, choosing `U := ball (Qv.Q.q k) ε_q` whose closed ball `closedBall (Qv.Q.q k) ε_q` avoids `stage3WhitneyObstacle`, all outer collars, all foreign Whitney cores, the own band `K_band k`, and `K_core_far k`, together with a positive far-core normal margin `ρ_far > 0` and controlled open neighborhood `O ⊇ coreFull` of diameter `swarmHGeomGropeTightRadius η_fill`.
  - `SwarmV4PreparedDualGerm.hit_straightened_eq` / `hit_mem_coreFull` / `hit_mem_O`: proves `L.Ψ (D.sphere.core swarmContractionHitPole) = Qv.Q.q k ∈ coreFull ∩ O`.
  - `SwarmV4PreparedDualGerm.coreFull_disjoint_obstacle`, `coreFull_disjoint_collars`, `coreFull_disjoint_foreign_whitney_core`: unconditionally derived from `D` and `U`.
  - `SwarmV4PreparedDualGerm.coreOffPatch_disjoint_own_whitney_core`: unconditionally proves `Disjoint coreOffPatch (Set.range (Qv.Q.S.whitney k).core)` using `L.hΨ_snd`, `R_chart_le_r_loc`, and `D.unique_whitney_hit`.
  - `SwarmV4PreparedDualGerm.annulus_disjoint_own_retainedBase`: unconditionally proves that for EVERY `C, δ, B, ρ` with `(ρ k).1 ≤ G.ρ_bound` (`:= min G.L.r_patch G.ρ_far`), the straightened annulus `(Qv.Q.S.whitney k).extMap (G.x.1 + v, u)` (`(ρ k).1 < ‖u‖ ≤ G.L.r_patch`, `‖v‖ < G.a_ann`) avoids `B.swarmRetainedBase ρ k`.
- **Global locally-finite closed dual obstacles**:
  - `swarmV4PreparedDualGerm_coreFull_lf`: proves `LocallyFinite (fun k => (G_germ k).coreFull)` via `locallyFinite_of_proper_r_proximity`.
  - `swarmV4DualObstacleAll G_germ := ⋃ k, (G_germ k).coreFull` — proved **closed** (`isClosed_swarmV4DualObstacleAll`).
  - `swarmV4DualObstacleExcept G_germ k := (G_germ k).coreOffPatch ∪ ⋃ m ≠ k, (G_germ m).coreFull` — proved **closed** (`isClosed_swarmV4DualObstacleExcept`) and unconditionally disjoint from both `Set.range (Qv.Q.S.whitney k).core` (`swarmV4DualObstacleExcept_disjoint_whitney_core`) and the protected outer band `(Qv.Q.S.whitney k).framing '' {p | 1/2 ≤ ‖p.1‖}` (`swarmV4DualObstacleExcept_disjoint_protected_band`).

### Module 2: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusFreshDualHGeom_Discharge.lean`
Imports `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusFreshDualHGeom_PreparedGerm`.

- **Section 1 — Dual-avoiding separated base refinement (`DualAvoidingBase`)**:
  - `thinNormalScale_antitone_r0` & `preparedThinMap_image_subset_of_le_a`: proves that increasing the transition threshold `a` toward `1/2` shrinks the thinned image of any base-restricted handle region inside the preselected compact neighborhoods `B₀.N k`.
  - `swarmHGeom_exists_band_and_thin_avoiding_closed`: compactness + tube-lemma margin yielding `a' ∈ (a₀, 1/2)` and `ρ_max ∈ (0, 1]` avoiding any closed set `Z` disjoint from the core and protected outer band.
  - `swarm_v4_refine_separatedBaseFamilies_for_duals` & `swarm_v4_exists_dual_avoiding_separatedBaseFamilies`: for ANY puncture sizes `δ`, refines/constructs `B : P1ASeparatedBaseFamilies_piece Qv.Q C δ` (preserving `B.N = B₀.N`) so that EVERY admissible `ρ : ∀ k, (B.base k).Thinning` automatically satisfies `(ρ k).1 ≤ (G_germ k).ρ_bound`, `Disjoint (B.swarmRetainedBase ρ k) (G_germ k).coreOffPatch`, and `∀ m ≠ k, Disjoint (B.swarmRetainedBase ρ k) (G_germ m).coreFull`.
- **Section 2 — Exact openness & positive-margin thinning helpers (`OpennessThinningHelpers`)**:
  - `swarm_v4_normal_thinning_avoids_closed`: general compact-base normal thinning avoiding any closed obstacle `Z`.
  - `swarm_v4_simultaneous_thinning_avoids_dualObstacleAll`: simultaneous positive per-piece thinning radii `r_thin : I → (0, 1]` across ANY (finite or locally-finite/infinite) index type `I` whose cores avoid every `(G_germ k).coreFull`, leveraging global closedness of `swarmV4DualObstacleAll G_germ`.
  - `swarm_v4_modelTorus_thinning_avoids_dualObstacleAll` & `swarm_v4_simultaneous_modelTorus_thinning_avoids_dualObstacleAll`: Stage-1 punctured torus/neck specialization on `modelPuncturedTorus4D` / `modelPuncturedTorusCore`.
  - `swarm_v4_cap_thinning_avoids_dualObstacleAll` & `swarm_v4_simultaneous_cap_thinning_avoids_dualObstacleAll`: Stage-2 framed disc/cap specialization on `CInfFramedDisc`.
  - `swarm_v4_compact_metric_margin_from_dualObstacleAll`: positive metric buffer `δ_sep > 0` separating any compact piece disjoint from `swarmV4DualObstacleAll G_germ`.
- **Section 3 — Explicit discharge of all 5 fields of `hGeom` (`FieldDischarge`)**:
  - **Field (i)** (`(ρ k).1 ≤ L.r_patch`, feeding `Stage1PuncturedTubing.swarm_normalized_patch_room` inside `swarm_v4_freshDual_of_selected_germs`): discharged by `(hThin k).trans (G_germ k).ρ_bound_le_r_patch`.
  - **Field (ii)** (`swarm_v4_annulus_clear_of_stage12_clear`): decomposes `(G k).bodyCarrier` into `B.swarmRetainedBase ρ k ∪ B_extra`, discharges `B.swarmRetainedBase ρ k` via `annulus_disjoint_own_retainedBase`, and discharges the compact `B_extra` (Stage-1 tori + Stage-2 A/B bodies) via the tube lemma on `{0} ×ˢ closedBall 0 L.r_patch` using `L.hpatch₀_core`.
  - **Field (iii)** (`swarm_v4_offPatch_clear_of_stage12_clear`): discharges off-patch straightened contraction core clearance from `(G k).bodyCarrier`.
  - **Field (iv)** (`swarm_v4_freshExterior_clear_of_stage12_clear`): discharges full straightened contraction core clearance from `swarmFreshExterior Qv.Q.toOG_twoRound G k`, deriving `OG.obstacleW` and full outer-collar clearances unconditionally from `G_germ`.
  - **Field (v)** (`swarm_v4_joint_carrier_small_of_tight_grope`): discharges `HasControlDiameter r (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 _) ((G k).carrier ∪ G_germ.O)` via `hasControlDiameter_star_union` around `Qv.Q.q k ∈ (G k).carrier ∩ G_germ.O`.
- **Section 4 — Master reusable discharge theorems (`MasterDischarge`)**:
  - **`swarm_v4_discharge_hGeom_of_stage12_clear`**: discharges all 5 fields of `hGeom` and returns `Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound G)` via `swarm_v4_freshDual_of_selected_germs`.
  - `swarm_v4_discharge_hGeom_of_dualObstacleAll`: single global closed-obstacle wrapper.
  - `swarm_v4_discharge_hGeom_of_open_avoidance`: arbitrary open-neighborhood avoidance wrapper.
  - `swarm_v4_freshDual_of_stage12_and_tight_from_hLift`: end-to-end Obligation 3 handoff directly from `(Qv, hLift)` constructing both `G_germ` and the dual-avoiding base family `B`.

---

## 2. Verification: Single-Target Build, Hygiene, SHA-256 & Rooted Gates

### Single-target compile
```bash
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusFreshDualHGeom_Discharge
```
- Result: `Build completed successfully (3826 jobs).`
- New-file errors: **0**
- New-file warnings: **0**
- Forbidden-token scan (`sorry`, `admit`, `axiom`, `instance`, `unsafe`, `partial`) across both new files: **0 matches** (`CLEAN_ZERO_FORBIDDEN_TOKENS`)
- Tracked repository diffs (`git diff --name-only`): **empty** (exclusive write ownership strictly respected; 0 frozen or other `SwarmTorus*` files edited).
- All 33 `#print axioms` checks across both modules: strictly `[propext, Classical.choice, Quot.sound]`.

### Artifact SHA-256 & sizes

| Module | Source SHA-256 | `.olean` SHA-256 | `.olean` bytes |
|---|---|---|---|
| `SwarmTorusFreshDualHGeom_PreparedGerm` | `8d6bffbcbfcbfa557abbace4513bf89f097197f15ff8c11ec9702f972eb8f6cf` | `53392631fe3765fc34e4163cbe58129f7dbbf849aedf3e37ac30dadf86716453` | 3,551,872 |
| `SwarmTorusFreshDualHGeom_Discharge` | `edd2fcf7456a24f538c62f92aa9d38813118071506224d1b73a82b2c92be4581` | `43d8b45bba589cea2491f3868f6e471b896e35e0a2145d4fd2f36faa28717701` | 2,287,168 |

### Rooted `coord_lead/tools/gate_file.sh` walks
All 6 rooted gates ran against overlay `.lake/build/lib/lean` with `GATE_SCRATCH=/tmp/gate_swarm_hgeom` and passed with `sorryAx_reached=false`, `unknown=0 []`, `unsafe_or_partial=0 []`, `exit=0`:

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusFreshDualHGeom_PreparedGerm.lean 13:56:29Z sha256=8d6bffbcbfcbfa557abbace4513bf89f097197f15ff8c11ec9702f972eb8f6cf
WALK root=Poincare4DModern.Core.exists_swarmV4PreparedDualGerm visited=50400
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 13:56:43Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusFreshDualHGeom_Discharge.lean 13:56:29Z sha256=edd2fcf7456a24f538c62f92aa9d38813118071506224d1b73a82b2c92be4581
WALK root=Poincare4DModern.Core.swarm_v4_discharge_hGeom_of_stage12_clear visited=53387
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 13:56:45Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusFreshDualHGeom_Discharge.lean 13:56:29Z sha256=edd2fcf7456a24f538c62f92aa9d38813118071506224d1b73a82b2c92be4581
WALK root=Poincare4DModern.Core.swarm_v4_freshDual_of_stage12_and_tight_from_hLift visited=54711
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 13:56:45Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusFreshDualHGeom_Discharge.lean 13:56:32Z sha256=edd2fcf7456a24f538c62f92aa9d38813118071506224d1b73a82b2c92be4581
WALK root=Poincare4DModern.Core.swarm_v4_exists_dual_avoiding_separatedBaseFamilies visited=49895
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 13:56:46Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusFreshDualHGeom_Discharge.lean 13:56:43Z sha256=edd2fcf7456a24f538c62f92aa9d38813118071506224d1b73a82b2c92be4581
WALK root=Poincare4DModern.Core.swarm_v4_simultaneous_modelTorus_thinning_avoids_dualObstacleAll visited=49068
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 13:56:54Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusFreshDualHGeom_Discharge.lean 13:56:45Z sha256=edd2fcf7456a24f538c62f92aa9d38813118071506224d1b73a82b2c92be4581
WALK root=Poincare4DModern.Core.swarm_v4_simultaneous_cap_thinning_avoids_dualObstacleAll visited=49068
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 13:56:55Z
```
