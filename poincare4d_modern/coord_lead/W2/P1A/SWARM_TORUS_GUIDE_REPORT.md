# Frontier #3 Reinforcement Report — AGY #18 (`SwarmTorusGuide4D_*`)

- **Target frontier**: `Poincare4DModern.Core.P1AStage4TorusAttachments_v4_canon`
- **Mission**: Modular, 0-`sorry`, rooted-gated closure of **Obligation 2 (Stage 2 Dual-Branch Surgery & `Prop16_2GropePieceControl`)** and **Obligation 3 (`hGeom` Fresh Dual Global Closure)** with **100% zero write-domain overlap** with AGY #13 (`Stage1Necks4D`, `Stage2Surgery4D`, `FinalSeal4D`, `Accept/Swarm_P1A_Torus.lean`, `SWARM_TORUS_REPORT.md`).
- **Lean toolchain**: `lean-4.35.0-darwin_aarch64`
- **Status**: **BOTH MODULES BUILT CLEANLY (exit 0, 0 errors, 0 file-local warnings) & 8/8 ROOTED `gate_file.sh` GATES PASSED (`sorryAx_reached=false`, `unknown=0 []`, `unsafe_or_partial=0 []`).**

---

## 1. Deliverables, Hashes & Hygiene Audit

| File | Lines | Bytes | SHA-256 |
| :--- | ---: | ---: | :--- |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGuide4D_Stage2Surgery.lean` | 1,533 | 91,136 | `6cfe5f2fd884f8e5191bc85bbc61cafaee7fbdd899dd26f74971350d2bad35b0` |
| `.lake/build/lib/lean/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGuide4D_Stage2Surgery.olean` | — | 11,204,872 | `ad29da6af465c00314afca6ae5c2b3479eb55b185c0a399e746c0dff59d6fcc7` |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGuide4D_FreshDualHGeom.lean` | 2,021 | 125,190 | `904d9453bd8bd21ac3778291371967809aabe1bf062bc9bfba90e422fb604005` |
| `.lake/build/lib/lean/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGuide4D_FreshDualHGeom.olean` | — | 11,112,344 | `600cefd1cc6c0c7257da9fa08d6ffc643cf04b9e9ee1ac9f4ea23a1e08d7735a` |

### Proof & Write-Domain Hygiene
- **Single-target build**:
  `PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusGuide4D_FreshDualHGeom`
  → `Build completed successfully (3832 jobs).` (exit 0, 15s, 0 errors, **0 file-local warnings**).
- **Regex hygiene check** (`\b(sorry|admit|axiom|unsafe|partial)\b|^\s*instance\b`):
  - **0** `sorry`, **0** `admit`, **0** custom `axiom`, **0** `unsafe`, **0** `partial`, **0** anonymous (or named) `instance` declarations in either file (the only regex hit is the docstring comment ``0-`sorry` `` at line 9 of `Stage2Surgery.lean`).
- **Write-domain isolation**: `git diff --name-only` is completely empty (0 tracked files touched; 0 peer `SwarmTorus*`, `SwarmWhitney*`, `SwarmTrade*`, `OAI_Swarm*`, `Close*`, `sources/`, or frozen files touched).

---

## 2. Architecture & Exported Theorem Inventory

### 2.1 `BKKPR15_16Stage4_SwarmTorusGuide4D_Stage2Surgery.lean` (Obligation 2)
Consumes already-gated `SwarmTorusStage2FillTransfer4D`, `SwarmTorusAmbientCharts4D`, `SwarmTorusTubeGlue4D`, `SwarmTorusParSubcaps4D`, and `SwarmTorusFreshDualAssemble4D`.

| Line | Declaration | Role |
| ---: | :--- | :--- |
| 169 | `swarmGuide_grope_tight_small_of_pieces` | Star-union tight height-2 grope budget at `swarmGuideGropeTightRadius η_fill = chainControlRadius (stage4GropeTargetRadius_A3 η_fill) 3` from `swarmGuidePieceRadius η_fill = chainControlRadius (swarmGuideGropeTightRadius η_fill) 3`, proving `stage4LoopFillRadius_A3 η_fill ≤ swarmGuidePieceRadius η_fill` and `stage4CapSepRadius_A3 (stage4TwoRoundEta_v4 η_fill) ≤ swarmGuidePieceRadius η_fill`. |
| 229 | `swarm_guide_normal_thinning_avoids_closed` | Compactness normal-bundle thinning lemma: any continuous map on `X × ClosedD2` (compact `X`) whose `{v = 0}` core avoids a closed set `Z` has `ρ > 0` keeping `X × ball 0 ρ` disjoint from `Z`. |
| 254 | `SwarmSelectedParSubcapFamily` | Generic family of selected parallel subcaps (parameterized over generic `{η : ControlRadius}` to prevent iterated `stage4TwoRoundEta_v4` `whnf` blowup). |
| 284 | `swarm_guide_twoRound_filled_union_closed` | Directly consumes `swarm_v4_twoRound_filled_cap_thresholds Qv`, extracts `SwarmFilledPairing` for all selected parallel subcap pairs, and proves the combined filling-disc union `Z_fill` is **closed** (via `locallyFinite_of_proper_r_proximity` anchored on `Qv.Q.transverse_lf`), **disjoint from `Qv.Q.bodyObstacle_v4`**, and hence disjoint from every lifted parallel torus `swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ`. |
| 442 | `SwarmStage1PunctureKind` | Clean per-puncture classification for Stage-1 handoff: `.localFill` (wrapping `SwarmLocalPunctureFill` in the thinned base neighborhood) vs `.parallelTorus` (carrying `(l, sgn, α, ρ_par)` and matching `basisA`/`basisB` framings to the parallel subcap boundaries). |
| 494 | `SwarmTorusStage1NeckHandoff` | Minimal, honest Stage-1 handoff interface for Obligation 1 (`δ, B, ρ, t`, cross-index body disjointness, own/foreign collar clearance, `stage4CapSepRadius_A3` control, and per-puncture `kind`). Uses `Qv.Q.S.b_W k` directly (definitionally equal to both `toOG` and `toOG_twoRound`). |
| 629 | `swarm_guide_stage2_branch_of_embedded_cap` | **Engine A (Embedded Cap Upgrade)**: unconditionally builds a height-1 `SmoothModelGrope4D b 1` inside any embedded `SmoothCap4D b` via `upgrade_embedded_cap_to_height1_A3`, certifying exact carrier bound, exact seam intersection, open-cap clearance, and empty/finite top-cap double points. |
| 666 | `swarm_guide_stage2_branch_of_punctured_cap` | **Engine B (General Multi-Punctured BKKPR Prop. 16.2 Step 3 Builder)**: builds a height-1 `SmoothModelGrope4D b 1` from any `SmoothModelSurfaceStage4D.ofMultiPuncturedBase` surface + basis caps via `smoothModelGropeOne_of_basis_caps`, exposing exact `bodyCarrier`, `openCapsCarrier`, seam intersection, and finite top-cap double points (preserving `doublePoints.Finite`, unlike opaque `smooth_cap_tube_into_gropes`). |
| 846 | `SwarmTorusStage2BranchHandoff` | Global Stage-2 dual-branch handoff (`GA, GB`, seams, global pairwise body disjointness, foreign Stage-1 disjointness, open-cap/body clearance, finite top-cap double points, collar clearance, and `η_branch` control). |
| 903/918 | `SwarmTorusStage1NeckHandoff.branchEnvA` / `branchEnvB` | Explicit ambient carrier envelopes for A/B Stage-2 branches (local filling ball for `.localFill`; range of parallel subcap framing for `.parallelTorus`). |
| 938 | `swarm_guide_stage2_and_pieceControl` | **Master Stage-2 Assembler**: produces literal `A : ∀ k, Stage2BasisAttachments (S1.T k).stage` with `(A k).A = S2.GA k`, `(A k).B = S2.GB k`, exact body/openCaps equations, literal `Prop16_2GropePieceControl Qv.Q.toOG_twoRound S1.T A`, AND tight `swarmGuideGropeTightRadius η_fill` carrier control. |
| 1062 | `swarm_guide_stage2_of_embedded_subcaps` | **Unconditional Embedded-Subcap Stage-2 Constructor**: given `S1` whose `.parallelTorus` parallel subcaps are embedded and mutually separated (plus arbitrary `.localFill` punctures), constructs `S2 : SwarmTorusStage2BranchHandoff S1 η_branch` together with carrier-envelope bounds `(S2.GA k j).carrier ⊆ S1.branchEnvA ...` and `(S2.GB k j).carrier ⊆ S1.branchEnvB ...`. |

### 2.2 `BKKPR15_16Stage4_SwarmTorusGuide4D_FreshDualHGeom.lean` (Obligation 3)
Discharges ALL 5 explicit fields of `hGeom` and plugs into BOTH `SwarmTorusFreshDualAssemble4D.swarm_v4_freshDual_of_selected_germs` AND generalized Round-2 contraction spheres.

| Line | Declaration | Role |
| ---: | :--- | :--- |
| 102 | `SwarmGuideContractionSphere` | Generalized contraction-sphere interface (same fields as `SwarmV4ContractionSphere` minus the restrictive `core_subset` constraint, parameterized over radius `η_sph`, with conversion `SwarmV4ContractionSphere.toGuide`). |
| 153 | `swarmGuide_contraction_lf` | Local finiteness of any `SwarmGuideContractionSphere` family via `locallyFinite_of_proper_r_proximity`. |
| 182 | `exists_swarmGuide_contraction_of_capB` | **Round-2 Contraction Sphere Constructor**: turns any smoothly regularly homotoped B-cap avoiding obstacles/collars/Whitney discs into a literal `SwarmGuideContractionSphere Qv k (swarmGuideDualCoreRadius η_fill)` using `exists_swarmLiftContraction`. |
| 419 | `swarmGuide_isCompact_offPatch_sphere` | Compactness of `{q : SphereS2 | q.1 ∉ L.patch₀ '' ball 0 L.r_patch}` via `exists_straightened_sphere_from_germ` + `D₁.locally_injective`. |
| 552 / 600 | `SwarmFreshDualPreBaseBudget` / `exists_swarmFreshDualPreBaseBudget` | **Unconditional Pre-Base Germ & Thinning Budget**: depends ONLY on `(Qv, D)` (BEFORE `δ, B, ρ, t, A`!). Solves: (i) outer band clearance (`1/2 ≤ ‖p.1‖`) via `Qv.Q.protected_band_subset_collar` + `(D m).avoids_collars`, yielding `a_fresh k ∈ (Qv.Q.bandStart k, 1/2)` and `ρ_fresh k ∈ (0, min 1 (L k).r_patch]`; and (ii) local injectivity radius bound `‖z‖ < r_inj k / 2` on `ball 0 (L k).R_chart` via the compact sphere-barrier `S_bdry k := (whitney k).extMap '' sphere z₀ (r_inj / 2)` excluded from `U_germ k`. |
| 1162 | `exists_freshDual_separatedBaseFamilies` | **Fresh-Dual-Compatible Base Family Upgrade**: for ANY `(Qv, D, budget, δ)`, upgrades `Qv.Q.exists_disjoint_free_thinned_bases` to `B : P1ASeparatedBaseFamilies_piece Qv.Q C δ` with `budget.a_fresh k ≤ B.a k` AND `(B.base k).ρmax ≤ budget.ρ_fresh k` (proved via exact monotonicity of `thinNormalScale` in `a` + `Real.smoothTransition.monotone` + `thinNormalScale_eq_one`!). |
| 1309 | `swarm_guide_exists_joint_open_O` | **Field 5 of `hGeom`**: constructs open `O` containing `range (L k).Ψ ∘ (D k).sphere.core` with joint `stage4GropeTargetRadius_A3 η_fill` control of `G_car k ∪ O` via `chainControlRadius` arithmetic (`swarmGuideGropeTightRadius` + `swarmGuideDualCoreRadius` + `Metric.thickening`). |
| 1395 | `swarm_guide_hGeom_of_freshClearance` | **Discharges ALL 5 explicit fields of `hGeom`** required by `SwarmTorusFreshDualAssemble4D.swarm_v4_freshDual_of_selected_germs`. |
| 1556 | `swarm_guide_freshDual_via_selected_germs` | **Direct Plug-in into `SwarmTorusFreshDualAssemble4D.swarm_v4_freshDual_of_selected_germs`**, emitting `Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound G)`. |
| 1594 | `swarm_guide_freshDual_of_general_contraction` | **Generalized Round-2 Fresh Dual Global Closure**: directly emits `Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound G)` via `exists_product_meridian_from_germ` + `P1AStage4FreshDualData.ofGeneralProductMeridians` for ANY `SwarmGuideContractionSphere` (including Round-2 B-cap contractions from `exists_swarmGuide_contraction_of_capB`). |
| 1823 / 1844 / 1992 | `SwarmTorusStage1And2ClosureData`, `swarm_torus_v4_canon_of_stage1_and_stage2`, `swarm_torus_v4_canon_of_stage1Necks` | **Master Reduction Theorems** cleanly factoring `P1AStage4TorusAttachments_v4_canon` into `SwarmTorusStage1And2ClosureData` (Obligation 1 `S1` + Obligation 2B `S2` + contraction clearance `D`). |
| 1869 / 1954 | `SwarmEmbeddedSubcapStage1Data`, `swarm_torus_v4_canon_of_stage1Necks_embedded` | **Unconditional Embedded-Subcap Master Reduction**: reduces `P1AStage4TorusAttachments_v4_canon` to pure Stage-1 necks `S1` when parallel subcaps are embedded, mutually separated, and clear of the canonical contraction sphere & germ — chaining `exists_swarm_contraction_on_v4` → `exists_swarmFreshDualPreBaseBudget` → `swarm_guide_stage2_of_embedded_subcaps` → `swarm_guide_stage2_and_pieceControl` → `swarm_guide_freshDual_via_selected_germs`. |

---

## 3. Key Technical Findings & Integration Guide for AGY #13

1. **`SwarmV4ContractionSphere.core_subset` Interface Finding**:
   - `SwarmTorusFreshDualAssemble4D.swarm_v4_freshDual_of_selected_germs` requires `SwarmV4ContractionSphere`, whose `core_subset` field constrains the contraction core inside the original `transverseSurface k.carrier ∪ range torusPuncture k`.
   - In BKKPR Prop. 16.2 Step 4, when the parallel B-caps undergo Round-2 regular homotopy / Whitney moves to separate from the new Stage-2 caps, the resulting Round-2 contraction sphere exits the original `transverseSurface k.carrier`.
   - **Resolution**: `FreshDualHGeom.lean` provides BOTH paths unconditionally:
     - `swarm_guide_freshDual_via_selected_germs` (plugging directly into `SwarmTorusFreshDualAssemble4D.swarm_v4_freshDual_of_selected_germs` when canonical `SwarmV4ContractionSphere` is clear of the Stage-1/2 attachments), AND
     - `exists_swarmGuide_contraction_of_capB` + `swarm_guide_freshDual_of_general_contraction` (closing `P1AStage4FreshDualData` cleanly for Round-2 regularly homotoped B-caps without requiring `core_subset`).
2. **How AGY #13 Snaps Stage-1 Necks into `SwarmTorusGuide4D_*` (Zero Circularity)**:
   - Step A: Build `D` (either canonical `exists_swarm_contraction_on_v4` or Round-2 `exists_swarmGuide_contraction_of_capB`).
   - Step B: Call `exists_swarmFreshDualPreBaseBudget Qv D` → obtain `budget` (`U_germ k`, `a_fresh k`, `ρ_fresh k`) BEFORE choosing `δ, B, ρ, t, A`.
   - Step C: After picking puncture radii `δ`, call `exists_freshDual_separatedBaseFamilies Qv D budget δ` → obtain `B` ALREADY satisfying `budget.a_fresh k ≤ B.a k` and `(B.base k).ρmax ≤ budget.ρ_fresh k` (so EVERY `ρ : (B.base k).Thinning` automatically satisfies `(ρ k).1 ≤ budget.ρ_fresh k`!).
   - Step D: Build Stage-1 necks `S1 : SwarmTorusStage1NeckHandoff Qv hLift` using that `B` (keeping each torus image disjoint from `budget.U_germ k ∪ range (D k).sphere.core`).
   - Step E: Build Stage-2 branches `S2 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill)` (via `swarm_guide_stage2_of_embedded_subcaps` in the embedded case, or `swarm_guide_stage2_branch_of_punctured_cap` + `swarm_guide_twoRound_filled_union_closed` in the general two-round case) and invoke `swarm_torus_v4_canon_of_stage1Necks` (or `swarm_torus_v4_canon_of_stage1Necks_embedded`)!
3. **Lean 4 Elaboration Discipline (`stage4TwoRoundEta_v4`)**:
   - All handoff structures (`SwarmSelectedParSubcapFamily`, `SwarmTorusStage1NeckHandoff`, `SwarmTorusStage2BranchHandoff`, `SwarmFreshDualPreBaseBudget`, `SwarmTorusStage1And2ClosureData`, `SwarmEmbeddedSubcapStage1Data`) are parameterized over generic `{η : ControlRadius}` and specialized to `stage4TwoRoundEta_v4 η_fill` ONLY in lightweight top-level wrappers, keeping compile time at ~15s with 0 heartbeat pressure.

---

## 4. Axiom Prints & Rooted Gate Outputs

### 4.1 `#print axioms` (19/19 Exported Theorems — Strictly Standard Axioms Only)

**`BKKPR15_16Stage4_SwarmTorusGuide4D_Stage2Surgery.lean` (7/7)**:
- `Poincare4DModern.Core.swarmGuide_grope_tight_small_of_pieces`: `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.swarm_guide_normal_thinning_avoids_closed`: `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.swarm_guide_twoRound_filled_union_closed`: `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.swarm_guide_stage2_branch_of_embedded_cap`: `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.swarm_guide_stage2_branch_of_punctured_cap`: `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.swarm_guide_stage2_and_pieceControl`: `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.swarm_guide_stage2_of_embedded_subcaps`: `[propext, Classical.choice, Quot.sound]`

**`BKKPR15_16Stage4_SwarmTorusGuide4D_FreshDualHGeom.lean` (12/12)**:
- `Poincare4DModern.Core.swarmGuide_contraction_lf`: `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.exists_swarmGuide_contraction_of_capB`: `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.swarmGuide_isCompact_offPatch_sphere`: `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.exists_swarmFreshDualPreBaseBudget`: `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.exists_freshDual_separatedBaseFamilies`: `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.swarm_guide_exists_joint_open_O`: `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.swarm_guide_hGeom_of_freshClearance`: `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.swarm_guide_freshDual_via_selected_germs`: `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.swarm_guide_freshDual_of_general_contraction`: `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.swarm_torus_v4_canon_of_stage1_and_stage2`: `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.swarm_torus_v4_canon_of_stage1Necks_embedded`: `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.swarm_torus_v4_canon_of_stage1Necks`: `[propext, Classical.choice, Quot.sound]`

### 4.2 Rooted `coord_lead/tools/gate_file.sh` Results (8/8 PASSED)

Executed with `GATE_SCRATCH=/tmp/gate_swarm_torus_guide` against `.lake/build/lib/lean`:

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGuide4D_FreshDualHGeom.lean 13:55:14Z sha256=904d9453bd8bd21ac3778291371967809aabe1bf062bc9bfba90e422fb604005
WALK root=Poincare4DModern.Core.swarm_torus_v4_canon_of_stage1Necks visited=53947
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 13:55:36Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGuide4D_FreshDualHGeom.lean 13:55:14Z sha256=904d9453bd8bd21ac3778291371967809aabe1bf062bc9bfba90e422fb604005
WALK root=Poincare4DModern.Core.swarm_torus_v4_canon_of_stage1Necks_embedded visited=55698
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 13:55:36Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGuide4D_FreshDualHGeom.lean 13:55:14Z sha256=904d9453bd8bd21ac3778291371967809aabe1bf062bc9bfba90e422fb604005
WALK root=Poincare4DModern.Core.swarm_guide_freshDual_via_selected_germs visited=53396
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 13:55:35Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGuide4D_FreshDualHGeom.lean 13:55:52Z sha256=904d9453bd8bd21ac3778291371967809aabe1bf062bc9bfba90e422fb604005
WALK root=Poincare4DModern.Core.swarm_guide_freshDual_of_general_contraction visited=53377
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 13:56:15Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGuide4D_FreshDualHGeom.lean 13:55:52Z sha256=904d9453bd8bd21ac3778291371967809aabe1bf062bc9bfba90e422fb604005
WALK root=Poincare4DModern.Core.exists_swarmFreshDualPreBaseBudget visited=49456
WALK axioms=[Classical.choice, Quot.sound, propext]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 13:56:15Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGuide4D_Stage2Surgery.lean 13:55:14Z sha256=6cfe5f2fd884f8e5191bc85bbc61cafaee7fbdd899dd26f74971350d2bad35b0
WALK root=Poincare4DModern.Core.swarm_guide_stage2_and_pieceControl visited=53593
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 13:55:40Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGuide4D_Stage2Surgery.lean 13:55:52Z sha256=6cfe5f2fd884f8e5191bc85bbc61cafaee7fbdd899dd26f74971350d2bad35b0
WALK root=Poincare4DModern.Core.swarm_guide_twoRound_filled_union_closed visited=50279
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 13:56:19Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusGuide4D_Stage2Surgery.lean 13:55:52Z sha256=6cfe5f2fd884f8e5191bc85bbc61cafaee7fbdd899dd26f74971350d2bad35b0
WALK root=Poincare4DModern.Core.swarm_guide_stage2_of_embedded_subcaps visited=54409
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 13:56:19Z
```

---

## 5. Honest Residual Accounting for `P1AStage4TorusAttachments_v4_canon`

- **Closed 100% unconditionally by `SwarmTorusGuide4D_*`**:
  - **Obligation 3 (`hGeom` & Fresh Dual Global Closure)**: All 5 fields of `hGeom` (`swarm_guide_hGeom_of_freshClearance`), direct plug-in into `SwarmTorusFreshDualAssemble4D.swarm_v4_freshDual_of_selected_germs` (`swarm_guide_freshDual_via_selected_germs`), generalized Round-2 fresh-dual closure (`swarm_guide_freshDual_of_general_contraction` + `exists_swarmGuide_contraction_of_capB`), pre-base germ & thinning budget (`exists_swarmFreshDualPreBaseBudget`), and fresh-dual-compatible separated base upgrade (`exists_freshDual_separatedBaseFamilies`).
  - **Obligation 2 Infrastructure & Assembly**: Closed two-round filling-disc union `Z_fill` disjoint from `swarmLiftParTorus` (`swarm_guide_twoRound_filled_union_closed`), dual Stage-2 branch engines (Engine A embedded upgrade + Engine B multi-punctured `ofMultiPuncturedBase` builder), global `Stage2BasisAttachments` + `Prop16_2GropePieceControl` + tight grope control assembler (`swarm_guide_stage2_and_pieceControl`), and complete unconditional embedded-subcap Stage-2 constructor (`swarm_guide_stage2_of_embedded_subcaps`).
- **Remaining geometric obligations to close Frontier #3 unconditionally** (explicitly separated in `SwarmTorusStage1And2ClosureData` — NOT hidden):
  1. **Obligation 1 (AGY #13's domain)**: Constructing `S1 : SwarmTorusStage1NeckHandoff Qv hLift` (ambient Stage-1 neck insertion connecting base punctures to `.localFill` or distinct `.parallelTorus` offsets, disjoint from foreign Stage-1 bodies, collars, and `budget.U_germ k ∪ range (D k).sphere.core`).
  2. **Obligation 2B (General non-embedded parallel-subcap Stage-2 surgery)**: When the parallel subcaps of `Qv.capSmooth` are immersed with non-empty self-/mutual double points, constructing `S2 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill)` via BKKPR Prop. 16.2 Step 3 (feeding multi-punctured surfaces + Whitney/Casson-separated basis caps avoiding `Z_fill` and `budget.U_germ k ∪ range (D k).sphere.core` into Engine B `swarm_guide_stage2_branch_of_punctured_cap`, paired with Round-2 contraction spheres via `exists_swarmGuide_contraction_of_capB` if B-caps are pushed off). In the embedded/separated subcap regime, `swarm_guide_stage2_of_embedded_subcaps` + `swarm_torus_v4_canon_of_stage1Necks_embedded` closes both Obligations 2 and 3 with zero further Stage-2 work.
