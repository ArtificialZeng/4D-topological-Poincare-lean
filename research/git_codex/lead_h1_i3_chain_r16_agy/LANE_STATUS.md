# LANE_STATUS — H1 Improvement 3 (`i3GeometryW R`)

Updated: 2026-11-20T20:54Z (LEAD-R16-AGY-H1-I3, scope `lead_h1_i3_chain_r16_agy`, module prefix `I3A`).
Frozen target:
```lean
Poincare4D.H1.Handle.i3GeometryW (R : OriginalRealization U) : Prop :=
  improvementGeometry R 2 (seqProg (stepW i3Allowed))
```
defined in `H1HandleTargetR2.lean`, consumed by `Poincare4D.H1.Handle.H1I2.improveTargets_of_geometry` (`H1I2Status.lean`) and `Poincare4D.H1.Handle.improveTarget_two_of_W` (`H1HandleReduceR2.lean`).

Original theorem `poincare_4d_topological`: **INCOMPLETE**. `i3GeometryW R`: **REDUCED to 5 frozen open leaves (`L1, L3b, L3c, L4, L6`)** after unconditionally proving **L2** (`MarkedStripGermLeaf U`) and **L5** (`TwoHandleInv2PreservationLeaf U`).

---

## 1. Proved upstream results (integration & ported WIP)

| Stage | Scope / Module | Exact proved theorem / artifact | Role in I3 chain |
|---|---|---|---|
| Handle model (HA0–HA2b) | `lead_h1_handle_assembly`, `lead_h1_hnf_coordinates`, `lead_h1_i2_geometry` (`H1I2Status`) | `handleCollarTarget_holds`, `handleTubularTarget_holds_unconditional`, `handleNormalFormTarget_holds`, `handleNeatModelTargetR21_holds`, `HM.modelRetractTarget_holds`, `handleGlueTarget_holds`, `improveTargets_of_geometry` | Discharges `handleNeatTargetR2 U mode` (both `.attach` and `.subtract`) so `i3GeometryW R ⇒ improveTarget R 2` |
| I2 core transfer & local strata | `lead_h1_i2_geometry` (`H1I2CoreTransfer`, `H1I2CoreMap`, `H1I2Noncompact`, `H1I2R3LocalStrata`) | `invUpTo_two_core_to_tail`, `inv1_of_closed_reachable_subset`, `neat_locallyPathConnected`, `neat_hasLocalRetraction_strata` | Used directly to prove L5 (`TwoHandleInv2PreservationLeaf U`) |
| I3a — finite side homotopies | `lead_h1_i3_finite_deformation` (`H1I3FiniteDeformation`) | `finite_original_side_homotopies_in_band` | Turns any finite family of paths `γ_i` in `{f > level (m+1)}` (endpoints on `sideSet U (s_i)`) into side paths `δ_i` and homotopies `Δ_i` in one band `H1.band R m b` (`b ≥ h`) |
| I3b — disk source descent | `lead_h1_i3_disk_source` (`H1I3DiskSource`) | `finite_original_side_disks_in_band`, `diskQuotient`, `diskDescend` | Descends each `Δ_i` to continuous `D_i : C(ClosedDisk, W U)` in `band R m b` |
| Admitted collar filling & relative-π₁ clause | `lead_h1_i3_admitted_collar_filling` (`H1I3CollarFilling`, `H1I3CollarRelative`) | `fill_original_side_disk_with_admitted_collar`, `relativePi1_clause_of_disk`, `homotopic_unwhisker`, `original_path_relativePi1_clause_of_collaredDisk` | Fills an embedded boundary collar `CollarAnnulus r → W U` into a continuous disk `F` and discharges the `RelativePi1Zero` clause once `F ⊆ Y` |
| Strict separated lower paths → smooth attaching circle | `lead_h1_i3_strict_lower_path_classes` .. `lead_h1_i3_original_smooth_attaching_circle` | `finite_strict_separated_lower_paths`, `prepare_original_tip_pair`, `original_full_lower_embedding`, `original_full_upper_side_embedding`, `diskBoundaryRead E K` | Smooth regular embedded circle `Circle → W U` in `band R m b`, meeting `sideSet U s` solely along `range K.upper` |
| Marked attaching annulus consumer | `lead_h1_i3_original_marked_attaching_annulus` (`H1I3OriginalMarkedAnnulus`, `H1I3OriginalMarkedAnnulusFilling`) | `MarkedStripGerm.thin`, `MarkedStripGerm.original_annulus_exact`, `OriginalMarkedAnnulus.fill_original_marked_disk` | Reduces `OriginalMarkedAnnulus E K` and collared continuous disk `F` to `Nonempty (MarkedStripGerm E K)` |
| Relative annular normal field | `lead_h1_i3_original_relative_annular_normal_field` (`H1I3OriginalMarkedNormalField`, `H1I3InitialStripRank`) | `original_marked_normal_field`, `initial_strip_rank` | Smooth nowhere-tangent normal field `S` along `diskBoundaryRead E K` with `d(sideDepth)(S) = 1` on `sideSet U s` and rank-2 initial derivative criterion |
| Ambient normal field extension (ported into this scope) | `I3ALocalParameterIFT` .. `I3ADoubleField` (ported from `codex/lead_h1_i3_original_marked_ambient_extension`) | `original_marked_ambient_extension`, `original_marked_product_extension` (all 6 modules officially built exit 0) | Smooth compactly supported extension `Y` of `d(capInProduct) ∘ S` on boundaryless `P × ℝ` |

---

## 2. Complete leaf status table (`I3AStatements.lean` → `I3AProvedChain.lean`)

| ID | Leaf name | Size | Risk | Final status | Theorem / receipt |
|---|---|---|---|---|---|
| **L1** | `FiniteRelPi1GenLeaf R` | M–L | Medium | **OPEN** | Frozen in `I3AStatements-002.json` |
| **L2** | `MarkedStripGermLeaf U` | M–L | High | **PROVED UNCONDITIONALLY** | `markedStripGermLeaf_holds` (`I3AMarkedStripGerm-001.json`, exit 0); yields `original_marked_annulus_unconditional` and `collaredDisk_unconditional` |
| **L3** | `EmbeddedTransverseDiskFamilyLeaf R` | XL | **RISKIEST** | **REDUCED** to **L3b + L3c** (L2 discharged) | `embeddedTransverseDiskFamily_of_split` (`I3AL3Split-002.json`) + `embeddedTransverseDiskFamily_of_L3b_L3c` (`I3AMarkedStripGerm-001.json`) |
| **L3b** | `RelativeDiskInteriorEmbeddingLeaf R` | L–XL | **HIGHEST** | **OPEN** | Frozen in `I3AStatements-002.json` (5D relative Whitney/general-position interior embedding + pairwise disjointness) |
| **L3c** | `DiskFrontierTransversalityLeaf R` | M–L | High | **OPEN** | Frozen in `I3AStatements-002.json` (relative Thom transversality of `N.ρ ∘ D_i` to `N.c`, producing finite 1-manifold `cutCount`) |
| **L4** | `InnermostSubdiskSiteLeaf R` | L | Med–High | **OPEN** | Frozen in `I3AStatements-002.json` (planar innermost sub-disk/half-disk → `HandleSiteR2` + isolated open support `O`) |
| **L5** | `TwoHandleInv2PreservationLeaf U` | M | Low–Med | **PROVED UNCONDITIONALLY** | `twoHandleInv2PreservationLeaf_holds` (`I3AInv2Subtract-001.json`, exit 0; both `.attach` and `.subtract`, both `.interior` and `.mixed s`, single-handle + `IsCompact (closure O)`) |
| **L6** | `TwoHandleRelPi1TransportLeaf U` | L | Med–High | **OPEN** | Frozen in `I3AStatements-002.json` (no single existing π₁ library theorem; needs `VanKampen.Based` + `VanKampenKernel` + `VanKampen.SimplyConnectedCover` for 2-handles) |

---

## 3. Compiled reductions & audit (all exit 0, 0 warnings, ≤ 300 lines/module)

| Deliverable | Module | Main theorem(s) | Official receipt |
|---|---|---|---|
| Frozen missing leaves | `I3AStatements` (236 lines) | `FiniteRelPi1GenLeaf`, `MarkedStripGermLeaf`, `EmbeddedTransverseDiskFamilyLeaf`, `RelativeDiskInteriorEmbeddingLeaf`, `DiskFrontierTransversalityLeaf`, `InnermostSubdiskSiteLeaf`, `TwoHandleInv2PreservationLeaf`, `TwoHandleRelPi1TransportLeaf` | `build/I3AStatements-002.json` (exit 0) |
| Top-level reduction | `I3AReduction` (292 lines) | `i3GeometryW_of_leaves`, `i3GeometryR2_of_leaves`, `improveTarget_two_of_R2` | `build/I3AReduction-002.json` (exit 0) |
| Riskiest-leaf split | `I3AL3Split` (79 lines) | `collaredDisk_of_markedStripGerm`, `embeddedTransverseDiskFamily_of_split`, `i3GeometryW_of_split_leaves` | `build/I3AL3Split-002.json` (exit 0) |
| L2 unconditional proof | `I3ALocalParameterIFT`..`I3ADoubleField`, `I3AFlowStrip` (256), `I3ALocalImmersion` (148), `I3AMarkedStripGerm` (273) | `markedStripGermLeaf_holds`, `original_marked_annulus_unconditional`, `collaredDisk_unconditional`, `embeddedTransverseDiskFamily_of_L3b_L3c`, `i3GeometryW_of_leaves_L2_proved` | `build/I3AMarkedStripGerm-001.json` (exit 0) |
| L5 unconditional proof | `I3AInv2Helpers` (286), `I3AInv2Preservation` (295), `I3AInv2Subtract` (215) | `inv2_attach_twoHandle`, `inv2_subtract_twoHandle`, `twoHandleInv2PreservationLeaf_holds` | `build/I3AInv2Subtract-001.json` (exit 0) |
| Combined remaining-leaf chain | `I3AProvedChain` (60 lines) | `i3GeometryW_of_remaining_leaves`, `i3GeometryR2_of_remaining_leaves`, `improveTarget_two_of_remaining_leaves` | `build/I3AProvedChain-001.json` (exit 0) |
| Kernel & exact-type audit | `I3AAudit` (166 lines) | `AUDIT PASS owned=309 closure=64607 axioms=[Quot.sound, Classical.choice, propext]` | `build/I3AAudit-001.json` (exit 0) |
