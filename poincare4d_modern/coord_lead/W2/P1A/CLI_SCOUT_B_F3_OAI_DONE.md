# CLI_SCOUT_B_F3_OAI — OAI Reuse Audit for Frontier #3 Open Assembly Pieces

**Authority**: Claude Lead Msg 22 §2 (`16:56Z`) — Time-Boxed Scout B  
**Status**: **DONE (`EXIT 0`)** — Full 7-piece OAI audit completed + compiled Lake-native OAI noncompact-pasting bridge (`Poincare4DModern/Core/OAI_SwarmReuseScout_B_01_F3OAIReuse4D.lean`, `exit 0`, 0 `sorry`, 0 banned tokens, strictly `[propext, Classical.choice, Quot.sound]`).

---

## 1. Executive Summary & Structural Findings

We audited **all 7 named open hypotheses** across the 3 compiled Frontier #3 assembly theorems (`Sub2.4`, `Sub2.5`, `Sub3.2`) against the entire vendored OpenAI library (`vendor/oai_smooth_sphere/OAI/DifferentialTopology/Handles/**` and `vendor/oai_smooth_sphere/OAIBridge/**`).

### Key Structural Findings (Why Most `OAI/Handles/*` Lemmas Do Not Plug Directly, While `OAIBridge/NoncompactPasting.lean` Does)
1. **Ambient Type & Smooth-Structure Mismatch**:
   - `OAI/DifferentialTopology/Handles/*` is formulated either in `complexTwoSpace := ℂ × ℂ` (max norm `Prod.norm_def`; `OAIBridge/EuclideanCompat.lean:51` proves `no_maxNorm_linear_isometry_equiv : IsEmpty (Euc4 ≃ₗᵢ[ℝ] complexTwoSpace)`) or on `[TopologicalSpace X] [SmoothRetract X]` (OAI's custom Euclidean-retract smooth class, not Mathlib's `[MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]`), and the Whitney push-off/extension theorems (`WhitneyDisk/PushOff.lean:66`, `WhitneyDisk/DiskExtension.lean:137`) additionally require **`[CompactSpace M]`**.
   - Frontier #3 operates on arbitrary **noncompact** Mathlib smooth 4-manifolds `M` with proper `r : M → HalfLine`, `ControlRadius` / `HasControlDiameter`, `SmoothCap4D`, `FramedWhitneyDiscOnCollar4D`, `SwarmFilledPairing`, and `parabLens2D`.
2. **Smoothness & Finiteness Mismatch**:
   - OAI's `WhitneyDisk/Bigon.lean:108` (`pushMap ε`) uses `max`/`min` and is **only a $C^0$ homeomorphism** (`M ≃ₜ M`), NOT $C^\infty$, so it cannot act on `SmoothCap4D` or preserve `ContMDiff ∞` / `IsManifoldTransverseAt 4`.
   - Every multi-operation theorem in `OAI/DifferentialTopology/Handles/*` (`SimultaneousFingers`, `FiniteFingerMoves`, `PerturbCaps.perturb`, `ResolveDisks.exists_resolved_family`, `SimultaneousFillings.remove_all_boundaries`, `WhitneyDisk/PushOff.exists_separation`, `TwoSheetMove.combine_isotopies_of_disjoint`, `ParallelCopies.exists_injective_supports`) requires **`[Finite I]` / `[Finite J]` / `[Finite N]`** and tracks **zero** `HalfLine` / `ControlRadius` diameter bounds.
3. **Build-System Isolation & Pure-Mathlib Lake-Native Port**:
   - `poincare4d_modern/lakefile.toml` requires only `mathlib` (it does NOT require `vendor/oai_smooth_sphere`; OAI-importing files are built out-of-band via `coord_lead/W2/P1B/build-direct.sh` into `Poincare4DModern/Accept/.direct`). Thus standard `lake build` Frontier #3 lanes (`Sub2.4`, `Sub2.5`, `Sub3.2`) **cannot directly `import OAI.*` or `import OAIBridge.*`** without editing `lakefile.toml` (forbidden).
   - **High-leverage exception**: `vendor/oai_smooth_sphere/OAIBridge/NoncompactPasting.lean` (`Homeomorph.pasteLocallyFinite`, `Homeomorph.pasteLocallyFinite_control`, `Homeomorph.extendOfOpenEmbedding`) uses **zero `OAI.*` imports** — only pure Mathlib (`LocallyFinite`, `Homeomorph`, `T2Space`). Porting it Lake-natively and upgrading it to `SmoothDiffeo4D`, `ControlRadius`/`HasControlDiameter`, ambient homotopies, `SmoothCap4D` families, and smooth sheet separation inside `Poincare4DModern/Core/OAI_SwarmReuseScout_B_01_F3OAIReuse4D.lean` makes it **immediately `import`-able by all Frontier #3 lanes under standard `lake build`!**

---

## 2. Complete 7-Piece Audit Table (`Sub2.4`, `Sub2.5`, `Sub3.2`)

| # | Leaf / Assembly File | Named Open Piece | Label | Best OAI Candidate(s) & Exact Signatures | Exact Gap to Frontier #3 Types & Recommended Action |
|---|---|---|---|---|---|
| 1 | `Sub2.4` (`k = 2`)<br>`BKKPR15_16Stage4_SwarmP1AF3_Sub24_04_Assembly_4D.lean:42-61` | `Sub24Piece1_StepCOracle`<br>(target: `S24CRound1StepCOracle` at `S24C_04B1:93-196`) | **`无对应`** | `OAI/DifferentialTopology/Handles/PushOffThinSets.lean:26,159` (`RelativePushOff n k`, `RelativePushOff.sphereToDisk_pushOff (v : n < m)`)<br>`OAI/DifferentialTopology/AvoidancePaths.lean:23,32` (`avoid_position`, `frequently_smooth_avoiding` needing `n + t < m`)<br>`OAI/DifferentialTopology/Handles/CompactObstacles.lean:33` (`MeridianSupport`)<br>`OAI/DifferentialTopology/Handles/TorusDisks.lean:98` (`TorusFillings`) | Needs 6 `.localFill` puncture-ball axioms + codimension-2 pushing (`2 + 2 = 4`) of `f : parabLens2D → M` off 2D `S1.B.swarmRetainedBase` & `(S1.t l).torusMap j '' modelPuncturedTorus4D` inside `< (2/5) * η_r1W` using Round-1 spheres `sph l`. OAI `PushOffThinSets`/`AvoidancePaths` require strict codimension `n + t < m` (fail for `2 + 2 = 4`); OAI `MeridianSupport`/`TorusFillings` are abstract $\pi_1$ `TrivialBoundaryTransport` in `complexTwoSpace` with no `HalfLine` shell or `parabLens2D` boundary constraint. **Use project's native `S24C_04A1`/`S24C_04A2` + `R2B_05B` + `03D1B` pipeline.** |
| 2 | `Sub2.4` (`k = 2`)<br>`BKKPR15_16Stage4_SwarmP1AF3_Sub24_04_Assembly_4D.lean:68-93` | `Sub24Piece2_PushOffAndMove`<br>(target: `Nonempty (Extra05Round1SeparatedCapsV2 ...)` from `C0, B, SD`) | **`需桥接`** | **Directly bridgeable (pasting + control + sheet separation)**:<br>`OAIBridge/NoncompactPasting.lean:83,133,200`:<br>• `Homeomorph.pasteLocallyFinite (U : ι → Set M) (h : ι → M ≃ₜ M) (ho : ∀ i, IsOpen (U i)) (hl : LocallyFinite U) (hd : Pairwise (Disjoint on U)) (hf : ∀ i x, x ∉ U i → h i x = x) : M ≃ₜ M`<br>• `Homeomorph.pasteLocallyFinite_control ... (r : M → ℝ) (δ : ℝ → ℝ) (hn : ∀ t, 0 ≤ δ t) (hb : ∀ i x y, x ∈ U i → y ∈ U i → \|r y - r x\| ≤ δ (r x)) (x : M) : \|r (pasteLocallyFinite ... x) - r x\| ≤ δ (r x)`<br>• `Homeomorph.extendOfOpenEmbedding`<br>**Pattern only (not directly usable)**:<br>• `Handles/WhitneyDisk/PushOff.lean:63,66` (`SeparatesSheets`, `SheetNeighborhood.exists_separation [CompactSpace M] [Finite N]`)<br>• `Handles/WhitneyDisk/Bigon.lean:108,170` (`pushMap`, `avoids_opposite_sheet` — $C^0$ only!)<br>• `Handles/WhitneyDisk/DiskExtension.lean:83,137` (`extend_sheetNeighborhood`, `separatesSheets_of_filling` — consumes topological $C^0$ `TowerDiskFilling`) | **Bridged & compiled in `OAI_SwarmReuseScout_B_01_F3OAIReuse4D.lean`!**<br>Once Step E.1/E.2 yields embedded pairwise-disjoint Whitney discs (note `S24C_05B1C` already handles Step E.2 `M_0 → M_1`), the simultaneous Step F Whitney move `C_par → (C_parA, C_parB)` across arbitrarily many locally-finite pairwise-disjoint tubular neighborhoods `U i` can now be executed in **ONE step (zero `Nat.rec` stabilization)** via our compiled:<br>• `SmoothDiffeo4D.pasteLocallyFinite` + `_control_le` / `_lt` + `_hasControlDiameter`<br>• `oai_pasteLocallyFinite_homotopy` & `oai_pasteLocallyFinite_disc_homotopy` (updates `SwarmFilledPairing` filling discs `D : C(ClosedD2, M)` with star-union `HasControlDiameter`)<br>• `oai_pasteLocallyFinite_push_smoothCapFamily_separate` (upgrades `WhitneyDisk/PushOff.exists_separation` to noncompact `M`, infinite `ι`, `C^∞` `SmoothCap4D`s, preserving outer half-collar `{1/2 ≤ ‖p.1‖}`, `doublePoints`, `IsManifoldTransverseAt 4`, `HasControlDiameter`, and target separation `Disjoint (range (C' a).disc.core) Z_target`).<br>*Remaining non-OAI local input*: single-disc smooth $C^\infty$ local Whitney move diffeo `φ i : SmoothDiffeo4D M` on each embedded `W i` (OAI `Bigon.pushMap` is only $C^0$ piecewise-linear) and `SD` double-point removal (already partially closed in `S24C_05A1..05B1C`). |
| 3 | `Sub2.5` (`k = 3`)<br>`BKKPR15_16Stage4_SwarmP1AExtra_05E_04B_Assembly_4D.lean:752-774` | `Extra05ESub25_FingerShellBodies`<br>(target: `Nonempty (Extra05ESub25BodyData G)` from `sep, G, Sel`) | **`需桥接`** *(pasting only; **`无对应`** for shell-torus surgery)* | **Auxiliary pasting bridge (`需桥接`)**:<br>`OAIBridge/NoncompactPasting.lean:83,133` (`pasteLocallyFinite`, `pasteLocallyFinite_control`) → compiled `OAI_SwarmReuseScout_B_01_F3OAIReuse4D.lean`.<br>**Checked & rejected (`无对应`)**:<br>• `Handles/SimultaneousFingers.lean:21,62` (`FingerDomain.exists_pairwise_disjoint_arcs`, `exists_finger_chart_family`)<br>• `Handles/FiniteFingerMoves.lean:31,162` (`SimultaneousFingers`, `FingerDomain.exists_finite_finger_moves`)<br>• `Handles/TwoSheetMove.lean:42,112,127` (`combine_isotopies_of_disjoint`, `exists_simultaneous_displacement`, `transverse_after_displacement`)<br>• `Handles/ReplaceDisks.lean:164,179` (`EmbeddedResolution`, `SlitEmbedding.exists_embeddedResolution`) & `ResolveCrossing.lean:55,105` (`resolutionCylinder`, `thickenedResolution`)<br>• `Handles/ResolveDisks.lean:48,169` (`CompatibleSurfaces.exists_disjoint_towers`, `TerminalDisks.exists_resolved_family`)<br>• `Handles/PerturbCaps.lean:43` (`PreservesBoundaryCollars.perturb`) | **Core surgical mismatch**: OAI's `SimultaneousFingers`/`FiniteFingerMoves`/`TwoSheetMove` perform **opposite-purpose** finger moves (creating *new* crossings to force $\pi_1$ commutator relations `ImpliesCommutation` / `AllTransportsTrivialOn`), NOT pushing existing intersections off cap boundaries into pinched Stage-1 shell tori `torusMap j '' modelPuncturedTorus4D` with `seamParam`, `hseam_glue`, `hseam_open`, `(T_arm, S_shell)` star-union envelopes, and V3 `b_B` clearance. OAI's `ReplaceDisks`/`ResolveCrossing`/`ResolveDisks` resolve double points locally in `complexTwoSpace` on abstract `HandleSites.ambientSurface` quotients (`[Finite I]`, no `ControlRadius`, no `modelPuncturedTorus4D` gluing to `S1.t`). OAI's `PerturbCaps.perturb` is already superseded by compiled `05E_03.extra05E_exists_generic_capFamily`.<br>**What IS bridgeable**: If the `S2B_04B1*` lane factors out any locally-finite pairwise-disjoint ambient cap-thinning or local finger-isotopy step before gluing the pinched shell tori, `OAI_SwarmReuseScout_B_01_F3OAIReuse4D`'s `SmoothDiffeo4D.pasteLocallyFinite` + `oai_pasteLocallyFinite_push_smoothCapFamily` pastes it in one step with `HasControlDiameter`. |
| 4 | `Sub2.5` (`k = 3`)<br>`BKKPR15_16Stage4_SwarmP1AExtra_05E_04B_Assembly_4D.lean:833-856` | `Extra05ESub25_ChildACapFactory`<br>(target: `Nonempty (Extra05ESub25ChildAData Body)`) | **`无对应`** *(optional aux pasting via `Scout_B_01`)* | `Handles/ParallelCopies.lean:49,120` (`DisjointSupports.surgeryPresentation`, `exists_injective_supports [Finite J]`)<br>`Handles/DisjointCopies.lean:61,97` (`CompactSupport.disjoint_translates`, `exists_injective_supports`)<br>`Handles/FramedCaps.lean:56,97` (`exists_framed_disk_in`, `framedDisk_fill`)<br>`Handles/NewCap.lean:28,124` (`Admissible.exists_framedDisk`, `exists_admissibleCaps`)<br>`Handles/ReplaceDisks.lean:27` (`LocalResolution.capChart`) | Requires explicit L-tapered longitude caps `CA x j : SmoothCap4D ((Body.branch x).bA j)` whose framings lie inside target `sep.M_A1 l_y` (Case B) / `sep.M_B1 l_y` (Case A), with inner transverse hits (`IsManifoldTransverseAt 4`) against `sep.M_B1 m` and controlled `SwarmFilledPairing r η_cap (v0Stage4Obs Qv)` inherited from `sep.hM1_pair`. OAI's `ParallelCopies`/`DisjointCopies` produce abstract compact `MeridianSupport` sets in `complexTwoSpace` (`[Finite J]`), and `FramedCaps.framedDisk_fill` fills single circles in `complexTwoSpace` from `TrivialBoundaryTransport` without containment in `sep.M_A1`/`sep.M_B1`, L-taper collars, or `SwarmFilledPairing`s. (If a post-construction simultaneous disjoint ambient perturbation of `CA` + pairing-disc homotopy is ever factored out, `OAI_SwarmReuseScout_B_01_F3OAIReuse4D` provides `oai_pasteLocallyFinite_push_smoothCapFamily` + `oai_pasteLocallyFinite_disc_homotopy`.) |
| 5 | `Sub2.5` (`k = 3`)<br>`BKKPR15_16Stage4_SwarmP1AExtra_05E_04B_Assembly_4D.lean:923-946` | `Extra05ESub25_ChildBCapFactory`<br>(target: `Nonempty (Extra05ESub25ChildBData Body)`) | **`无对应`** *(optional aux pasting via `Scout_B_01`)* | `Handles/CompactObstacles.lean:135` (`HasMeridianSupportIn.propagate_pathConnected`)<br>`Handles/TorusDisks.lean:110,134` (`TorusFillings.exists_meridianSupports_avoiding_disks`, `exists_disjoint_meridianSupports`)<br>`Handles/ParallelCopies.lean:120` (`exists_injective_supports`)<br>`Handles/MoveSphere.lean:46` (`SlidePath.exists_slideProfile`) | Requires explicit meridian-tubed `SmoothCap4D ((Body.branch x).bB j)` sliding along `S1.T k_y` into `V0_02B`'s localized `S_dual x j ⊆ C_ball x j ∪ range (sep.M_B1 (m_dual x j)).disc.framing` with explicit `(merTube, C_ball, S_dual)` `HasControlDiameter r η` bounds, inner transversality against `sep.M_B1 m`, and `SwarmFilledPairing`. OAI's `CompactObstacles.propagate_pathConnected` & `TorusDisks` produce only abstract $\pi_1$ `MeridianSupport` compacts in `complexTwoSpace` (no smooth framed `SmoothCap4D`, no `HasControlDiameter`, no `SwarmFilledPairing`); `MoveSphere.SlideProfile` slides 2-spheres via 5D `UniformAttachingMaps I 2 3 Y`. |
| 6 | `Sub3.2` (`k = 2` / `k_own = 1`)<br>`BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_03_Assembly_4D.lean:61-72` | `Sub32Piece1_OwnBaseProbeClear` | **`无对应`** | *(None — pure project-internal interface wiring)* | Requires exhibiting `ownProbe : S2BOwnBaseProbe Qv hLift` disjoint from `S1.B.swarmRetainedBase S1.ρ m` given `V0Stage1ExtClear S1`. Purely project-internal bookkeeping already bypassed/supplied by `V0_03C_Sub1ExtAndSub2V3Reduction4D.lean` (`V0BdyV2Sub32FinWhitneyV3_Own`, receiving `ownProbe` directly from `Sub1`) and `S2B_03B.s2b_exists_ownBaseProbe`. |
| 7 | `Sub3.2` (`k = 2` / `k_own = 1`)<br>`BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_04A_Pass2AGAClear4D.lean:518-591` | `Sub32Piece3B_Pass2BGBClear`<br>(Pass-2B simultaneous `GB` clearing with `hf_vert_corridor`) | **`无对应`** | `Handles/PushOffThinSets.lean:26,159` (`RelativePushOff`)<br>`Handles/SimultaneousFillings.lean:58,204` (`RelativeFillingData.exists_disjoint_fillings`, `DisjointBoundaryData.remove_all_boundaries`)<br>`OAIBridge/NoncompactPasting.lean` (not needed: single disc, finitely many near `GB` branches in `< (9/20) * R`) | Domain-specific per-disc (`parabLens2D`) simultaneous pushout of a single 2D lens map `f₂ → f_core` off finitely many near 2D Stage-2 `GB` bodies inside `< (9/20) * R` preserving the literal vertical-corridor invariant `∀ p ∈ parabLens2D, f_core p ∈ v6StepDKMB → ∀ τ ∈ Icc 0 1, f_core (v0VertArcPt p τ) ∉ v6StepDKbB`. OAI's `PushOffThinSets` requires `n < m`, and `SimultaneousFillings` operates on `GenericDiskFamily` in `complexTwoSpace` via finger moves with no `v0VertArcPt` / `v6StepDKbB` corridor invariant. **Note**: `BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_04B_Pass2BGBClear4D.lean` already exists in the tree targeting this exact piece natively via `03D3B` + `Sub32V2_04A.sub32_nearGB_corridor_data`. |

---

## 3. Additional OAI Modules Checked (For Completeness)

- `vendor/oai_smooth_sphere/OAIBridge/LocalTowerDiskFilling.lean`: `exists_local_flat_disk_of_openEmbedding_tower`, `exists_locallyFinite_disjoint_flat_disks_of_towers` — builds **topological ($C^0$ flat)** discs from 4-level Freedman towers (`Tower.cappingPattern`); used in the final topological disc-embedding step (P1B/DET), NOT in Stage-4 smooth grope/cap separation (`Sub2.4`/`Sub2.5`/`Sub3.2`), which requires $C^\infty$ `SmoothCap4D`s and `FramedWhitneyDiscOnCollar4D`s.
- `vendor/oai_smooth_sphere/OAIBridge/PrescribedCollarTube.lean`: `exists_inward_framed_tube` — thin closed normal tube around an OAI `complexTwoSpace ≃ₜ complexTwoSpace` topological filling; same $C^0$ / `complexTwoSpace` mismatch.
- `vendor/oai_smooth_sphere/OAIBridge/CornerDomainObstruction.lean`: `ambientTowerDomain_not_compact_collar` — negative result confirming OAI's `AmbientTowerDomain` requires open-ended (non-compact) collars.
- `vendor/oai_smooth_sphere/OAI/DifferentialTopology/Handles/WhitneyDisk/{Existence,FramedChart,InteriorChart,Collars,Reduction}.lean`: all build OAI's compact-manifold, finite-index, $C^0$-filled Whitney trick (`whitney_move_of_tower_filling : TowerDiskFilling → WhitneyMovePrinciple`); cannot replace Frontier #3's noncompact smooth controlled `SmoothCap4D` / `FramedWhitneyDiscOnCollar4D` machinery.
- `vendor/oai_smooth_sphere/OAI/DifferentialTopology/Handles/{SlitTorus,PuncturedShell,CapEmbedding,SublevelCaps,AuxiliaryDisks,ExteriorLoops,MoveSheets}.lean` and `SurfaceSpine/CompressSurface.lean`, `TowerModel/Realization.lean`: all specialized to OAI's `complexTwoSpace` tower/sphere-recognition pipeline; no direct match to any of the 7 Frontier #3 open pieces.

---

## 4. Compiled Lake-Native Bridge Module (`OAI_SwarmReuseScout_B_01_F3OAIReuse4D.lean`)

**File**: `Poincare4DModern/Core/OAI_SwarmReuseScout_B_01_F3OAIReuse4D.lean`  
**Compiled `.olean`**: `.lake/build/lib/lean/Poincare4DModern/Core/OAI_SwarmReuseScout_B_01_F3OAIReuse4D.olean` (`1,370,072` bytes)  
**Imports** (100% Lake-native, zero `OAI`/`OAIBridge` external build needed):
- `Poincare4DModern.Core.BKKPR17_18SmoothSurgeryCore4D`
- `Poincare4DModern.Core.ControlRadiusArithmetic`
- `Poincare4DModern.Core.TwoScaleDETInterface4D`

### Exported Declarations Ready for Immediate `import` by Frontier #3 Lanes (`Sub2.4` `P₂`, `Sub2.5` `P₁`/`P₂`/`P₃`)

1. **Section 0 — Lake-Native Port of `OAIBridge/NoncompactPasting.lean`**:
   - `oaiPasteLocallyFinite` (exact port of `Homeomorph.pasteLocallyFinite`)
   - `oaiPasteLocallyFinite_apply`, `oaiPasteLocallyFinite_apply_of_notMem`, `oaiPasteLocallyFinite_symm_apply`, `oaiPasteLocallyFinite_symm_apply_of_notMem`, `oaiPasteLocallyFinite_image`
   - `oaiPasteLocallyFinite_control` (exact port of `Homeomorph.pasteLocallyFinite_control`)
   - `oaiExtendOfOpenEmbedding` (exact port of `Homeomorph.extendOfOpenEmbedding`)
2. **Section 1 — Smooth & `ControlRadius`-Controlled Noncompact Pasting**:
   - `SmoothDiffeo4D.pasteLocallyFinite`: upgrades `oaiPasteLocallyFinite` to a global $C^\infty$ `SmoothDiffeo4D M` on arbitrary noncompact `M` for any locally-finite pairwise-disjoint open family `U i` and closed active supports `K i ⊆ U i`.
   - `SmoothDiffeo4D.pasteLocallyFinite_apply`, `_apply_of_notMem_K`, `_symm_apply_of_notMem_K`, `_image_U`, `_image_subset`.
   - `SmoothDiffeo4D.pasteLocallyFinite_control_le` & `_control_lt`: lifts `pasteLocallyFinite_control` directly to `r : M → HalfLine` and `η : ControlRadius`.
   - `SmoothDiffeo4D.pasteLocallyFinite_hasControlDiameter`: star-union `HasControlDiameter r η` transfer from `chainControlRadius η 3 _`.
   - `SmoothDiffeo4D.locallyFinite_image` & `SmoothDiffeo4D.isClosed_iUnion_image_of_locallyFinite`: preserves `LocallyFinite` and closed unions (for `Z_fill_sep`).
   - `oai_extendOfOpenEmbedding_smoothDiffeo`: smooth `SmoothDiffeo4D M` upgrade of `extendOfOpenEmbedding` for any smooth chart `e : OpenPartialHomeomorph M Euc4` and compactly supported $C^\infty$ `d : Euc4 ≃ₜ Euc4`.
3. **Section 2 — Simultaneous Locally-Finite Ambient Homotopy & Filling-Disc Pasting**:
   - `oai_pasteLocallyFinite_homotopy`: pastes arbitrary locally-finite pairwise-disjoint ambient isotopies `h : ι → unitInterval → M ≃ₜ M` into one continuous `H : C(unitInterval × M, M)` with exact `ControlRadius` displacement bound.
   - `oai_pasteLocallyFinite_disc_homotopy`: pushes any filling disc `D : C(ClosedD2, M)` (e.g. `SwarmFilledPairing` filling discs in `Sub2.4` `P₂` / `Sub2.5` `P₂`/`P₃`) with star-union `HasControlDiameter r η` on both the homotopy track and `D'`.
4. **Section 3 — Simultaneous Locally-Finite `SmoothCap4D` Family Push-Off, Transversality & Sheet Separation**:
   - `oai_isManifoldTransverseAt_postcomp_smoothDiffeo`: two-way `SmoothDiffeo4D M` invariance (`↔`) of `IsManifoldTransverseAt 4`.
   - `oai_pasteLocallyFinite_separate_sheets`: noncompact smooth locally-finite upgrade of `WhitneyDisk/PushOff.lean`'s sheet-separation logic: if `A ∩ B ⊆ ⋃ i, U i` and each local `φ i` satisfies `Disjoint (A ∩ U i) (φ i '' (B ∩ U i))`, then `Disjoint A (Φ '' B)`.
   - `oai_pasteLocallyFinite_push_smoothCapFamily`: one-shot simultaneous push-off of an arbitrary (possibly infinite!) family `C : ∀ a : α, SmoothCap4D (b a)` via `SmoothDiffeo4D.pasteLocallyFinite` (no `Nat.rec` stabilization!), preserving framing/core/`doublePoints`/`IsManifoldTransverseAt 4`/outer half-collar `{1/2 ≤ ‖p.1‖}`/`LocallyFinite`/`HasControlDiameter`.
   - `oai_pasteLocallyFinite_push_smoothCapFamily_separate`: combined one-call simultaneous push-off + global target separation `∀ a, Disjoint (Set.range (C' a).disc.core) Z_target` + closed/open-core obstacle preservation (directly matching Step F of `Sub24Piece2_PushOffAndMove`!).

---

## 5. Verification Evidence

### Build Command & Result
```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" \
  lake build Poincare4DModern.Core.OAI_SwarmReuseScout_B_01_F3OAIReuse4D
```
- **Exit code**: `0` (`Build completed successfully (3190 jobs).`)
- **Warnings/errors on `OAI_SwarmReuseScout_B_01_F3OAIReuse4D.lean`**: `0` errors, `0` warnings.
- **Banned token scan** (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `opaque`, `partial`): `0` code occurrences (only doc-comment line 57 noting `with 0 \`sorry\`.`).

### Verbatim `#print axioms` Output
```text
info: Poincare4DModern/Core/OAI_SwarmReuseScout_B_01_F3OAIReuse4D.lean:1140:0: 'Poincare4DModern.Core.oaiPasteLocallyFinite' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/OAI_SwarmReuseScout_B_01_F3OAIReuse4D.lean:1141:0: 'Poincare4DModern.Core.oaiPasteLocallyFinite_control' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/OAI_SwarmReuseScout_B_01_F3OAIReuse4D.lean:1142:0: 'Poincare4DModern.Core.oaiExtendOfOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/OAI_SwarmReuseScout_B_01_F3OAIReuse4D.lean:1143:0: 'Poincare4DModern.Core.SmoothDiffeo4D.pasteLocallyFinite' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/OAI_SwarmReuseScout_B_01_F3OAIReuse4D.lean:1144:0: 'Poincare4DModern.Core.SmoothDiffeo4D.pasteLocallyFinite_control_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/OAI_SwarmReuseScout_B_01_F3OAIReuse4D.lean:1145:0: 'Poincare4DModern.Core.SmoothDiffeo4D.pasteLocallyFinite_control_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/OAI_SwarmReuseScout_B_01_F3OAIReuse4D.lean:1146:0: 'Poincare4DModern.Core.SmoothDiffeo4D.pasteLocallyFinite_hasControlDiameter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/OAI_SwarmReuseScout_B_01_F3OAIReuse4D.lean:1147:0: 'Poincare4DModern.Core.SmoothDiffeo4D.isClosed_iUnion_image_of_locallyFinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/OAI_SwarmReuseScout_B_01_F3OAIReuse4D.lean:1148:0: 'Poincare4DModern.Core.oai_extendOfOpenEmbedding_smoothDiffeo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/OAI_SwarmReuseScout_B_01_F3OAIReuse4D.lean:1149:0: 'Poincare4DModern.Core.oai_pasteLocallyFinite_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/OAI_SwarmReuseScout_B_01_F3OAIReuse4D.lean:1150:0: 'Poincare4DModern.Core.oai_pasteLocallyFinite_disc_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/OAI_SwarmReuseScout_B_01_F3OAIReuse4D.lean:1151:0: 'Poincare4DModern.Core.oai_isManifoldTransverseAt_postcomp_smoothDiffeo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/OAI_SwarmReuseScout_B_01_F3OAIReuse4D.lean:1152:0: 'Poincare4DModern.Core.oai_pasteLocallyFinite_separate_sheets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/OAI_SwarmReuseScout_B_01_F3OAIReuse4D.lean:1153:0: 'Poincare4DModern.Core.oai_pasteLocallyFinite_push_smoothCapFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/OAI_SwarmReuseScout_B_01_F3OAIReuse4D.lean:1154:0: 'Poincare4DModern.Core.oai_pasteLocallyFinite_push_smoothCapFamily_separate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### Files Written (Strict Exclusive Write Domain)
- `Poincare4DModern/Core/OAI_SwarmReuseScout_B_01_F3OAIReuse4D.lean`
- `coord_lead/W2/P1A/CLI_SCOUT_B_F3_OAI_DONE.md`
