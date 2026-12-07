STATUS: PAUSED (MasterReductionV2 & Frontier_A9_V2 CLOSED & GATED; Part (b) Pillar B item 5 Modules 1A, 1B, 2A, 2B compiled with fresh .olean objects — 0 unfinished files; Modules 2C/3/4/5 + Accept/A9b.lean remain; paused per LEAD Decision 18)

# Task W2-A9 Checkpoint Report — Master Reduction V2, Frontier V2, and Pillar B Item 5 (Body Stages)

*Written for LEAD Decision 18 pause (2026-12-05T15:42Z) so any subsequent model with no memory of this session can inspect, gate, or resume cleanly.*

---

## 1. Summary of Scope & Open Target

W2-A9 handled three sequential assignments:
1. **Original target (CLOSED & FROZEN, Decision 9)**: Independent Layer A vendoring in `vendor/layer_a2/` + `Poincare4DModern/Final/MasterReductionV2.lean` (`poincare_4d_topological_of_active_BKKPR20_pipeline_v2`). **FROZEN — never edit.**
2. **Continuation 1 Part (a) (CLOSED & GATED at 14:09Z)**: `Poincare4DModern/Final/Frontier_A9_V2.lean` (`poincare_4d_topological_of_open_residuals_A9`) + `coord_lead/W2/FRONTIER.md` (7 residuals at 14:09Z; per Decision 16/17 subsequent frontier rebuilds moved to W2-FR in `Poincare4DModern/Final/Frontier_FR.lean`, gated at 14:47Z).
3. **Continuation 1 & 2 Part (b) (OPEN — paused mid-chain after Module 2B)**: **Pillar B item 5** — realize the two `.uncapped` body stages (`stage1`, `stage2A`/`stage2B` with thickenings) of ANY `G : SmoothModelHeight2Grope4D b` on ANY smooth 4-manifold `M` (NO ambient Euclidean chart assumption) as two `.uncapped` OAI `TowerStage`s in a smooth model chart, with exact boundary-germ compatibility, disjointness, and Decision 8 non-vacuity (`Poincare4DModern/Accept/A9b.lean`, theorem `a9b_closed`).
   - **Open downstream frontier residuals**:
     - `P1BHeight2CoreCapSeparationV3` (`Poincare4DModern/Core/BKKPR15_16V3Handoff4D.lean`)
     - `P1BSeparatedGeometricTowerAssemblyV3` (`Poincare4DModern/Core/OAIPreparedGeometricTowerAssemblyV3_4D.lean`)
   - **Announced A9 contract**: `OAIBodyStagesRealization_A9` & `exists_oai_body_stages_realization_A9` in `coord_lead/W2/INTERFACE_NOTES.md:1099-1204`.
   - **Downstream A8 consumer (compiled & gated at 15:18Z)**: `OAIBodyStagesWithOutletDisks_A8` in `Poincare4DModern/Core/OAI_A8_ThreeLevelTowerChart4D.lean` (see A8's 14:27Z request for 3 minimal additive fields: matched Stage-2 outlet collar agreement, pairwise-disjoint embedded Stage-2 outlet disks `outletDisk`, and root planar-base chart patch).
   - **Acceptance file status**: `Poincare4DModern/Accept/A9b.lean` has **NOT** been created yet (not started per Decision 18). No `Poincare4DModern/Accept/A9*.lean` exists on disk.

---

## 2. Proved & Compiled Artifacts (ALL Files on Disk Compile Cleanly, Fresh `.olean` Objects)

**Zero unfinished or uncompiled `.lean` files exist on disk.** Every `_A9_` file has 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `implemented_by`, 0 `unsafe`, 0 warnings, and **0 `instance` declarations** (Decision 11).

### 2.1. Frozen & Gated Prior Deliverables

| File | SHA-256 | Lines | Status / Verification |
| :--- | :--- | ---: | :--- |
| `Poincare4DModern/Final/MasterReductionV2.lean` | `00f298817838c8eb02a006c083a45c2fb6879679d103cb8c98178a6094d3c4cd` | — | **FROZEN (Decision 9)**; 3 standard axioms; `vendor/layer_a2/SOURCES.md` lists all 1,518 copied files |
| `Poincare4DModern/Final/Frontier_A9_V2.lean` | `af84aacc47cf19dbf993f9935246f77a542378e0a7dba814abde92f8e7677866` | 51 | **GATED (14:09Z)**; `120,596` constants; 3 standard axioms |

### 2.2. Part (b) Compiled Core Modules (`7,827` Lines Total)

Build script: `zsh coord_lead/W2/A9/build_a9b.sh <file>` (direct `lean` against `vendor/oai_smooth_sphere/.lake/build/lib/lean` + `Poincare4DModern/Accept/.direct` + `.lake/build/lib/lean`, writing `.olean`/`.ilean` to `coord_lead/W2/A9/.direct/`). All four modules' fresh `.olean`/`.ilean` files are ALSO synced into `Poincare4DModern/Accept/.direct/Poincare4DModern/Core/` so `coord_lead/tools/gate_oai.sh` and downstream lanes can import them directly.

| Module | File & SHA-256 | Lines | `.olean` Freshness & Size | Build Log / Axioms |
| :--- | :--- | ---: | :--- | :--- |
| **1A** | `Poincare4DModern/Core/OAI_A9_SeamAndTorusBridge4D.lean`<br>`99975a2d757bb5877bda82953bb2c3caa9d88eb243611b0a389b6d6` *(full: `99975a2d757bb5877bda82953bb73a5211cb2c3caa9d88eb243611b0a389b6d6`)* | 1,340 | **FRESH** (`4.7M`) in both `coord_lead/W2/A9/.direct/` and `Accept/.direct/` | Exit 0, 0 warnings, 0 `sorry`, 0 `instance` |
| **1B** | `Poincare4DModern/Core/OAI_A9_SeamGluing4D.lean`<br>`98d53b44d649cf7c572896a303ddfedecb566a6b47c87abe1c4d2a1b0b03bce6` | 2,653 | **FRESH** (`10M`) in both `coord_lead/W2/A9/.direct/` and `Accept/.direct/` | Exit 0, 0 warnings, 0 `sorry`, 0 `instance` |
| **2A** | `Poincare4DModern/Core/OAI_A9_IntrinsicStage4D.lean`<br>`5a221a1d0eab923cdde25cadcbbfe1736a9c69094c3d2ba9e6a5c7e7d346ad43` | 1,728 | **FRESH** (`5.1M`) in both `coord_lead/W2/A9/.direct/` and `Accept/.direct/` | `coord_lead/W2/A9/build_intrinsic_stage.log` (15s, exit 0, 0 warnings) |
| **2B** | `Poincare4DModern/Core/OAI_A9_IntrinsicStageGlue4D.lean`<br>`d136cddcfd1c257f64e36b292afeb044dfbaf786c1ad99256b0ed3a382565f7a` | 2,106 | **FRESH** (`6.1M`) in both `coord_lead/W2/A9/.direct/` and `Accept/.direct/` | `coord_lead/W2/A9/build_intrinsic_stage_glue.log` (49s, exit 0, 0 warnings) |

#### Exact `#print axioms` Output (`coord_lead/W2/A9/build_intrinsic_stage_glue.log`)
```
'Poincare4DModern.Core.pullback_by_oai_framedSurface_A9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.exists_intrinsic_oai_stage_embedding_A9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### Key Compiled Exported Declarations (with File:Line)
1. **`Poincare4DModern/Core/OAI_A9_SeamAndTorusBridge4D.lean`**:
   - `euc2ToComplex_A9` (`:48`), `oaiEuc4ToComplex_A9` (`:91`), `oaiComplexToEuc4_A9`, `unitCircleEquivBoundaryS1_A9` (`:129`), `euc2Refl1_A9` (`:140`, reflection `(x, y) ↦ (x, -y)`).
   - `turnBridge_A9` (`:510`), `oaiCircleBridge_A9` (`:694`), `oaiTorusBridge_A9` (`:826`, diffeomorphism `twoTorus ≃ BoundaryS1 × BoundaryS1` matching `diskInTorus` with `chordS1` puncture and matching both OAI torus axes with `(θ, -e₀)` / `(-e₀, φ)`).
   - `basisFramedTransportOAI_A9` & `basisFramedInvOAI_A9`: smooth collar transport from disjoint normal offsets of our attachments to OAI outlet axes (`ContDiffOn`, `InjOn`, bijective `fderiv`, `mem_torus`, `at_offset_A`, `at_offset_B`, `at_core`).
2. **`Poincare4DModern/Core/OAI_A9_SeamGluing4D.lean`**:
   - `outerRadialProf_A9` (`:36`), `outerRadialMap4D_A9` (`:138`).
   - **`exists_glued_4d_annulus_seam_A9`** (`:1542`): universal smooth 4D `S¹ × D²` annular seam gluing on ANY smooth 4-manifold `M` (no ambient Euclidean chart assumption) for arbitrary `0 ≤ r_lo < 1 < r_hi`, gluing `F_in` on `{r_lo ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1}` to `F_out` on `{1 ≤ ‖u‖ ≤ r_hi, ‖v‖ ≤ 1}` into a global `C^∞` embedding `F_glued` on an open neighborhood `W` of `{r_lo ≤ ‖u‖ ≤ r_hi, ‖v‖ ≤ 1}` matching `F_in` on `{r_lo ≤ ‖u‖ ≤ 1 - 2δ}` and `F_out` on `{1 + ε_hi ≤ ‖u‖ ≤ r_hi}`.
   - `exists_glued_4d_seam_A9` (`:1954`, `r_lo = 0` specialization).
   - **`exists_circle_diffeo_lift_A9`** (`:2025`): automatic orientation sign + `C^∞` lift `H : ℝ → ℝ` (`H' > 0`, `H(t+1) = H(t) ± 1`) for any `C^∞` diffeomorphism of `unitCircle`.
   - **`circleCollarIso_A9`** (`:2271`): smooth radial isotopy on `ℂ \ {0}` equal to `id` for `7/4 ≤ ‖z‖` and `‖z‖ * f (radialDirection z)` for `‖z‖ ≤ 5/4` (`ContDiffOn`, `InjOn`, bijective `fderiv`).
3. **`Poincare4DModern/Core/OAI_A9_IntrinsicStage4D.lean`**:
   - `oaiHandleSite_scaled_A9` (`:44`), `oaiHandleSites_scaled_A9` (`:95`, scaled sites at `punctureCenter g j` with radius `scale * punctureRadius g` for any `scale ∈ (0, 1/2]`), `oaiHandleSites_scaled_A9_equiv` (`:129`).
   - **`exists_oaiHandleSites_scaledReparam_A9`** (`:158`): global `SmoothEucDiffeo 2` fixing `{‖u‖ ≥ 7/8}` identically and mapping `c_j + (scale * r) • w ↦ c_j + r • w` affinely on the ENTIRE extended ball `‖w‖ ≤ 15/8` (`> 7/4`).
   - `circleCollarIsoRev_A9` (`:282`): inverted radial isotopy fixing `{0 < ‖z‖ ≤ 4/7}` and matching `f` on `{4/5 ≤ ‖z‖}`.
   - **`exists_oaiNormalBridge_A9`** (`:402`): `O(2)` smooth collar bridge rotating opaque `oaiEuc2Iso.symm` (on `{r ≥ 3/4}`) into `w ↦ (w.re, ±w.im)` (on `{r ≤ 1/2}`).
   - `R_torus_A9` (`:565`), `torusBridgeSigned_A9` (`:606`), `euc2Refl1_A9_punctureCenter` (`euc2Refl1_A9 (punctureCenter g j) = punctureCenter g j`).
   - **`exists_stage_seam_diffeo_A9`** (`:658`) & **`exists_stage_seam_glued_A9`** (`:1134`): automatic `C^∞` orientation lift + 4D annular seam gluing of `S.torusMap j` on `{1/2 ≤ ‖u‖ ≤ 1}` to `S.baseMap` on `{1 ≤ ‖u‖ ≤ 15/8}` for any `SmoothModelSurfaceStage4D b` on any smooth 4-manifold `M` (with optional `reflBase : Bool`).
4. **`Poincare4DModern/Core/OAI_A9_IntrinsicStageGlue4D.lean`**:
   - `localDiffeoAt_euc_contDiffAt_and_bij_A9` (`:39`), `contMDiffAt_euc4_of_complexTwoSpace_A9` (`:70`), `torusBridgeSigned_torusThickMap_regular_A9` (`:123`).
   - **`IntrinsicOAIStageEmbedding_A9`** (`:369`): packaged intrinsic `C^∞` local diffeomorphism `Ψ : C.ambientSurface × ℂ → M` on an open neighborhood `openDomain` of `C.zeroSection`, matching `S.baseMap` on `{7/8 ≤ ‖z‖}`, matching `S.torusMap j` away from the seam, globally injective on `C.zeroSection`, mapping `C.zeroSection` into `S.toThickened.thickening`, with explicit seam-collar distance bound (`v = 0 ∨ ‖θ - e₀‖² + ‖φ - e₀‖² ≤ 1/4`).
   - **`pullback_by_oai_framedSurface_A9`** (`:499`): universal chart-cancellation bridge pulling ANY `E : IntrinsicOAIStageEmbedding_A9` back along ANY OAI `FramedSurface` `r` with `r.sites = C` via `DiffeoOn.extends_to_partialHomeomorph` and `DiffeoOn.symm`, yielding an open neighborhood `W_r ⊇ r.image` in `complexTwoSpace` and a `C^∞` local diffeomorphism `Φ = E.Ψ ∘ e_r.symm : W_r → M` injective on `r.image` with exact germ cancellation:
     - `Φ ∘ r.attachingBoundary.chart =ᶠ[𝓝ˢ attachingCircle] E.Ψ ∘ C.thickenedBase`
     - `Φ ∘ (r.outgoingBoundary o).chart =ᶠ[𝓝ˢ attachingCircle] E.Ψ ∘ C.outletChart p_j f (r.twists p_j f)`.
   - **`exists_intrinsic_oai_stage_embedding_A9`** (`:726`): constructs an `IntrinsicOAIStageEmbedding_A9` for ANY `S : SmoothModelSurfaceStage4D b` on ANY smooth 4-manifold `M`, ANY `scale ∈ (0, 1/2]`, optional `reflBase`, outer circle diffeomorphism `G_outer` fixing `{‖z‖ ≤ 1/2}`, and smooth normal-fiber family `N_norm : ℝ → ℂ → Euc2` constant `= N_in` on `{r ≤ 1/2}`.

### 2.3. Frozen Files Integrity Check (All 5 Verified Intact)

| File | Current SHA-256 | Matches RULES §2 / Decision 9 |
| :--- | :--- | :--- |
| `Poincare4DModern/Outer/BKKPR20_ActiveEndToEndBridge5D.lean` | `b4fb7e00045a4703c761c50c736ead8a05bc4482e6e68d47004019de332e4498` | **YES** (`b4fb7e00045a4703…`) |
| `Poincare4DModern/Core/TwoScaleDETInterface4D.lean` | `20ad427b27293a898bc05ec333a6e6634c5a1cbad4661035d106d30c89e51533` | **YES** (`20ad427b27293a89…`) |
| `Poincare4DModern/Core/TwoScaleProp16Interface4D.lean` | `6d095d9cd33a939e11e4ae883b1181d93912ce4b98c59a5e076e3412c2cc5123` | **YES** (`6d095d9cd33a939e…`) |
| `Poincare4DModern/Final/MasterReduction.lean` | `d3df933bac64d736741765b16ab27488594f6736d10cd5112e9478897bd4786a` | **YES** (`d3df933bac64d736…`) |
| `Poincare4DModern/Final/MasterReductionV2.lean` | `00f298817838c8eb02a006c083a45c2fb6879679d103cb8c98178a6094d3c4cd` | **YES** (Decision 9) |

---

## 3. IN PROGRESS, NOT COMPILED

**None.** Every `.lean` file written by W2-A9 compiles cleanly with fresh `.olean` objects and zero `sorry`.

---

## 4. Statements Found False / Key Technical Obstructions Resolved

No formal statement in A9's scope was found false. Two crucial geometric/formalization subtleties were uncovered and resolved in compiled code:
1. **Opaque `oaiEuc2Iso` (`OAITowerWhitneyBridge4D.lean:18`)**: `oaiEuc2Iso : Euc2 ≃ₗᵢ[ℝ] ℂ` is defined via `stdOrthonormalBasis ℝ ℂ` (`Classical.choice`), so `oaiEuc2Iso.symm (toComplex a b)` is NOT definitionally `(a, b)`. **Resolved** by `exists_oaiNormalBridge_A9` (`OAI_A9_IntrinsicStage4D.lean:402`), which smoothly bridges `oaiEuc2Iso.symm` on `{r ≥ 3/4}` through `O(2)` isometries into `w ↦ (w.re, ±w.im)` on `{r ≤ 1/2}` (fixing `±torusBaseE0` identically on punctures and handles).
2. **Base-reflection invariance of `punctureCenter`**: `euc2Refl1_A9_punctureCenter` (`OAI_A9_IntrinsicStage4D.lean`) shows `euc2Refl1_A9 (punctureCenter g j) = punctureCenter g j` for all `g, j`, allowing `reflBase : Bool` to flip base orientation in `exists_intrinsic_oai_stage_embedding_A9` without moving a single puncture!

---

## 5. Believed But NOT Compiled (Exact Blueprint for Remaining Modules)

> **NOTE (Decision 18 honesty)**: None of the 5 items below have been written or compiled yet. They form the exact remaining path from compiled Module 2B (`OAI_A9_IntrinsicStageGlue4D.lean`) to `Poincare4DModern/Accept/A9b.lean`.

### 5.1. Module 2C — `Poincare4DModern/Core/OAI_A9_Stage2CollarGlue4D.lean` (NOT WRITTEN)
Goal: Given `G : SmoothModelHeight2Grope4D b`, Stage-1 embedding `E₁ : IntrinsicOAIStageEmbedding_A9 G.stage1 (1/8) ...` (with `N_in₁ w = R₁⁻¹ • (w.re, s_im_1 * w.im)`), and an outlet `(j, f)` of Stage 1 with `S₂ := match f with | .first => G.stage2A j | .second => G.stage2B j`, construct a Stage-2 embedding `E₂` over `C₂ := oaiHandleSites_scaled_A9 g₂ hg₂ (1/8) _ _` whose outer boundary germ matches `E₁.Ψ ∘ C₁.outletChart (p_j) f (twists)` IDENTICALLY near `attachingCircle`, with `E₂ '' (C₂.interior ×ˢ {0})` disjoint from `E₁ '' C₁.zeroSection` and pairwise disjoint across `(j, f)`.
- **Explicit triangular Stage-1-to-Stage-2 collar `H_collar (side ori s_im_1 : Bool) (R₁ R₂ : ℝ) : Euc4 → Euc4`** on `{3/4 ≤ ‖u‖ ≤ 1, ‖w‖ ≤ R₂}` into `modelPuncturedTorus4D`:
  - Pick `δ_top := min (R₁ / 4) (1 / 32)`, `a := 1 - 2 * δ_top ≥ 7/8`, `b := 1 - δ_top ≥ 15/16`, `φ(r) := Real.smoothTransition ((r - a) / (b - a))`, and strictly decreasing smooth ramp `τ(r)` with `τ(3/4) = 1`, `τ(r) = R₁⁻¹ * (1 - r)` for `r ≥ b`, `τ' < 0`, `τ(a) ≤ 3/4`.
  - Coordinates in `modelPuncturedTorus4D`:
    - `dir(u) = (if side && !ori then euc2Refl1_A9 else id) (oaiCircleBridge_A9 (u / ‖u‖))` (independent of `r`),
    - `cross(w₀) = rotAngle2D (s_φ * 2π * w₀) (-e₀)` with `s_φ = if !side && !ori then -1 else 1` (independent of `r`),
    - `v₁(w₁) = s_im * R₁⁻¹ * w₁` (independent of `r`),
    - `v₀(r, w₁) = s_side * τ(r) * (φ(r) + (1 - φ(r)) * √(1 - (R₁⁻¹ * w₁)²))` (`s_side = if side then -1 else 1`, strictly monotone in `r` for small `R₂`).
  - Matches `E₁.Ψ ∘ C₁.outletChart` identically for `r ≥ b` (`φ = 1`, `τ = R₁⁻¹ * (1 - r)`).
  - Matches `S₂.baseMap (Q_base (circleCollarIsoRev_A9 H_bridge u), N_adj w)` identically at `r = 3/4` (`φ = 0`, `τ = 1`), where `N_adj (w₀, w₁) := (s_φ * 16π * w₀, s_norm_im * 8 * arcsin(R₁⁻¹ * w₁))`.
  - If `s_φ = -1` (only when `side = false ∧ ori = false`), rotate `N_adj w` by `rotAngle2D (π * (1 - Real.smoothTransition (4 * (r - 1/2))))` inside `E₂_inner`'s `N_norm` on `1/2 ≤ r ≤ 3/4` so inside `r ≤ 1/2` and on all Stage-2 tori `N_in` ALWAYS has positive first coordinate `+16π * w₀`.
  - **5-line radial trick (`ρ_rad`)**: apply a smooth radial diffeomorphism `ρ_rad : [0, 1] → [0, 4/3]` fixing `[0, 1/2]` identically and mapping `3/4 ↦ 1` (`ρ_rad(r) = (4/3) * r` on `[5/8, 1]`). Since all `C₂` punctures lie inside `‖u‖ < 1/4 < 1/2`, `E₂_inner` (from `exists_intrinsic_oai_stage_embedding_A9` with `scale = 1/8`) is untouched on all punctures and glues cleanly at `‖u‖ = 3/4` to `S₁.torusMap j ∘ H_collar` via ONE call to `exists_glued_4d_annulus_seam_A9`!
  - **Disjointness**: on `3/4 < ‖u‖ < 1, w = 0`, `H_collar` has `v = (s_side * τ(‖u‖), 0)` (`v ≠ 0`) and one torus coordinate `= -e₀` (`‖-e₀ - e₀‖² = 4 > 1/4`), so it is automatically disjoint from `E₁.Ψ '' C₁.zeroSection` (by `E₁.zeroSection_torus_or_seam` + `E₁.zeroSection_base_sub` + `S₁.base_inter_torus`), from `S₂`, and A-vs-B (`v₀ > 0` vs `v₀ < 0`)!

### 5.2. Module 3 — `Poincare4DModern/Core/OAI_A9_StandardBodyTower4D.lean` (NOT WRITTEN)
Goal: Construct standard `.uncapped` OAI stages `(r₁, r₂)` in `complexTwoSpace` with arbitrary genera `(g₁, g₂)` and `r₁.surface.sites = oaiHandleSites_scaled_A9 g₁ hg₁ (1/8) _ _`, `(r₂ o).surface.sites = oaiHandleSites_scaled_A9 (g₂ o) _ (1/8) _ _`, plus pairwise-disjoint embedded framed Stage-2 outlet disks `outletDisk₂ o₁ o₂` (for A8's 14:27Z request #2).
- Build a single standard 1-site `.uncapped` stage `q_std : TowerStage .uncapped` with `q_std.surface.sites = HandleSites.singleton ⟨0, 1/4, _⟩` inside `ball 0 1 ×ˢ ball 0 1` together with two pairwise-disjoint embedded framed outlet disks `D_A, D_B` (either explicitly in `ℂ × ℝ ⊂ ℂ × ℂ` or by applying `exists_intrinsic_oai_stage_embedding_A9` to A3's compiled `exists_euclidean_height1_modelGrope_ball_two_A3` in `BKKPR15_16_A3_EuclideanHeight2Model4D.lean` + OAI `straighten_by_diffeomorphism`).
- Assemble `r₁` over `T₁ := oaiHandleSites_halfRadius g₁ hg₁` via OAI `TowerStage.FramedAttachments.exists_assembled_stage`: notice `T₁.assemble (fun _ => singleton ⟨0, 1/4, _⟩)` has sites `oaiHandleSite_scaled_A9 g₁ hg₁ (1/8) _ j` **definitionally**!
- Push forward `D_A, D_B` to pairwise-disjoint outlet disks `D₁ o` for every outlet `o` of `r₁`, squeeze assembled `r₂_std` in the normal direction (as in A8's `isDiffeomorphism_squeezeNormal_A8` — write an independent `_A9` copy so A9 remains upstream of A8), and push into `D₁ o`.

### 5.3. Module 4 — `Poincare4DModern/Core/OAI_A9_BodyStagesRealization4D.lean` (NOT WRITTEN)
Goal: Define `OAIBodyStagesRealization_A9` (preserving all fields announced in `INTERFACE_NOTES.md:1112-1194` verbatim + A8's 3 requested additive fields matching `OAIBodyStagesWithOutletDisks_A8`) and prove `exists_oai_body_stages_realization_A9`:
- Obtain `(r₁, r₂, outletDisk₂)` from Module 3, `E₁` from Module 2B (`OAI_A9_IntrinsicStageGlue4D`), `E₂ o` from Module 2C.
- Apply `pullback_by_oai_framedSurface_A9` (ALREADY COMPILED!) to `(E₁, r₁.surface)` and `(E₂ o, (r₂ o).surface)` → `(W₁, Φ₁)` and `(W₂ o, Φ₂ o)` with exact germ equality `Φ₁ =ᶠ[𝓝ˢ (r₁.outletCircle o).support] Φ₂ o`.
- Paste `Φ₁` and `Φ₂ o` on an open neighborhood of the compact set `K_ext := bodyTower.support ∪ T_in`, prove `InjOn Φ_raw K_ext`, upgrade via `exists_open_diffeo_of_compact_injOn` to `(W, Φ, Φ_inv)`, intersect with `Φ ⁻¹' U_body`, and populate all fields.

### 5.4. Module 5 & Acceptance — `OAI_A9_BodyStages_NonVacuity4D.lean` + `Poincare4DModern/Accept/A9b.lean` (NOT WRITTEN)
- Instantiate `exists_oai_body_stages_realization_A9` directly on A3's ALREADY-COMPILED `euclideanHeight2ModelGrope_A3_height2 : SmoothModelHeight2Grope4D genusOneBaseBoundaryA3` (`Poincare4DModern/Core/BKKPR15_16_A3_Height2Model4D.lean`) with `U_body := Set.univ` to produce `oaiBodyStagesRealization_A9_nonvacuous` (Decision 8).
- Export `Poincare4DModern.Accept.a9b_closed` and `Poincare4DModern.Accept.a9b_nonvacuous` with `#print axioms` in `Poincare4DModern/Accept/A9b.lean`, and verify with `coord_lead/tools/gate_oai.sh`.

---

## 6. Single Next Step on Resume

Write and compile **`Poincare4DModern/Core/OAI_A9_Stage2CollarGlue4D.lean`** (importing `Poincare4DModern.Core.OAI_A9_IntrinsicStageGlue4D`): implement the explicit triangular Stage-1-to-Stage-2 collar `H_collar` and radial reparametrization `ρ_rad` described in Section 5.1, glue it to `exists_intrinsic_oai_stage_embedding_A9` via `exists_glued_4d_annulus_seam_A9`, and compile with `zsh coord_lead/W2/A9/build_a9b.sh Poincare4DModern/Core/OAI_A9_Stage2CollarGlue4D.lean` (checking `ps -axo comm | grep -c -E '/lean$'` first).
