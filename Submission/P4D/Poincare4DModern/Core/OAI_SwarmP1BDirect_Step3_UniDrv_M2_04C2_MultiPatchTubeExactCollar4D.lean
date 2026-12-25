import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_M2_04C1_DisjointH4PatchNecks4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C1_UnembedAndPatchNecks4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Step 1 Piece 2 Engine 3 (`M2_04C2`):
# Multi-Patch Countable Height-4 Tubing + Outer-Annulus Glue + Zero-Expansion Exact OAI Collar
(`OAI_SwarmP1BDirect_Step3_UniDrv_M2_04C2_MultiPatchTubeExactCollar4D`)

Provides the master planar-patch multi-cap height-4 tubing + exact-collar restoration theorem
**`p1bStep3_uniDrv_multiPatch_tube_h4_exactCollar`**:

Given ANY locally finite family of embedded planar patches `(F_patch h, T_ext3 h, D_ext h)` with
clean rooms `(O_F h, U_A1 h, V_ext h ⊆ W_h h)` and ANY locally finite, pairwise framing-disjoint,
embedded cap family `C_B3 β : SmoothCap4D ((b_orig β).subDisc 0 (η β))` matching
`(C_orig β).subCap 0 (η β)` on an outer annulus `{r_in β ≤ ‖u‖}` and intersecting `F_patch h`
transversely strictly inside `{‖u‖ < r_in β}`:
1. Restricts each `C_B3 β` to the inner disc `{‖u‖ ≤ r_gl β}` (`r_gl β := (r_in β + 1) / 2`) via
   compiled `FPlus_06C1.fplus_smoothCap_restrict_inner_disc`;
2. Prepares per-cap transverse hits (`step1_cap_prepare_base_hits`), constructs per-patch matched
   necks + **pairwise carrier-disjoint** height-4 target gropes via compiled
   `M2_04C1.p1bStep3_uniDrv_patch_disjointCarrier_h4_necks_and_gropes` (excluding `Z_forb ∪ Z_outerAnn`),
   applies multi-scale normal thinning (`step1_cap_multiScale_clear_core`), and tubes each inner cap
   to height-4 `G_in β : SmoothModelGrope4D (b_in β) 4` via `step1_l17_5_singleCap_tube_grope`;
3. Re-attaches the outer annulus `{r_gl β ≤ ‖u‖ ≤ 1}` of `(C_orig β).subCap 0 (η β)` inside
   pairwise-disjoint open seam neighborhoods `V_seam_out β` via compiled
   `M2_04A.p1bStep3_uniDrv_grope_attach_outerAnnulus_rampNormal`;
4. Restores exact `=ᶠ[𝓝ˢ attachingCircle]` OAI outer collars matching `(C_orig β).disc.extMap` with
   **ZERO geometric expansion** via compiled `M2_04B.p1bStep3_uniDrv_grope_restore_exactCollar_subDisc`;
5. Outputs globally **pairwise full-carrier-disjoint**, locally finite height-4 gropes `G_ex β`
   avoiding `Z_forb ∪ ⋃ h, range (F_patch h).core` away from `range (b_ex β).map`, ready for
   instant isolated Stage-(3,4) open room extraction via
   `M2_04C1.p1bStep3_uniDrv_isolated_rooms_of_disjointCarriers_h4`!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Topology Real BigOperators

section MultiPatchTubeExactCollar

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Flat data bundle for inner-disc restriction of a single embedded cap `C_B3 β`. -/
private structure M2InnerCapData {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (r₀ : ℝ) where
  b_in : FramedDiskBoundary M K
  C_in : SmoothCap4D b_in
  hb_in : ∀ p : attachingRegion, b_in.map p = C.disc.extMap (affDisc4D 0 r₀ (handleToEuc4 p.1))
  hext : ∀ z : Euc4, C_in.disc.extMap z = C.disc.extMap (affDisc4D 0 r₀ z)
  hfr : ∀ p : StandardHandle, C_in.disc.framing p = C.disc.extMap (affDisc4D 0 r₀ (handleToEuc4 p))
  hinj : Function.Injective C_in.disc.framing
  hrng : Set.range C_in.disc.framing = C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r₀}
  hopen : C_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
    C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ < r₀}

/-- Flat data bundle for per-cap prepared hit neighborhoods on `C_in β`. -/
private structure M2CapPrepData {K : Set M} {b : FramedDiskBoundary M K}
    (C_in : SmoothCap4D b) (Z_core : Set M) {m : ℕ}
    (x_s : Fin m → ClosedD2) (O_hit : Fin m → Set M) where
  r_0 : Fin m → ℝ
  C_th : SmoothCap4D b
  hr0_pos : ∀ k, 0 < r_0 k
  hr0_in : ∀ k, ‖(x_s k : Euc2)‖ + 6 * r_0 k < 1
  hr0_disj : Pairwise fun k₁ k₂ => 6 * r_0 k₁ + 6 * r_0 k₂ < ‖(x_s k₁ : Euc2) - (x_s k₂ : Euc2)‖
  hcore : ∀ u : ClosedD2, C_th.disc.core u = C_in.disc.core u
  hrng : Set.range C_th.disc.framing ⊆ Set.range C_in.disc.framing
  hopen : C_th.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
    C_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
  hinj : Set.InjOn C_th.disc.framing Set.univ
  hO : ∀ k, C_th.disc.extMap '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - (x_s k : Euc2)‖ ≤ 6 * r_0 k ∧
    ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ O_hit k
  hfar : Disjoint (C_th.disc.framing '' {p : StandardHandle | ∀ k : Fin m, r_0 k ≤ ‖(p.1 : Euc2) - (x_s k : Euc2)‖}) Z_core

/-- Flat data bundle for per-cap 3-zone normal-scaled cap `C_sc β`. -/
private structure M2CapScaledData {K : Set M} {b : FramedDiskBoundary M K}
    (C_th : SmoothCap4D b) (Z_core : Set M) {m : ℕ}
    (x_s : Fin m → ClosedD2) (r_0 r_k ρ_k : Fin m → ℝ) where
  C_sc : SmoothCap4D b
  hrng : Set.range C_sc.disc.framing ⊆ Set.range C_th.disc.framing
  hopen : C_sc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
    C_th.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
  hinj : Set.InjOn C_sc.disc.framing Set.univ
  hnear : ∀ k (u v : Euc2), ‖u - (x_s k : Euc2)‖ ≤ (257 / 256 : ℝ) * r_k k →
    C_sc.disc.extMap (euc2ProdToEuc4 (u, v)) = C_th.disc.extMap (euc2ProdToEuc4 (u, ρ_k k • v))
  hpt : ∀ (u v : Euc2), ∃ w : Euc2, ‖w‖ ≤ ‖v‖ ∧
    (∀ k : Fin m, ‖u - (x_s k : Euc2)‖ ≤ r_0 k → ‖w‖ ≤ ρ_k k * ‖v‖) ∧
    C_sc.disc.extMap (euc2ProdToEuc4 (u, v)) = C_th.disc.extMap (euc2ProdToEuc4 (u, w))
  hclear : Disjoint (C_sc.disc.framing '' {p : StandardHandle |
    ∀ k : Fin m, r_k k ≤ ‖(p.1 : Euc2) - (x_s k : Euc2)‖}) Z_core

/-- Flat data bundle for per-patch closed-safe pairwise-disjoint open seam neighborhoods. -/
private structure M2PatchSeamNbhds {m : ℕ} (Seam U_s : Fin m → Set M) where
  V_s : Fin m → Set M
  hopen : ∀ j, IsOpen (V_s j)
  hsub_seam : ∀ j, Seam j ⊆ V_s j
  hclosure_sub : ∀ j, closure (V_s j) ⊆ U_s j
  hpw : Pairwise fun j₁ j₂ => Disjoint (V_s j₁) (V_s j₂)

/-- Helper: exact normal-scaled `extMap` formula for `subCap (α := 0)`. -/
private lemma m2_04c2_subCap_zero_extMap {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {η : ℝ} (hη0 : 0 < η) (hη32 : η ≤ 1 / 32) (z : Euc4) :
    (C.subCap (α := 0) (by norm_num) hη0 hη32).disc.extMap z =
      C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, η • (euc4ToEuc2Prod z).2)) := by
  change C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
    WithLp.toLp 2 ![η * (euc4ToEuc2Prod z).2 0, Real.sin 0 + η * (euc4ToEuc2Prod z).2 1])) = _
  congr 1; rw [Real.sin_zero, zero_add]
  apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
  ext i; fin_cases i <;> simp

set_option maxHeartbeats 2400000 in
/-- **Master Multi-Patch Height-4 Tubing + Zero-Expansion Exact OAI Collar Theorem
(`p1bStep3_uniDrv_multiPatch_tube_h4_exactCollar`)**:
Tubes a locally finite, pairwise framing-disjoint family of embedded caps `C_B3 β` across a
locally finite family of embedded planar patches `(F_patch h, T_ext3 h, D_ext h)` into globally
**pairwise full-carrier-disjoint**, locally finite height-4 gropes `G_ex β` with exact
`=ᶠ[𝓝ˢ attachingCircle]` OAI outer collars matching `(C_orig β).disc.extMap`! -/
theorem p1bStep3_uniDrv_multiPatch_tube_h4_exactCollar_avoidSurf
    (orient : SmoothOrientation4D M)
    {K : Set M} (hK_cl : IsClosed K) {H B : Type}
    -- Planar patches & height-3 exterior duals:
    {b_F : H → FramedDiskBoundary M K} (F_patch : ∀ h, CInfFramedDisc (b_F h))
    (hF_inj : ∀ h, Function.Injective (F_patch h).framing)
    (hF_bij : ∀ h (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((F_patch h).extMap (handleToEuc4 p)) ∘ (F_patch h).extMap) (handleToEuc4 p)))
    {b_ext : H → FramedDiskBoundary M K}
    (T_ext3 : ∀ h, SmoothModelGrope4D (b_ext h) 3)
    (D_ext : ∀ h, SmoothCap4D (b_ext h))
    (hT3_inter_D : ∀ h, SmoothModelGrope4D.bodyCarrier (T_ext3 h) ∩ Set.range (D_ext h).disc.framing = Set.range (b_ext h).map)
    (hT3_open_disj_D : ∀ h, Disjoint (SmoothModelGrope4D.openCapsCarrier (T_ext3 h)) (Set.range (D_ext h).disc.framing))
    (hD_inj : ∀ h, Set.InjOn (D_ext h).disc.framing Set.univ)
    (u₀ : H → Euc2) (hu₀_open : ∀ h, u₀ h ∈ OpenD2)
    (hHit₀ : ∀ h, (D_ext h).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
      (F_patch h).extMap (euc2ProdToEuc4 (u₀ h, 0)))
    (hUniq₀ : ∀ h (x : ClosedD2), (D_ext h).disc.core x ∈ Set.range (F_patch h).core →
      x = ⟨0, mem_closedBall_self zero_le_one⟩)
    (hTr₀ : ∀ h, IsManifoldTransverseAt 4 (discCoreMap4D (D_ext h).disc)
      (fun u : Euc2 => (F_patch h).extMap (euc2ProdToEuc4 (u, 0))) 0 (u₀ h))
    -- Clean open rooms per patch:
    (W_h U_A1 V_ext O_F : H → Set M)
    (hWh_K : ∀ h, Disjoint (W_h h) K)
    (hWh_lf : LocallyFinite W_h)
    (hUA1_open : ∀ h, IsOpen (U_A1 h)) (hUA1_sub_W : ∀ h, U_A1 h ⊆ W_h h)
    (hT3_sub_UA1 : ∀ h, (T_ext3 h).carrier ⊆ U_A1 h)
    (hVext_open : ∀ h, IsOpen (V_ext h)) (hVext_sub_W : ∀ h, V_ext h ⊆ W_h h)
    (hD_sub_Vext : ∀ h, Set.range (D_ext h).disc.framing ⊆ V_ext h)
    (hOF_open : ∀ h, IsOpen (O_F h))
    (hF_sub_OF : ∀ h, Set.range (F_patch h).framing ⊆ O_F h)
    (hOF_sub_W : ∀ h, O_F h ⊆ W_h h)
    (hOF_pw : Pairwise fun h₁ h₂ : H => Disjoint (O_F h₁) (O_F h₂))
    (hOF_lf : LocallyFinite O_F)
    (hUA1_disj_OF : ∀ h₁ h₂ : H, Disjoint (U_A1 h₁) (O_F h₂))
    (hVU_pw : Pairwise fun h₁ h₂ : H => Disjoint (V_ext h₁ ∪ U_A1 h₁) (V_ext h₂ ∪ U_A1 h₂))
    (hD_disj_otherF : ∀ h₁ h₂ : H, h₁ ≠ h₂ →
      Disjoint (Set.range (D_ext h₁).disc.framing) (Set.range (F_patch h₂).framing))
    -- Closed forbidden set:
    (Z_forb : Set M) (hZforb_cl : IsClosed Z_forb)
    (hZforb_disj_core : ∀ h, Disjoint Z_forb (Set.range (F_patch h).core))
    (hZforb_disj_UA1 : ∀ h, Disjoint Z_forb (U_A1 h))
    (hZforb_disj_Dext : ∀ h, Disjoint Z_forb (Set.range (D_ext h).disc.framing))
    -- Embedded pairwise-disjoint cap family with exact outer annulus:
    {b_orig : B → FramedDiskBoundary M K} (C_orig : ∀ β, SmoothCap4D (b_orig β))
    (η : B → ℝ) (hη0 : ∀ β, 0 < η β) (hη32 : ∀ β, η β ≤ 1 / 32)
    (C_B3 : ∀ β, SmoothCap4D ((b_orig β).subDisc (α := 0) (by norm_num) (hη0 β) (hη32 β)))
    (r_in : B → ℝ) (hrin_lo : ∀ β, 1 / 2 ≤ r_in β) (hrin_lt : ∀ β, r_in β < 1)
    (hCB_outer : ∀ β (p : StandardHandle), r_in β ≤ ‖(p.1 : Euc2)‖ →
      (C_B3 β).disc.framing p = (C_orig β).disc.extMap (euc2ProdToEuc4 (p.1.1, η β • p.2.1)))
    (hCB_inj : ∀ β, Function.Injective (C_B3 β).disc.framing)
    (hCB_pw : Pairwise fun β₁ β₂ : B =>
      Disjoint (Set.range (C_B3 β₁).disc.framing) (Set.range (C_B3 β₂).disc.framing))
    (hCB_lf : LocallyFinite fun β : B => Set.range (C_B3 β).disc.framing)
    (V_cap : B → Set M) (hVcap_open : ∀ β, IsOpen (V_cap β))
    (hVcap_sub : ∀ β, Set.range (C_B3 β).disc.framing ⊆ V_cap β)
    (hVcap_lf : LocallyFinite V_cap)
    (hCB_col_disj_core : ∀ β h,
      Disjoint ((C_B3 β).disc.framing '' {p : StandardHandle | r_in β ≤ ‖(p.1 : Euc2)‖})
        (Set.range (F_patch h).core))
    (hCB_open_disj_forb : ∀ β,
      Disjoint ((C_B3 β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z_forb)
    (hCB_disj_UA1 : ∀ β h, Disjoint (Set.range (C_B3 β).disc.framing) (U_A1 h))
    (hCB_disj_Dext : ∀ β h, Disjoint (Set.range (C_B3 β).disc.framing) (Set.range (D_ext h).disc.framing))
    (hCB_hits_open : ∀ β h (x : ClosedD2), (C_B3 β).disc.core x ∈ Set.range (F_patch h).core →
      ∃ u ∈ OpenD2, (F_patch h).extMap (euc2ProdToEuc4 (u, 0)) = (C_B3 β).disc.core x)
    (hCB_tr : ∀ β h (x : ClosedD2) (u : Euc2), u ∈ OpenD2 →
      IsManifoldTransverseAt 4 (discCoreMap4D (C_B3 β).disc)
        (fun w : Euc2 => (F_patch h).extMap (euc2ProdToEuc4 (w, 0))) x.1 u)
    (hCB_finHits : ∀ h, {p : B × ClosedD2 | (C_B3 p.1).disc.core p.2 ∈ Set.range (F_patch h).core}.Finite)
    (hCB_finH : ∀ β, {h : H | (Set.range (C_B3 β).disc.framing ∩ O_F h).Nonempty}.Finite)
    (hCB_finB : ∀ h, {β : B | (Set.range (C_B3 β).disc.framing ∩ O_F h).Nonempty}.Finite)
    -- Closed surface/base set intersecting patches/caps ONLY inside `⋃ h, range (F_patch h).core`:
    (Z_surf : Set M) (hZsurf_cl : IsClosed Z_surf)
    (hZsurf_OF_open : ∀ h,
      O_F h ∩ ((F_patch h).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∩ Z_surf ⊆
        Set.range (F_patch h).core)
    (hZsurf_UA1 : ∀ h, Disjoint (U_A1 h) Z_surf)
    (hZsurf_Vext : ∀ h, V_ext h ∩ Z_surf ⊆ Set.range (F_patch h).core)
    (hZsurf_CB_open : ∀ β,
      ((C_B3 β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∩ Z_surf ⊆
        ⋃ h : H, Set.range (F_patch h).core) :
    ∃ (b_ex : B → FramedDiskBoundary M K) (G_ex : ∀ β, SmoothModelGrope4D (b_ex β) 4),
      (∀ β, ((G_ex β).stage.baseMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        ((C_orig β).disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      (∀ β, Set.range (b_ex β).map ⊆ Set.range ((b_orig β).subDisc (α := 0) (by norm_num) (hη0 β) (hη32 β)).map) ∧
      (Pairwise fun β₁ β₂ : B => Disjoint (G_ex β₁).carrier (G_ex β₂).carrier) ∧
      (∀ β₁ β₂ : B, Disjoint (G_ex β₁).openCapsCarrier (G_ex β₂).bodyCarrier) ∧
      (∀ β, (G_ex β).carrier ⊆
        V_cap β ∪ ⋃ (h : H) (_ : (Set.range (C_B3 β).disc.framing ∩ O_F h).Nonempty), W_h h) ∧
      LocallyFinite (fun β : B => (G_ex β).carrier) ∧
      (∀ β, Disjoint ((G_ex β).carrier \ Set.range (b_ex β).map)
        (Z_forb ∪ Z_surf ∪ ⋃ h : H, Set.range (F_patch h).core)) := by
  classical
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace StandardHandle := inferInstance
  let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  have hCore_sub_OF (h : H) : Set.range (F_patch h).core ⊆ O_F h :=
    (F_patch h).range_core_subset.trans (hF_sub_OF h)
  -- Step 0: Restrict each `C_B3 β` to `{‖u‖ ≤ r_gl β}` where `r_gl β = (r_in β + 1) / 2`!
  let r_gl (β : B) : ℝ := (r_in β + 1) / 2
  have hrgl_gt_in (β : B) : r_in β < r_gl β := by dsimp [r_gl]; linarith [hrin_lt β]
  have hrgl_lo (β : B) : (1 / 2 : ℝ) ≤ r_gl β := by dsimp [r_gl]; linarith [hrin_lo β, hrin_lt β]
  have hrgl_pos (β : B) : 0 < r_gl β := by linarith [hrgl_lo β]
  have hrgl_lt (β : B) : r_gl β < 1 := by dsimp [r_gl]; linarith [hrin_lt β]
  have hIn_ex : ∀ β : B, Nonempty (M2InnerCapData (C_B3 β) (r_gl β)) := fun β => by
    obtain ⟨b_in, C_in, h1, h2, h3, h4, h5, h6⟩ :=
      fplus_smoothCap_restrict_inner_disc (C_B3 β) (hCB_inj β) (hrgl_pos β) (hrgl_lt β)
    exact ⟨{ b_in := b_in, C_in := C_in, hb_in := h1, hext := h2, hfr := h3,
             hinj := h4, hrng := h5, hopen := h6 }⟩
  obtain ⟨InB⟩ : Nonempty (∀ β : B, M2InnerCapData (C_B3 β) (r_gl β)) :=
    ⟨fun β => Classical.choice (hIn_ex β)⟩
  let C_in (β : B) := (InB β).C_in
  let b_in (β : B) := (InB β).b_in
  have hCin_sub_B3 (β : B) : Set.range (C_in β).disc.framing ⊆ Set.range (C_B3 β).disc.framing := by
    rw [(InB β).hrng]; exact image_subset_range _ _
  have hCin_open_sub_B3 (β : B) :
      (C_in β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (C_B3 β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rw [(InB β).hopen]; rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, mem_ball_zero_iff.mpr (lt_trans hp (hrgl_lt β)), rfl⟩
  have hCin_core (β : B) (x : ClosedD2) :
      (C_in β).disc.core x = (C_B3 β).disc.core ⟨r_gl β • x.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrgl_pos β)]
        exact (mul_le_mul (hrgl_lt β).le (mem_closedBall_zero_iff.mp x.2) (norm_nonneg x.1) zero_le_one).trans (by norm_num))⟩ := by
    let x' : ClosedD2 := ⟨r_gl β • x.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrgl_pos β)]
      exact (mul_le_mul (hrgl_lt β).le (mem_closedBall_zero_iff.mp x.2) (norm_nonneg x.1) zero_le_one).trans (by norm_num))⟩
    change (C_in β).disc.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) =
      (C_B3 β).disc.framing (x', ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [(InB β).hfr, ← (C_B3 β).disc.extMap_eq]
    congr 1; simp [affDisc4D, handleToEuc4, x']
  -- Global closed sets:
  let Z_core : Set M := ⋃ h : H, Set.range (F_patch h).core
  have hZcore_cl : IsClosed Z_core :=
    (hOF_lf.subset hCore_sub_OF).isClosed_iUnion fun h => (isCompact_range (F_patch h).core.continuous).isClosed
  let Ann (β : B) : Set M := (C_B3 β).disc.framing '' {p : StandardHandle | r_gl β ≤ ‖(p.1 : Euc2)‖}
  have hAnn_cpt (β : B) : IsCompact (Ann β) :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact).image
      (C_B3 β).disc.framing.continuous
  let Z_outerAnn : Set M := ⋃ β : B, Ann β
  have hZouter_cl : IsClosed Z_outerAnn :=
    (hCB_lf.subset fun β => image_subset_range _ _).isClosed_iUnion fun β => (hAnn_cpt β).isClosed
  let Z_forb' : Set M := Z_forb ∪ Z_outerAnn
  have hZforb'_cl : IsClosed Z_forb' := hZforb_cl.union hZouter_cl
  have hZforb'_disj_core (h : H) : Disjoint Z_forb' (Set.range (F_patch h).core) :=
    (hZforb_disj_core h).union_left (disjoint_iUnion_left.mpr fun β =>
      (hCB_col_disj_core β h).mono_left (image_mono fun p (hp : r_gl β ≤ ‖(p.1 : Euc2)‖) =>
        (hrgl_gt_in β).le.trans hp))
  have hZforb'_disj_UA1 (h : H) : Disjoint Z_forb' (U_A1 h) :=
    (hZforb_disj_UA1 h).union_left (disjoint_iUnion_left.mpr fun β =>
      (hCB_disj_UA1 β h).mono_left (image_subset_range _ _))
  have hZforb'_disj_Dext (h : H) : Disjoint Z_forb' (Set.range (D_ext h).disc.framing) :=
    (hZforb_disj_Dext h).union_left (disjoint_iUnion_left.mpr fun β =>
      (hCB_disj_Dext β h).mono_left (image_subset_range _ _))
  let Z_allC : Set M := ⋃ β : B, Set.range (C_B3 β).disc.framing
  have hZallC_cl : IsClosed Z_allC :=
    hCB_lf.isClosed_iUnion fun β => (isCompact_range (C_B3 β).disc.framing.continuous).isClosed
  let Z_otherF (h : H) : Set M := ⋃ h' : H, if h' = h then ∅ else Set.range (F_patch h').framing
  have hZotherF_cl (h : H) : IsClosed (Z_otherF h) :=
    (hOF_lf.subset fun h' => by split_ifs; exact empty_subset _; exact hF_sub_OF h').isClosed_iUnion
      fun h' => by split_ifs; exact isClosed_empty; exact (isCompact_range (F_patch h').framing.continuous).isClosed
  have hbin_disj_core (β : B) (h : H) : Disjoint (Set.range (b_in β).map) (Set.range (F_patch h).core) := by
    refine (hCB_col_disj_core β h).mono_left ?_
    rintro _ ⟨pa, rfl⟩
    let q : StandardHandle := (⟨r_gl β • pa.1.1.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrgl_pos β), mem_sphere_zero_iff_norm.mp pa.2, mul_one]
      exact (hrgl_lt β).le)⟩, pa.1.2)
    refine ⟨q, ?_, ?_⟩
    · change r_in β ≤ ‖r_gl β • pa.1.1.1‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrgl_pos β), mem_sphere_zero_iff_norm.mp pa.2, mul_one]
      exact (hrgl_gt_in β).le
    · rw [(InB β).hb_in pa, ← (C_B3 β).disc.extMap_eq q]; congr 1; simp [affDisc4D, handleToEuc4, q]
  -- Step 1: Enumerate all finite hits of each `C_in β` on `Z_core`, and prepare `PrepB β`!
  have hCin_injHits (β₁ β₂ : B) (x₁ x₂ : ClosedD2)
      (hEq : (C_in β₁).disc.core x₁ = (C_in β₂).disc.core x₂) : β₁ = β₂ ∧ x₁ = x₂ := by
    have hβ : β₁ = β₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (hCB_pw hne)
        (hCin_sub_B3 β₁ ((C_in β₁).disc.range_core_subset ⟨x₁, rfl⟩))
        (hEq ▸ hCin_sub_B3 β₂ ((C_in β₂).disc.range_core_subset ⟨x₂, rfl⟩))
    subst hβ
    exact ⟨rfl, congrArg Prod.fst ((InB β₁).hinj hEq)⟩
  have hHitPts_fin (β : B) : {x : ClosedD2 | (C_in β).disc.core x ∈ Z_core}.Finite := by
    have hSub : {x : ClosedD2 | (C_in β).disc.core x ∈ Z_core} ⊆
        ⋃ h ∈ {h : H | (Set.range (C_B3 β).disc.framing ∩ O_F h).Nonempty},
          {x : ClosedD2 | (C_in β).disc.core x ∈ Set.range (F_patch h).core} := by
      intro x hx
      rcases mem_iUnion.mp hx with ⟨h, hh⟩
      exact mem_iUnion₂.mpr ⟨h, ⟨_, hCin_sub_B3 β ((C_in β).disc.range_core_subset ⟨x, rfl⟩), hCore_sub_OF h hh⟩, hh⟩
    refine ((hCB_finH β).biUnion fun h _ => ?_).subset hSub
    let φ : ClosedD2 → B × ClosedD2 := fun x =>
      (β, ⟨r_gl β • x.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrgl_pos β)]
        exact (mul_le_mul (hrgl_lt β).le (mem_closedBall_zero_iff.mp x.2) (norm_nonneg x.1) zero_le_one).trans (by norm_num))⟩)
    have hφ_inj : Function.Injective φ := fun x₁ x₂ hEq => by
      have h1 : r_gl β • x₁.1 = r_gl β • x₂.1 := congrArg (fun p : B × ClosedD2 => (p.2 : Euc2)) hEq
      exact Subtype.ext (smul_right_injective Euc2 (hrgl_pos β).ne' h1)
    exact (hCB_finHits h).preimage hφ_inj.injOn |>.subset fun x hx => by
      change (C_B3 β).disc.core _ ∈ Set.range (F_patch h).core
      rwa [← hCin_core β x]
  let m_β (β : B) : ℕ := (hHitPts_fin β).toFinset.card
  obtain ⟨eX⟩ : Nonempty (∀ β : B, Fin (m_β β) ≃ {x : ClosedD2 // x ∈ (hHitPts_fin β).toFinset}) :=
    ⟨fun β => (Fintype.equivFinOfCardEq (Fintype.card_coe (hHitPts_fin β).toFinset)).symm⟩
  let x_cap (β : B) (k : Fin (m_β β)) : ClosedD2 := (eX β k).1
  have hxcap_inj (β : B) : Function.Injective (x_cap β) := fun k₁ k₂ h => (eX β).injective (Subtype.ext h)
  let h_cap (β : B) (k : Fin (m_β β)) : H :=
    Classical.choose (mem_iUnion.mp ((hHitPts_fin β).mem_toFinset.mp (eX β k).2))
  have hhcap (β : B) (k : Fin (m_β β)) : (C_in β).disc.core (x_cap β k) ∈ Set.range (F_patch (h_cap β k)).core :=
    Classical.choose_spec (mem_iUnion.mp ((hHitPts_fin β).mem_toFinset.mp (eX β k).2))
  have hhcap_uniq (β : B) (k : Fin (m_β β)) (h : H)
      (hh : (C_in β).disc.core (x_cap β k) ∈ Set.range (F_patch h).core) : h_cap β k = h := by
    by_contra hne
    exact Set.disjoint_left.mp (hOF_pw hne) (hCore_sub_OF _ (hhcap β k)) (hCore_sub_OF h hh)
  have hxcap_open (β : B) (k : Fin (m_β β)) : ‖(x_cap β k : Euc2)‖ < 1 := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp (x_cap β k).2) fun h1 => ?_
    let q : attachingRegion := ⟨(x_cap β k, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    exact Set.disjoint_left.mp (hbin_disj_core β (h_cap β k))
      ⟨q, ((C_in β).disc.agrees_boundary q).symm⟩ (hhcap β k)
  have hPrepB_ex : ∀ β : B, Nonempty (M2CapPrepData (C_in β) Z_core (x_cap β) (fun k => O_F (h_cap β k))) := fun β => by
    obtain ⟨r_0, C_th, h1, h2, h3, h4, h5, h6, h7g, -, h8, h9⟩ :=
      step1_cap_prepare_base_hits (C_in β) Z_core hZcore_cl
        (disjoint_iUnion_right.mpr fun h => hbin_disj_core β h)
        (x_cap β) (hxcap_inj β)
        (fun u hu => by
          have hm := (hHitPts_fin β).mem_toFinset.mpr hu
          exact ⟨(eX β).symm ⟨u, hm⟩, (congrArg Subtype.val ((eX β).apply_symm_apply ⟨u, hm⟩)).symm⟩)
        (fun k => O_F (h_cap β k)) (fun k => hOF_open _)
        (fun k => hCore_sub_OF _ (hhcap β k)) (hxcap_open β)
    exact ⟨{ r_0 := r_0, C_th := C_th, hr0_pos := h1, hr0_in := h2, hr0_disj := h3,
             hcore := h4, hrng := h5, hopen := h6, hinj := h7g (InB β).hinj.injOn, hO := h8, hfar := h9 }⟩
  obtain ⟨PrepB⟩ : Nonempty (∀ β : B, M2CapPrepData (C_in β) Z_core (x_cap β) (fun k => O_F (h_cap β k))) :=
    ⟨fun β => Classical.choice (hPrepB_ex β)⟩
  have hCth_tr (β : B) (h : H) (x : ClosedD2) (u : Euc2) (hu : u ∈ OpenD2) :
      IsManifoldTransverseAt 4 (discCoreMap4D (PrepB β).C_th.disc)
        (fun w : Euc2 => (F_patch h).extMap (euc2ProdToEuc4 (w, 0))) x.1 u := by
    intro hEq
    have hCoreEq : (C_in β).disc.core x = (F_patch h).extMap (euc2ProdToEuc4 (u, 0)) := by
      rw [← (PrepB β).hcore x]
      exact ((PrepB β).C_th.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm.trans hEq
    have hxlt : ‖(x : Euc2)‖ < 1 := by
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.2) fun h1 => ?_
      let q : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
      have hcoreM : (F_patch h).extMap (euc2ProdToEuc4 (u, 0)) ∈ Set.range (F_patch h).core :=
        ⟨⟨u, Metric.ball_subset_closedBall hu⟩, ((F_patch h).extMap_eq _).symm⟩
      exact Set.disjoint_left.mp (hbin_disj_core β h)
        ⟨q, ((C_in β).disc.agrees_boundary q).symm.trans hCoreEq⟩ hcoreM
    have hEv : discCoreMap4D (PrepB β).C_th.disc =ᶠ[𝓝 x.1]
        (fun w : Euc2 => discCoreMap4D (C_B3 β).disc (r_gl β • w)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hxlt)] with w hw
      let wD : ClosedD2 := ⟨w, Metric.ball_subset_closedBall hw⟩
      have h1 := ((PrepB β).C_th.disc.extMap_eq (wD, ⟨0, mem_closedBall_self zero_le_one⟩)).trans ((PrepB β).hcore wD)
      change (PrepB β).C_th.disc.extMap (euc2ProdToEuc4 (w, 0)) = (C_B3 β).disc.extMap (euc2ProdToEuc4 (r_gl β • w, 0))
      rw [show euc2ProdToEuc4 (w, 0) = handleToEuc4 (wD, ⟨0, mem_closedBall_self zero_le_one⟩) from rfl, h1]
      change (C_in β).disc.framing (wD, ⟨0, mem_closedBall_self zero_le_one⟩) = _
      rw [← (C_in β).disc.extMap_eq, (InB β).hext]; simp [affDisc4D, handleToEuc4, wD]
    have hPt : discCoreMap4D (PrepB β).C_th.disc x.1 = discCoreMap4D (C_B3 β).disc (r_gl β • x.1) := hEv.eq_of_nhds
    let x' : ClosedD2 := ⟨r_gl β • x.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrgl_pos β)]
      exact (mul_le_mul (hrgl_lt β).le (mem_closedBall_zero_iff.mp x.2) (norm_nonneg x.1) zero_le_one).trans (by norm_num))⟩
    have hTr := hCB_tr β h x' u hu (hPt.symm.trans hEq)
    let ch := chartAt (Euc 4) (discCoreMap4D (C_B3 β).disc (r_gl β • x.1))
    have hEvC : (ch ∘ discCoreMap4D (PrepB β).C_th.disc) =ᶠ[𝓝 x.1]
        ((ch ∘ discCoreMap4D (C_B3 β).disc) ∘ fun w : Euc2 => r_gl β • w) :=
      hEv.mono fun w hw => congrArg ch hw
    have hD_diff : DifferentiableAt ℝ (ch ∘ discCoreMap4D (C_B3 β).disc) (r_gl β • x.1) := by
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch (discCoreMap4D (C_B3 β).disc (r_gl β • x.1)) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (ch.open_source.mem_nhds (mem_chart_source Euc4 _))
      have hmap : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (C_B3 β).disc) :=
        (C_B3 β).disc.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
      exact ((hch.comp (r_gl β • x.1) hmap.contMDiffAt).contDiffAt).differentiableAt (by simp)
    have hSc_fd : HasFDerivAt (fun w : Euc2 => r_gl β • w) (r_gl β • ContinuousLinearMap.id ℝ Euc2) x.1 :=
      (hasFDerivAt_id x.1).const_smul (r_gl β)
    have hfd_eq : fderiv ℝ (ch ∘ discCoreMap4D (PrepB β).C_th.disc) x.1 =
        (fderiv ℝ (ch ∘ discCoreMap4D (C_B3 β).disc) (r_gl β • x.1)).comp (r_gl β • ContinuousLinearMap.id ℝ Euc2) := by
      rw [hEvC.fderiv_eq, fderiv_comp x.1 hD_diff hSc_fd.differentiableAt, hSc_fd.fderiv]
    have hRng_eq : LinearMap.range (fderiv ℝ (ch ∘ discCoreMap4D (PrepB β).C_th.disc) x.1).toLinearMap =
        LinearMap.range (fderiv ℝ (ch ∘ discCoreMap4D (C_B3 β).disc) (r_gl β • x.1)).toLinearMap := by
      rw [hfd_eq]; ext y; constructor
      · rintro ⟨v, rfl⟩; exact ⟨r_gl β • v, rfl⟩
      · rintro ⟨v, rfl⟩
        refine ⟨(r_gl β)⁻¹ • v, ?_⟩
        change fderiv ℝ (ch ∘ discCoreMap4D (C_B3 β).disc) (r_gl β • x.1) (r_gl β • ((r_gl β)⁻¹ • v)) = _
        rw [smul_smul, mul_inv_cancel₀ (hrgl_pos β).ne', one_smul]; rfl
    dsimp only [IsManifoldTransverseAt] at hTr ⊢
    rw [hPt, show chartAt (Euc 4) (discCoreMap4D (C_B3 β).disc (r_gl β • x.1)) = ch from rfl]
    change LinearMap.range (fderiv ℝ (ch ∘ discCoreMap4D (PrepB β).C_th.disc) x.1).toLinearMap ⊔ _ = ⊤
    rw [hRng_eq]; exact hTr
  -- Step 2: Per-patch disjoint-carrier height-4 necks & target gropes via `M2_04C1`!
  have hHitsH_fin (h : H) : {p : (β : B) × Fin (m_β β) | h_cap p.1 p.2 = h}.Finite := by
    refine ((hCB_finB h).biUnion fun β _ => (Set.finite_univ (α := Fin (m_β β))).image (Sigma.mk β)).subset ?_
    rintro ⟨β, k⟩ hk
    exact mem_iUnion₂.mpr ⟨β, ⟨(C_in β).disc.core (x_cap β k),
      hCin_sub_B3 β ((C_in β).disc.range_core_subset ⟨x_cap β k, rfl⟩),
      hCore_sub_OF h (hk ▸ hhcap β k)⟩, k, trivial, rfl⟩
  let m_h (h : H) : ℕ := (hHitsH_fin h).toFinset.card
  obtain ⟨eH⟩ : Nonempty (∀ h : H, Fin (m_h h) ≃ {p : (β : B) × Fin (m_β β) // p ∈ (hHitsH_fin h).toFinset}) :=
    ⟨fun h => (Fintype.equivFinOfCardEq (Fintype.card_coe (hHitsH_fin h).toFinset)).symm⟩
  let hitOf (h : H) (j : Fin (m_h h)) : (β : B) × Fin (m_β β) := (eH h j).1
  have hhitOf_h (h : H) (j : Fin (m_h h)) : h_cap (hitOf h j).1 (hitOf h j).2 = h :=
    (hHitsH_fin h).mem_toFinset.mp (eH h j).2
  have hhitOf_inj (h : H) : Function.Injective (hitOf h) := fun j₁ j₂ hEq => (eH h).injective (Subtype.ext hEq)
  let N_h (h : H) : ℕ := (hCB_finB h).toFinset.card
  obtain ⟨eCap⟩ : Nonempty (∀ h : H, Fin (N_h h) ≃ {β : B // β ∈ (hCB_finB h).toFinset}) :=
    ⟨fun h => (Fintype.equivFinOfCardEq (Fintype.card_coe (hCB_finB h).toFinset)).symm⟩
  let capOf (h : H) (i : Fin (N_h h)) : B := (eCap h i).1
  have hhitOf_core (h : H) (j : Fin (m_h h)) :
      (C_in (hitOf h j).1).disc.core (x_cap (hitOf h j).1 (hitOf h j).2) ∈ Set.range (F_patch h).core := by
    have h' := hhcap (hitOf h j).1 (hitOf h j).2; rwa [hhitOf_h h j] at h'
  let own_h (h : H) (j : Fin (m_h h)) : Fin (N_h h) :=
    (eCap h).symm ⟨(hitOf h j).1, (hCB_finB h).mem_toFinset.mpr
      ⟨(C_in (hitOf h j).1).disc.core (x_cap (hitOf h j).1 (hitOf h j).2),
        hCin_sub_B3 _ ((C_in _).disc.range_core_subset ⟨_, rfl⟩), hCore_sub_OF h (hhitOf_core h j)⟩⟩
  have hown_eq (h : H) (j : Fin (m_h h)) : capOf h (own_h h j) = (hitOf h j).1 :=
    congrArg Subtype.val ((eCap h).apply_symm_apply _)
  have hHit_u_ex (h : H) (j : Fin (m_h h)) :
      ∃ u ∈ OpenD2, (F_patch h).extMap (euc2ProdToEuc4 (u, 0)) =
        (C_in (hitOf h j).1).disc.core (x_cap (hitOf h j).1 (hitOf h j).2) := by
    rw [hCin_core]
    exact hCB_hits_open (hitOf h j).1 h _ (by rw [← hCin_core]; exact hhitOf_core h j)
  let u_s (h : H) (j : Fin (m_h h)) : Euc2 := Classical.choose (hHit_u_ex h j)
  have hus_spec (h : H) (j : Fin (m_h h)) := Classical.choose_spec (hHit_u_ex h j)
  have hHData_ex : ∀ h : H, Nonempty (M2PatchDisjointH4TubeData (F_patch h) (D_ext h)
      (W_h h) (U_A1 h) (V_ext h) (O_F h) Z_core Z_forb' Z_allC (Z_otherF h) ∅
      (fun i => (PrepB (capOf h i)).C_th) (own_h h) (fun j => x_cap (hitOf h j).1 (hitOf h j).2)
      (fun j => (PrepB (hitOf h j).1).r_0 (hitOf h j).2)) := fun h =>
    p1bStep3_uniDrv_patch_disjointCarrier_h4_necks_and_gropes orient (F_patch h) (hF_inj h) (hF_bij h)
      (T_ext3 h) (D_ext h) (hT3_inter_D h) (hT3_open_disj_D h) (hD_inj h)
      (hu₀_open h) (hHit₀ h) (hUniq₀ h) (hTr₀ h)
      (hWh_K h) (hUA1_open h) (hUA1_sub_W h)
      (Disjoint.union_right (disjoint_iUnion_right.mpr fun h' => (hUA1_disj_OF h h').mono_right (hCore_sub_OF h'))
        (hZforb'_disj_UA1 h).symm)
      (disjoint_iUnion_right.mpr fun β => (hCB_disj_UA1 β h).symm)
      (disjoint_iUnion_right.mpr fun h' => by
        split_ifs; exact disjoint_empty _; exact (hUA1_disj_OF h h').mono_right (hF_sub_OF h'))
      (disjoint_empty _) (hUA1_disj_OF h h) (hT3_sub_UA1 h)
      (hVext_open h) (hVext_sub_W h) (hOF_open h) (hCore_sub_OF h) (hOF_sub_W h)
      hZcore_cl hZforb'_cl hZallC_cl (hZotherF_cl h) isClosed_empty
      (fun y ⟨hyO, hyC⟩ => by
        rcases mem_iUnion.mp hyC with ⟨h', hh'⟩
        by_cases heq : h' = h
        · subst heq; exact hh'
        · exact False.elim (Set.disjoint_left.mp (hOF_pw heq) (hCore_sub_OF h' hh') hyO))
      (hZforb'_disj_core h) (hD_sub_Vext h) (hZforb'_disj_Dext h).symm
      (disjoint_iUnion_right.mpr fun β => (hCB_disj_Dext β h).symm)
      (disjoint_iUnion_right.mpr fun h' => by
        split_ifs with heq; exact disjoint_empty _; exact hD_disj_otherF h h' (Ne.symm heq))
      (disjoint_empty _)
      (fun y ⟨hyD, hyC⟩ => by
        rcases mem_iUnion.mp hyC with ⟨h', hh'⟩
        by_cases heq : h' = h
        · subst heq; exact hh'
        · exact False.elim (Set.disjoint_left.mp (hD_disj_otherF h h' (Ne.symm heq)) hyD
            ((F_patch h').range_core_subset hh')))
      (fun i => (PrepB (capOf h i)).C_th)
      (own_h h) (fun j => x_cap (hitOf h j).1 (hitOf h j).2) (u_s h)
      (fun j => (PrepB (hitOf h j).1).r_0 (hitOf h j).2)
      (fun j => (PrepB _).hr0_pos _) (fun j => (PrepB _).hr0_in _)
      (fun j₁ j₂ hne hown => by
        have hβEq : (hitOf h j₁).1 = (hitOf h j₂).1 := by rw [← hown_eq h j₁, ← hown_eq h j₂, hown]
        rcases h1 : hitOf h j₁ with ⟨β₁, k₁⟩; rcases h2 : hitOf h j₂ with ⟨β₂, k₂⟩
        rw [h1, h2] at hβEq; dsimp only at hβEq; subst hβEq
        exact (PrepB β₁).hr0_disj (fun hk => hne (hhitOf_inj h (by rw [h1, h2]; exact congrArg (Sigma.mk β₁) hk))))
      (fun j => (hus_spec h j).1)
      (fun j₁ j₂ hEq => by
        have hc : (C_in (hitOf h j₁).1).disc.core (x_cap (hitOf h j₁).1 (hitOf h j₁).2) =
            (C_in (hitOf h j₂).1).disc.core (x_cap (hitOf h j₂).1 (hitOf h j₂).2) := by
          rw [← (hus_spec h j₁).2, ← (hus_spec h j₂).2]
          exact congrArg (fun w => (F_patch h).extMap (euc2ProdToEuc4 (w, 0))) hEq
        obtain ⟨hβ12, hx12⟩ := hCin_injHits _ _ _ _ hc
        apply hhitOf_inj h
        rcases h1 : hitOf h j₁ with ⟨β₁, k₁⟩; rcases h2 : hitOf h j₂ with ⟨β₂, k₂⟩
        rw [h1, h2] at hβ12 hx12; dsimp only at hβ12 hx12; subst hβ12
        exact congrArg (Sigma.mk β₁) (hxcap_inj β₁ hx12))
      (fun j => by rw [hown_eq h j, (PrepB _).hcore, (hus_spec h j).2])
      (fun j => by rw [hown_eq h j]; exact hCth_tr _ h _ _ (hus_spec h j).1)
      (fun i x hx => by
        rw [(PrepB _).hcore] at hx
        have hm := (hHitPts_fin (capOf h i)).mem_toFinset.mpr (mem_iUnion.mpr ⟨h, hx⟩)
        let k := (eX (capOf h i)).symm ⟨x, hm⟩
        have hxk : x_cap (capOf h i) k = x := congrArg Subtype.val ((eX (capOf h i)).apply_symm_apply ⟨x, hm⟩)
        let p : (β : B) × Fin (m_β β) := ⟨capOf h i, k⟩
        have hpm : p ∈ (hHitsH_fin h).toFinset :=
          (hHitsH_fin h).mem_toFinset.mpr (hhcap_uniq (capOf h i) k h (hxk.symm ▸ hx))
        let j := (eH h).symm ⟨p, hpm⟩
        have hj : hitOf h j = p := congrArg Subtype.val ((eH h).apply_symm_apply ⟨p, hpm⟩)
        refine ⟨j, (eCap h).injective (Subtype.ext (by change capOf h (own_h h j) = capOf h i; rw [hown_eq h j, hj])), ?_⟩
        rw [hj]; exact hxk.symm)
      (fun i => by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hCore
        refine Set.disjoint_left.mp (PrepB (capOf h i)).hfar ⟨p, fun k => ?_, rfl⟩ (mem_iUnion.mpr ⟨h, hCore⟩)
        by_cases hkh : h_cap (capOf h i) k = h
        · let q : (β : B) × Fin (m_β β) := ⟨capOf h i, k⟩
          have hqm : q ∈ (hHitsH_fin h).toFinset := (hHitsH_fin h).mem_toFinset.mpr hkh
          let j := (eH h).symm ⟨q, hqm⟩
          have hj : hitOf h j = q := congrArg Subtype.val ((eH h).apply_symm_apply ⟨q, hqm⟩)
          have h1 := hp j ((eCap h).injective (Subtype.ext (by change capOf h (own_h h j) = capOf h i; rw [hown_eq h j, hj])))
          rwa [hj] at h1
        · by_contra hlt; push Not at hlt
          have hO : (PrepB (capOf h i)).C_th.disc.framing p ∈ O_F (h_cap (capOf h i) k) := by
            rw [← (PrepB (capOf h i)).C_th.disc.extMap_eq]
            refine (PrepB (capOf h i)).hO k ⟨handleToEuc4 p, ⟨?_, ?_⟩, rfl⟩
            · rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hlt, (PrepB (capOf h i)).hr0_pos k]
            · rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2
          exact Set.disjoint_left.mp (hOF_pw hkh) hO (hCore_sub_OF h hCore))
  obtain ⟨HData⟩ : Nonempty (∀ h : H, M2PatchDisjointH4TubeData (F_patch h) (D_ext h)
      (W_h h) (U_A1 h) (V_ext h) (O_F h) Z_core Z_forb' Z_allC (Z_otherF h) ∅
      (fun i => (PrepB (capOf h i)).C_th) (own_h h) (fun j => x_cap (hitOf h j).1 (hitOf h j).2)
      (fun j => (PrepB (hitOf h j).1).r_0 (hitOf h j).2)) :=
    ⟨fun h => Classical.choice (hHData_ex h)⟩
  -- Step 3: Per-cap 3-zone normal scaling `ScB β` + global pairwise disjointness of `G_tgt`!
  let j_of (β : B) (k : Fin (m_β β)) : Fin (m_h (h_cap β k)) :=
    (eH (h_cap β k)).symm ⟨⟨β, k⟩, (hHitsH_fin (h_cap β k)).mem_toFinset.mpr rfl⟩
  have hj_hit (β : B) (k : Fin (m_β β)) : hitOf (h_cap β k) (j_of β k) = ⟨β, k⟩ :=
    congrArg Subtype.val ((eH (h_cap β k)).apply_symm_apply _)
  have hj_own (β : B) (k : Fin (m_β β)) : capOf (h_cap β k) (own_h (h_cap β k) (j_of β k)) = β := by
    rw [hown_eq, hj_hit β k]
  let r_k_β (β : B) (k : Fin (m_β β)) : ℝ := (HData (h_cap β k)).r_k (j_of β k)
  let ρ_k_β (β : B) (k : Fin (m_β β)) : ℝ := (HData (h_cap β k)).ρ_k (j_of β k)
  have hrk_lt_β (β : B) (k : Fin (m_β β)) : r_k_β β k < (PrepB β).r_0 k / 4 := by
    have h := (HData (h_cap β k)).hrk_lt (j_of β k); rwa [hj_hit β k] at h
  have hMatch (h : H) (β : B) (j' : Fin (m_h h)) (hβ' : (hitOf h j').1 = β) :
      ∃ k' : Fin (m_β β), hitOf h j' = ⟨β, k'⟩ ∧
        (HData h).r_k j' = r_k_β β k' ∧ (HData h).ρ_k j' = ρ_k_β β k' := by
    have hEq_p : hitOf h j' = ⟨β, hβ' ▸ (hitOf h j').2⟩ :=
      (show ∀ (p : (β : B) × Fin (m_β β)) (ha : p.1 = β), p = ⟨β, ha ▸ p.2⟩ from by rintro ⟨_, _⟩ rfl; rfl) _ hβ'
    let k' : Fin (m_β β) := hβ' ▸ (hitOf h j').2
    have hhk' : h_cap β k' = h := by have := hhitOf_h h j'; rwa [hEq_p] at this
    have hPair : ∀ {h₁ h₂ : H} (heq : h₁ = h₂) (j₁ : Fin (m_h h₁)) (j₂ : Fin (m_h h₂)),
        hitOf h₁ j₁ = hitOf h₂ j₂ →
        (HData h₁).r_k j₁ = (HData h₂).r_k j₂ ∧ (HData h₁).ρ_k j₁ = (HData h₂).ρ_k j₂ := by
      rintro h₁ _ rfl j₁ j₂ hj; rw [hhitOf_inj h₁ hj]; exact ⟨rfl, rfl⟩
    have hP := hPair hhk'.symm j' (j_of β k') (hEq_p.trans (hj_hit β k').symm)
    exact ⟨k', hEq_p, hP.1, hP.2⟩
  have hScB_ex : ∀ β : B, Nonempty (M2CapScaledData (PrepB β).C_th Z_core
      (x_cap β) (PrepB β).r_0 (r_k_β β) (ρ_k_β β)) := fun β => by
    obtain ⟨C_sc, -, hrng, hopen, hinj, -, hnear, hpt, -, hclear⟩ :=
      step1_cap_multiScale_clear_core (PrepB β).C_th (x_cap β) (PrepB β).r_0 (r_k_β β) (ρ_k_β β)
        (PrepB β).hr0_pos (fun k => (HData _).hrk0 _) (hrk_lt_β β)
        (fun k => (HData _).hρk0 _) (fun k => (HData _).hρk1 _)
        (PrepB β).hr0_in (PrepB β).hr0_disj Z_core hZcore_cl
        (fun u hu => by
          rw [(PrepB β).hcore u] at hu; have hm := (hHitPts_fin β).mem_toFinset.mpr hu
          exact ⟨(eX β).symm ⟨u, hm⟩, (congrArg Subtype.val ((eX β).apply_symm_apply ⟨u, hm⟩)).symm⟩)
        (PrepB β).hfar
        (fun k u v hlo hhi hv hZ => by
          rcases mem_iUnion.mp hZ with ⟨h', hh'⟩
          by_cases heq : h' = h_cap β k
          · subst heq; have h := (HData (h_cap β k)).hStart_near (j_of β k) u v
            rw [hj_own β k, hj_hit β k] at h; exact h hlo hhi hv hh'
          · have hO : (PrepB β).C_th.disc.extMap (euc2ProdToEuc4 (u, v)) ∈ O_F (h_cap β k) :=
              (PrepB β).hO k ⟨euc2ProdToEuc4 (u, v),
                ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hhi, hrk_lt_β β k, (PrepB β).hr0_pos k],
                 by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv.trans ((HData _).hρk1 _)⟩, rfl⟩
            exact Set.disjoint_left.mp (hOF_pw heq) (hCore_sub_OF h' hh') hO)
    exact ⟨{ C_sc := C_sc, hrng := hrng, hopen := hopen, hinj := hinj (PrepB β).hinj,
             hnear := hnear, hpt := hpt, hclear := hclear }⟩
  obtain ⟨ScB⟩ : Nonempty (∀ β : B, M2CapScaledData (PrepB β).C_th Z_core
      (x_cap β) (PrepB β).r_0 (r_k_β β) (ρ_k_β β)) :=
    ⟨fun β => Classical.choice (hScB_ex β)⟩
  let K_ann : Set Euc4 := {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  let tubeOf (h : H) (j : Fin (m_h h)) : Set M :=
    (HData h).φ_tube j '' (tubeNeck4D 1 1 ((HData h).wScale j) '' K_ann)
  have htubeOf_cpt (h : H) (j : Fin (m_h h)) : IsCompact (tubeOf h j) :=
    (step1_isCompact_K_ann.image_of_continuousOn
      ((tubeNeck4D_contDiffOn 1 1 ((HData h).wScale j)).continuousOn.mono fun z hz => by
        change (euc4ToEuc2Prod z).1 ≠ 0; intro h0
        have := hz.1; rw [h0, norm_zero] at this; norm_num at this)).image_of_continuousOn
      (((HData h).hφ_cd j).continuousOn.mono ((HData h).hUt_sub j))
  let Base (β : B) : Set M :=
    (ScB β).C_sc.disc.framing '' {p : StandardHandle | ∀ k : Fin (m_β β), r_k_β β k ≤ ‖(p.1 : Euc2) - (x_cap β k : Euc2)‖}
  have hBase_cpt (β : B) : IsCompact (Base β) := by
    have heq : {p : StandardHandle | ∀ k : Fin (m_β β), r_k_β β k ≤ ‖(p.1 : Euc2) - (x_cap β k : Euc2)‖} =
        ⋂ k : Fin (m_β β), {p : StandardHandle | r_k_β β k ≤ ‖(p.1 : Euc2) - (x_cap β k : Euc2)‖} := by
      ext p; simp
    change IsCompact ((ScB β).C_sc.disc.framing '' _)
    rw [heq]
    exact (isClosed_iInter fun k => isClosed_le continuous_const
      ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm).isCompact.image
      (ScB β).C_sc.disc.framing.continuous
  have hCsc_sub_in (β : B) : Set.range (ScB β).C_sc.disc.framing ⊆ Set.range (C_in β).disc.framing :=
    (ScB β).hrng.trans (PrepB β).hrng
  have hCsc_sub_B3 (β : B) : Set.range (ScB β).C_sc.disc.framing ⊆ Set.range (C_B3 β).disc.framing :=
    (hCsc_sub_in β).trans (hCin_sub_B3 β)
  have hCsc_open_sub_in (β : B) :
      (ScB β).C_sc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (C_in β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
    (ScB β).hopen.trans (PrepB β).hopen
  have hGtgt_car_sub_VU (h : H) (j : Fin (m_h h)) : ((HData h).G_tgt j).carrier ⊆ V_ext h ∪ U_A1 h := by
    rintro y (hyB | hyC)
    · exact ((HData h).hGtgt_body_sub_W j hyB).1
    · exact Or.inr ((HData h).hGtgt_caps_sub_UA1 j hyC)
  have hGtgt_car_pw_glob (h₁ h₂ : H) (j₁ : Fin (m_h h₁)) (j₂ : Fin (m_h h₂))
      (hne : (⟨h₁, j₁⟩ : Σ h : H, Fin (m_h h)) ≠ ⟨h₂, j₂⟩) :
      Disjoint ((HData h₁).G_tgt j₁).carrier ((HData h₂).G_tgt j₂).carrier := by
    by_cases hh : h₁ = h₂
    · subst hh; exact (HData h₁).hGtgt_car_pw fun hj => hne (by subst hj; rfl)
    · exact (hVU_pw hh).mono (hGtgt_car_sub_VU h₁ j₁) (hGtgt_car_sub_VU h₂ j₂)
  have hBase_disj_otherTube (h : H) (j : Fin (m_h h)) (β : B) (hne : (hitOf h j).1 ≠ β) :
      Disjoint (Base β) (tubeOf h j) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hyT
    have hhit : (Set.range (C_B3 β).disc.framing ∩ O_F h).Nonempty :=
      ⟨_, hCsc_sub_B3 β ⟨p, rfl⟩, ((HData h).hTube_sub j hyT).1.1⟩
    let i : Fin (N_h h) := (eCap h).symm ⟨β, (hCB_finB h).mem_toFinset.mpr hhit⟩
    have hi : capOf h i = β := congrArg Subtype.val ((eCap h).apply_symm_apply _)
    have hown_ne : own_h h j ≠ i := fun heq => hne (by rw [← hown_eq h j, heq, hi])
    obtain ⟨w, hw_le, hw_ρk, hEq_th⟩ := (ScB β).hpt p.1.1 p.2.1
    have hfp : (ScB β).C_sc.disc.framing p = (PrepB β).C_th.disc.extMap (euc2ProdToEuc4 (p.1.1, w)) := by
      rw [← (ScB β).C_sc.disc.extMap_eq p]; exact hEq_th
    rw [hfp] at hyT
    have h1 := ((HData h).hStart_disj j i p.1.1 w (mem_closedBall_zero_iff.mp p.1.2)
      (hw_le.trans (mem_closedBall_zero_iff.mp p.2.2))
      (fun j' hown' => by
        obtain ⟨k', hEq_p, hrk', -⟩ := hMatch h β j' (by rw [← hown_eq, hown', hi])
        rw [hrk', hEq_p]; exact hp k')
      (fun j' hown' hle => by
        obtain ⟨k', hEq_p, -, hρ'⟩ := hMatch h β j' (by rw [← hown_eq, hown', hi])
        rw [hEq_p] at hle; rw [hρ']
        exact (hw_ρk k' hle).trans (by
          change ρ_k_β β k' * ‖p.2.1‖ ≤ ρ_k_β β k'
          nlinarith only [(HData (h_cap β k')).hρk0 (j_of β k'), mem_closedBall_zero_iff.mp p.2.2]))).1 hown_ne
    rw [hi] at h1; exact h1 hyT
  -- Step 4: Per-patch pairwise-disjoint closed-safe open seam neighborhoods `V_s h j ⊆ O_F h`!
  let Z_otherGtgt (h : H) : Set M :=
    ⋃ h' : H, if h' = h then ∅ else ⋃ j' : Fin (m_h h'), ((HData h').G_tgt j').carrier
  have hZotherGtgt_cl (h : H) : IsClosed (Z_otherGtgt h) :=
    (hWh_lf.subset fun h' => by
      split_ifs; exact empty_subset _
      exact iUnion_subset fun j' => ((HData h').hGtgt_car_sub_W j').trans sdiff_subset).isClosed_iUnion
      fun h' => by
        split_ifs; exact isClosed_empty
        exact isClosed_iUnion_of_finite fun j' => (m2_04c1_isCompact_carrier _).isClosed
  let U_seam_h (h : H) (j : Fin (m_h h)) : Set M :=
    O_F h \ (Z_core ∪ Z_forb' ∪ Z_otherGtgt h ∪
      (⋃ i : Fin (N_h h), if i = own_h h j then ∅ else Base (capOf h i)) ∪
      (⋃ j' : Fin (m_h h), if j' = j then ∅ else tubeOf h j' ∪ ((HData h).G_tgt j').carrier) ∪
      SmoothModelGrope4D.capsCarrier ((HData h).G_tgt j))
  let U_seam_h_s (h : H) (j : Fin (m_h h)) : Set M := U_seam_h h j \ Z_surf
  have hSeamN_ex : ∀ h : H, Nonempty (M2PatchSeamNbhds (tubeOf h) (U_seam_h_s h)) := fun h => by
    have hUo (j : Fin (m_h h)) : IsOpen (U_seam_h h j) :=
      (hOF_open h).sdiff (((((hZcore_cl.union hZforb'_cl).union (hZotherGtgt_cl h)).union
        (isClosed_iUnion_of_finite fun i => by split_ifs; exact isClosed_empty; exact (hBase_cpt _).isClosed)).union
        (isClosed_iUnion_of_finite fun j' => by
          split_ifs; exact isClosed_empty
          exact (htubeOf_cpt h j').isClosed.union (m2_04c1_isCompact_carrier _).isClosed)).union
        (m2_04c1_isCompact_capsCarrier _).isClosed)
    have hUo_s (j : Fin (m_h h)) : IsOpen (U_seam_h_s h j) := (hUo j).sdiff hZsurf_cl
    have hT_sub_U (j : Fin (m_h h)) : tubeOf h j ⊆ U_seam_h h j := fun y hy => by
      obtain ⟨⟨hyO, hyF⟩, hyNot⟩ := (HData h).hTube_sub j hy
      refine ⟨hyO, ?_⟩
      rintro (((((hC | hF') | hOG) | hOB) | hOT) | hCap)
      · exact hyNot (Or.inl (Or.inl (Or.inl hC)))
      · exact hyNot (Or.inl (Or.inl (Or.inr hF')))
      · rcases mem_iUnion.mp hOG with ⟨h', hh'⟩
        split_ifs at hh' with heq
        · exact hh'
        · rcases mem_iUnion.mp hh' with ⟨j', hj'⟩
          exact Set.disjoint_left.mp ((HData h').hGtgt_disj_otherF j') hj'
            (mem_iUnion.mpr ⟨h, by rw [ite_eq_right (Ne.symm heq)]; exact image_subset_range _ _ hyF⟩)
      · rcases mem_iUnion.mp hOB with ⟨i, hi⟩
        split_ifs at hi with heq
        · exact hi
        · exact Set.disjoint_left.mp
            (hBase_disj_otherTube h j (capOf h i) fun hEq => heq ((eCap h).injective (Subtype.ext
              (by change capOf h i = capOf h (own_h h j); rw [hown_eq, hEq])))) hi hy
      · rcases mem_iUnion.mp hOT with ⟨j', hj'⟩
        split_ifs at hj' with heq
        · exact hj'
        · rcases hj' with hT' | hG'
          · exact Set.disjoint_left.mp ((HData h).hTube_pw (Ne.symm heq)) hy hT'
          · exact Set.disjoint_left.mp ((HData h).hGtgt_disj_other_tube j' j heq) hG' hy
      · exact Set.disjoint_left.mp (hUA1_disj_OF h h) ((HData h).hGtgt_caps_sub_UA1 j hCap) hyO
    have hT_sub_Us (j : Fin (m_h h)) : tubeOf h j ⊆ U_seam_h_s h j := fun y hy =>
      ⟨hT_sub_U j hy, fun hyS =>
        ((HData h).hTube_sub j hy).2 (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨h, hZsurf_OF_open h ⟨((HData h).hTube_sub j hy).1, hyS⟩⟩))))⟩
    obtain ⟨V0, hV0_open, hV0_sub, hV0_U, hV0_pw⟩ :=
      step1_locallyFinite_disjoint_open_nbhds (tubeOf h) (U_seam_h_s h)
        (htubeOf_cpt h) hUo_s hT_sub_Us (HData h).hTube_pw (locallyFinite_of_finite _)
    have hr_ex : ∀ j : Fin (m_h h), ∃ r : ℝ, 0 < r ∧ Metric.thickening r (tubeOf h j) ⊆ V0 j :=
      fun j => (htubeOf_cpt h j).exists_thickening_subset_open (hV0_open j) (hV0_sub j)
    choose rs hrs0 hrs_sub using hr_ex
    refine ⟨{
      V_s := fun j => Metric.thickening (rs j / 2) (tubeOf h j)
      hopen := fun j => Metric.isOpen_thickening
      hsub_seam := fun j => Metric.self_subset_thickening (half_pos (hrs0 j)) _
      hclosure_sub := fun j x hx => by
        apply (hrs_sub j).trans (hV0_U j)
        obtain ⟨y, hyT, hxy⟩ := Metric.mem_closure_iff.mp hx (rs j / 2) (half_pos (hrs0 j))
        obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.mp hyT
        exact Metric.mem_thickening_iff.mpr ⟨z, hz, (dist_triangle x y z).trans_lt (by linarith)⟩
      hpw := fun j₁ j₂ hne => (hV0_pw hne).mono
        ((Metric.thickening_mono (half_le_self (hrs0 j₁).le) _).trans (hrs_sub j₁))
        ((Metric.thickening_mono (half_le_self (hrs0 j₂).le) _).trans (hrs_sub j₂)) }⟩
  obtain ⟨SeamN⟩ : Nonempty (∀ h : H, M2PatchSeamNbhds (tubeOf h) (U_seam_h_s h)) :=
    ⟨fun h => Classical.choice (hSeamN_ex h)⟩
  let Vs_β (β : B) : Set M := ⋃ k : Fin (m_β β), (SeamN (h_cap β k)).V_s (j_of β k)
  let Tubes_β (β : B) : Set M := ⋃ k : Fin (m_β β), tubeOf (h_cap β k) (j_of β k)
  let Gtgt_β (β : B) : Set M :=
    ⋃ k : Fin (m_β β), SmoothModelGrope4D.bodyCarrier ((HData (h_cap β k)).G_tgt (j_of β k))
  have hVs_sub_U (h : H) (j : Fin (m_h h)) : (SeamN h).V_s j ⊆ U_seam_h h j :=
    subset_closure.trans (((SeamN h).hclosure_sub j).trans sdiff_subset)
  have hVs_disj_Zsurf (h : H) (j : Fin (m_h h)) : Disjoint ((SeamN h).V_s j) Z_surf :=
    Set.disjoint_left.mpr fun _ hyV hyS => ((SeamN h).hclosure_sub j (subset_closure hyV)).2 hyS
  have htubeOf_pw_glob (h₁ h₂ : H) (j₁ : Fin (m_h h₁)) (j₂ : Fin (m_h h₂))
      (hne : (⟨h₁, j₁⟩ : Σ h : H, Fin (m_h h)) ≠ ⟨h₂, j₂⟩) :
      Disjoint (tubeOf h₁ j₁) (tubeOf h₂ j₂) := by
    by_cases hh : h₁ = h₂
    · subst hh; exact (HData h₁).hTube_pw fun hj => hne (by subst hj; rfl)
    · exact (hOF_pw hh).mono (fun _ hy => ((HData h₁).hTube_sub j₁ hy).1.1)
        (fun _ hy => ((HData h₂).hTube_sub j₂ hy).1.1)
  have hGtgt_disj_tube_glob (h₁ h₂ : H) (j₁ : Fin (m_h h₁)) (j₂ : Fin (m_h h₂))
      (hne : (⟨h₁, j₁⟩ : Σ h : H, Fin (m_h h)) ≠ ⟨h₂, j₂⟩) :
      Disjoint ((HData h₁).G_tgt j₁).carrier (tubeOf h₂ j₂) := by
    by_cases hh : h₁ = h₂
    · subst hh; exact (HData h₁).hGtgt_disj_other_tube j₁ j₂ fun hj => hne (by subst hj; rfl)
    · exact ((HData h₁).hGtgt_disj_otherF j₁).mono_right fun _ hy =>
        mem_iUnion.mpr ⟨h₂, by rw [ite_eq_right (Ne.symm hh)]; exact image_subset_range _ _ ((HData h₂).hTube_sub j₂ hy).1.2⟩
  have hVs_pw_glob (h₁ h₂ : H) (j₁ : Fin (m_h h₁)) (j₂ : Fin (m_h h₂))
      (hne : (⟨h₁, j₁⟩ : Σ h : H, Fin (m_h h)) ≠ ⟨h₂, j₂⟩) :
      Disjoint ((SeamN h₁).V_s j₁) ((SeamN h₂).V_s j₂) := by
    by_cases hh : h₁ = h₂
    · subst hh; exact (SeamN h₁).hpw fun hj => hne (by subst hj; rfl)
    · exact (hOF_pw hh).mono (fun _ hy => (hVs_sub_U h₁ j₁ hy).1) (fun _ hy => (hVs_sub_U h₂ j₂ hy).1)
  have hVs_disj_tube_glob (h₁ h₂ : H) (j₁ : Fin (m_h h₁)) (j₂ : Fin (m_h h₂))
      (hne : (⟨h₁, j₁⟩ : Σ h : H, Fin (m_h h)) ≠ ⟨h₂, j₂⟩) :
      Disjoint ((SeamN h₁).V_s j₁) (tubeOf h₂ j₂) := by
    by_cases hh : h₁ = h₂
    · subst hh
      have hne_j : j₂ ≠ j₁ := fun hj => hne (by subst hj; rfl)
      exact Set.disjoint_left.mpr fun _ hyV hyT =>
        (hVs_sub_U h₁ j₁ hyV).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨j₂, by simp [hne_j, hyT]⟩)))
    · exact (hOF_pw hh).mono (fun _ hy => (hVs_sub_U h₁ j₁ hy).1)
        (fun _ hy => ((HData h₂).hTube_sub j₂ hy).1.1)
  have hVs_disj_Gtgt_glob (h₁ h₂ : H) (j₁ : Fin (m_h h₁)) (j₂ : Fin (m_h h₂))
      (hne : (⟨h₁, j₁⟩ : Σ h : H, Fin (m_h h)) ≠ ⟨h₂, j₂⟩) :
      Disjoint ((SeamN h₁).V_s j₁) ((HData h₂).G_tgt j₂).carrier := by
    by_cases hh : h₁ = h₂
    · subst hh
      have hne_j : j₂ ≠ j₁ := fun hj => hne (by subst hj; rfl)
      exact Set.disjoint_left.mpr fun _ hyV hyG =>
        (hVs_sub_U h₁ j₁ hyV).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨j₂, by simp [hne_j, hyG]⟩)))
    · exact Set.disjoint_left.mpr fun _ hyV hyG =>
        (hVs_sub_U h₁ j₁ hyV).2 (Or.inl (Or.inl (Or.inl (Or.inr
          (mem_iUnion.mpr ⟨h₂, by simp [Ne.symm hh]; exact ⟨j₂, hyG⟩⟩)))))
  -- Step 5: Upgrade / tube each inner cap `C_in β` to `G_in β : SmoothModelGrope4D (b_in β) 4`!
  have hOutB_ex : ∀ β : B, Nonempty (Step1TubedGropeOut (a := 3) (b_B := b_in β)
      (Base β) (Tubes_β β) (Gtgt_β β) (Vs_β β)
      (if m_β β = 0 then (ScB β).C_sc.disc.framing '' handleInterior
        else ⋃ k : Fin (m_β β), SmoothModelGrope4D.capsCarrier ((HData (h_cap β k)).G_tgt (j_of β k)))
      (if m_β β = 0 then (ScB β).C_sc.disc.framing '' handleInterior
        else ⋃ k : Fin (m_β β), SmoothModelGrope4D.openCapsCarrier ((HData (h_cap β k)).G_tgt (j_of β k)))) :=
    fun β => by
      have hHit_inj_k : Function.Injective (fun k : Fin (m_β β) => (⟨h_cap β k, j_of β k⟩ : Σ h : H, Fin (m_h h))) := by
        intro k₁ k₂ hEq
        have hp : hitOf (h_cap β k₁) (j_of β k₁) = hitOf (h_cap β k₂) (j_of β k₂) :=
          congrArg (fun q : Σ h : H, Fin (m_h h) => hitOf q.1 q.2) hEq
        rw [hj_hit β k₁, hj_hit β k₂] at hp; exact eq_of_heq (Sigma.mk.inj hp).2
      have hOuter_sc (k : Fin (m_β β)) (z : Euc4) (hz1 : ‖(euc4ToEuc2Prod z).1‖ = 1)
          (hz2 : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
          (HData (h_cap β k)).φ_tube (j_of β k) (tubeNeck4D 1 1 ((HData (h_cap β k)).wScale (j_of β k)) z) =
            (ScB β).C_sc.disc.extMap (affDisc4D (x_cap β k : Euc2) (r_k_β β k) z) := by
        have h := (HData (h_cap β k)).hOuter (j_of β k) z hz1 hz2
        rw [hj_own β k, hj_hit β k] at h; rw [h]; dsimp only [affDisc4D]
        have hnorm : ‖((x_cap β k : Euc2) + r_k_β β k • (euc4ToEuc2Prod z).1) - (x_cap β k : Euc2)‖ ≤
            (257 / 256 : ℝ) * r_k_β β k := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ((HData _).hrk0 _), hz1, mul_one]
          linarith only [(HData (h_cap β k)).hrk0 (j_of β k)]
        exact ((ScB β).hnear k _ _ hnorm).symm
      exact step1_l17_5_singleCap_tube_grope (ScB β).C_sc (ScB β).hinj
        (x_cap β) (r_k_β β) (fun k => (HData (h_cap β k)).wScale (j_of β k))
        (fun k => (HData _).hrk0 _)
        (fun k => by
          have h1 := hrk_lt_β β k; have h2 := (PrepB β).hr0_in k; have h3 := (PrepB β).hr0_pos k
          linarith only [h1, h2, h3])
        (fun k₁ k₂ hne => by
          have h1 := hrk_lt_β β k₁; have h2 := hrk_lt_β β k₂
          have h3 := (PrepB β).hr0_disj hne; have h4 := (PrepB β).hr0_pos k₁; have h5 := (PrepB β).hr0_pos k₂
          linarith only [h1, h2, h3, h4, h5])
        (fun k => (HData _).hw0 _) (fun k => (HData _).hwMax _)
        (fun k => (HData (h_cap β k)).U_tube (j_of β k))
        (fun k => (HData (h_cap β k)).φ_tube (j_of β k))
        (fun k => (HData _).hUt_open _) (fun k => (HData _).hUt_sub _)
        (fun k => (HData _).hφ_cd _) (fun k => (HData _).hφ_bij _) (fun k => (HData _).hφ_inj _)
        hOuter_sc
        (fun k => (HData (h_cap β k)).b_tgt (j_of β k))
        (fun k p => (HData (h_cap β k)).hInner (j_of β k) p)
        (fun k => (HData (h_cap β k)).G_tgt (j_of β k))
        (fun k => (hWh_K _).mono_left (fun _ hy => hOF_sub_W _ ((HData _).hTube_sub _ hy).1.1))
        (fun k₁ k₂ hne => htubeOf_pw_glob _ _ _ _ fun heq => hne (hHit_inj_k heq))
        (fun k => Set.disjoint_left.mpr fun y hyT ⟨p, hp, hEq⟩ => by
          obtain ⟨w, hw_le, hw_ρk, hEq_th⟩ := (ScB β).hpt p.1.1 p.2.1
          have hfp : (ScB β).C_sc.disc.framing p = (PrepB β).C_th.disc.extMap (euc2ProdToEuc4 (p.1.1, w)) := by
            rw [← (ScB β).C_sc.disc.extMap_eq p]; exact hEq_th
          rw [hfp] at hEq
          have h1 := ((HData (h_cap β k)).hStart_disj (j_of β k) (own_h (h_cap β k) (j_of β k))
            p.1.1 w (mem_closedBall_zero_iff.mp p.1.2)
            (hw_le.trans (mem_closedBall_zero_iff.mp p.2.2))
            (fun j' hown' => by
              obtain ⟨k', hEq_p, hrk', -⟩ := hMatch (h_cap β k) β j' (by rw [← hown_eq, hown', hj_own β k])
              rw [hrk', hEq_p]; exact hp k')
            (fun j' hown' hle => by
              obtain ⟨k', hEq_p, -, hρ'⟩ := hMatch (h_cap β k) β j' (by rw [← hown_eq, hown', hj_own β k])
              rw [hEq_p] at hle; rw [hρ']
              exact (hw_ρk k' hle).trans (by
                change ρ_k_β β k' * ‖p.2.1‖ ≤ ρ_k_β β k'
                nlinarith only [(HData (h_cap β k')).hρk0 (j_of β k'), mem_closedBall_zero_iff.mp p.2.2]))).2 rfl
          rw [hj_own β k] at h1; exact h1 (hEq ▸ hyT))
        (fun k₁ k₂ hne => (hGtgt_car_pw_glob _ _ _ _ fun heq => hne (hHit_inj_k heq)).mono subset_union_left subset_union_left)
        (fun k => ((HData _).hGtgt_disj_allC _).mono subset_union_left
          ((hCsc_sub_B3 β).trans (subset_iUnion (fun β' : B => Set.range (C_B3 β').disc.framing) β)))
        (fun k => (HData _).hGtgt_inter_tube _)
        (fun k₁ k₂ hne => (hGtgt_disj_tube_glob _ _ _ _ fun heq => hne (hHit_inj_k heq)).mono_left subset_union_left)
        (fun k => (hCB_disj_UA1 β _).symm.mono ((HData _).hGtgt_open_sub_UA1 _) (hCsc_sub_B3 β))
        (fun k₁ k₂ => (hUA1_disj_OF _ _).mono ((HData _).hGtgt_open_sub_UA1 _)
          (fun _ hy => ((HData _).hTube_sub _ hy).1.1))
        (fun k₁ k₂ => by
          by_cases hkk : k₁ = k₂
          · subst hkk; exact m2_04c1_openCaps_disj_body _
          · exact (hGtgt_car_pw_glob _ _ _ _ fun heq => hkk (hHit_inj_k heq)).mono
              ((step1_grope_openCaps_sub_caps _).trans subset_union_right) subset_union_left)
        (Vs_β β) (isOpen_iUnion fun k => (SeamN _).hopen _)
        (fun k y hy => by
          rcases hy with ⟨z, ⟨hz1, hz2⟩, rfl⟩
          let u' : Euc2 := (r_k_β β k)⁻¹ • ((euc4ToEuc2Prod z).1 - (x_cap β k : Euc2))
          have hrk_pos : 0 < r_k_β β k := (HData _).hrk0 _
          have hu'1 : ‖u'‖ = 1 := by
            dsimp [u']; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrk_pos, hz1, inv_mul_cancel₀ hrk_pos.ne']
          let w : Euc4 := euc2ProdToEuc4 (u', (euc4ToEuc2Prod z).2)
          have haff : affDisc4D (x_cap β k : Euc2) (r_k_β β k) w = z := by
            dsimp only [affDisc4D, w, u']; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul,
              mul_inv_cancel₀ hrk_pos.ne', one_smul, add_sub_cancel, euc2ProdToEuc4_euc4ToEuc2Prod]
          refine mem_iUnion.mpr ⟨k, (SeamN _).hsub_seam _ ⟨tubeNeck4D 1 1 ((HData _).wScale _) w,
            ⟨w, ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu'1]; norm_num,
                 by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu'1],
                 by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hz2⟩, rfl⟩, ?_⟩⟩
          rw [hOuter_sc k w (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu'1)
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hz2), haff])
        (fun k y hy => by
          refine mem_iUnion.mpr ⟨k, (SeamN _).hsub_seam _ ?_⟩
          rw [← (HData (h_cap β k)).hGtgt_inter_tube (j_of β k)] at hy; exact hy.2)
        (disjoint_iUnion_left.mpr fun k => (hWh_K _).mono_left
          (((hVs_sub_U _ _).trans sdiff_subset).trans (hOF_sub_W _)))
        (fun k => disjoint_iUnion_left.mpr fun k' => by
          by_cases hkk : k' = k
          · subst hkk
            exact Set.disjoint_left.mpr fun _ hyV hyO =>
              (hVs_sub_U _ _ hyV).2 (Or.inr (step1_grope_openCaps_sub_caps _ hyO))
          · exact (hVs_disj_Gtgt_glob _ _ _ _ fun heq => hkk (hHit_inj_k heq)).mono_right
              ((step1_grope_openCaps_sub_caps _).trans subset_union_right))
  obtain ⟨OutB⟩ : Nonempty (∀ β : B, Step1TubedGropeOut (a := 3) (b_B := b_in β)
      (Base β) (Tubes_β β) (Gtgt_β β) (Vs_β β)
      (if m_β β = 0 then (ScB β).C_sc.disc.framing '' handleInterior
        else ⋃ k : Fin (m_β β), SmoothModelGrope4D.capsCarrier ((HData (h_cap β k)).G_tgt (j_of β k)))
      (if m_β β = 0 then (ScB β).C_sc.disc.framing '' handleInterior
        else ⋃ k : Fin (m_β β), SmoothModelGrope4D.openCapsCarrier ((HData (h_cap β k)).G_tgt (j_of β k)))) :=
    ⟨fun β => Classical.choice (hOutB_ex β)⟩
  let G_in (β : B) : SmoothModelGrope4D (b_in β) 4 := (OutB β).G_out
  have hHit_ne (β₁ β₂ : B) (hne : β₁ ≠ β₂) (k₁ : Fin (m_β β₁)) (k₂ : Fin (m_β β₂)) :
      (⟨h_cap β₁ k₁, j_of β₁ k₁⟩ : Σ h : H, Fin (m_h h)) ≠ ⟨h_cap β₂ k₂, j_of β₂ k₂⟩ := by
    intro hEq
    have hp := congrArg (fun q : Σ h : H, Fin (m_h h) => hitOf q.1 q.2) hEq
    rw [hj_hit β₁ k₁, hj_hit β₂ k₂] at hp; exact hne (congrArg Sigma.fst hp)
  have hVs_disj_other (h₁ : H) (j₁ : Fin (m_h h₁)) (β₂ : B) (hne : (hitOf h₁ j₁).1 ≠ β₂) :
      Disjoint ((SeamN h₁).V_s j₁) (Base β₂ ∪ Tubes_β β₂ ∪ Gtgt_β β₂ ∪ Vs_β β₂) := by
    rw [Set.disjoint_left]; intro y hyV hy2
    have hU := hVs_sub_U h₁ j₁ hyV
    have hne_pair (k₂ : Fin (m_β β₂)) :
        (⟨h₁, j₁⟩ : Σ h : H, Fin (m_h h)) ≠ ⟨h_cap β₂ k₂, j_of β₂ k₂⟩ := fun hEq => by
      have hp := congrArg (fun q : Σ h : H, Fin (m_h h) => hitOf q.1 q.2) hEq
      dsimp only at hp; rw [hj_hit β₂ k₂] at hp; exact hne (congrArg Sigma.fst hp)
    rcases hy2 with ((hB2 | hT2) | hG2) | hV2
    · have hhit : (Set.range (C_B3 β₂).disc.framing ∩ O_F h₁).Nonempty := by
        rcases hB2 with ⟨p, -, rfl⟩; exact ⟨_, hCsc_sub_B3 β₂ ⟨p, rfl⟩, hU.1⟩
      let i : Fin (N_h h₁) := (eCap h₁).symm ⟨β₂, (hCB_finB h₁).mem_toFinset.mpr hhit⟩
      have hi : capOf h₁ i = β₂ := congrArg Subtype.val ((eCap h₁).apply_symm_apply _)
      have hne_i : i ≠ own_h h₁ j₁ := fun heq => hne (by rw [← hown_eq h₁ j₁, ← heq, hi])
      exact hU.2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, by simp [hne_i, hi, hB2]⟩))))
    · rcases mem_iUnion.mp hT2 with ⟨k₂, hk₂⟩
      exact Set.disjoint_left.mp (hVs_disj_tube_glob _ _ _ _ (hne_pair k₂)) hyV hk₂
    · rcases mem_iUnion.mp hG2 with ⟨k₂, hk₂⟩
      exact Set.disjoint_left.mp (hVs_disj_Gtgt_glob _ _ _ _ (hne_pair k₂)) hyV (Or.inl hk₂)
    · rcases mem_iUnion.mp hV2 with ⟨k₂, hk₂⟩
      exact Set.disjoint_left.mp (hVs_pw_glob _ _ _ _ (hne_pair k₂)) hyV hk₂
  have hGin_body_pw : Pairwise fun β₁ β₂ : B =>
      Disjoint (G_in β₁).bodyCarrier (G_in β₂).bodyCarrier := by
    intro β₁ β₂ hne; rw [Set.disjoint_left]; intro y hy1 hy2
    rcases (OutB β₁).hbody hy1 with ((hB1 | hT1) | hG1) | hV1
    · rcases (OutB β₂).hbody hy2 with ((hB2 | hT2) | hG2) | hV2
      · rcases hB1 with ⟨p₁, -, rfl⟩; rcases hB2 with ⟨p₂, -, hEq⟩
        exact Set.disjoint_left.mp (hCB_pw hne) (hCsc_sub_B3 β₁ ⟨p₁, rfl⟩) (hEq ▸ hCsc_sub_B3 β₂ ⟨p₂, rfl⟩)
      · rcases mem_iUnion.mp hT2 with ⟨k₂, hk₂⟩
        exact Set.disjoint_left.mp (hBase_disj_otherTube _ _ β₁ (by rw [hj_hit]; exact hne.symm)) hB1 hk₂
      · rcases mem_iUnion.mp hG2 with ⟨k₂, hk₂⟩; rcases hB1 with ⟨p₁, -, rfl⟩
        exact Set.disjoint_left.mp ((HData _).hGtgt_disj_allC _) (Or.inl hk₂)
          (mem_iUnion.mpr ⟨β₁, hCsc_sub_B3 β₁ ⟨p₁, rfl⟩⟩)
      · rcases mem_iUnion.mp hV2 with ⟨k₂, hk₂⟩
        exact Set.disjoint_left.mp (hVs_disj_other _ _ β₁ (by rw [hj_hit]; exact hne.symm)) hk₂
          (Or.inl (Or.inl (Or.inl hB1)))
    · rcases mem_iUnion.mp hT1 with ⟨k₁, hk₁⟩
      rcases (OutB β₂).hbody hy2 with ((hB2 | hT2) | hG2) | hV2
      · exact Set.disjoint_left.mp (hBase_disj_otherTube _ _ β₂ (by rw [hj_hit]; exact hne)) hB2 hk₁
      · rcases mem_iUnion.mp hT2 with ⟨k₂, hk₂⟩
        exact Set.disjoint_left.mp (htubeOf_pw_glob _ _ _ _ (hHit_ne β₁ β₂ hne k₁ k₂)) hk₁ hk₂
      · rcases mem_iUnion.mp hG2 with ⟨k₂, hk₂⟩
        exact Set.disjoint_left.mp (hGtgt_disj_tube_glob _ _ _ _ (hHit_ne β₁ β₂ hne k₁ k₂).symm) (Or.inl hk₂) hk₁
      · rcases mem_iUnion.mp hV2 with ⟨k₂, hk₂⟩
        exact Set.disjoint_left.mp (hVs_disj_other _ _ β₁ (by rw [hj_hit]; exact hne.symm)) hk₂
          (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k₁, hk₁⟩))))
    · rcases mem_iUnion.mp hG1 with ⟨k₁, hk₁⟩
      rcases (OutB β₂).hbody hy2 with ((hB2 | hT2) | hG2) | hV2
      · rcases hB2 with ⟨p₂, -, rfl⟩
        exact Set.disjoint_left.mp ((HData _).hGtgt_disj_allC _) (Or.inl hk₁)
          (mem_iUnion.mpr ⟨β₂, hCsc_sub_B3 β₂ ⟨p₂, rfl⟩⟩)
      · rcases mem_iUnion.mp hT2 with ⟨k₂, hk₂⟩
        exact Set.disjoint_left.mp (hGtgt_disj_tube_glob _ _ _ _ (hHit_ne β₁ β₂ hne k₁ k₂)) (Or.inl hk₁) hk₂
      · rcases mem_iUnion.mp hG2 with ⟨k₂, hk₂⟩
        exact Set.disjoint_left.mp (hGtgt_car_pw_glob _ _ _ _ (hHit_ne β₁ β₂ hne k₁ k₂)) (Or.inl hk₁) (Or.inl hk₂)
      · rcases mem_iUnion.mp hV2 with ⟨k₂, hk₂⟩
        exact Set.disjoint_left.mp (hVs_disj_other _ _ β₁ (by rw [hj_hit]; exact hne.symm)) hk₂
          (Or.inl (Or.inr (mem_iUnion.mpr ⟨k₁, hk₁⟩)))
    · rcases mem_iUnion.mp hV1 with ⟨k₁, hk₁⟩
      exact Set.disjoint_left.mp (hVs_disj_other _ _ β₂ (by rw [hj_hit]; exact hne)) hk₁ ((OutB β₂).hbody hy2)
  have hGin_caps_disj_otherBody (β₁ β₂ : B) (hne : β₁ ≠ β₂) :
      Disjoint (G_in β₁).capsCarrier (G_in β₂).bodyCarrier := by
    rw [Set.disjoint_left]; intro y hyC hyB2
    have hc := (OutB β₁).hcaps hyC
    by_cases hm0 : m_β β₁ = 0
    · simp only [hm0, ↓reduceIte] at hc
      have hyB3 : y ∈ Set.range (C_B3 β₁).disc.framing := hCsc_sub_B3 β₁ (image_subset_range _ _ hc)
      rcases (OutB β₂).hbody hyB2 with ((hB2 | hT2) | hG2) | hV2
      · rcases hB2 with ⟨p₂, -, rfl⟩
        exact Set.disjoint_left.mp (hCB_pw hne) hyB3 (hCsc_sub_B3 β₂ ⟨p₂, rfl⟩)
      · rcases mem_iUnion.mp hT2 with ⟨k₂, hk₂⟩
        have hB1 : y ∈ Base β₁ := by
          rcases hc with ⟨p₁, -, rfl⟩; exact ⟨p₁, fun k => Fin.elim0 (hm0 ▸ k), rfl⟩
        exact Set.disjoint_left.mp (hBase_disj_otherTube _ _ β₁ (by rw [hj_hit]; exact hne.symm)) hB1 hk₂
      · rcases mem_iUnion.mp hG2 with ⟨k₂, hk₂⟩
        exact Set.disjoint_left.mp ((HData _).hGtgt_disj_allC _) (Or.inl hk₂) (mem_iUnion.mpr ⟨β₁, hyB3⟩)
      · rcases mem_iUnion.mp hV2 with ⟨k₂, hk₂⟩
        have hB1 : y ∈ Base β₁ := by
          rcases hc with ⟨p₁, -, rfl⟩; exact ⟨p₁, fun k => Fin.elim0 (hm0 ▸ k), rfl⟩
        exact Set.disjoint_left.mp (hVs_disj_other _ _ β₁ (by rw [hj_hit]; exact hne.symm)) hk₂
          (Or.inl (Or.inl (Or.inl hB1)))
    · simp only [hm0, ↓reduceIte] at hc
      rcases mem_iUnion.mp hc with ⟨k₁, hk₁⟩
      rcases (OutB β₂).hbody hyB2 with ((hB2 | hT2) | hG2) | hV2
      · rcases hB2 with ⟨p₂, -, rfl⟩
        exact Set.disjoint_left.mp ((HData _).hGtgt_disj_allC _) (Or.inr hk₁)
          (mem_iUnion.mpr ⟨β₂, hCsc_sub_B3 β₂ ⟨p₂, rfl⟩⟩)
      · rcases mem_iUnion.mp hT2 with ⟨k₂, hk₂⟩
        exact Set.disjoint_left.mp (hGtgt_disj_tube_glob _ _ _ _ (hHit_ne β₁ β₂ hne k₁ k₂)) (Or.inr hk₁) hk₂
      · rcases mem_iUnion.mp hG2 with ⟨k₂, hk₂⟩
        exact Set.disjoint_left.mp (hGtgt_car_pw_glob _ _ _ _ (hHit_ne β₁ β₂ hne k₁ k₂)) (Or.inr hk₁) (Or.inl hk₂)
      · rcases mem_iUnion.mp hV2 with ⟨k₂, hk₂⟩
        exact Set.disjoint_left.mp (hVs_disj_Gtgt_glob _ _ _ _ (hHit_ne β₁ β₂ hne k₁ k₂).symm) hk₂ (Or.inr hk₁)
  have hGin_caps_pw : Pairwise fun β₁ β₂ : B => Disjoint (G_in β₁).capsCarrier (G_in β₂).capsCarrier := by
    intro β₁ β₂ hne; rw [Set.disjoint_left]; intro y hy1 hy2
    have h1 := (OutB β₁).hcaps hy1; have h2 := (OutB β₂).hcaps hy2
    by_cases hm1 : m_β β₁ = 0 <;> by_cases hm2 : m_β β₂ = 0
    · simp only [hm1, hm2, ↓reduceIte] at h1 h2
      exact Set.disjoint_left.mp (hCB_pw hne) (hCsc_sub_B3 β₁ (image_subset_range _ _ h1))
        (hCsc_sub_B3 β₂ (image_subset_range _ _ h2))
    · simp only [hm1, hm2, ↓reduceIte] at h1 h2
      rcases mem_iUnion.mp h2 with ⟨k₂, hk₂⟩
      exact Set.disjoint_left.mp (hCB_disj_UA1 β₁ _)
        (hCsc_sub_B3 β₁ (image_subset_range _ _ h1)) ((HData _).hGtgt_caps_sub_UA1 _ hk₂)
    · simp only [hm1, hm2, ↓reduceIte] at h1 h2
      rcases mem_iUnion.mp h1 with ⟨k₁, hk₁⟩
      exact Set.disjoint_left.mp (hCB_disj_UA1 β₂ _)
        (hCsc_sub_B3 β₂ (image_subset_range _ _ h2)) ((HData _).hGtgt_caps_sub_UA1 _ hk₁)
    · simp only [hm1, hm2, ↓reduceIte] at h1 h2
      rcases mem_iUnion.mp h1 with ⟨k₁, hk₁⟩; rcases mem_iUnion.mp h2 with ⟨k₂, hk₂⟩
      exact Set.disjoint_left.mp (hGtgt_car_pw_glob _ _ _ _ (hHit_ne β₁ β₂ hne k₁ k₂)) (Or.inr hk₁) (Or.inr hk₂)
  have hGin_car_pw : Pairwise fun β₁ β₂ : B => Disjoint (G_in β₁).carrier (G_in β₂).carrier :=
    fun β₁ β₂ hne =>
      ((hGin_body_pw hne).union_right (hGin_caps_disj_otherBody β₂ β₁ hne.symm).symm).union_left
        ((hGin_caps_disj_otherBody β₁ β₂ hne).union_right (hGin_caps_pw hne))
  have hGin_car_sub (β : B) : (G_in β).carrier ⊆
      Set.range (C_in β).disc.framing ∪
        ⋃ (h : H) (_ : (Set.range (C_B3 β).disc.framing ∩ O_F h).Nonempty), W_h h := by
    have hHit_mem (k : Fin (m_β β)) : (Set.range (C_B3 β).disc.framing ∩ O_F (h_cap β k)).Nonempty :=
      ⟨(C_in β).disc.core (x_cap β k), hCin_sub_B3 β ((C_in β).disc.range_core_subset ⟨x_cap β k, rfl⟩),
        hCore_sub_OF _ (hhcap β k)⟩
    rintro y (hyB | hyC)
    · rcases (OutB β).hbody hyB with ((hB | hT) | hG) | hV
      · exact Or.inl (hCsc_sub_in β (image_subset_range _ _ hB))
      · rcases mem_iUnion.mp hT with ⟨k, hk⟩
        exact Or.inr (mem_iUnion₂.mpr ⟨h_cap β k, hHit_mem k, hOF_sub_W _ ((HData _).hTube_sub _ hk).1.1⟩)
      · rcases mem_iUnion.mp hG with ⟨k, hk⟩
        exact Or.inr (mem_iUnion₂.mpr ⟨h_cap β k, hHit_mem k, ((HData _).hGtgt_car_sub_W _ (Or.inl hk)).1⟩)
      · rcases mem_iUnion.mp hV with ⟨k, hk⟩
        exact Or.inr (mem_iUnion₂.mpr ⟨h_cap β k, hHit_mem k, hOF_sub_W _ (hVs_sub_U _ _ hk).1⟩)
    · have hc := (OutB β).hcaps hyC
      by_cases hm0 : m_β β = 0
      · simp only [hm0, ↓reduceIte] at hc
        exact Or.inl (hCsc_sub_in β (image_subset_range _ _ hc))
      · simp only [hm0, ↓reduceIte] at hc
        rcases mem_iUnion.mp hc with ⟨k, hk⟩
        exact Or.inr (mem_iUnion₂.mpr ⟨h_cap β k, hHit_mem k, hUA1_sub_W _ ((HData _).hGtgt_caps_sub_UA1 _ hk)⟩)
  -- Step 6: Re-attach the outer annulus `{r_gl β ≤ ‖u‖ ≤ 1}` of `(C_orig β).subCap 0 (η β)`
  -- inside pairwise-disjoint open seam neighborhoods `V_seam_out β` (`M2_04A`)!
  let Z_allTubes_all : Set M := ⋃ h : H, ⋃ j : Fin (m_h h), tubeOf h j
  have hZallTubes_cl : IsClosed Z_allTubes_all :=
    (hOF_lf.subset fun h => iUnion_subset fun j => fun _ hy => ((HData h).hTube_sub j hy).1.1).isClosed_iUnion
      fun h => isClosed_iUnion_of_finite fun j => (htubeOf_cpt h j).isClosed
  let Z_allGtgt_all : Set M := ⋃ h : H, ⋃ j : Fin (m_h h), ((HData h).G_tgt j).carrier
  have hZallGtgt_cl : IsClosed Z_allGtgt_all :=
    (hWh_lf.subset fun h => iUnion_subset fun j => ((HData h).hGtgt_car_sub_W j).trans sdiff_subset).isClosed_iUnion
      fun h => isClosed_iUnion_of_finite fun j => (m2_04c1_isCompact_carrier _).isClosed
  let Z_allVs_cl : Set M := ⋃ h : H, ⋃ j : Fin (m_h h), closure ((SeamN h).V_s j)
  have hZallVs_cl : IsClosed Z_allVs_cl :=
    (hOF_lf.subset fun h => iUnion_subset fun j => (((SeamN h).hclosure_sub j).trans sdiff_subset).trans sdiff_subset).isClosed_iUnion
      fun h => isClosed_iUnion_of_finite fun j => isClosed_closure
  have hGin_lf_caps : LocallyFinite fun β : B => (G_in β).capsCarrier := by
    intro x
    obtain ⟨U1, hU1, hfin1⟩ := hCB_lf x
    obtain ⟨U2, hU2, hfin2⟩ := hWh_lf x
    refine ⟨U1 ∩ U2, Filter.inter_mem hU1 hU2, ?_⟩
    refine (hfin1.union (hfin2.biUnion fun h _ => hCB_finB h)).subset ?_
    rintro β ⟨y, hyC, hy1, hy2⟩
    rcases hGin_car_sub β (Or.inr hyC) with hyIn | hyW
    · exact Or.inl ⟨y, hCin_sub_B3 β hyIn, hy1⟩
    · rcases mem_iUnion₂.mp hyW with ⟨h, hHit, hyWh⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨h, ⟨y, hyWh, hy2⟩, hHit⟩)
  let Z_allCaps : Set M := ⋃ β : B, (G_in β).capsCarrier
  have hZallCaps_cl : IsClosed Z_allCaps :=
    hGin_lf_caps.isClosed_iUnion fun β => (m2_04c1_isCompact_capsCarrier (G_in β)).isClosed
  let Z_otherCap (β : B) : Set M := ⋃ β' : B, if β' = β then ∅ else Set.range (C_B3 β').disc.framing
  have hZotherCap_cl (β : B) : IsClosed (Z_otherCap β) :=
    (hCB_lf.subset fun β' => by split_ifs; exact empty_subset _; exact Subset.rfl).isClosed_iUnion
      fun β' => by split_ifs; exact isClosed_empty; exact (isCompact_range (C_B3 β').disc.framing.continuous).isClosed
  let Seam_out (β : B) : Set M := Set.range (b_in β).map
  have hSeamOut_sub_Ann (β : B) : Seam_out β ⊆ Ann β := by
    rintro _ ⟨pa, rfl⟩
    let q : StandardHandle := (⟨r_gl β • pa.1.1.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrgl_pos β), mem_sphere_zero_iff_norm.mp pa.2, mul_one]
      exact (hrgl_lt β).le)⟩, pa.1.2)
    refine ⟨q, by
      change r_gl β ≤ ‖r_gl β • pa.1.1.1‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrgl_pos β), mem_sphere_zero_iff_norm.mp pa.2, mul_one], ?_⟩
    rw [(InB β).hb_in pa, ← (C_B3 β).disc.extMap_eq q]; congr 1; simp [affDisc4D, handleToEuc4, q]
  have hSeamOut_sub_open (β : B) :
      Seam_out β ⊆ (C_B3 β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rintro _ ⟨pa, rfl⟩
    let q : StandardHandle := (⟨r_gl β • pa.1.1.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrgl_pos β), mem_sphere_zero_iff_norm.mp pa.2, mul_one]
      exact (hrgl_lt β).le)⟩, pa.1.2)
    refine ⟨q, mem_ball_zero_iff.mpr (by
      change ‖r_gl β • pa.1.1.1‖ < 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrgl_pos β), mem_sphere_zero_iff_norm.mp pa.2, mul_one]
      exact hrgl_lt β), ?_⟩
    rw [(InB β).hb_in pa, ← (C_B3 β).disc.extMap_eq q]; congr 1; simp [affDisc4D, handleToEuc4, q]
  let U_out (β : B) : Set M :=
    V_cap β \ (K ∪ Z_forb ∪ Z_core ∪ Z_allTubes_all ∪ Z_allGtgt_all ∪ Z_allVs_cl ∪ Z_otherCap β ∪ Z_allCaps)
  have hUout_open (β : B) : IsOpen (U_out β) :=
    (hVcap_open β).sdiff (((((((hK_cl.union hZforb_cl).union hZcore_cl).union hZallTubes_cl).union
      hZallGtgt_cl).union hZallVs_cl).union (hZotherCap_cl β)).union hZallCaps_cl)
  have hSeamOut_sub_Uout (β : B) : Seam_out β ⊆ U_out β := fun y hy => by
    have hyAnn : y ∈ Ann β := hSeamOut_sub_Ann β hy
    have hyB3 : y ∈ Set.range (C_B3 β).disc.framing := image_subset_range _ _ hyAnn
    refine ⟨hVcap_sub β hyB3, ?_⟩
    rintro (((((((hK | hF) | hC) | hTb) | hGt) | hVs) | hOC) | hCap)
    · exact Set.disjoint_left.mp (C_B3 β).disc.disjoint_K hyB3 hK
    · exact Set.disjoint_left.mp (hCB_open_disj_forb β) (hSeamOut_sub_open β hy) hF
    · rcases mem_iUnion.mp hC with ⟨h, hh⟩
      exact Set.disjoint_left.mp (hbin_disj_core β h) hy hh
    · rcases mem_iUnion.mp hTb with ⟨h, hTb'⟩; rcases mem_iUnion.mp hTb' with ⟨j, hj⟩
      exact ((HData h).hTube_sub j hj).2 (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨β, hyAnn⟩)))))
    · rcases mem_iUnion.mp hGt with ⟨h, hGt'⟩; rcases mem_iUnion.mp hGt' with ⟨j, hj⟩
      exact Set.disjoint_left.mp ((HData h).hGtgt_disj_allC j) hj (mem_iUnion.mpr ⟨β, hyB3⟩)
    · rcases mem_iUnion.mp hVs with ⟨h, hVs'⟩; rcases mem_iUnion.mp hVs' with ⟨j, hj⟩
      exact ((SeamN h).hclosure_sub j hj).1.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨β, hyAnn⟩)))))))
    · rcases mem_iUnion.mp hOC with ⟨β', hβ'⟩
      split_ifs at hβ' with heq
      · exact hβ'
      · exact Set.disjoint_left.mp (hCB_pw (Ne.symm heq)) hyB3 hβ'
    · rcases mem_iUnion.mp hCap with ⟨β', hβ'⟩
      by_cases heq : β' = β
      · subst heq
        have hc := (OutB β').hcaps hβ'
        by_cases hm0 : m_β β' = 0
        · simp only [hm0, ↓reduceIte] at hc
          have hOpen : y ∈ (C_in β').disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
            hCsc_open_sub_in β' (image_mono (by exact fun _ hp => hp.1) hc)
          rcases hOpen with ⟨p, hp, rfl⟩
          rcases hy with ⟨pa, hpa⟩
          rw [← (C_in β').disc.agrees_boundary pa] at hpa
          have hpq := (InB β').hinj hpa
          have h1 : ‖(p.1 : Euc2)‖ = 1 := by rw [← hpq]; exact mem_sphere_zero_iff_norm.mp pa.2
          have hlt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
          linarith
        · simp only [hm0, ↓reduceIte] at hc
          rcases mem_iUnion.mp hc with ⟨k, hk⟩
          exact Set.disjoint_left.mp (hCB_disj_UA1 β' _) hyB3 ((HData _).hGtgt_caps_sub_UA1 _ hk)
      · exact Set.disjoint_left.mp (hGin_caps_disj_otherBody β' β heq) hβ'
          (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_in β) hy)
  let U_out_s (β : B) : Set M := U_out β \ Z_surf
  have hUouts_open (β : B) : IsOpen (U_out_s β) := (hUout_open β).sdiff hZsurf_cl
  have hSeamOut_sub_Uouts (β : B) : Seam_out β ⊆ U_out_s β := fun y hy =>
    ⟨hSeamOut_sub_Uout β hy, fun hyS => by
      rcases mem_iUnion.mp (hZsurf_CB_open β ⟨hSeamOut_sub_open β hy, hyS⟩) with ⟨h, hh⟩
      exact Set.disjoint_left.mp (hbin_disj_core β h) hy hh⟩
  obtain ⟨V_seam_out, hVso_open, hVso_seam, hVso_Us, hVso_pw⟩ :=
    step1_locallyFinite_disjoint_open_nbhds Seam_out U_out_s
      (fun β => isCompact_range (b_in β).isEmbedding.continuous) hUouts_open hSeamOut_sub_Uouts
      (fun β₁ β₂ hne => (hCB_pw hne).mono ((hSeamOut_sub_Ann β₁).trans (image_subset_range _ _))
        ((hSeamOut_sub_Ann β₂).trans (image_subset_range _ _)))
      (hCB_lf.subset fun β => (hSeamOut_sub_Ann β).trans (image_subset_range _ _))
  have hVso_U (β : B) : V_seam_out β ⊆ U_out β := (hVso_Us β).trans sdiff_subset
  have hVso_disj_Zsurf (β : B) : Disjoint (V_seam_out β) Z_surf :=
    Set.disjoint_left.mpr fun _ hyV hyS => (hVso_Us β hyV).2 hyS
  -- Apply `M2_04A` + `M2_04B` per cap `β : B`!
  have hGex_ex : ∀ β : B,
      ∃ (b_ex : FramedDiskBoundary M K) (G_ex : SmoothModelGrope4D b_ex 4),
        ((G_ex.stage.baseMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          ((C_orig β).disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Set.range b_ex.map ⊆ Set.range ((b_orig β).subDisc (α := 0) (by norm_num) (hη0 β) (hη32 β)).map ∧
        G_ex.bodyCarrier ⊆ (G_in β).bodyCarrier ∪ Ann β ∪ V_seam_out β ∧
        G_ex.bodyCarrier \ Set.range b_ex.map ⊆
          ((G_in β).bodyCarrier ∪ Ann β ∪ V_seam_out β) \
            Set.range ((b_orig β).subDisc (α := 0) (by norm_num) (hη0 β) (hη32 β)).map ∧
        G_ex.capsCarrier = (G_in β).capsCarrier ∧
        G_ex.openCapsCarrier = (G_in β).openCapsCarrier := fun β => by
    let C_sub := (C_orig β).subCap (α := 0) (by norm_num) (hη0 β) (hη32 β)
    have hCsub_eq_B3 : ∀ p : StandardHandle, r_gl β ≤ ‖(p.1 : Euc2)‖ →
        C_sub.disc.framing p = (C_B3 β).disc.framing p := fun p hp => by
      rw [← C_sub.disc.extMap_eq p, m2_04c2_subCap_zero_extMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact (hCB_outer β p ((hrgl_gt_in β).le.trans hp)).symm
    have hCsub_ann_eq : C_sub.disc.framing '' {p : StandardHandle | r_gl β ≤ ‖(p.1 : Euc2)‖} = Ann β := by
      ext y; constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, (hCsub_eq_B3 p hp).symm⟩
      · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, hCsub_eq_B3 p hp⟩
    have hCsub_inj_ann : Set.InjOn C_sub.disc.framing {p : StandardHandle | r_gl β ≤ ‖(p.1 : Euc2)‖} := by
      intro p₁ hp₁ p₂ hp₂ hEq
      rw [hCsub_eq_B3 p₁ hp₁, hCsub_eq_B3 p₂ hp₂] at hEq
      exact hCB_inj β hEq
    have hb_in_eq : ∀ p : attachingRegion,
        (b_in β).map p = C_sub.disc.extMap (euc2ProdToEuc4 (r_gl β • p.1.1.1, (1 : ℝ) • p.1.2.1)) := fun p => by
      let q : StandardHandle := (⟨r_gl β • p.1.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrgl_pos β), mem_sphere_zero_iff_norm.mp p.2, mul_one]
        exact (hrgl_lt β).le)⟩, p.1.2)
      have hq_ge : r_gl β ≤ ‖(q.1 : Euc2)‖ := by
        change r_gl β ≤ ‖r_gl β • p.1.1.1‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrgl_pos β), mem_sphere_zero_iff_norm.mp p.2, mul_one]
      rw [(InB β).hb_in p, show affDisc4D 0 (r_gl β) (handleToEuc4 p.1) = handleToEuc4 q by
        simp [affDisc4D, handleToEuc4, q], (C_B3 β).disc.extMap_eq q, ← hCsub_eq_B3 q hq_ge,
        ← C_sub.disc.extMap_eq q]
      simp [handleToEuc4, q]
    have hGin_inter_ann : (G_in β).bodyCarrier ∩ Ann β = Seam_out β := by
      apply Subset.antisymm
      · intro y ⟨hyG, hyA⟩
        rcases (OutB β).hbody hyG with ((hB | hT) | hG) | hV
        · have hyIn : y ∈ Set.range (C_in β).disc.framing := hCsc_sub_in β (image_subset_range _ _ hB)
          rw [(InB β).hrng] at hyIn
          rcases hyIn with ⟨p₁, hp₁, hEq₁⟩; rcases hyA with ⟨p₂, hp₂, hEq₂⟩
          have hpEq := hCB_inj β (hEq₁.trans hEq₂.symm)
          subst hpEq
          have hnorm : ‖(p₁.1 : Euc2)‖ = r_gl β := le_antisymm hp₁ hp₂
          let u1 : Euc2 := (r_gl β)⁻¹ • p₁.1.1
          have hu1 : ‖u1‖ = 1 := by
            dsimp [u1]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hrgl_pos β), hnorm,
              inv_mul_cancel₀ (hrgl_pos β).ne']
          let pa : attachingRegion := ⟨(⟨u1, mem_closedBall_zero_iff.mpr hu1.le⟩, p₁.2),
            mem_sphere_zero_iff_norm.mpr hu1⟩
          refine ⟨pa, ?_⟩
          rw [(InB β).hb_in pa, ← hEq₁, ← (C_B3 β).disc.extMap_eq p₁]
          congr 1; simp only [affDisc4D, handleToEuc4, pa, u1, euc4ToEuc2Prod_euc2ProdToEuc4,
            zero_add, smul_smul, mul_inv_cancel₀ (hrgl_pos β).ne', one_smul]
        · rcases mem_iUnion.mp hT with ⟨k, hk⟩
          exact False.elim (((HData _).hTube_sub _ hk).2 (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨β, hyA⟩))))))
        · rcases mem_iUnion.mp hG with ⟨k, hk⟩
          exact False.elim (((HData _).hGtgt_body_sub_W _ hk).2 (Or.inr (Or.inr (mem_iUnion.mpr ⟨β, hyA⟩))))
        · rcases mem_iUnion.mp hV with ⟨k, hk⟩
          exact False.elim ((hVs_sub_U _ _ hk).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨β, hyA⟩))))))))
      · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_in β)) (hSeamOut_sub_Ann β)
    have hGin_open_disj_ann : Disjoint (G_in β).openCapsCarrier (Ann β) := by
      rw [Set.disjoint_left]; intro y hyO hyA
      have ho := (OutB β).hopenCaps hyO
      by_cases hm0 : m_β β = 0
      · simp only [hm0, ↓reduceIte] at ho
        have hOpen : y ∈ (C_in β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
          hCsc_open_sub_in β (image_mono (by exact fun _ hp => hp.1) ho)
        rw [(InB β).hopen] at hOpen
        rcases hOpen with ⟨p₁, hp₁, hEq₁⟩; rcases hyA with ⟨p₂, hp₂, hEq₂⟩
        have hpEq := hCB_inj β (hEq₁.trans hEq₂.symm); subst hpEq
        have hlt : ‖(p₁.1 : Euc2)‖ < r_gl β := hp₁
        have hge : r_gl β ≤ ‖(p₁.1 : Euc2)‖ := hp₂
        linarith
      · simp only [hm0, ↓reduceIte] at ho
        rcases mem_iUnion.mp ho with ⟨k, hk⟩
        exact Set.disjoint_left.mp (hCB_disj_UA1 β _) (image_subset_range _ _ hyA)
          ((HData _).hGtgt_open_sub_UA1 _ hk)
    obtain ⟨G_thin, R_col, hRcol_lt, hCol_thin, hGthin_body, hGthin_caps, hGthin_open⟩ :=
      p1bStep3_uniDrv_grope_attach_outerAnnulus_rampNormal C_sub
        (hrgl_lo β) (hrgl_lt β) zero_lt_one le_rfl hCsub_inj_ann hb_in_eq (G_in β)
        (hCsub_ann_eq.symm ▸ hGin_inter_ann)
        (hCsub_ann_eq.symm ▸ hGin_open_disj_ann)
        (V_seam_out β) (hVso_open β) (hVso_seam β)
        (Set.disjoint_left.mpr fun _ hyV hK => (hVso_U β hyV).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hK))))))))
        (Set.disjoint_left.mpr fun _ hyV hyO => (hVso_U β hyV).2 (Or.inr (mem_iUnion.mpr ⟨β, step1_grope_openCaps_sub_caps _ hyO⟩)))
    obtain ⟨b_ex, G_ex, hCol_ex, hbex_sub, hGex_body, hGex_sdiff, hGex_caps, hGex_open, -⟩ :=
      p1bStep3_uniDrv_grope_restore_exactCollar_subDisc (C_orig β) (hη0 β) (hη32 β) hRcol_lt G_thin
        (fun z hz => by rw [hCol_thin z hz, m2_04c2_subCap_zero_extMap])
    rw [hCsub_ann_eq] at hGthin_body
    exact ⟨b_ex, G_ex, hCol_ex, hbex_sub, hGex_body.trans hGthin_body,
      hGex_sdiff.trans (sdiff_subset_sdiff_left hGthin_body),
      hGex_caps.trans hGthin_caps, hGex_open.trans hGthin_open⟩
  choose b_ex G_ex hCol_ex hbex_sub hGex_body hGex_sdiff hGex_caps hGex_open using hGex_ex
  -- Step 7: Verify all 7 global conclusions for `G_ex`!
  have hGex_car_pw : Pairwise fun β₁ β₂ : B => Disjoint (G_ex β₁).carrier (G_ex β₂).carrier := by
    intro β₁ β₂ hne; rw [Set.disjoint_left]; intro y hy1 hy2
    have hPiece_disj_other (α₁ α₂ : B) (hneq : α₁ ≠ α₂) (z : M)
        (hz1 : z ∈ (G_in α₁).bodyCarrier ∪ Ann α₁ ∪ V_seam_out α₁)
        (hz2 : z ∈ (G_in α₂).bodyCarrier ∪ Ann α₂ ∪ V_seam_out α₂) : False := by
      rcases hz1 with (hB1 | hA1) | hV1
      · rcases hz2 with (hB2 | hA2) | hV2
        · exact Set.disjoint_left.mp (hGin_body_pw hneq) hB1 hB2
        · rcases (OutB α₁).hbody hB1 with ((h1 | h1) | h1) | h1
          · exact Set.disjoint_left.mp (hCB_pw hneq) (hCsc_sub_B3 α₁ (image_subset_range _ _ h1)) (image_subset_range _ _ hA2)
          · rcases mem_iUnion.mp h1 with ⟨k, hk⟩
            exact ((HData _).hTube_sub _ hk).2 (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨α₂, hA2⟩)))))
          · rcases mem_iUnion.mp h1 with ⟨k, hk⟩
            exact ((HData _).hGtgt_body_sub_W _ hk).2 (Or.inr (Or.inr (mem_iUnion.mpr ⟨α₂, hA2⟩)))
          · rcases mem_iUnion.mp h1 with ⟨k, hk⟩
            exact (hVs_sub_U _ _ hk).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨α₂, hA2⟩)))))))
        · rcases (OutB α₁).hbody hB1 with ((h1 | h1) | h1) | h1
          · exact (hVso_U α₂ hV2).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨α₁, by simp [hneq, hCsc_sub_B3 α₁ (image_subset_range _ _ h1)]⟩)))
          · rcases mem_iUnion.mp h1 with ⟨k, hk⟩
            exact (hVso_U α₂ hV2).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨_, hk⟩⟩))))))
          · rcases mem_iUnion.mp h1 with ⟨k, hk⟩
            exact (hVso_U α₂ hV2).2 (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨_, Or.inl hk⟩⟩)))))
          · rcases mem_iUnion.mp h1 with ⟨k, hk⟩
            exact (hVso_U α₂ hV2).2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨_, subset_closure hk⟩⟩))))
      · rcases hz2 with (hB2 | hA2) | hV2
        · rcases (OutB α₂).hbody hB2 with ((h2 | h2) | h2) | h2
          · exact Set.disjoint_left.mp (hCB_pw hneq) (image_subset_range _ _ hA1) (hCsc_sub_B3 α₂ (image_subset_range _ _ h2))
          · rcases mem_iUnion.mp h2 with ⟨k, hk⟩
            exact ((HData _).hTube_sub _ hk).2 (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨α₁, hA1⟩)))))
          · rcases mem_iUnion.mp h2 with ⟨k, hk⟩
            exact ((HData _).hGtgt_body_sub_W _ hk).2 (Or.inr (Or.inr (mem_iUnion.mpr ⟨α₁, hA1⟩)))
          · rcases mem_iUnion.mp h2 with ⟨k, hk⟩
            exact (hVs_sub_U _ _ hk).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨α₁, hA1⟩)))))))
        · exact Set.disjoint_left.mp (hCB_pw hneq) (image_subset_range _ _ hA1) (image_subset_range _ _ hA2)
        · exact (hVso_U α₂ hV2).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨α₁, by simp [hneq, image_subset_range _ _ hA1]⟩)))
      · rcases hz2 with (hB2 | hA2) | hV2
        · rcases (OutB α₂).hbody hB2 with ((h2 | h2) | h2) | h2
          · exact (hVso_U α₁ hV1).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨α₂, by simp [hneq.symm, hCsc_sub_B3 α₂ (image_subset_range _ _ h2)]⟩)))
          · rcases mem_iUnion.mp h2 with ⟨k, hk⟩
            exact (hVso_U α₁ hV1).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨_, hk⟩⟩))))))
          · rcases mem_iUnion.mp h2 with ⟨k, hk⟩
            exact (hVso_U α₁ hV1).2 (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨_, Or.inl hk⟩⟩)))))
          · rcases mem_iUnion.mp h2 with ⟨k, hk⟩
            exact (hVso_U α₁ hV1).2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨_, subset_closure hk⟩⟩))))
        · exact (hVso_U α₁ hV1).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨α₂, by simp [hneq.symm, image_subset_range _ _ hA2]⟩)))
        · exact Set.disjoint_left.mp (hVso_pw hneq) hV1 hV2
    have hCap_disj_other (α₁ α₂ : B) (hneq : α₁ ≠ α₂) (z : M)
        (hzC : z ∈ (G_in α₁).capsCarrier)
        (hzB : z ∈ (G_in α₂).bodyCarrier ∪ Ann α₂ ∪ V_seam_out α₂) : False := by
      rcases hzB with (hB2 | hA2) | hV2
      · exact Set.disjoint_left.mp (hGin_caps_disj_otherBody α₁ α₂ hneq) hzC hB2
      · have hc := (OutB α₁).hcaps hzC
        by_cases hm0 : m_β α₁ = 0
        · simp only [hm0, ↓reduceIte] at hc
          exact Set.disjoint_left.mp (hCB_pw hneq) (hCsc_sub_B3 α₁ (image_subset_range _ _ hc)) (image_subset_range _ _ hA2)
        · simp only [hm0, ↓reduceIte] at hc
          rcases mem_iUnion.mp hc with ⟨k, hk⟩
          exact Set.disjoint_left.mp (hCB_disj_UA1 α₂ _) (image_subset_range _ _ hA2) ((HData _).hGtgt_caps_sub_UA1 _ hk)
      · exact (hVso_U α₂ hV2).2 (Or.inr (mem_iUnion.mpr ⟨α₁, hzC⟩))
    rcases hy1 with hyB1 | hyC1
    · rcases hy2 with hyB2 | hyC2
      · exact hPiece_disj_other β₁ β₂ hne y (hGex_body β₁ hyB1) (hGex_body β₂ hyB2)
      · rw [hGex_caps β₂] at hyC2; exact hCap_disj_other β₂ β₁ hne.symm y hyC2 (hGex_body β₁ hyB1)
    · rw [hGex_caps β₁] at hyC1
      rcases hy2 with hyB2 | hyC2
      · exact hCap_disj_other β₁ β₂ hne y hyC1 (hGex_body β₂ hyB2)
      · rw [hGex_caps β₂] at hyC2; exact Set.disjoint_left.mp (hGin_caps_pw hne) hyC1 hyC2
  have hGex_car_sub (β : B) : (G_ex β).carrier ⊆
      V_cap β ∪ ⋃ (h : H) (_ : (Set.range (C_B3 β).disc.framing ∩ O_F h).Nonempty), W_h h := by
    rintro y (hyB | hyC)
    · rcases hGex_body β hyB with (hGin | hAnn) | hVso
      · rcases hGin_car_sub β (Or.inl hGin) with hIn | hW
        · exact Or.inl (hVcap_sub β (hCin_sub_B3 β hIn))
        · exact Or.inr hW
      · exact Or.inl (hVcap_sub β (image_subset_range _ _ hAnn))
      · exact Or.inl (hVso_U β hVso).1
    · rw [hGex_caps β] at hyC
      rcases hGin_car_sub β (Or.inr hyC) with hIn | hW
      · exact Or.inl (hVcap_sub β (hCin_sub_B3 β hIn))
      · exact Or.inr hW
  have hGex_lf : LocallyFinite fun β : B => (G_ex β).carrier := by
    intro x
    obtain ⟨U1, hU1, hfin1⟩ := hVcap_lf x
    obtain ⟨U2, hU2, hfin2⟩ := hWh_lf x
    refine ⟨U1 ∩ U2, Filter.inter_mem hU1 hU2, ?_⟩
    refine (hfin1.union (hfin2.biUnion fun h _ => hCB_finB h)).subset ?_
    rintro β ⟨y, hyG, hy1, hy2⟩
    rcases hGex_car_sub β hyG with hyV | hyW
    · exact Or.inl ⟨y, hyV, hy1⟩
    · rcases mem_iUnion₂.mp hyW with ⟨h, hHit, hyWh⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨h, ⟨y, hyWh, hy2⟩, hHit⟩)
  refine ⟨b_ex, G_ex, hCol_ex, hbex_sub, hGex_car_pw, ?_, hGex_car_sub, hGex_lf, ?_⟩
  · intro β₁ β₂
    by_cases hβ : β₁ = β₂
    · subst hβ; exact m2_04c1_openCaps_disj_body (G_ex β₁)
    · exact (hGex_car_pw hβ).mono ((step1_grope_openCaps_sub_caps _).trans subset_union_right) subset_union_left
  · intro β; rw [Set.disjoint_left]; rintro y ⟨hyB | hyC, hynb⟩ hBad
    · have hsd := hGex_sdiff β ⟨hyB, hynb⟩
      rcases hsd.1 with (hGin | hAnn) | hVso
      · rcases (OutB β).hbody hGin with ((hB | hT) | hG) | hV
        · rcases hBad with (hF | hS) | hC
          · rcases hB with ⟨p, -, rfl⟩
            have hyIn : (ScB β).C_sc.disc.framing p ∈ Set.range (C_in β).disc.framing := hCsc_sub_in β ⟨p, rfl⟩
            rw [(InB β).hrng] at hyIn
            rcases hyIn with ⟨q, hq, hqEq⟩
            exact Set.disjoint_left.mp (hCB_open_disj_forb β)
              ⟨q, mem_ball_zero_iff.mpr (lt_of_le_of_lt hq (hrgl_lt β)), hqEq⟩ hF
          · rcases hB with ⟨p, hp, rfl⟩
            have hyIn : (ScB β).C_sc.disc.framing p ∈ Set.range (C_in β).disc.framing := hCsc_sub_in β ⟨p, rfl⟩
            rw [(InB β).hrng] at hyIn
            rcases hyIn with ⟨q, hq, hqEq⟩
            exact Set.disjoint_left.mp (ScB β).hclear ⟨p, hp, rfl⟩
              (hZsurf_CB_open β ⟨⟨q, mem_ball_zero_iff.mpr (lt_of_le_of_lt hq (hrgl_lt β)), hqEq⟩, hS⟩)
          · exact Set.disjoint_left.mp (ScB β).hclear hB hC
        · rcases mem_iUnion.mp hT with ⟨k, hk⟩
          rcases hBad with (hF | hS) | hC
          · exact ((HData _).hTube_sub _ hk).2 (Or.inl (Or.inl (Or.inr (Or.inl hF))))
          · exact ((HData _).hTube_sub _ hk).2 (Or.inl (Or.inl (Or.inl
              (mem_iUnion.mpr ⟨_, hZsurf_OF_open _ ⟨((HData _).hTube_sub _ hk).1, hS⟩⟩))))
          · exact ((HData _).hTube_sub _ hk).2 (Or.inl (Or.inl (Or.inl hC)))
        · rcases mem_iUnion.mp hG with ⟨k, hk⟩
          rcases hBad with (hF | hS) | hC
          · exact ((HData _).hGtgt_body_sub_W _ hk).2 (Or.inr (Or.inl hF))
          · rcases ((HData _).hGtgt_body_sub_W _ hk).1 with hVe | hUa
            · exact ((HData _).hGtgt_body_sub_W _ hk).2 (Or.inl (mem_iUnion.mpr ⟨_, hZsurf_Vext _ ⟨hVe, hS⟩⟩))
            · exact Set.disjoint_left.mp (hZsurf_UA1 _) hUa hS
          · exact ((HData _).hGtgt_body_sub_W _ hk).2 (Or.inl hC)
        · rcases mem_iUnion.mp hV with ⟨k, hk⟩
          rcases hBad with (hF | hS) | hC
          · exact (hVs_sub_U _ _ hk).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl hF))))))
          · exact Set.disjoint_left.mp (hVs_disj_Zsurf _ _) hk hS
          · exact (hVs_sub_U _ _ hk).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hC)))))
      · rcases hBad with (hF | hS) | hC
        · rcases hAnn with ⟨p, hp, rfl⟩
          by_cases h1 : ‖(p.1 : Euc2)‖ < 1
          · exact Set.disjoint_left.mp (hCB_open_disj_forb β) ⟨p, mem_ball_zero_iff.mpr h1, rfl⟩ hF
          · have heq1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp h1)
            let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr heq1⟩
            exact hsd.2 ⟨pa, ((C_B3 β).disc.agrees_boundary pa).symm⟩
        · rcases hAnn with ⟨p, hp, rfl⟩
          by_cases h1 : ‖(p.1 : Euc2)‖ < 1
          · rcases mem_iUnion.mp (hZsurf_CB_open β ⟨⟨p, mem_ball_zero_iff.mpr h1, rfl⟩, hS⟩) with ⟨h, hh⟩
            exact Set.disjoint_left.mp (hCB_col_disj_core β h) ⟨p, (hrgl_gt_in β).le.trans hp, rfl⟩ hh
          · have heq1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp h1)
            let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr heq1⟩
            exact hsd.2 ⟨pa, ((C_B3 β).disc.agrees_boundary pa).symm⟩
        · rcases mem_iUnion.mp hC with ⟨h, hh⟩
          have hAnn' : y ∈ (C_B3 β).disc.framing '' {p : StandardHandle | r_in β ≤ ‖(p.1 : Euc2)‖} := by
            rcases hAnn with ⟨p, hp, rfl⟩
            exact ⟨p, (hrgl_gt_in β).le.trans hp, rfl⟩
          exact Set.disjoint_left.mp (hCB_col_disj_core β h) hAnn' hh
      · rcases hBad with (hF | hS) | hC
        · exact (hVso_U β hVso).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hF)))))))
        · exact Set.disjoint_left.mp (hVso_disj_Zsurf β) hVso hS
        · exact (hVso_U β hVso).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hC))))))
    · rw [hGex_caps β] at hyC
      have hc := (OutB β).hcaps hyC
      by_cases hm0 : m_β β = 0
      · simp only [hm0, ↓reduceIte] at hc
        rcases hBad with (hF | hS) | hC
        · exact Set.disjoint_left.mp (hCB_open_disj_forb β)
            (hCin_open_sub_B3 β (hCsc_open_sub_in β (image_mono (by exact fun _ hp => hp.1) hc))) hF
        · have hCmem := hZsurf_CB_open β
            ⟨hCin_open_sub_B3 β (hCsc_open_sub_in β (image_mono (by exact fun _ hp => hp.1) hc)), hS⟩
          rcases hc with ⟨p, -, rfl⟩
          exact Set.disjoint_left.mp (ScB β).hclear ⟨p, fun k => Fin.elim0 (hm0 ▸ k), rfl⟩ hCmem
        · rcases hc with ⟨p, -, rfl⟩
          exact Set.disjoint_left.mp (ScB β).hclear ⟨p, fun k => Fin.elim0 (hm0 ▸ k), rfl⟩ hC
      · simp only [hm0, ↓reduceIte] at hc
        rcases mem_iUnion.mp hc with ⟨k, hk⟩
        have hUA := (HData _).hGtgt_caps_sub_UA1 _ hk
        rcases hBad with (hF | hS) | hC
        · exact Set.disjoint_left.mp (hZforb_disj_UA1 _) hF hUA
        · exact Set.disjoint_left.mp (hZsurf_UA1 _) hUA hS
        · rcases mem_iUnion.mp hC with ⟨h', hh'⟩
          exact Set.disjoint_left.mp (hUA1_disj_OF _ h') hUA (hCore_sub_OF h' hh')

/-- Backward-compatible wrapper (`Z_surf := ∅`). -/
theorem p1bStep3_uniDrv_multiPatch_tube_h4_exactCollar
    (orient : SmoothOrientation4D M)
    {K : Set M} (hK_cl : IsClosed K) {H B : Type}
    {b_F : H → FramedDiskBoundary M K} (F_patch : ∀ h, CInfFramedDisc (b_F h))
    (hF_inj : ∀ h, Function.Injective (F_patch h).framing)
    (hF_bij : ∀ h (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((F_patch h).extMap (handleToEuc4 p)) ∘ (F_patch h).extMap) (handleToEuc4 p)))
    {b_ext : H → FramedDiskBoundary M K}
    (T_ext3 : ∀ h, SmoothModelGrope4D (b_ext h) 3)
    (D_ext : ∀ h, SmoothCap4D (b_ext h))
    (hT3_inter_D : ∀ h, SmoothModelGrope4D.bodyCarrier (T_ext3 h) ∩ Set.range (D_ext h).disc.framing = Set.range (b_ext h).map)
    (hT3_open_disj_D : ∀ h, Disjoint (SmoothModelGrope4D.openCapsCarrier (T_ext3 h)) (Set.range (D_ext h).disc.framing))
    (hD_inj : ∀ h, Set.InjOn (D_ext h).disc.framing Set.univ)
    (u₀ : H → Euc2) (hu₀_open : ∀ h, u₀ h ∈ OpenD2)
    (hHit₀ : ∀ h, (D_ext h).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
      (F_patch h).extMap (euc2ProdToEuc4 (u₀ h, 0)))
    (hUniq₀ : ∀ h (x : ClosedD2), (D_ext h).disc.core x ∈ Set.range (F_patch h).core →
      x = ⟨0, mem_closedBall_self zero_le_one⟩)
    (hTr₀ : ∀ h, IsManifoldTransverseAt 4 (discCoreMap4D (D_ext h).disc)
      (fun u : Euc2 => (F_patch h).extMap (euc2ProdToEuc4 (u, 0))) 0 (u₀ h))
    (W_h U_A1 V_ext O_F : H → Set M)
    (hWh_K : ∀ h, Disjoint (W_h h) K)
    (hWh_lf : LocallyFinite W_h)
    (hUA1_open : ∀ h, IsOpen (U_A1 h)) (hUA1_sub_W : ∀ h, U_A1 h ⊆ W_h h)
    (hT3_sub_UA1 : ∀ h, (T_ext3 h).carrier ⊆ U_A1 h)
    (hVext_open : ∀ h, IsOpen (V_ext h)) (hVext_sub_W : ∀ h, V_ext h ⊆ W_h h)
    (hD_sub_Vext : ∀ h, Set.range (D_ext h).disc.framing ⊆ V_ext h)
    (hOF_open : ∀ h, IsOpen (O_F h))
    (hF_sub_OF : ∀ h, Set.range (F_patch h).framing ⊆ O_F h)
    (hOF_sub_W : ∀ h, O_F h ⊆ W_h h)
    (hOF_pw : Pairwise fun h₁ h₂ : H => Disjoint (O_F h₁) (O_F h₂))
    (hOF_lf : LocallyFinite O_F)
    (hUA1_disj_OF : ∀ h₁ h₂ : H, Disjoint (U_A1 h₁) (O_F h₂))
    (hVU_pw : Pairwise fun h₁ h₂ : H => Disjoint (V_ext h₁ ∪ U_A1 h₁) (V_ext h₂ ∪ U_A1 h₂))
    (hD_disj_otherF : ∀ h₁ h₂ : H, h₁ ≠ h₂ →
      Disjoint (Set.range (D_ext h₁).disc.framing) (Set.range (F_patch h₂).framing))
    (Z_forb : Set M) (hZforb_cl : IsClosed Z_forb)
    (hZforb_disj_core : ∀ h, Disjoint Z_forb (Set.range (F_patch h).core))
    (hZforb_disj_UA1 : ∀ h, Disjoint Z_forb (U_A1 h))
    (hZforb_disj_Dext : ∀ h, Disjoint Z_forb (Set.range (D_ext h).disc.framing))
    {b_orig : B → FramedDiskBoundary M K} (C_orig : ∀ β, SmoothCap4D (b_orig β))
    (η : B → ℝ) (hη0 : ∀ β, 0 < η β) (hη32 : ∀ β, η β ≤ 1 / 32)
    (C_B3 : ∀ β, SmoothCap4D ((b_orig β).subDisc (α := 0) (by norm_num) (hη0 β) (hη32 β)))
    (r_in : B → ℝ) (hrin_lo : ∀ β, 1 / 2 ≤ r_in β) (hrin_lt : ∀ β, r_in β < 1)
    (hCB_outer : ∀ β (p : StandardHandle), r_in β ≤ ‖(p.1 : Euc2)‖ →
      (C_B3 β).disc.framing p = (C_orig β).disc.extMap (euc2ProdToEuc4 (p.1.1, η β • p.2.1)))
    (hCB_inj : ∀ β, Function.Injective (C_B3 β).disc.framing)
    (hCB_pw : Pairwise fun β₁ β₂ : B =>
      Disjoint (Set.range (C_B3 β₁).disc.framing) (Set.range (C_B3 β₂).disc.framing))
    (hCB_lf : LocallyFinite fun β : B => Set.range (C_B3 β).disc.framing)
    (V_cap : B → Set M) (hVcap_open : ∀ β, IsOpen (V_cap β))
    (hVcap_sub : ∀ β, Set.range (C_B3 β).disc.framing ⊆ V_cap β)
    (hVcap_lf : LocallyFinite V_cap)
    (hCB_col_disj_core : ∀ β h,
      Disjoint ((C_B3 β).disc.framing '' {p : StandardHandle | r_in β ≤ ‖(p.1 : Euc2)‖})
        (Set.range (F_patch h).core))
    (hCB_open_disj_forb : ∀ β,
      Disjoint ((C_B3 β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z_forb)
    (hCB_disj_UA1 : ∀ β h, Disjoint (Set.range (C_B3 β).disc.framing) (U_A1 h))
    (hCB_disj_Dext : ∀ β h, Disjoint (Set.range (C_B3 β).disc.framing) (Set.range (D_ext h).disc.framing))
    (hCB_hits_open : ∀ β h (x : ClosedD2), (C_B3 β).disc.core x ∈ Set.range (F_patch h).core →
      ∃ u ∈ OpenD2, (F_patch h).extMap (euc2ProdToEuc4 (u, 0)) = (C_B3 β).disc.core x)
    (hCB_tr : ∀ β h (x : ClosedD2) (u : Euc2), u ∈ OpenD2 →
      IsManifoldTransverseAt 4 (discCoreMap4D (C_B3 β).disc)
        (fun w : Euc2 => (F_patch h).extMap (euc2ProdToEuc4 (w, 0))) x.1 u)
    (hCB_finHits : ∀ h, {p : B × ClosedD2 | (C_B3 p.1).disc.core p.2 ∈ Set.range (F_patch h).core}.Finite)
    (hCB_finH : ∀ β, {h : H | (Set.range (C_B3 β).disc.framing ∩ O_F h).Nonempty}.Finite)
    (hCB_finB : ∀ h, {β : B | (Set.range (C_B3 β).disc.framing ∩ O_F h).Nonempty}.Finite) :
    ∃ (b_ex : B → FramedDiskBoundary M K) (G_ex : ∀ β, SmoothModelGrope4D (b_ex β) 4),
      (∀ β, ((G_ex β).stage.baseMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        ((C_orig β).disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      (∀ β, Set.range (b_ex β).map ⊆ Set.range ((b_orig β).subDisc (α := 0) (by norm_num) (hη0 β) (hη32 β)).map) ∧
      (Pairwise fun β₁ β₂ : B => Disjoint (G_ex β₁).carrier (G_ex β₂).carrier) ∧
      (∀ β₁ β₂ : B, Disjoint (G_ex β₁).openCapsCarrier (G_ex β₂).bodyCarrier) ∧
      (∀ β, (G_ex β).carrier ⊆
        V_cap β ∪ ⋃ (h : H) (_ : (Set.range (C_B3 β).disc.framing ∩ O_F h).Nonempty), W_h h) ∧
      LocallyFinite (fun β : B => (G_ex β).carrier) ∧
      (∀ β, Disjoint ((G_ex β).carrier \ Set.range (b_ex β).map)
        (Z_forb ∪ ⋃ h : H, Set.range (F_patch h).core)) := by
  obtain ⟨b_ex, G_ex, h1, h2, h3, h4, h5, h6, h7⟩ :=
    p1bStep3_uniDrv_multiPatch_tube_h4_exactCollar_avoidSurf orient hK_cl F_patch hF_inj hF_bij
      T_ext3 D_ext hT3_inter_D hT3_open_disj_D hD_inj u₀ hu₀_open hHit₀ hUniq₀ hTr₀
      W_h U_A1 V_ext O_F hWh_K hWh_lf hUA1_open hUA1_sub_W hT3_sub_UA1 hVext_open hVext_sub_W
      hD_sub_Vext hOF_open hF_sub_OF hOF_sub_W hOF_pw hOF_lf hUA1_disj_OF hVU_pw hD_disj_otherF
      Z_forb hZforb_cl hZforb_disj_core hZforb_disj_UA1 hZforb_disj_Dext
      C_orig η hη0 hη32 C_B3 r_in hrin_lo hrin_lt hCB_outer hCB_inj hCB_pw hCB_lf
      V_cap hVcap_open hVcap_sub hVcap_lf hCB_col_disj_core hCB_open_disj_forb hCB_disj_UA1
      hCB_disj_Dext hCB_hits_open hCB_tr hCB_finHits hCB_finH hCB_finB
      ∅ isClosed_empty (fun _ _ h => h.2.elim) (fun _ => disjoint_empty _)
      (fun _ _ h => h.2.elim) (fun _ _ h => h.2.elim)
  exact ⟨b_ex, G_ex, h1, h2, h3, h4, h5, h6, fun β => by simpa only [union_empty] using h7 β⟩

end MultiPatchTubeExactCollar

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_multiPatch_tube_h4_exactCollar_avoidSurf
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_multiPatch_tube_h4_exactCollar
