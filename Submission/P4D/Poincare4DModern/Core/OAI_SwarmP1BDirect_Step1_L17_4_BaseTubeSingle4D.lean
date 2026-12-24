import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_L17_4_BaseAlign4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Depth1ExtFam4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Depth1Scale4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_MultiCapTube4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 6b): Multi-Handle Base Tubing for BKKPR Lemma 17.4
(`OAI_SwarmP1BDirect_Step1_L17_4_BaseTubeSingle4D`)

Modular three-stage base tubing for Lemma 17.4 using flat structures + `Classical.choice`:
1. `Step1HandleTubeData` & `step1_l17_4_singleHandle_necks_and_targets`: single-handle matched necks
   (`BaseTube4D`), meridian annulus thinning (`step1_thin_meridAnnulus_clear_core`), and glued target
   caps `D_tgt` (`step1_meridAnnulus_glue_cap`).
2. `step1_l17_4_singleCap_tube`: single-cap 3-zone scaling (`step1_cap_multiScale_clear_core`) +
   multi-disc tubing (`step1_cap_multi_tube_into_caps`).
3. `step1_l17_4_tube_aligned_caps_off_bases`: orchestrates stages 1–2 across the countable family!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- The punctured-disc base of any surface stage `S` is 100% disjoint from `step1_surfaceBasisCoreSet S`. -/
lemma step1_baseMap_disj_surfaceBasisCoreSet {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) :
    Disjoint (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos))
      (step1_surfaceBasisCoreSet S) := by
  rw [Set.disjoint_left]; intro y hyB hyS
  rcases mem_iUnion.mp hyS with ⟨l, hl⟩
  rcases mem_iUnion.mp hl with ⟨side, p, rfl⟩
  have hinv := basisCoreModelPoint_inv side p
  have hgt : (1 / 16 : ℝ) <
      ‖torusThickInvTheta (basisCoreModelPoint side p) - torusBaseE0‖ ^ 2 +
      ‖torusThickInvPhi (basisCoreModelPoint side p) - torusBaseE0‖ ^ 2 := by
    rw [hinv.1, hinv.2.1]; exact basisCoreAngles_punct_gt side p.1
  exact torusMap_not_mem_base_of_punct_gt S l (basisCoreModelPoint_mem side p) hgt hyB

/-- Compactness of `K_ann := {1/2 ≤ ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1}` in `Euc4`. -/
lemma step1_isCompact_K_ann :
    IsCompact {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
  have h1 : {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} =
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖} ∩
      ({z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1} ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    ext z; simp
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [h1]; exact (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
      ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
       (isClosed_le euc4SndCLM.continuous.norm continuous_const))
  · refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨2, fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, euc2_norm_sq_expand, euc2_norm_sq_expand, Fin.sum_univ_four]
      simp only [euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1, Real.norm_eq_abs, sq_abs]; ring
    nlinarith only [hsq, norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2,
      hz.2.1, hz.2.2]

/-- Flat data bundle for per-cap thinning (`step1_smoothCap_thinNormal_disj_closed`). -/
structure Step1ThinCapData {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) (Z : Set M) where
  cap : SmoothCap4D b
  hrng : Set.range cap.disc.framing ⊆ Set.range C.disc.framing
  hopen : cap.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
    C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
  hcore : ∀ u : ClosedD2, cap.disc.core u = C.disc.core u
  hdisj : Disjoint (Set.range cap.disc.framing) Z

/-- Flat data bundle for per-cap hit preparation (`step1_cap_prepare_base_hits`). -/
structure Step1CapHitPrep {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (Z_core : Set M) {m : ℕ} (x_s : Fin m → ClosedD2) (O_hit : Fin m → Set M) where
  r_0 : Fin m → ℝ
  C_th : SmoothCap4D b
  hr0_pos : ∀ k, 0 < r_0 k
  hr0_in : ∀ k, ‖(x_s k : Euc2)‖ + 6 * r_0 k < 1
  hr0_disj : Pairwise fun k₁ k₂ => 6 * r_0 k₁ + 6 * r_0 k₂ < ‖(x_s k₁ : Euc2) - (x_s k₂ : Euc2)‖
  hcore : ∀ u : ClosedD2, C_th.disc.core u = C.disc.core u
  hrng : Set.range C_th.disc.framing ⊆ Set.range C.disc.framing
  hopen : C_th.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
    C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
  hinj : ∀ k, Set.InjOn C_th.disc.extMap
    {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - (x_s k : Euc2)‖ ≤ 6 * r_0 k ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  hO : ∀ k, C_th.disc.extMap ''
    {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - (x_s k : Euc2)‖ ≤ 6 * r_0 k ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ O_hit k
  hfar : Disjoint (C_th.disc.framing '' {p : StandardHandle |
    ∀ k : Fin m, r_0 k ≤ ‖(p.1 : Euc2) - (x_s k : Euc2)‖}) Z_core

/-- Flat data bundle for a single glued target cap `D_tgt`. -/
structure Step1TgtCapData {K : Set M} {b_e : FramedDiskBoundary M K} (D_e_th : SmoothCap4D b_e)
    (b_q sgnV1 : Bool) (r_k ρ_k : ℝ) (W_h Z_bad tubeK C_rng : Set M) where
  b_tgt : FramedDiskBoundary M K
  D_tgt : SmoothCap4D b_tgt
  hbdy : ∀ p : attachingRegion,
    b_tgt.flipV.map p = D_e_th.disc.extMap (euc2ProdToEuc4
      (r_k • tgReflX2D b_q p.1.1.1, ρ_k • tgReflY2D sgnV1 (tgReflX2D false p.1.2.1)))
  hsub : Set.range D_tgt.disc.framing ⊆ W_h \ Z_bad
  htube : Disjoint (D_tgt.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) tubeK
  hC : Disjoint (Set.range D_tgt.disc.framing) C_rng

/-- Flat data bundle for per-handle matched necks & glued target caps in Lemma 17.4. -/
structure Step1HandleTubeData
    {K : Set M} {b_B : FramedDiskBoundary M K} (S_B : SmoothModelSurfaceStage4D b_B)
    (W_h O_SB Z_core Z_forb Z_stage Z_basis : Set M)
    {N m : ℕ} {b_C : Fin N → FramedDiskBoundary M K} (C_fam : ∀ i : Fin N, SmoothCap4D (b_C i))
    (own : Fin m → Fin N) (x_s : Fin m → ClosedD2) (r_0 : Fin m → ℝ) where
  r_k : Fin m → ℝ
  ρ_k : Fin m → ℝ
  wScale : Fin m → ℝ
  U_tube : Fin m → Set Euc4
  φ_tube : Fin m → Euc4 → M
  b_tgt : Fin m → FramedDiskBoundary M K
  D_tgt : ∀ k : Fin m, SmoothCap4D (b_tgt k)
  hrk0 : ∀ k, 0 < r_k k
  hrk_lt : ∀ k, r_k k < r_0 k / 4
  hρk0 : ∀ k, 0 < ρ_k k
  hρk1 : ∀ k, ρ_k k ≤ 1
  hw0 : ∀ k, 0 < wScale k
  hwMax : ∀ k, wScale k ≤ tubeMaxWidth
  hUt_open : ∀ k, IsOpen (U_tube k)
  hUt_sub : ∀ k, tubeNeck4D 1 1 (wScale k) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_tube k
  hφ_cd : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ_tube k) (U_tube k)
  hφ_bij : ∀ k, ∀ w ∈ U_tube k, Function.Bijective (fderiv ℝ (chartAt Euc4 (φ_tube k w) ∘ φ_tube k) w)
  hφ_inj : ∀ k, Set.InjOn (φ_tube k) (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 |
    1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
  hOuter : ∀ k (z : Euc4), ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
    φ_tube k (tubeNeck4D 1 1 (wScale k) z) =
      (C_fam (own k)).disc.extMap (euc2ProdToEuc4
        ((x_s k : Euc2) + r_k k • (euc4ToEuc2Prod z).1, ρ_k k • (euc4ToEuc2Prod z).2))
  hInner : ∀ k (z : Euc4), ‖(euc4ToEuc2Prod z).1‖ = 1 / 2 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
    φ_tube k (tubeNeck4D 1 1 (wScale k) z) =
      (D_tgt k).flipV.disc.extMap (euc2ProdToEuc4 ((2 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
  hTube_sub : ∀ k, φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 |
    1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ⊆
    O_SB \ (Z_core ∪ Z_forb ∪ Z_stage ∪ Z_basis)
  hStart_disj : ∀ k (u v : Euc2), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
    (∀ k' : Fin m, own k' = own k → r_k k' ≤ ‖u - (x_s k' : Euc2)‖) →
    (∀ k' : Fin m, own k' = own k → ‖u - (x_s k' : Euc2)‖ ≤ r_0 k' → ‖v‖ ≤ ρ_k k') →
    (C_fam (own k)).disc.extMap (euc2ProdToEuc4 (u, v)) ∉
      φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 |
        1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
  hStart_near : ∀ k (u v : Euc2), r_k k ≤ ‖u - (x_s k : Euc2)‖ →
    ‖u - (x_s k : Euc2)‖ ≤ (129 / 128 : ℝ) * r_k k → ‖v‖ ≤ ρ_k k →
    (C_fam (own k)).disc.extMap (euc2ProdToEuc4 (u, v)) ∉ S_B.toThickened.coreSurface
  hDtgt_sub : ∀ k, Set.range (D_tgt k).disc.framing ⊆ W_h \ (Z_core ∪ Z_forb ∪ Z_stage ∪ Z_basis)
  hDtgt_tube : ∀ k, Disjoint ((D_tgt k).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
    (φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 |
      1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
  hDtgt_C : ∀ k, Disjoint (Set.range (D_tgt k).disc.framing) (Set.range (C_fam (own k)).disc.framing)

/-- **Stage 1**: Single-handle matched necks & glued target caps for Lemma 17.4. -/
theorem step1_l17_4_singleHandle_necks_and_targets
    {K : Set M} {b_S : FramedDiskBoundary M K} {a : ℕ}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus)
    (S_B : SmoothModelSurfaceStage4D (S.toThickened.basisB j))
    {ε Λ_B δ_B' : ℝ} (hε0 : 0 < ε) (hΛB0 : 0 < Λ_B) (hδB'32 : δ_B' ≤ 1 / 32)
    {b_ext : FramedDiskBoundary M K}
    (T_ext : SmoothModelGrope4D b_ext (a + 1)) (D_ext Δ_ext : SmoothCap4D b_ext)
    (hT_inter_D : SmoothModelGrope4D.bodyCarrier T_ext ∩ Set.range D_ext.disc.framing = Set.range b_ext.map)
    (hD_inj : Set.InjOn D_ext.disc.framing Set.univ)
    (hD_eq : ∀ p : StandardHandle,
      D_ext.disc.framing p = S.torusMap j (extLinkingAnnulus4D ε (gropeShiftBound (a + 1))
        (Real.sin (gropeShiftBound (a + 1)) / 8) (extAffMerid (handleToEuc4 p))))
    (hD_hits : ∀ (s : ℝ) (_hs : |s| ≤ 1 / 8) (hv : WithLp.toLp 2 ![0, s] ∈ ClosedD2),
      let u_h := extMeridHitPt ε Λ_B (Real.sin (gropeShiftBound (a + 1)) / 8) s
      let v_s : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], hv⟩
      1 - δ_B' < ‖u_h‖ ∧ ‖u_h‖ < 1 ∧
      D_ext.disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, v_s) = S_B.baseMap (euc2ProdToEuc4 (u_h, 0)) ∧
      (∀ (x : ClosedD2) (y : M), y ∈ S_B.toThickened.coreSurface → D_ext.disc.framing (x, v_s) = y →
        x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = S_B.baseMap (euc2ProdToEuc4 (u_h, 0))) ∧
      IsManifoldTransverseAt 4
        (fun x : Euc2 => S.torusMap j (extLinkingAnnulus4D ε (gropeShiftBound (a + 1))
          (Real.sin (gropeShiftBound (a + 1)) / 8) (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
        (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_h)
    (hΔ_open_disj_D : Disjoint (Δ_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Set.range D_ext.disc.framing))
    {W_h O_SB Z_core Z_forb Z_stage Z_basis : Set M}
    (hWh_open : IsOpen W_h) (hWh_K : Disjoint W_h K)
    (hOSB_open : IsOpen O_SB) (hOSB_th : S_B.toThickened.thickening ⊆ O_SB) (hOSB_sub_W : O_SB ⊆ W_h)
    (hZcore_cl : IsClosed Z_core) (hZforb_cl : IsClosed Z_forb)
    (hZstage_cl : IsClosed Z_stage) (hZbasis_cl : IsClosed Z_basis)
    (hCore_sub_Zcore : S_B.toThickened.coreSurface ⊆ Z_core)
    (hOSB_inter_Zcore : O_SB ∩ Z_core ⊆ S_B.toThickened.coreSurface)
    (hOSB_inter_Zbasis : O_SB ∩ Z_basis ⊆ step1_surfaceBasisCoreSet S_B)
    (hZforb_disj_core : Disjoint Z_forb S_B.toThickened.coreSurface)
    (hSB_sdiff_Zstage : Disjoint (S_B.toThickened.thickening \ Set.range (S.toThickened.basisB j).map) Z_stage)
    (hD_sub_W : Set.range D_ext.disc.framing ⊆ W_h)
    (hΔ_sub_W : Set.range Δ_ext.disc.framing ⊆ W_h)
    (hD_disj_bad : Disjoint (Set.range D_ext.disc.framing) (Z_forb ∪ Z_stage ∪ Z_basis))
    (hD_inter_Zcore : Set.range D_ext.disc.framing ∩ Z_core ⊆ S_B.toThickened.coreSurface)
    (hΔ_disj_bad : Disjoint (Set.range Δ_ext.disc.framing) (Z_core ∪ Z_forb ∪ Z_stage ∪ Z_basis))
    {N m : ℕ} {b_C : Fin N → FramedDiskBoundary M K} (C_fam : ∀ i : Fin N, SmoothCap4D (b_C i))
    (hC_disj_D : ∀ i, Disjoint (Set.range (C_fam i).disc.framing) (Set.range D_ext.disc.framing))
    (hC_disj_Δ : ∀ i, Disjoint (Set.range (C_fam i).disc.framing) (Set.range Δ_ext.disc.framing))
    (own : Fin m → Fin N) (x_s : Fin m → ClosedD2) (u_s : Fin m → Euc2) (r_0 : Fin m → ℝ)
    (hr0_pos : ∀ k, 0 < r_0 k) (hx_in : ∀ k, ‖(x_s k : Euc2)‖ + 6 * r_0 k < 1)
    (hx_disj : ∀ k₁ k₂, k₁ ≠ k₂ → own k₁ = own k₂ → 6 * r_0 k₁ + 6 * r_0 k₂ < ‖(x_s k₁ : Euc2) - (x_s k₂ : Euc2)‖)
    (hus_base : ∀ k, u_s k ∈ strictRootPuncturedBase S_B.toThickened.genus)
    (hus_inj : Function.Injective u_s)
    (hHit_s : ∀ k, (C_fam (own k)).disc.core (x_s k) = S_B.baseMap (euc2ProdToEuc4 (u_s k, 0)))
    (hTr_s : ∀ k, IsManifoldTransverseAt 4 (discCoreMap4D (C_fam (own k)).disc)
      (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) (x_s k).1 (u_s k))
    (hC_core_hits : ∀ (i : Fin N) (x : ClosedD2), (C_fam i).disc.core x ∈ S_B.toThickened.coreSurface →
      ∃ k : Fin m, own k = i ∧ x = x_s k)
    (hC_far_disj : ∀ i : Fin N,
      Disjoint ((C_fam i).disc.framing '' {p : StandardHandle |
        ∀ k : Fin m, own k = i → r_0 k ≤ ‖(p.1 : Euc2) - (x_s k : Euc2)‖})
        S_B.toThickened.coreSurface) :
    Nonempty (Step1HandleTubeData S_B W_h O_SB Z_core Z_forb Z_stage Z_basis C_fam own x_s r_0) := by
  classical
  let α_ext : ℝ := gropeShiftBound (a + 1)
  have hα0 : 0 < α_ext := by dsimp only [α_ext, gropeShiftBound]; positivity
  have hα16 : α_ext ≤ 1 / 16 := (gropeShiftBound_le_200 (a + 1)).trans (by norm_num)
  have hρ0 : 0 < Real.sin α_ext / 8 := div_pos (Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith only [hα16, Real.pi_gt_three])) (by norm_num)
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace StandardHandle := inferInstance
  obtain ⟨α_c, ρ_c, hαc, hρc0, hρc32, u_e, hue_base, hue_inj, hue_notUs,
      hDe_hit, hDe_uniq, hDe_tr, hDe_inj, hDe_pw, -, -, -⟩ :=
    step1_exterior_parallelCopies S j S_B hε0 hΛB0 hρ0 hδB'32 T_ext D_ext hT_inter_D hD_inj hD_eq hD_hits
      m (Set.finite_range u_s)
  let hα16_c (k : Fin m) : |α_c k| ≤ 1 / 16 := ((hαc k).trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)
  let b_e (k : Fin m) : FramedDiskBoundary M K := b_ext.subDisc (hα16_c k) hρc0 hρc32
  let D_e (k : Fin m) : SmoothCap4D (b_e k) := D_ext.subCap (hα16_c k) hρc0 hρc32
  let Δ_e (k : Fin m) : SmoothCap4D (b_e k) := Δ_ext.subCap (hα16_c k) hρc0 hρc32
  let A_ext : Set M := Z_forb ∪ Set.range Δ_ext.disc.framing
  have hAext_cl : IsClosed A_ext := hZforb_cl.union (isCompact_range Δ_ext.disc.framing.continuous).isClosed
  have hAext_disj : Disjoint A_ext S_B.toThickened.coreSurface :=
    Disjoint.union_left hZforb_disj_core
      (hΔ_disj_bad.mono_right (hCore_sub_Zcore.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
  obtain ⟨b_q, sgnV1, r_k, r_mid_s, r_mid_e, ρ_k, ρ_e_thin, wScale, hρe0, hρe32, U_tube, φ_tube,
      hbds, hUt_open, hUt_sub, hφ_cd, hφ_bij, hφ_inj, hOuter, hInner, hTube_sub, -,
      hStart_disj, -, -, hEnd_disj, hStart_near, hEnd_near, hEnd_far⟩ :=
    step1_handle_build_matched_necks S_B hOSB_open (S_B.toThickened.coreSurface_subset.trans hOSB_th)
      (hWh_K.mono_left hOSB_sub_W) hAext_cl hAext_disj
      C_fam own x_s u_s r_0 hr0_pos hx_in hx_disj hus_base hus_inj hHit_s hTr_s
      Set.finite_empty (empty_subset _) (fun _ h => h)
      (fun i x hx => Or.inl (hC_core_hits i x hx)) hC_far_disj
      D_e hDe_inj hDe_pw u_e hue_base hue_inj (fun _ h => h) (fun k₁ k₂ hEq => hue_notUs k₂ ⟨k₁, hEq⟩)
      hDe_hit hDe_uniq hDe_tr
  let K_ann : Set Euc4 := {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  let D_e_th : ∀ k : Fin m, SmoothCap4D ((b_e k).subDisc (by norm_num : |(0 : ℝ)| ≤ 1 / 16) (hρe0 k) (hρe32 k)) :=
    fun k => (D_e k).subCap (by norm_num : |(0 : ℝ)| ≤ 1 / 16) (hρe0 k) (hρe32 k)
  let Δ_e_th : ∀ k : Fin m, SmoothCap4D ((b_e k).subDisc (by norm_num : |(0 : ℝ)| ≤ 1 / 16) (hρe0 k) (hρe32 k)) :=
    fun k => (Δ_e k).subCap (by norm_num : |(0 : ℝ)| ≤ 1 / 16) (hρe0 k) (hρe32 k)
  have hDeth_ext (k : Fin m) (w : Euc4) : (D_e_th k).disc.extMap w =
      (D_e k).disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, ρ_e_thin k • (euc4ToEuc2Prod w).2)) := by
    change (D_e k).disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1,
      WithLp.toLp 2 ![ρ_e_thin k * (euc4ToEuc2Prod w).2 0, Real.sin 0 + ρ_e_thin k * (euc4ToEuc2Prod w).2 1])) = _
    congr 1; rw [Real.sin_zero, zero_add]
    apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
    ext i; fin_cases i <;> simp
  have hDeth_sub (k : Fin m) : Set.range (D_e_th k).disc.framing ⊆ Set.range D_ext.disc.framing :=
    ((D_e k).subCap_range_subset _ _ _).trans (D_ext.subCap_range_subset _ _ _)
  have hΔeth_sub (k : Fin m) : Set.range (Δ_e_th k).disc.framing ⊆ Set.range Δ_ext.disc.framing :=
    ((Δ_e k).subCap_range_subset _ _ _).trans (Δ_ext.subCap_range_subset _ _ _)
  have hDeth_inj (k : Fin m) : Set.InjOn (D_e_th k).disc.framing Set.univ := fun p₁ _ p₂ _ hEq => by
    rw [← (D_e_th k).disc.extMap_eq p₁, ← (D_e_th k).disc.extMap_eq p₂, hDeth_ext k, hDeth_ext k] at hEq
    let mkQ : StandardHandle → StandardHandle := fun s =>
      (s.1, ⟨ρ_e_thin k • s.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρe0 k)]
        nlinarith only [hρe0 k, hρe32 k, norm_nonneg s.2.1, mem_closedBall_zero_iff.mp s.2.2])⟩)
    have hm (s : StandardHandle) :
        euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 s)).1, ρ_e_thin k • (euc4ToEuc2Prod (handleToEuc4 s)).2) =
        handleToEuc4 (mkQ s) := by rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    rw [hm p₁, hm p₂, (D_e k).disc.extMap_eq, (D_e k).disc.extMap_eq] at hEq
    have hqEq := hDe_inj k (mem_univ _) (mem_univ _) hEq
    have h1 : p₁.1 = p₂.1 := by simpa [mkQ] using congrArg Prod.fst hqEq
    have h2 : ρ_e_thin k • p₁.2.1 = ρ_e_thin k • p₂.2.1 := congrArg (fun x : StandardHandle => (x.2 : Euc2)) hqEq
    exact Prod.ext h1 (Subtype.ext (smul_right_injective Euc2 (hρe0 k).ne' h2))
  let TgtData (k : Fin m) : Step1TgtCapData (D_e_th k) (b_q k) (sgnV1 k) (r_k k) (ρ_k k) W_h
      (Z_core ∪ Z_forb ∪ Z_stage ∪ Z_basis)
      (φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' K_ann)) (Set.range (C_fam (own k)).disc.framing) :=
    Classical.choice <| by
      have hUniq_th (u : ClosedD2) (hu : (D_e_th k).disc.core u ∈ S_B.toThickened.coreSurface) :
          u = ⟨0, mem_closedBall_self zero_le_one⟩ := by
        have hEq : (D_e_th k).disc.core u = (D_e k).disc.core u := by
          change (D_e_th k).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) =
            (D_e k).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)
          rw [← (D_e_th k).disc.extMap_eq, hDeth_ext k, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
          exact (D_e k).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [hEq] at hu; exact hDe_uniq k u hu
      obtain ⟨D_cl, hDcl_sub, hDcl_inj, hDcl_near, hDcl_pt, hDcl_clear⟩ :=
        step1_thin_meridAnnulus_clear_core (D_e_th k) (hbds k).1 (hbds k).2.2.2.1 (hbds k).2.2.2.2.1
          (hbds k).2.2.2.2.2.1 (hbds k).2.2.2.2.2.2.1 S_B.toThickened.coreSurface
          S_B.toThickened.isCompact_coreSurface.isClosed hUniq_th
          (fun u v hlo hhi hv hC => (hEnd_near k u v hlo hhi hv).2 (Or.inl hC)) (hEnd_far k)
      have hDcl_sub_Dext : Set.range D_cl.disc.framing ⊆ Set.range D_ext.disc.framing :=
        hDcl_sub.trans (hDeth_sub k)
      let tubeK : Set M := φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' K_ann)
      have htubeK_cl : IsClosed tubeK := by
        have hTneck_cpt : IsCompact (tubeNeck4D 1 1 (wScale k) '' K_ann) :=
          step1_isCompact_K_ann.image_of_continuousOn
            ((tubeNeck4D_contDiffOn 1 1 (wScale k)).continuousOn.mono fun z hz => by
              change (euc4ToEuc2Prod z).1 ≠ 0; intro h0; have := hz.1; rw [h0, norm_zero] at this; norm_num at this)
        exact (hTneck_cpt.image_of_continuousOn ((hφ_cd k).continuousOn.mono (hUt_sub k))).isClosed
      let BadAmb : Set M := Z_core ∪ Z_forb ∪ Z_stage ∪ Z_basis ∪
        (D_cl.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r_k k}) ∪
        tubeK ∪ Set.range (C_fam (own k)).disc.framing
      have hBadAmb_cl : IsClosed BadAmb :=
        ((((((hZcore_cl.union hZforb_cl).union hZstage_cl).union hZbasis_cl).union
          ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).isCompact.image
            D_cl.disc.framing.continuous).isClosed).union htubeK_cl).union
          (isCompact_range (C_fam (own k)).disc.framing.continuous).isClosed)
      let V_amb : Set M := W_h \ BadAmb
      have hSeam_Vamb : Set.range ((b_e k).subDisc (by norm_num : |(0 : ℝ)| ≤ 1 / 16) (hρe0 k) (hρe32 k)).map ⊆ V_amb := by
        rintro _ ⟨pa, rfl⟩
        have hp_eq : ((b_e k).subDisc (by norm_num : |(0 : ℝ)| ≤ 1 / 16) (hρe0 k) (hρe32 k)).map pa =
            D_cl.disc.framing pa.1 := (D_cl.disc.agrees_boundary pa).symm
        have hInD : D_cl.disc.framing pa.1 ∈ Set.range D_ext.disc.framing := hDcl_sub_Dext ⟨pa.1, rfl⟩
        have h1 : ‖(pa.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp pa.2
        rw [hp_eq]; refine ⟨hD_sub_W hInD, ?_⟩
        rintro ((((((hC | hZ) | hSt) | hBa) | hDr) | hTb) | hCf)
        · exact Set.disjoint_left.mp hDcl_clear ⟨pa.1, Or.inr (by linarith only [h1, (hbds k).2.2.2.2.1]), rfl⟩
            (hD_inter_Zcore ⟨hInD, hC⟩)
        · exact Set.disjoint_left.mp hD_disj_bad hInD (Or.inl (Or.inl hZ))
        · exact Set.disjoint_left.mp hD_disj_bad hInD (Or.inl (Or.inr hSt))
        · exact Set.disjoint_left.mp hD_disj_bad hInD (Or.inr hBa)
        · rcases hDr with ⟨q, hq_le, hqEq⟩
          have hpq := hDcl_inj (hDeth_inj k) (mem_univ _) (mem_univ _) hqEq
          have hq_le' : ‖(q.1 : Euc2)‖ ≤ r_k k := hq_le
          rw [hpq] at hq_le'; linarith only [h1, hq_le', (hbds k).2.2.2.1, (hbds k).2.2.2.2.1]
        · obtain ⟨w, -, hwEq⟩ := hDcl_pt pa.1
          rw [hwEq] at hTb
          exact Set.disjoint_left.mp (hEnd_disj k) hTb ⟨(pa.1.1, w), Or.inr (by linarith only [h1, (hbds k).2.2.2.2.1]), rfl⟩
        · exact Set.disjoint_left.mp (hC_disj_D (own k)) hCf hInD
      obtain ⟨b_tgt, D_tgt, hbtgt_eq, hDtgt_rng, hDtgt_open⟩ :=
        step1_meridAnnulus_glue_cap D_cl (hDcl_inj (hDeth_inj k)) (Δ_e_th k)
          (hΔ_open_disj_D.mono (((Δ_e k).subCap_open_subset _ _ _).trans (Δ_ext.subCap_open_subset _ _ _)) hDcl_sub_Dext)
          (b_q k) (sgnV1 k) (hbds k).1 (by linarith only [(hbds k).2.2.2.1, (hbds k).1]) (hbds k).2.2.2.2.1
          (hbds k).2.2.2.2.2.1 (hbds k).2.2.2.2.2.2.1 V_amb (hWh_open.sdiff hBadAmb_cl) hSeam_Vamb
          (hWh_K.mono_left sdiff_subset)
          (Set.disjoint_left.mpr fun y hyV hyD => hyV.2 (Or.inl (Or.inl (Or.inr hyD))))
      refine ⟨{ b_tgt := b_tgt, D_tgt := D_tgt, hbdy := fun p => ?_, hsub := ?_, htube := ?_, hC := ?_ }⟩
      · rw [hbtgt_eq p]; apply hDcl_near
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hbds k).1, tgReflX2D_norm, mem_sphere_zero_iff_norm.mp p.2, mul_one]
        linarith only [(hbds k).1]
      · intro y hy
        rcases hDtgt_rng hy with (⟨p, hp, rfl⟩ | hΔ) | hV
        · have hInD : D_cl.disc.framing p ∈ Set.range D_ext.disc.framing := hDcl_sub_Dext ⟨p, rfl⟩
          refine ⟨hD_sub_W hInD, ?_⟩
          rintro (((hC | hZ) | hSt) | hBa)
          · exact Set.disjoint_left.mp hDcl_clear ⟨p, hp, rfl⟩ (hD_inter_Zcore ⟨hInD, hC⟩)
          · exact Set.disjoint_left.mp hD_disj_bad hInD (Or.inl (Or.inl hZ))
          · exact Set.disjoint_left.mp hD_disj_bad hInD (Or.inl (Or.inr hSt))
          · exact Set.disjoint_left.mp hD_disj_bad hInD (Or.inr hBa)
        · exact ⟨hΔ_sub_W (hΔeth_sub k hΔ), Set.disjoint_left.mp hΔ_disj_bad (hΔeth_sub k hΔ)⟩
        · exact ⟨hV.1, fun hbad => hV.2 (Or.inl (Or.inl (Or.inl hbad)))⟩
      · rw [Set.disjoint_left]; intro y hyO hyT
        rcases hDtgt_open hyO with (⟨p, hp, rfl⟩ | hΔ) | hV
        · obtain ⟨w, hw_le, hwEq⟩ := hDcl_pt p; rw [hwEq] at hyT
          refine Set.disjoint_left.mp (hEnd_disj k) hyT ⟨(p.1, w), ?_, rfl⟩
          rcases hp with ⟨hlo, hhi, hv⟩ | hfar
          · exact Or.inl ⟨hlo, hhi, hw_le.trans hv⟩
          · exact Or.inr hfar
        · exact (hTube_sub k hyT).2 (Or.inl (Or.inr (Or.inr (hΔeth_sub k hΔ))))
        · exact hV.2 (Or.inl (Or.inr hyT))
      · rw [Set.disjoint_left]; intro y hyD hyC
        rcases hDtgt_rng hyD with (⟨p, -, rfl⟩ | hΔ) | hV
        · exact Set.disjoint_left.mp (hC_disj_D (own k)) hyC (hDcl_sub_Dext ⟨p, rfl⟩)
        · exact Set.disjoint_left.mp (hC_disj_Δ (own k)) hyC (hΔeth_sub k hΔ)
        · exact hV.2 (Or.inr hyC)
  exact ⟨{
    r_k := r_k, ρ_k := ρ_k, wScale := wScale, U_tube := U_tube, φ_tube := φ_tube,
    b_tgt := fun k => (TgtData k).b_tgt, D_tgt := fun k => (TgtData k).D_tgt,
    hrk0 := fun k => (hbds k).1,
    hrk_lt := fun k => by linarith only [(hbds k).2.1, (hbds k).2.2.1],
    hρk0 := fun k => (hbds k).2.2.2.2.2.1,
    hρk1 := fun k => (hbds k).2.2.2.2.2.2.1,
    hw0 := fun k => (hbds k).2.2.2.2.2.2.2.1,
    hwMax := fun k => (hbds k).2.2.2.2.2.2.2.2,
    hUt_open := hUt_open, hUt_sub := hUt_sub, hφ_cd := hφ_cd, hφ_bij := hφ_bij, hφ_inj := hφ_inj,
    hOuter := hOuter,
    hInner := fun k z hz1 hz2 => by
      rw [hInner k z hz1 hz2]
      have h2norm : ‖(2 : ℝ) • (euc4ToEuc2Prod z).1‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), hz1]; norm_num
      let pa : attachingRegion :=
        ⟨(⟨(2 : ℝ) • (euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h2norm.le⟩,
          ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz2⟩), mem_sphere_zero_iff_norm.mpr h2norm⟩
      have hEq1 : (TgtData k).D_tgt.flipV.disc.extMap (euc2ProdToEuc4 ((2 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) =
          (TgtData k).b_tgt.flipV.map pa := by
        change (TgtData k).D_tgt.flipV.disc.extMap (handleToEuc4 pa.1) = _
        rw [(TgtData k).D_tgt.flipV.disc.extMap_eq pa.1, (TgtData k).D_tgt.flipV.disc.agrees_boundary pa]
      rw [hEq1, (TgtData k).hbdy pa],
    hTube_sub := fun k y hy => by
      obtain ⟨⟨hyO, hyBase⟩, hyNot⟩ := hTube_sub k hy
      refine ⟨hyO, ?_⟩
      rintro (((hC | hZ) | hSt) | hBa)
      · exact hyNot (Or.inl (Or.inl (hOSB_inter_Zcore ⟨hyO, hC⟩)))
      · exact hyNot (Or.inl (Or.inr (Or.inl hZ)))
      · exact Set.disjoint_left.mp hSB_sdiff_Zstage
          ⟨by rw [S_B.thickening_eq]; exact Or.inl hyBase, fun hb => hyNot (Or.inr hb)⟩ hSt
      · exact Set.disjoint_left.mp (step1_baseMap_disj_surfaceBasisCoreSet S_B) hyBase (hOSB_inter_Zbasis ⟨hyO, hBa⟩),
    hStart_disj := fun k u v hu hv hrk_ge hρ_le => (hStart_disj k (own k) u v hu hv hrk_ge hρ_le).2 rfl,
    hStart_near := fun k u v hlo hhi hv hC => (hStart_near k u v hlo hhi hv).2 (Or.inl hC),
    hDtgt_sub := fun k => (TgtData k).hsub,
    hDtgt_tube := fun k => (TgtData k).htube,
    hDtgt_C := fun k => (TgtData k).hC }⟩

/-- Flat output bundle for a single tubed cap (`step1_l17_4_singleCap_tube`). -/
structure Step1TubedCapOut {K : Set M} {b_A : FramedDiskBoundary M K}
    (C_A3 : SmoothCap4D b_A) (W_hit Z_core Z_basis Z_forb Z_stage : Set M) where
  C_out : SmoothCap4D b_A
  hrng : Set.range C_out.disc.framing ⊆ Set.range C_A3.disc.framing ∪ W_hit
  hopen : C_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
    C_A3.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪ W_hit
  hCB : Disjoint (Set.range C_out.disc.framing) (Z_core ∪ Z_basis)
  hZS : Disjoint (C_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Z_forb ∪ Z_stage)

/-- **Stage 2**: Single-cap 3-zone normal scaling + simultaneous multi-disc tubing off `Z_core`. -/
theorem step1_l17_4_singleCap_tube
    {K : Set M} {b_A : FramedDiskBoundary M K}
    (C_A3 C_A3' C_th : SmoothCap4D b_A)
    {W_hit Z_core Z_basis Z_forb Z_stage : Set M}
    (hZcore_cl : IsClosed Z_core) (hZforb_cl : IsClosed Z_forb)
    (hZstage_cl : IsClosed Z_stage) (hZbasis_cl : IsClosed Z_basis)
    (hCA3'_rng : Set.range C_A3'.disc.framing ⊆ Set.range C_A3.disc.framing)
    (hCA3'_open : C_A3'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C_A3.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
    (hCA3'_basis : Disjoint (Set.range C_A3'.disc.framing) Z_basis)
    (hCth_rng : Set.range C_th.disc.framing ⊆ Set.range C_A3'.disc.framing)
    (hCth_open : C_th.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C_A3'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
    (hCA_bdy_sub_Zforb : Set.range b_A.map ⊆ Z_forb)
    (hCA_open_disj_Z : Disjoint (C_A3.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Z_forb ∪ Z_stage))
    {m : ℕ} (x_s : Fin m → ClosedD2) (r_0 r_k ρ_k wScale : Fin m → ℝ)
    (O_hit W_k : Fin m → Set M) (U_tube : Fin m → Set Euc4) (φ_tube : Fin m → Euc4 → M)
    (b_tgt : Fin m → FramedDiskBoundary M K) (D_tgt : ∀ k : Fin m, SmoothCap4D (b_tgt k))
    (hr0_pos : ∀ k, 0 < r_0 k) (hrk0 : ∀ k, 0 < r_k k) (hrk_lt : ∀ k, r_k k < r_0 k / 4)
    (hρk0 : ∀ k, 0 < ρ_k k) (hρk1 : ∀ k, ρ_k k ≤ 1)
    (hw0 : ∀ k, 0 < wScale k) (hwMax : ∀ k, wScale k ≤ tubeMaxWidth)
    (hx_in : ∀ k, ‖(x_s k : Euc2)‖ + 6 * r_0 k < 1)
    (hx_disj : Pairwise fun k₁ k₂ => 6 * r_0 k₁ + 6 * r_0 k₂ < ‖(x_s k₁ : Euc2) - (x_s k₂ : Euc2)‖)
    (hOhit_open : ∀ k, IsOpen (O_hit k)) (hOhit_sub_W : ∀ k, O_hit k ⊆ W_k k)
    (hWk_sub_Whit : ∀ k, W_k k ⊆ W_hit) (hWk_K : ∀ k, Disjoint (W_k k) K)
    (hCore_hits : ∀ u : ClosedD2, C_th.disc.core u ∈ Z_core → ∃ k : Fin m, u = x_s k)
    (hCth_inj : ∀ k, Set.InjOn C_th.disc.extMap
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - (x_s k : Euc2)‖ ≤ 6 * r_0 k ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
    (hCth_O : ∀ k, C_th.disc.extMap ''
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - (x_s k : Euc2)‖ ≤ 6 * r_0 k ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ O_hit k)
    (hCth_far : Disjoint (C_th.disc.framing '' {p : StandardHandle |
      ∀ k : Fin m, r_0 k ≤ ‖(p.1 : Euc2) - (x_s k : Euc2)‖}) Z_core)
    (hNear : ∀ k (u v : Euc2), r_k k ≤ ‖u - (x_s k : Euc2)‖ →
      ‖u - (x_s k : Euc2)‖ ≤ (129 / 128 : ℝ) * r_k k → ‖v‖ ≤ ρ_k k →
      C_th.disc.extMap (euc2ProdToEuc4 (u, v)) ∉ Z_core)
    (hUt_open : ∀ k, IsOpen (U_tube k))
    (hUt_sub : ∀ k, tubeNeck4D 1 1 (wScale k) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_tube k)
    (hφ_cd : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ_tube k) (U_tube k))
    (hφ_bij : ∀ k, ∀ w ∈ U_tube k, Function.Bijective (fderiv ℝ (chartAt Euc4 (φ_tube k w) ∘ φ_tube k) w))
    (hφ_inj : ∀ k, Set.InjOn (φ_tube k) (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 |
      1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
    (hOuter : ∀ k (z : Euc4), ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      φ_tube k (tubeNeck4D 1 1 (wScale k) z) =
        C_th.disc.extMap (euc2ProdToEuc4 ((x_s k : Euc2) + r_k k • (euc4ToEuc2Prod z).1, ρ_k k • (euc4ToEuc2Prod z).2)))
    (hInner : ∀ k (z : Euc4), ‖(euc4ToEuc2Prod z).1‖ = 1 / 2 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      φ_tube k (tubeNeck4D 1 1 (wScale k) z) =
        (D_tgt k).flipV.disc.extMap (euc2ProdToEuc4 ((2 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)))
    (hTube_sub : ∀ k, φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 |
      1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ⊆
      O_hit k \ (Z_core ∪ Z_forb ∪ Z_stage ∪ Z_basis))
    (hStart_disj : ∀ k (u v : Euc2), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      (∀ k' : Fin m, r_k k' ≤ ‖u - (x_s k' : Euc2)‖) →
      (∀ k' : Fin m, ‖u - (x_s k' : Euc2)‖ ≤ r_0 k' → ‖v‖ ≤ ρ_k k') →
      C_th.disc.extMap (euc2ProdToEuc4 (u, v)) ∉
        φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 |
          1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
    (hDtgt_sub : ∀ k, Set.range (D_tgt k).disc.framing ⊆ W_k k \ (Z_core ∪ Z_forb ∪ Z_stage ∪ Z_basis))
    (hDtgt_tube : ∀ k, Disjoint ((D_tgt k).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 |
        1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})))
    (hDtgt_C : ∀ k, Disjoint (Set.range (D_tgt k).disc.framing) (Set.range C_th.disc.framing)) :
    Nonempty (Step1TubedCapOut C_A3 W_hit Z_core Z_basis Z_forb Z_stage) := by
  classical
  let K_ann : Set Euc4 := {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  let K_ann_out : Set Euc4 := {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  obtain ⟨C_sc, -, hCsc_rng, hCsc_open, -, hCsc_injBall, hCsc_near, hCsc_pt, -, hCsc_clear⟩ :=
    step1_cap_multiScale_clear_core C_th x_s r_0 r_k ρ_k hr0_pos hrk0 hrk_lt hρk0 hρk1 hx_in hx_disj
      Z_core hZcore_cl hCore_hits hCth_far hNear
  have hCsc_sub_A3' : Set.range C_sc.disc.framing ⊆ Set.range C_A3'.disc.framing := hCsc_rng.trans hCth_rng
  have hCsc_open_sub_A3 : C_sc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C_A3.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
    hCsc_open.trans (hCth_open.trans hCA3'_open)
  let Cband (k : Fin m) : Set M :=
    C_sc.disc.extMap '' {z : Euc4 | r_k k ≤ ‖(euc4ToEuc2Prod z).1 - (x_s k : Euc2)‖ ∧
      ‖(euc4ToEuc2Prod z).1 - (x_s k : Euc2)‖ ≤ 4 * r_k k ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hCband_cl (k : Fin m) : IsClosed (Cband k) := by
    have hK_cpt : IsCompact {z : Euc4 | r_k k ≤ ‖(euc4ToEuc2Prod z).1 - (x_s k : Euc2)‖ ∧
        ‖(euc4ToEuc2Prod z).1 - (x_s k : Euc2)‖ ≤ 4 * r_k k ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
      refine Metric.isCompact_of_isClosed_isBounded
        ((isClosed_le continuous_const (euc4FstCLM.continuous.sub continuous_const).norm).inter
          ((isClosed_le (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
           (isClosed_le euc4SndCLM.continuous.norm continuous_const)))
        ((Metric.isBounded_iff_subset_closedBall 0).mpr ⟨‖(x_s k : Euc2)‖ + 4 * r_k k + 1, fun z hz => ?_⟩)
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri := norm_add_le ((euc4ToEuc2Prod z).1 - (x_s k : Euc2)) (x_s k : Euc2)
      rw [sub_add_cancel] at htri
      have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, euc2_norm_sq_expand, euc2_norm_sq_expand, Fin.sum_univ_four]
        simp only [euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1, Real.norm_eq_abs, sq_abs]; ring
      nlinarith only [hsq, htri, norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2,
        norm_nonneg (x_s k : Euc2), hrk0 k, hz.2.1, hz.2.2]
    exact (hK_cpt.image C_sc.disc.contMDiff_extMap.continuous).isClosed
  have hCband_far (k : Fin m) (z : Euc4)
      (hz : r_k k ≤ ‖(euc4ToEuc2Prod z).1 - (x_s k : Euc2)‖ ∧
        ‖(euc4ToEuc2Prod z).1 - (x_s k : Euc2)‖ ≤ 4 * r_k k ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
      ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ∀ k' : Fin m, r_k k' ≤ ‖(euc4ToEuc2Prod z).1 - (x_s k' : Euc2)‖ := by
    have htri := norm_add_le ((euc4ToEuc2Prod z).1 - (x_s k : Euc2)) (x_s k : Euc2)
    rw [sub_add_cancel] at htri
    refine ⟨by linarith only [htri, hrk_lt k, hx_in k, hr0_pos k, hz.2.1], fun k' => ?_⟩
    by_cases hkk : k' = k
    · subst hkk; exact hz.1
    · have hsep := hx_disj hkk
      have htri2 := norm_add_le ((x_s k' : Euc2) - (euc4ToEuc2Prod z).1) ((euc4ToEuc2Prod z).1 - (x_s k : Euc2))
      rw [show (x_s k' : Euc2) - (euc4ToEuc2Prod z).1 + ((euc4ToEuc2Prod z).1 - (x_s k : Euc2)) =
        (x_s k' : Euc2) - (x_s k : Euc2) by abel, norm_sub_rev (x_s k' : Euc2) (euc4ToEuc2Prod z).1] at htri2
      linarith only [htri2, hsep, hrk_lt k, hrk_lt k', hr0_pos k, hr0_pos k', hz.2.1]
  have hTube_disj_Cband (k : Fin m) :
      Disjoint (φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' K_ann_out)) (Cband k) := by
    rw [Set.disjoint_left]; rintro _ hyT ⟨z, hz, hEq⟩
    obtain ⟨hu_lt, hge_all⟩ := hCband_far k z hz
    obtain ⟨w, hw_le, hw_ρk, hEq_th⟩ := hCsc_pt (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z, hEq_th] at hEq
    exact hStart_disj k (euc4ToEuc2Prod z).1 w hu_lt.le (hw_le.trans hz.2.2) hge_all
      (fun k' hle0 => (hw_ρk k' hle0).trans (by nlinarith only [hρk0 k', hz.2.2])) (hEq.symm ▸ hyT)
  let V_col (k : Fin m) : Set M := O_hit k \ (Z_core ∪ Z_forb ∪ Z_stage ∪ Z_basis)
  let V_in (k : Fin m) : Set M := V_col k \ Cband k
  have hVcol_open (k : Fin m) : IsOpen (V_col k) :=
    (hOhit_open k).sdiff (((hZcore_cl.union hZforb_cl).union hZstage_cl).union hZbasis_cl)
  have hVcol_band (k : Fin m) : C_sc.disc.extMap '' {z : Euc4 |
      r_k k ≤ ‖(euc4ToEuc2Prod z).1 - (x_s k : Euc2)‖ ∧
      ‖(euc4ToEuc2Prod z).1 - (x_s k : Euc2)‖ ≤ (9 / 4 : ℝ) * r_k k ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V_col k := by
    rintro _ ⟨z, hz, rfl⟩
    have hz4 : r_k k ≤ ‖(euc4ToEuc2Prod z).1 - (x_s k : Euc2)‖ ∧
        ‖(euc4ToEuc2Prod z).1 - (x_s k : Euc2)‖ ≤ 4 * r_k k ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 :=
      ⟨hz.1, by linarith only [hrk0 k, hz.2.1], hz.2.2⟩
    obtain ⟨hu_lt, hge_all⟩ := hCband_far k z hz4
    let p : StandardHandle :=
      (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu_lt.le⟩,
       ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.2⟩)
    have hp_eq : C_sc.disc.extMap z = C_sc.disc.framing p := by
      rw [← C_sc.disc.extMap_eq]; congr 1; exact (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
    obtain ⟨w, hw_le, -, hEq_th⟩ := hCsc_pt (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2
    refine ⟨?_, ?_⟩
    · rw [← euc2ProdToEuc4_euc4ToEuc2Prod z, hEq_th]
      exact hCth_O k ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, w),
        ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hrk_lt k, hr0_pos k, hz4.2.1],
         by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hw_le.trans hz.2.2⟩, rfl⟩
    · rw [hp_eq]
      rintro (((hC | hZ) | hSt) | hBa)
      · exact Set.disjoint_left.mp hCsc_clear ⟨p, hge_all, rfl⟩ hC
      · exact Set.disjoint_left.mp hCA_open_disj_Z (hCsc_open_sub_A3 ⟨p, mem_ball_zero_iff.mpr hu_lt, rfl⟩) (Or.inl hZ)
      · exact Set.disjoint_left.mp hCA_open_disj_Z (hCsc_open_sub_A3 ⟨p, mem_ball_zero_iff.mpr hu_lt, rfl⟩) (Or.inr hSt)
      · exact Set.disjoint_left.mp hCA3'_basis (hCsc_sub_A3' ⟨p, rfl⟩) hBa
  have hVin_seam (k : Fin m) : Set.range (b_tgt k).map ⊆ V_in k := by
    rintro _ ⟨pa, rfl⟩
    let pa_fl : attachingRegion := flipVAttachingCoord pa
    have hflip : (b_tgt k).map pa = (b_tgt k).flipV.map pa_fl := by
      change (b_tgt k).map pa = (b_tgt k).map (flipVAttachingCoord (flipVAttachingCoord pa))
      rw [flipVAttachingCoord_invol]
    let z_in : Euc4 := euc2ProdToEuc4 ((1 / 2 : ℝ) • pa_fl.1.1.1, pa_fl.1.2.1)
    have hz1 : ‖(euc4ToEuc2Prod z_in).1‖ = 1 / 2 := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        mem_sphere_zero_iff_norm.mp pa_fl.2, mul_one]
    have hz2 : ‖(euc4ToEuc2Prod z_in).2‖ ≤ 1 := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp pa_fl.1.2.2
    have hEq_tube : (b_tgt k).map pa = φ_tube k (tubeNeck4D 1 1 (wScale k) z_in) := by
      rw [hflip, hInner k z_in hz1 hz2]
      have h2eq : (2 : ℝ) • (euc4ToEuc2Prod z_in).1 = pa_fl.1.1.1 := by
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]; norm_num
      rw [h2eq, show (euc4ToEuc2Prod z_in).2 = pa_fl.1.2.1 by rw [euc4ToEuc2Prod_euc2ProdToEuc4]]
      exact ((D_tgt k).flipV.disc.extMap_eq pa_fl.1).trans ((D_tgt k).flipV.disc.agrees_boundary pa_fl) |>.symm
    rw [hEq_tube]
    refine ⟨hTube_sub k ⟨_, ⟨z_in, ⟨by linarith only [hz1], by linarith only [hz1], hz2⟩, rfl⟩, rfl⟩, ?_⟩
    exact Set.disjoint_left.mp (hTube_disj_Cband k) ⟨_, ⟨z_in, ⟨by linarith only [hz1], by linarith only [hz1], hz2⟩, rfl⟩, rfl⟩
  obtain ⟨C_out, -, hCout_rng⟩ :=
    step1_cap_multi_tube_into_caps C_sc (fun k => (x_s k : Euc2)) r_k (fun _ => 1) wScale
      hrk0 (fun k => by linarith only [hrk_lt k, hx_in k, hr0_pos k])
      (fun k₁ k₂ hne => by linarith only [hrk_lt k₁, hrk_lt k₂, hx_disj hne, hr0_pos k₁, hr0_pos k₂])
      (fun k => hCsc_injBall k (hCth_inj k))
      (fun _ => zero_lt_one) hw0 hwMax U_tube φ_tube b_tgt D_tgt V_col V_in
      hUt_open hVcol_open (fun k => (hVcol_open k).sdiff (hCband_cl k))
      hUt_sub hφ_cd hφ_bij hφ_inj
      (fun k z hz1 hz2 => by
        rw [hOuter k z hz1 hz2]; dsimp only [affDisc4D]
        have hnorm : ‖((x_s k : Euc2) + r_k k • (euc4ToEuc2Prod z).1) - (x_s k : Euc2)‖ ≤ (257 / 256 : ℝ) * r_k k := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hrk0 k), hz1, mul_one]; linarith only [hrk0 k]
        exact (hCsc_near k _ _ hnorm).symm)
      hInner
      (fun k => ((hWk_K k).mono_left (hOhit_sub_W k)).mono_left fun y hy => (hTube_sub k hy).1)
      (fun k => Set.disjoint_left.mpr fun y hyT hyB =>
        (hTube_sub k (image_mono (image_mono (show K_ann_out ⊆ K_ann from fun z hz => ⟨hz.1, hz.2.1.le, hz.2.2⟩)) hyT)).2
          (Or.inl (Or.inl (Or.inr (hCA_bdy_sub_Zforb hyB)))))
      hTube_disj_Cband hDtgt_tube
      (fun k => (hDtgt_C k).mono_right (by
        rintro _ ⟨z, hz, rfl⟩
        have hz_far := hCband_far k z hz
        let p : StandardHandle :=
          (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz_far.1.le⟩,
           ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.2⟩)
        have hp_eq : C_sc.disc.extMap z = C_sc.disc.framing p := by
          rw [← C_sc.disc.extMap_eq]; congr 1; exact (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
        rw [hp_eq]; exact hCsc_rng ⟨p, rfl⟩))
      (fun k => Set.disjoint_left.mpr fun y hyD hyB =>
        (hDtgt_sub k hyD).2 (Or.inl (Or.inl (Or.inr (hCA_bdy_sub_Zforb hyB)))))
      hVcol_band
      (fun k => (hWk_K k).mono_left (sdiff_subset.trans (hOhit_sub_W k)))
      (fun k => Set.disjoint_left.mpr fun y hyV hyB => hyV.2 (Or.inl (Or.inl (Or.inr (hCA_bdy_sub_Zforb hyB)))))
      hVin_seam
      (fun k => (hWk_K k).mono_left ((sdiff_subset.trans sdiff_subset).trans (hOhit_sub_W k)))
      (fun k => Set.disjoint_left.mpr fun y hyV hyB => hyV.1.2 (Or.inl (Or.inl (Or.inr (hCA_bdy_sub_Zforb hyB)))))
      (fun k => disjoint_sdiff_left)
  have hPiece_sub (k : Fin m) :
      V_col k ∪ V_in k ∪ (φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' K_ann)) ∪ Set.range (D_tgt k).disc.framing ⊆
        W_k k \ (Z_core ∪ Z_forb ∪ Z_stage ∪ Z_basis) :=
    union_subset (union_subset (union_subset
      (fun _ hy => ⟨hOhit_sub_W k hy.1, hy.2⟩)
      (fun _ hy => ⟨hOhit_sub_W k hy.1.1, hy.1.2⟩))
      (fun _ hy => ⟨hOhit_sub_W k (hTube_sub k hy).1, (hTube_sub k hy).2⟩))
      (hDtgt_sub k)
  refine ⟨{ C_out := C_out, hrng := ?_, hopen := ?_, hCB := ?_, hZS := ?_ }⟩
  · intro y hy
    rcases hCout_rng hy with ⟨p, -, rfl⟩ | hU
    · exact Or.inl (hCA3'_rng (hCsc_sub_A3' ⟨p, rfl⟩))
    · rcases mem_iUnion.mp hU with ⟨k, hk⟩; exact Or.inr (hWk_sub_Whit k (hPiece_sub k hk).1)
  · rintro y ⟨p, hp, rfl⟩
    rcases hCout_rng ⟨p, rfl⟩ with ⟨q, -, hqEq⟩ | hU
    · by_cases hlt : ‖(q.1 : Euc2)‖ < 1
      · exact Or.inl (hCsc_open_sub_A3 ⟨q, mem_ball_zero_iff.mpr hlt, hqEq⟩)
      · have h1 : ‖(q.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp hlt)
        let qb : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr h1⟩
        exact False.elim (Set.disjoint_left.mp C_out.open_disj_bdy ⟨p, hp, rfl⟩
          ⟨qb, (C_sc.disc.agrees_boundary qb).symm.trans hqEq⟩)
    · rcases mem_iUnion.mp hU with ⟨k, hk⟩; exact Or.inr (hWk_sub_Whit k (hPiece_sub k hk).1)
  · rw [Set.disjoint_left]; intro y hy hCB
    rcases hCout_rng hy with ⟨p, hp, rfl⟩ | hU
    · exact hCB.elim (Set.disjoint_left.mp hCsc_clear ⟨p, hp, rfl⟩) (Set.disjoint_left.mp hCA3'_basis (hCsc_sub_A3' ⟨p, rfl⟩))
    · rcases mem_iUnion.mp hU with ⟨k, hk⟩
      exact hCB.elim (fun hC => (hPiece_sub k hk).2 (Or.inl (Or.inl (Or.inl hC))))
        (fun hB => (hPiece_sub k hk).2 (Or.inr hB))
  · rw [Set.disjoint_left]; rintro y ⟨p, hp, rfl⟩ hZS
    rcases hCout_rng ⟨p, rfl⟩ with ⟨q, -, hqEq⟩ | hU
    · by_cases hlt : ‖(q.1 : Euc2)‖ < 1
      · exact Set.disjoint_left.mp hCA_open_disj_Z (hCsc_open_sub_A3 ⟨q, mem_ball_zero_iff.mpr hlt, hqEq⟩) hZS
      · have h1 : ‖(q.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp hlt)
        let qb : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr h1⟩
        exact False.elim (Set.disjoint_left.mp C_out.open_disj_bdy ⟨p, hp, rfl⟩
          ⟨qb, (C_sc.disc.agrees_boundary qb).symm.trans hqEq⟩)
    · rcases mem_iUnion.mp hU with ⟨k, hk⟩
      exact hZS.elim (fun hZ => (hPiece_sub k hk).2 (Or.inl (Or.inl (Or.inr hZ))))
        (fun hSt => (hPiece_sub k hk).2 (Or.inl (Or.inr hSt)))


end Poincare4DModern.Core
