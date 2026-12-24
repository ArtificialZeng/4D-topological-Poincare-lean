import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_L17_4_BaseTubeSingle4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_GropeCollar4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushDownAndTube4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (L17.5a): Single-Handle & Single-Cap Grope Base Tubing
(`OAI_SwarmP1BDirect_Step1_L17_5_BaseTubeSingle4D`)

Grope twin of `OAI_SwarmP1BDirect_Step1_L17_4_BaseTubeSingle4D` for BKKPR Lemma 17.5:
1. `Step1HandleGropeTubeData` & `step1_l17_5_singleHandle_necks_and_gropes`: extracts `m` pairwise
   framing-disjoint meridian discs `D_e k` and `m` pairwise body-disjoint height-`(a + 1)` gropes
   `T_e k` (`step1_exterior_parallelCopies`), builds matched pairwise-disjoint necks `φ_tube k`
   (`step1_handle_build_matched_necks`), thins each meridian annulus (`step1_thin_meridAnnulus_clear_core`),
   separates seam neighborhoods `V_merid k` inside `V_ext_h`, and glues `T_e_th k` via
   `step1_meridAnnulus_glue_grope` to yield globally pairwise-body-disjoint target gropes
   `G_tgt k : SmoothModelGrope4D (b_tgt k) (a + 1)`.
2. `Step1TubedGropeOut` & `step1_l17_5_singleCap_tube_grope`: upgrades an embedded scaled cap `C_sc`
   to `SmoothModelGrope4D b_B (a + 1)` — via `upgrade_embedded_cap_to_height_succ` when `m = 0`,
   and via `smooth_cap_tube_into_gropes` when `m ≥ 1`!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Flat data bundle for a single glued target grope `G_tgt` on handle `h`. -/
structure Step1TgtGropeData {K : Set M} {a : ℕ} {b_e : FramedDiskBoundary M K}
    (D_e_th : SmoothCap4D b_e) (T_e_th : SmoothModelGrope4D b_e (a + 1))
    (b_q sgnV1 : Bool) (r_k ρ_k : ℝ)
    (W_h V_merid Z_bad Z_capsA Z_allC Z_otherSB Z_otherExt tubeK : Set M) where
  b_tgt : FramedDiskBoundary M K
  G_tgt : SmoothModelGrope4D b_tgt (a + 1)
  hbdy : ∀ p : attachingRegion,
    b_tgt.flipV.map p = D_e_th.disc.extMap (euc2ProdToEuc4
      (r_k • tgReflX2D b_q p.1.1.1, ρ_k • tgReflY2D sgnV1 (tgReflX2D false p.1.2.1)))
  hsub_pieces : SmoothModelGrope4D.bodyCarrier G_tgt ⊆
    Set.range D_e_th.disc.framing ∪ SmoothModelGrope4D.bodyCarrier T_e_th ∪ V_merid
  hsub_W : SmoothModelGrope4D.bodyCarrier G_tgt ⊆ W_h \ Z_bad
  hcapsA_out : SmoothModelGrope4D.bodyCarrier G_tgt ⊆
    SmoothModelGrope4D.bodyCarrier T_e_th ∪ Z_capsAᶜ
  hcaps : SmoothModelGrope4D.capsCarrier G_tgt = SmoothModelGrope4D.capsCarrier T_e_th
  hopenCaps : SmoothModelGrope4D.openCapsCarrier G_tgt = SmoothModelGrope4D.openCapsCarrier T_e_th
  hinter_tube : SmoothModelGrope4D.bodyCarrier G_tgt ∩ tubeK = Set.range b_tgt.map
  hdisj_allC : Disjoint (SmoothModelGrope4D.bodyCarrier G_tgt) Z_allC
  hdisj_otherSB : Disjoint (SmoothModelGrope4D.bodyCarrier G_tgt) Z_otherSB
  hdisj_otherExt : Disjoint (SmoothModelGrope4D.bodyCarrier G_tgt) Z_otherExt

/-- Flat data bundle for per-handle matched necks & pairwise-body-disjoint target gropes (L17.5). -/
structure Step1HandleGropeTubeData
    {K : Set M} {a : ℕ} {b_B : FramedDiskBoundary M K} (S_B : SmoothModelSurfaceStage4D b_B)
    {b_ext : FramedDiskBoundary M K}
    (T_ext : SmoothModelGrope4D b_ext (a + 1)) (D_ext : SmoothCap4D b_ext)
    (W_h V_ext_h O_SB Z_core Z_forb Z_stage Z_basis Z_capsA Z_allC Z_otherSB Z_otherExt : Set M)
    {N m : ℕ} {b_C : Fin N → FramedDiskBoundary M K} (C_fam : ∀ i : Fin N, SmoothCap4D (b_C i))
    (own : Fin m → Fin N) (x_s : Fin m → ClosedD2) (r_0 : Fin m → ℝ) where
  r_k : Fin m → ℝ
  ρ_k : Fin m → ℝ
  wScale : Fin m → ℝ
  U_tube : Fin m → Set Euc4
  φ_tube : Fin m → Euc4 → M
  b_tgt : Fin m → FramedDiskBoundary M K
  G_tgt : ∀ k : Fin m, SmoothModelGrope4D (b_tgt k) (a + 1)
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
  hInner : ∀ k (p : attachingRegion),
    (b_tgt k).flipV.map p =
      φ_tube k (tubeNeck4D 1 1 (wScale k) (euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1.1, p.1.2.1)))
  hTube_sub : ∀ k, φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 |
    1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ⊆
    (O_SB ∩ S_B.toThickened.thickening) \ (Z_core ∪ Z_forb ∪ Z_stage ∪ Z_basis ∪ Z_capsA)
  hTube_pw : Pairwise fun k₁ k₂ => Disjoint
    (φ_tube k₁ '' (tubeNeck4D 1 1 (wScale k₁) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
    (φ_tube k₂ '' (tubeNeck4D 1 1 (wScale k₂) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
  hStart_disj : ∀ (k : Fin m) (i : Fin N) (u v : Euc2), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
    (∀ k' : Fin m, own k' = i → r_k k' ≤ ‖u - (x_s k' : Euc2)‖) →
    (∀ k' : Fin m, own k' = i → ‖u - (x_s k' : Euc2)‖ ≤ r_0 k' → ‖v‖ ≤ ρ_k k') →
    (own k ≠ i → (C_fam i).disc.extMap (euc2ProdToEuc4 (u, v)) ∉
      φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 |
        1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) ∧
    (own k = i → (C_fam i).disc.extMap (euc2ProdToEuc4 (u, v)) ∉
      φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 |
        1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
  hStart_near : ∀ k (u v : Euc2), r_k k ≤ ‖u - (x_s k : Euc2)‖ →
    ‖u - (x_s k : Euc2)‖ ≤ (129 / 128 : ℝ) * r_k k → ‖v‖ ≤ ρ_k k →
    (C_fam (own k)).disc.extMap (euc2ProdToEuc4 (u, v)) ∉ S_B.toThickened.coreSurface
  hGtgt_sub_W : ∀ k, SmoothModelGrope4D.bodyCarrier (G_tgt k) ⊆
    W_h \ (Z_core ∪ Z_forb ∪ Z_stage ∪ Z_basis)
  hGtgt_pieces : ∀ k, SmoothModelGrope4D.bodyCarrier (G_tgt k) ⊆
    Set.range D_ext.disc.framing ∪ SmoothModelGrope4D.bodyCarrier T_ext ∪ V_ext_h
  hGtgt_capsA_out : ∀ k, SmoothModelGrope4D.bodyCarrier (G_tgt k) ⊆
    SmoothModelGrope4D.bodyCarrier T_ext ∪ Z_capsAᶜ
  hGtgt_caps : ∀ k, SmoothModelGrope4D.capsCarrier (G_tgt k) ⊆ SmoothModelGrope4D.capsCarrier T_ext
  hGtgt_openCaps : ∀ k,
    SmoothModelGrope4D.openCapsCarrier (G_tgt k) ⊆ SmoothModelGrope4D.openCapsCarrier T_ext
  hGtgt_pw : Pairwise fun k₁ k₂ =>
    Disjoint (SmoothModelGrope4D.bodyCarrier (G_tgt k₁)) (SmoothModelGrope4D.bodyCarrier (G_tgt k₂))
  hGtgt_inter_tube : ∀ k, SmoothModelGrope4D.bodyCarrier (G_tgt k) ∩
    (φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 |
      1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) =
    Set.range (b_tgt k).map
  hGtgt_disj_other_tube : ∀ k₁ k₂, k₁ ≠ k₂ →
    Disjoint (SmoothModelGrope4D.bodyCarrier (G_tgt k₁))
      (φ_tube k₂ '' (tubeNeck4D 1 1 (wScale k₂) '' {z : Euc4 |
        1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
  hGtgt_disj_allC : ∀ k, Disjoint (SmoothModelGrope4D.bodyCarrier (G_tgt k)) Z_allC
  hGtgt_disj_otherSB : ∀ k, Disjoint (SmoothModelGrope4D.bodyCarrier (G_tgt k)) Z_otherSB
  hGtgt_disj_otherExt : ∀ k, Disjoint (SmoothModelGrope4D.bodyCarrier (G_tgt k)) Z_otherExt

/-- **Stage 1 (L17.5)**: Single-handle matched necks & pairwise-body-disjoint glued height-`(a + 1)`
target gropes. -/
theorem step1_l17_5_singleHandle_necks_and_gropes
    {K : Set M} {b_S : FramedDiskBoundary M K} {a : ℕ}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus)
    (S_B : SmoothModelSurfaceStage4D (S.toThickened.basisB j))
    {ε Λ_B δ_B' : ℝ} (hε0 : 0 < ε) (hΛB0 : 0 < Λ_B) (hδB'32 : δ_B' ≤ 1 / 32)
    {b_ext : FramedDiskBoundary M K}
    (T_ext : SmoothModelGrope4D b_ext (a + 1)) (D_ext : SmoothCap4D b_ext)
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
    {W_h V_ext_h O_SB Z_core Z_forb Z_stage Z_basis Z_capsA Z_allC Z_otherSB Z_otherExt : Set M}
    (_hWh_open : IsOpen W_h) (hWh_K : Disjoint W_h K)
    (hVext_open : IsOpen V_ext_h) (hVext_sub_W : V_ext_h ⊆ W_h)
    (hOSB_open : IsOpen O_SB) (hOSB_th : S_B.toThickened.thickening ⊆ O_SB) (hOSB_sub_W : O_SB ⊆ W_h)
    (hZcore_cl : IsClosed Z_core) (hZforb_cl : IsClosed Z_forb)
    (hZstage_cl : IsClosed Z_stage) (hZbasis_cl : IsClosed Z_basis)
    (hZcapsA_cl : IsClosed Z_capsA) (hZallC_cl : IsClosed Z_allC)
    (hZotherSB_cl : IsClosed Z_otherSB) (hZotherExt_cl : IsClosed Z_otherExt)
    (hCore_sub_Zcore : S_B.toThickened.coreSurface ⊆ Z_core)
    (hOSB_inter_Zcore : O_SB ∩ Z_core ⊆ S_B.toThickened.coreSurface)
    (hOSB_inter_Zbasis : O_SB ∩ Z_basis ⊆ step1_surfaceBasisCoreSet S_B)
    (hZforb_disj_core : Disjoint Z_forb S_B.toThickened.coreSurface)
    (hZcapsA_disj_core : Disjoint Z_capsA S_B.toThickened.coreSurface)
    (hSB_sdiff_Zstage : Disjoint (S_B.toThickened.thickening \ Set.range (S.toThickened.basisB j).map) Z_stage)
    (hD_sub_Vext : Set.range D_ext.disc.framing ⊆ V_ext_h)
    (hD_disj_bad : Disjoint (Set.range D_ext.disc.framing) (Z_forb ∪ Z_stage ∪ Z_basis ∪ Z_capsA))
    (hD_disj_allC : Disjoint (Set.range D_ext.disc.framing) Z_allC)
    (hD_disj_otherSB : Disjoint (Set.range D_ext.disc.framing) Z_otherSB)
    (hD_disj_otherExt : Disjoint (Set.range D_ext.disc.framing) Z_otherExt)
    (hD_inter_Zcore : Set.range D_ext.disc.framing ∩ Z_core ⊆ S_B.toThickened.coreSurface)
    (hT_sub_W : SmoothModelGrope4D.bodyCarrier T_ext ⊆ W_h)
    (hT_disj_bad : Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) (Z_core ∪ Z_forb ∪ Z_stage ∪ Z_basis))
    (hT_disj_allC : Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) Z_allC)
    (hT_disj_otherSB : Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) Z_otherSB)
    (hT_disj_otherExt : Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) Z_otherExt)
    (hT_open_sub_capsA : SmoothModelGrope4D.openCapsCarrier T_ext ⊆ Z_capsA)
    {N m : ℕ} {b_C : Fin N → FramedDiskBoundary M K} (C_fam : ∀ i : Fin N, SmoothCap4D (b_C i))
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
    Nonempty (Step1HandleGropeTubeData S_B T_ext D_ext W_h V_ext_h O_SB
      Z_core Z_forb Z_stage Z_basis Z_capsA Z_allC Z_otherSB Z_otherExt C_fam own x_s r_0) := by
  classical
  let α_ext : ℝ := gropeShiftBound (a + 1)
  have hα0 : 0 < α_ext := by dsimp only [α_ext, gropeShiftBound]; positivity
  have hα16 : α_ext ≤ 1 / 16 := (gropeShiftBound_le_200 (a + 1)).trans (by norm_num)
  have hρ0 : 0 < Real.sin α_ext / 8 :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith only [hα16, Real.pi_gt_three])) (by norm_num)
  have hD_sub_W : Set.range D_ext.disc.framing ⊆ W_h := hD_sub_Vext.trans hVext_sub_W
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace StandardHandle := inferInstance
  let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  obtain ⟨α_c, ρ_c, hαc, hρc0, hρc32, u_e, hue_base, hue_inj, hue_notUs,
      hDe_hit, hDe_uniq, hDe_tr, hDe_inj, hDe_pw, hTe_pw, hTe_inter_De, hTe_disj_otherDe⟩ :=
    step1_exterior_parallelCopies S j S_B hε0 hΛB0 hρ0 hδB'32 T_ext D_ext hT_inter_D hD_inj hD_eq hD_hits
      m (Set.finite_range u_s)
  let hα16_c (k : Fin m) : |α_c k| ≤ 1 / 16 := ((hαc k).trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)
  let b_e (k : Fin m) : FramedDiskBoundary M K := b_ext.subDisc (hα16_c k) hρc0 hρc32
  let D_e (k : Fin m) : SmoothCap4D (b_e k) := D_ext.subCap (hα16_c k) hρc0 hρc32
  let T_e_sub (k : Fin m) := SmoothModelGrope4D.subGrope T_ext (hαc k) hρc0 hρc32
  let T_e (k : Fin m) : SmoothModelGrope4D (b_e k) (a + 1) := (T_e_sub k).1
  let A_ext : Set M := Z_forb ∪ Z_capsA ∪ SmoothModelGrope4D.bodyCarrier T_ext
  have hAext_cl : IsClosed A_ext :=
    (hZforb_cl.union hZcapsA_cl).union (SmoothModelGrope4D.isCompact_bodyCarrier T_ext).isClosed
  have hAext_disj : Disjoint A_ext S_B.toThickened.coreSurface :=
    (hZforb_disj_core.union_left hZcapsA_disj_core).union_left
      (hT_disj_bad.mono_right (hCore_sub_Zcore.trans
        (subset_union_left.trans (subset_union_left.trans subset_union_left))))
  obtain ⟨b_q, sgnV1, r_k, r_mid_s, r_mid_e, ρ_k, ρ_e_thin, wScale, hρe0, hρe32, U_tube, φ_tube,
      hbds, hUt_open, hUt_sub, hφ_cd, hφ_bij, hφ_inj, hOuter, hInner, hTube_sub, hTube_pw,
      hStart_disj, hEnd_disj_other, -, hEnd_disj, hStart_near, hEnd_near, hEnd_far⟩ :=
    step1_handle_build_matched_necks S_B hOSB_open (S_B.toThickened.coreSurface_subset.trans hOSB_th)
      (hWh_K.mono_left hOSB_sub_W) hAext_cl hAext_disj
      C_fam own x_s u_s r_0 hr0_pos hx_in hx_disj hus_base hus_inj hHit_s hTr_s
      Set.finite_empty (empty_subset _) (fun _ h => h)
      (fun i x hx => Or.inl (hC_core_hits i x hx)) hC_far_disj
      D_e hDe_inj hDe_pw u_e hue_base hue_inj (fun _ h => h) (fun k₁ k₂ hEq => hue_notUs k₂ ⟨k₁, hEq⟩)
      hDe_hit hDe_uniq hDe_tr
  let K_ann : Set Euc4 := {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  let tubeImg (k : Fin m) : Set M := φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' K_ann)
  have h0_le : |(0 : ℝ)| ≤ gropeShiftBound (a + 1) := by
    rw [abs_zero]; unfold gropeShiftBound; positivity
  let b_e_th (k : Fin m) : FramedDiskBoundary M K :=
    (b_e k).subDisc ((h0_le.trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)) (hρe0 k) (hρe32 k)
  let D_e_th (k : Fin m) : SmoothCap4D (b_e_th k) :=
    (D_e k).subCap ((h0_le.trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)) (hρe0 k) (hρe32 k)
  let T_e_th_sub (k : Fin m) := SmoothModelGrope4D.subGrope (T_e k) h0_le (hρe0 k) (hρe32 k)
  let T_e_th (k : Fin m) : SmoothModelGrope4D (b_e_th k) (a + 1) := (T_e_th_sub k).1
  have hDeth_ext (k : Fin m) (w : Euc4) : (D_e_th k).disc.extMap w =
      (D_e k).disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, ρ_e_thin k • (euc4ToEuc2Prod w).2)) := by
    change (D_e k).disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1,
      WithLp.toLp 2 ![ρ_e_thin k * (euc4ToEuc2Prod w).2 0, Real.sin 0 + ρ_e_thin k * (euc4ToEuc2Prod w).2 1])) = _
    congr 1; rw [Real.sin_zero, zero_add]
    apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
    ext i; fin_cases i <;> simp
  have hDeth_sub_De (k : Fin m) : Set.range (D_e_th k).disc.framing ⊆ Set.range (D_e k).disc.framing :=
    (D_e k).subCap_range_subset _ _ _
  have hDeth_sub (k : Fin m) : Set.range (D_e_th k).disc.framing ⊆ Set.range D_ext.disc.framing :=
    (hDeth_sub_De k).trans (D_ext.subCap_range_subset _ _ _)
  have hTeth_sub_Te (k : Fin m) :
      SmoothModelGrope4D.bodyCarrier (T_e_th k) ⊆ SmoothModelGrope4D.bodyCarrier (T_e k) :=
    (T_e_th_sub k).2.1
  have hTeth_sub (k : Fin m) :
      SmoothModelGrope4D.bodyCarrier (T_e_th k) ⊆ SmoothModelGrope4D.bodyCarrier T_ext :=
    (hTeth_sub_Te k).trans (T_e_sub k).2.1
  have hTeth_caps (k : Fin m) :
      SmoothModelGrope4D.capsCarrier (T_e_th k) ⊆ SmoothModelGrope4D.capsCarrier T_ext :=
    (T_e_th_sub k).2.2.1.trans (T_e_sub k).2.2.1
  have hTeth_open (k : Fin m) :
      SmoothModelGrope4D.openCapsCarrier (T_e_th k) ⊆ SmoothModelGrope4D.openCapsCarrier T_ext :=
    (T_e_th_sub k).2.2.2.1.trans (T_e_sub k).2.2.2.1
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
    have h2 : ρ_e_thin k • p₁.2.1 = ρ_e_thin k • p₂.2.1 :=
      congrArg (fun x : StandardHandle => (x.2 : Euc2)) hqEq
    exact Prod.ext h1 (Subtype.ext (smul_right_injective Euc2 (hρe0 k).ne' h2))
  have htube_cl (k : Fin m) : IsClosed (tubeImg k) := by
    have hTneck_cpt : IsCompact (tubeNeck4D 1 1 (wScale k) '' K_ann) :=
      step1_isCompact_K_ann.image_of_continuousOn
        ((tubeNeck4D_contDiffOn 1 1 (wScale k)).continuousOn.mono fun z hz => by
          change (euc4ToEuc2Prod z).1 ≠ 0; intro h0
          have := hz.1; rw [h0, norm_zero] at this; norm_num at this)
    exact (hTneck_cpt.image_of_continuousOn ((hφ_cd k).continuousOn.mono (hUt_sub k))).isClosed
  -- Choose pairwise-disjoint open seam neighborhoods `V_merid k ⊆ V_ext_h` around `range (b_e_th k).map`!
  let Seam (k : Fin m) : Set M := Set.range (b_e_th k).map
  have hSeam_sub_De (k : Fin m) : Seam k ⊆ Set.range (D_e k).disc.framing :=
    Subset.trans (fun _ ⟨pa, hpa⟩ => hpa ▸ ⟨pa.1, (D_e_th k).disc.agrees_boundary pa⟩) (hDeth_sub_De k)
  let Z_allTubes : Set M := ⋃ k' : Fin m, tubeImg k'
  have hZallTubes_cl : IsClosed Z_allTubes := isClosed_iUnion_of_finite htube_cl
  let Z_othCopy (k : Fin m) : Set M :=
    ⋃ k' : Fin m, if k' = k then ∅ else Set.range (D_e k').disc.framing ∪ SmoothModelGrope4D.bodyCarrier (T_e k')
  have hZothCopy_cl (k : Fin m) : IsClosed (Z_othCopy k) := by
    refine isClosed_iUnion_of_finite fun k' => ?_
    split_ifs
    · exact isClosed_empty
    · exact (isCompact_range (D_e k').disc.framing.continuous).isClosed.union
        (SmoothModelGrope4D.isCompact_bodyCarrier (T_e k')).isClosed
  let Z_glob : Set M := Z_core ∪ Z_forb ∪ Z_stage ∪ Z_basis ∪ Z_capsA ∪
    Z_allC ∪ Z_otherSB ∪ Z_otherExt ∪ Z_allTubes
  have hZglob_cl : IsClosed Z_glob :=
    ((((((((hZcore_cl.union hZforb_cl).union hZstage_cl).union hZbasis_cl).union
      hZcapsA_cl).union hZallC_cl).union hZotherSB_cl).union hZotherExt_cl).union hZallTubes_cl)
  let U_merid (k : Fin m) : Set M := V_ext_h \ (Z_glob ∪ Z_othCopy k)
  have hSeam_sub_U (k : Fin m) : Seam k ⊆ U_merid k := by
    rintro _ ⟨pa, rfl⟩
    have hp_eq : (b_e_th k).map pa = (D_e_th k).disc.framing pa.1 := ((D_e_th k).disc.agrees_boundary pa).symm
    have hInDe : (D_e_th k).disc.framing pa.1 ∈ Set.range (D_e k).disc.framing := hDeth_sub_De k ⟨pa.1, rfl⟩
    have hInD : (D_e_th k).disc.framing pa.1 ∈ Set.range D_ext.disc.framing := hDeth_sub k ⟨pa.1, rfl⟩
    have h1 : ‖(pa.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp pa.2
    rw [hp_eq]; refine ⟨hD_sub_Vext hInD, ?_⟩
    rintro (((((((((hC | hZ) | hSt) | hBa) | hCA) | hAllC) | hOSB) | hOExt) | hTb) | hOth)
    · exact hEnd_far k pa.1 (by linarith only [h1, (hbds k).2.2.2.2.1]) (hD_inter_Zcore ⟨hInD, hC⟩)
    · exact Set.disjoint_left.mp hD_disj_bad hInD (Or.inl (Or.inl (Or.inl hZ)))
    · exact Set.disjoint_left.mp hD_disj_bad hInD (Or.inl (Or.inl (Or.inr hSt)))
    · exact Set.disjoint_left.mp hD_disj_bad hInD (Or.inl (Or.inr hBa))
    · exact Set.disjoint_left.mp hD_disj_bad hInD (Or.inr hCA)
    · exact Set.disjoint_left.mp hD_disj_allC hInD hAllC
    · exact Set.disjoint_left.mp hD_disj_otherSB hInD hOSB
    · exact Set.disjoint_left.mp hD_disj_otherExt hInD hOExt
    · rcases mem_iUnion.mp hTb with ⟨k', hk'⟩
      by_cases hkk : k' = k
      · subst hkk
        exact Set.disjoint_left.mp (hEnd_disj k') hk' ⟨pa.1, Or.inr (by linarith only [h1, (hbds k').2.2.2.2.1]), rfl⟩
      · exact Set.disjoint_left.mp (hEnd_disj_other k' k hkk) hk' ⟨pa.1, rfl⟩
    · rcases mem_iUnion.mp hOth with ⟨k', hk'⟩
      split_ifs at hk' with hkk
      · exact hk'
      · rcases hk' with hDk' | hTk'
        · exact Set.disjoint_left.mp (hDe_pw (Ne.symm hkk)) hInDe hDk'
        · exact Set.disjoint_left.mp (hTe_disj_otherDe k' k hkk) hTk' hInDe
  obtain ⟨V_merid, hVm_open, hVm_seam, hVm_sub, hVm_pw⟩ :=
    step1_locallyFinite_disjoint_open_nbhds Seam U_merid
      (fun k => isCompact_range (b_e_th k).isEmbedding.continuous)
      (fun k => hVext_open.sdiff (hZglob_cl.union (hZothCopy_cl k)))
      hSeam_sub_U
      (fun k₁ k₂ hne => (hDe_pw hne).mono (hSeam_sub_De k₁) (hSeam_sub_De k₂))
      (locallyFinite_of_finite _)
  have hTgt_ex : ∀ k : Fin m, Nonempty (Step1TgtGropeData (D_e_th k) (T_e_th k)
      (b_q k) (sgnV1 k) (r_k k) (ρ_k k) W_h (V_merid k)
      (Z_core ∪ Z_forb ∪ Z_stage ∪ Z_basis) Z_capsA Z_allC Z_otherSB Z_otherExt (tubeImg k)) := fun k => by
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
    have hTeth_inter_Dcl : SmoothModelGrope4D.bodyCarrier (T_e_th k) ∩ Set.range D_cl.disc.framing =
        Set.range (b_e_th k).map := by
      apply Subset.antisymm
      · intro y ⟨hyT, hyD⟩
        have hy0 : y ∈ SmoothModelGrope4D.bodyCarrier (T_e k) ∩ Set.range (D_e k).disc.framing :=
          ⟨hTeth_sub_Te k hyT, hDeth_sub_De k (hDcl_sub hyD)⟩
        rw [hTe_inter_De k] at hy0
        have hy1 : y ∈ SmoothModelGrope4D.bodyCarrier (T_e_th k) ∩ Set.range (b_e k).map := ⟨hyT, hy0⟩
        rwa [(T_e_th_sub k).2.2.2.2] at hy1
      · rintro _ ⟨pa, rfl⟩
        exact ⟨SmoothModelGrope4D.bdry_subset_bodyCarrier (T_e_th k) ⟨pa, rfl⟩,
          ⟨pa.1, D_cl.disc.agrees_boundary pa⟩⟩
    have hTeth_open_disj_Dcl : Disjoint (SmoothModelGrope4D.openCapsCarrier (T_e_th k))
        (Set.range D_cl.disc.framing) :=
      (hD_disj_bad.mono_right subset_union_right).symm.mono
        ((hTeth_open k).trans hT_open_sub_capsA) hDcl_sub_Dext
    let V_amb : Set M := V_merid k \ (D_cl.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r_k k})
    have hVamb_open : IsOpen V_amb :=
      (hVm_open k).sdiff ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).isCompact.image
        D_cl.disc.framing.continuous).isClosed
    have hVamb_seam : Set.range (b_e_th k).map ⊆ V_amb := by
      rintro _ ⟨pa, rfl⟩
      refine ⟨hVm_seam k ⟨pa, rfl⟩, ?_⟩
      rintro ⟨q, hq_le, hqEq⟩
      rw [← D_cl.disc.agrees_boundary pa] at hqEq
      have hpq := hDcl_inj (hDeth_inj k) (mem_univ _) (mem_univ _) hqEq
      have hq_le' : ‖(q.1 : Euc2)‖ ≤ r_k k := hq_le
      rw [hpq] at hq_le'
      have h1 : ‖(pa.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp pa.2
      linarith only [h1, hq_le', (hbds k).2.2.2.1, (hbds k).2.2.2.2.1]
    obtain ⟨b_tgt, G_tgt, hbtgt_eq, hGtgt_body, hGtgt_inter_r, hGtgt_caps, hGtgt_open⟩ :=
      step1_meridAnnulus_glue_grope D_cl (hDcl_inj (hDeth_inj k)) (T_e_th k)
        hTeth_inter_Dcl hTeth_open_disj_Dcl
        (b_q k) (sgnV1 k) (hbds k).1 (by linarith only [(hbds k).2.2.2.1, (hbds k).1])
        (hbds k).2.2.2.2.1 (hbds k).2.2.2.2.2.1 (hbds k).2.2.2.2.2.2.1
        V_amb hVamb_open hVamb_seam
        (hWh_K.mono_left ((sdiff_subset.trans (hVm_sub k)).trans (sdiff_subset.trans hVext_sub_W)))
        (Set.disjoint_left.mpr fun y hyV hyO =>
          (hVm_sub k hyV.1).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (hT_open_sub_capsA (hTeth_open k hyO)))))))))
        disjoint_sdiff_left
    refine ⟨{
      b_tgt := b_tgt, G_tgt := G_tgt
      hbdy := fun p => by
        rw [hbtgt_eq p]; apply hDcl_near
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hbds k).1, tgReflX2D_norm,
          mem_sphere_zero_iff_norm.mp p.2, mul_one]
        linarith only [(hbds k).1]
      hsub_pieces := fun y hy => by
        rcases hGtgt_body hy with (⟨p, -, rfl⟩ | hT) | hV
        · exact Or.inl (Or.inl (hDcl_sub ⟨p, rfl⟩))
        · exact Or.inl (Or.inr hT)
        · exact Or.inr hV.1
      hsub_W := fun y hy => by
        rcases hGtgt_body hy with (⟨p, hp, rfl⟩ | hT) | hV
        · have hInD : D_cl.disc.framing p ∈ Set.range D_ext.disc.framing := hDcl_sub_Dext ⟨p, rfl⟩
          refine ⟨hD_sub_W hInD, ?_⟩
          rintro (((hC | hZ) | hSt) | hBa)
          · exact Set.disjoint_left.mp hDcl_clear ⟨p, hp, rfl⟩ (hD_inter_Zcore ⟨hInD, hC⟩)
          · exact Set.disjoint_left.mp hD_disj_bad hInD (Or.inl (Or.inl (Or.inl hZ)))
          · exact Set.disjoint_left.mp hD_disj_bad hInD (Or.inl (Or.inl (Or.inr hSt)))
          · exact Set.disjoint_left.mp hD_disj_bad hInD (Or.inl (Or.inr hBa))
        · exact ⟨hT_sub_W (hTeth_sub k hT), Set.disjoint_left.mp hT_disj_bad (hTeth_sub k hT)⟩
        · have hVm := hVm_sub k hV.1
          exact ⟨hVext_sub_W hVm.1, fun hbad => hVm.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hbad))))))⟩
      hcapsA_out := fun y hy => by
        rcases hGtgt_body hy with (⟨p, -, rfl⟩ | hT) | hV
        · exact Or.inr fun hCA => Set.disjoint_left.mp hD_disj_bad (hDcl_sub_Dext ⟨p, rfl⟩) (Or.inr hCA)
        · exact Or.inl hT
        · exact Or.inr fun hCA => (hVm_sub k hV.1).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hCA))))))
      hcaps := hGtgt_caps
      hopenCaps := hGtgt_open
      hinter_tube := by
        apply Subset.antisymm
        · intro y ⟨hyG, hyT⟩
          rcases hGtgt_body hyG with (⟨p, hp, rfl⟩ | hT) | hV
          · obtain ⟨w, hw_le, hwEq⟩ := hDcl_pt p
            by_cases hgt : r_k k < ‖(p.1 : Euc2)‖
            · rw [hwEq] at hyT
              refine False.elim (Set.disjoint_left.mp (hEnd_disj k) hyT ⟨(p.1, w), ?_, rfl⟩)
              rcases hp with ⟨_, hhi, hv⟩ | hfar
              · exact Or.inl ⟨hgt, hhi, hw_le.trans hv⟩
              · exact Or.inr hfar
            · have hle : ‖(p.1 : Euc2)‖ ≤ r_k k := not_lt.mp hgt
              rw [← hGtgt_inter_r]; exact ⟨hyG, p, hle, rfl⟩
          · exact False.elim ((hTube_sub k hyT).2 (Or.inl (Or.inr (Or.inr (hTeth_sub k hT)))))
          · exact False.elim ((hVm_sub k hV.1).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, hyT⟩))))
        · rintro _ ⟨pa, rfl⟩
          refine ⟨SmoothModelGrope4D.bdry_subset_bodyCarrier G_tgt ⟨pa, rfl⟩, ?_⟩
          let pa_fl : attachingRegion := flipVAttachingCoord pa
          have hflip : b_tgt.map pa = b_tgt.flipV.map pa_fl := by
            change b_tgt.map pa = b_tgt.map (flipVAttachingCoord (flipVAttachingCoord pa))
            rw [flipVAttachingCoord_invol]
          let z_in : Euc4 := euc2ProdToEuc4 ((1 / 2 : ℝ) • pa_fl.1.1.1, pa_fl.1.2.1)
          have hz1 : ‖(euc4ToEuc2Prod z_in).1‖ = 1 / 2 := by
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mem_sphere_zero_iff_norm.mp pa_fl.2, mul_one]
          have hz2 : ‖(euc4ToEuc2Prod z_in).2‖ ≤ 1 := by
            rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp pa_fl.1.2.2
          refine ⟨tubeNeck4D 1 1 (wScale k) z_in, ⟨z_in, ⟨by linarith, by linarith, hz2⟩, rfl⟩, ?_⟩
          rw [hInner k z_in hz1 hz2, hflip, hbtgt_eq pa_fl]
          have h2eq : (2 : ℝ) • (euc4ToEuc2Prod z_in).1 = pa_fl.1.1.1 := by
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]; norm_num
          rw [h2eq, show (euc4ToEuc2Prod z_in).2 = pa_fl.1.2.1 by rw [euc4ToEuc2Prod_euc2ProdToEuc4]]
          exact (hDcl_near _ _ (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hbds k).1, tgReflX2D_norm,
              mem_sphere_zero_iff_norm.mp pa_fl.2, mul_one]
            linarith only [(hbds k).1])).symm
      hdisj_allC := Set.disjoint_left.mpr fun y hyG hyC => by
        rcases hGtgt_body hyG with (⟨p, -, rfl⟩ | hT) | hV
        · exact Set.disjoint_left.mp hD_disj_allC (hDcl_sub_Dext ⟨p, rfl⟩) hyC
        · exact Set.disjoint_left.mp hT_disj_allC (hTeth_sub k hT) hyC
        · exact (hVm_sub k hV.1).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hyC)))))
      hdisj_otherSB := Set.disjoint_left.mpr fun y hyG hyS => by
        rcases hGtgt_body hyG with (⟨p, -, rfl⟩ | hT) | hV
        · exact Set.disjoint_left.mp hD_disj_otherSB (hDcl_sub_Dext ⟨p, rfl⟩) hyS
        · exact Set.disjoint_left.mp hT_disj_otherSB (hTeth_sub k hT) hyS
        · exact (hVm_sub k hV.1).2 (Or.inl (Or.inl (Or.inl (Or.inr hyS))))
      hdisj_otherExt := Set.disjoint_left.mpr fun y hyG hyE => by
        rcases hGtgt_body hyG with (⟨p, -, rfl⟩ | hT) | hV
        · exact Set.disjoint_left.mp hD_disj_otherExt (hDcl_sub_Dext ⟨p, rfl⟩) hyE
        · exact Set.disjoint_left.mp hT_disj_otherExt (hTeth_sub k hT) hyE
        · exact (hVm_sub k hV.1).2 (Or.inl (Or.inl (Or.inr hyE))) }⟩
  obtain ⟨TgtData⟩ : Nonempty (∀ k : Fin m, Step1TgtGropeData (D_e_th k) (T_e_th k)
      (b_q k) (sgnV1 k) (r_k k) (ρ_k k) W_h (V_merid k)
      (Z_core ∪ Z_forb ∪ Z_stage ∪ Z_basis) Z_capsA Z_allC Z_otherSB Z_otherExt (tubeImg k)) :=
    ⟨fun k => Classical.choice (hTgt_ex k)⟩
  refine ⟨{
    r_k := r_k, ρ_k := ρ_k, wScale := wScale, U_tube := U_tube, φ_tube := φ_tube
    b_tgt := fun k => (TgtData k).b_tgt, G_tgt := fun k => (TgtData k).G_tgt
    hrk0 := fun k => (hbds k).1
    hrk_lt := fun k => by linarith only [(hbds k).2.1, (hbds k).2.2.1]
    hρk0 := fun k => (hbds k).2.2.2.2.2.1
    hρk1 := fun k => (hbds k).2.2.2.2.2.2.1
    hw0 := fun k => (hbds k).2.2.2.2.2.2.2.1
    hwMax := fun k => (hbds k).2.2.2.2.2.2.2.2
    hUt_open := hUt_open, hUt_sub := hUt_sub, hφ_cd := hφ_cd, hφ_bij := hφ_bij, hφ_inj := hφ_inj
    hOuter := hOuter
    hInner := fun k p => by
      let z_in : Euc4 := euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1.1, p.1.2.1)
      have hz1 : ‖(euc4ToEuc2Prod z_in).1‖ = 1 / 2 := by
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mem_sphere_zero_iff_norm.mp p.2, mul_one]
      have hz2 : ‖(euc4ToEuc2Prod z_in).2‖ ≤ 1 := by
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2.2
      rw [hInner k z_in hz1 hz2, (TgtData k).hbdy p]
      have h2eq : (2 : ℝ) • (euc4ToEuc2Prod z_in).1 = p.1.1.1 := by
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]; norm_num
      rw [h2eq, show (euc4ToEuc2Prod z_in).2 = p.1.2.1 by rw [euc4ToEuc2Prod_euc2ProdToEuc4]]
    hTube_sub := fun k y hy => by
      obtain ⟨⟨hyO, hyBase⟩, hyNot⟩ := hTube_sub k hy
      have hySB : y ∈ S_B.toThickened.thickening := by rw [S_B.thickening_eq]; exact Or.inl hyBase
      refine ⟨⟨hyO, hySB⟩, ?_⟩
      rintro ((((hC | hZ) | hSt) | hBa) | hCA)
      · exact hyNot (Or.inl (Or.inl (hOSB_inter_Zcore ⟨hyO, hC⟩)))
      · exact hyNot (Or.inl (Or.inr (Or.inl (Or.inl hZ))))
      · exact Set.disjoint_left.mp hSB_sdiff_Zstage ⟨hySB, fun hb => hyNot (Or.inr hb)⟩ hSt
      · exact Set.disjoint_left.mp (step1_baseMap_disj_surfaceBasisCoreSet S_B) hyBase
          (hOSB_inter_Zbasis ⟨hyO, hBa⟩)
      · exact hyNot (Or.inl (Or.inr (Or.inl (Or.inr hCA))))
    hTube_pw := hTube_pw
    hStart_disj := hStart_disj
    hStart_near := fun k u v hlo hhi hv hC => (hStart_near k u v hlo hhi hv).2 (Or.inl hC)
    hGtgt_sub_W := fun k => (TgtData k).hsub_W
    hGtgt_pieces := fun k y hy => by
      rcases (TgtData k).hsub_pieces hy with (hD | hT) | hV
      · exact Or.inl (Or.inl (hDeth_sub k hD))
      · exact Or.inl (Or.inr (hTeth_sub k hT))
      · exact Or.inr (hVm_sub k hV).1
    hGtgt_capsA_out := fun k y hy => by
      rcases (TgtData k).hcapsA_out hy with hT | hCA
      · exact Or.inl (hTeth_sub k hT)
      · exact Or.inr hCA
    hGtgt_caps := fun k => by rw [(TgtData k).hcaps]; exact hTeth_caps k
    hGtgt_openCaps := fun k => by rw [(TgtData k).hopenCaps]; exact hTeth_open k
    hGtgt_pw := fun k₁ k₂ hne => Set.disjoint_left.mpr fun y hy1 hy2 => by
      rcases (TgtData k₁).hsub_pieces hy1 with (hD1 | hT1) | hV1 <;>
      rcases (TgtData k₂).hsub_pieces hy2 with (hD2 | hT2) | hV2
      · exact Set.disjoint_left.mp (hDe_pw hne) (hDeth_sub_De k₁ hD1) (hDeth_sub_De k₂ hD2)
      · exact Set.disjoint_left.mp (hTe_disj_otherDe k₂ k₁ hne.symm) (hTeth_sub_Te k₂ hT2) (hDeth_sub_De k₁ hD1)
      · exact (hVm_sub k₂ hV2).2 (Or.inr (mem_iUnion.mpr ⟨k₁, by simp [hne, hDeth_sub_De k₁ hD1]⟩))
      · exact Set.disjoint_left.mp (hTe_disj_otherDe k₁ k₂ hne) (hTeth_sub_Te k₁ hT1) (hDeth_sub_De k₂ hD2)
      · exact Set.disjoint_left.mp (hTe_pw hne) (hTeth_sub_Te k₁ hT1) (hTeth_sub_Te k₂ hT2)
      · exact (hVm_sub k₂ hV2).2 (Or.inr (mem_iUnion.mpr ⟨k₁, by simp [hne, hTeth_sub_Te k₁ hT1]⟩))
      · exact (hVm_sub k₁ hV1).2 (Or.inr (mem_iUnion.mpr ⟨k₂, by simp [hne.symm, hDeth_sub_De k₂ hD2]⟩))
      · exact (hVm_sub k₁ hV1).2 (Or.inr (mem_iUnion.mpr ⟨k₂, by simp [hne.symm, hTeth_sub_Te k₂ hT2]⟩))
      · exact Set.disjoint_left.mp (hVm_pw hne) hV1 hV2
    hGtgt_inter_tube := fun k => (TgtData k).hinter_tube
    hGtgt_disj_other_tube := fun k₁ k₂ hne => Set.disjoint_left.mpr fun y hy1 hyT2 => by
      rcases (TgtData k₁).hsub_pieces hy1 with (hD1 | hT1) | hV1
      · exact Set.disjoint_left.mp (hEnd_disj_other k₂ k₁ hne.symm) hyT2 hD1
      · exact (hTube_sub k₂ hyT2).2 (Or.inl (Or.inr (Or.inr (hTeth_sub k₁ hT1))))
      · exact (hVm_sub k₁ hV1).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨k₂, hyT2⟩)))
    hGtgt_disj_allC := fun k => (TgtData k).hdisj_allC
    hGtgt_disj_otherSB := fun k => (TgtData k).hdisj_otherSB
    hGtgt_disj_otherExt := fun k => (TgtData k).hdisj_otherExt }⟩

/-- Flat output bundle for a single upgraded/tubed height-`(a + 1)` grope (L17.5). -/
structure Step1TubedGropeOut {K : Set M} {a : ℕ} {b_B : FramedDiskBoundary M K}
    (BaseSet TubesSet GtgtSet VseamSet CapsSet OpenCapsSet : Set M) where
  G_out : SmoothModelGrope4D b_B (a + 1)
  hbody : SmoothModelGrope4D.bodyCarrier G_out ⊆ BaseSet ∪ TubesSet ∪ GtgtSet ∪ VseamSet
  hcaps : SmoothModelGrope4D.capsCarrier G_out ⊆ CapsSet
  hopenCaps : SmoothModelGrope4D.openCapsCarrier G_out ⊆ OpenCapsSet

/-- **Stage 2 (L17.5)**: Upgrades a single **embedded** scaled cap `C_sc` to a height-`(a + 1)`
smooth model grope `G_out : SmoothModelGrope4D b_B (a + 1)`:
- if `m = 0`, invokes `upgrade_embedded_cap_to_height_succ a C_sc hInj`;
- if `m ≥ 1`, invokes `smooth_cap_tube_into_gropes`! -/
theorem step1_l17_5_singleCap_tube_grope
    {K : Set M} {a m : ℕ} {b_B : FramedDiskBoundary M K}
    (C_sc : SmoothCap4D b_B)
    (hCsc_inj : Set.InjOn C_sc.disc.framing Set.univ)
    (x_s : Fin m → ClosedD2) (r_k wScale : Fin m → ℝ)
    (hrk0 : ∀ k, 0 < r_k k)
    (hxs_in : ∀ k, ‖(x_s k : Euc2)‖ + (3 / 2 : ℝ) * r_k k < 1)
    (hxs_disj : Pairwise fun k₁ k₂ => (3 / 2 : ℝ) * r_k k₁ + (3 / 2 : ℝ) * r_k k₂ <
      ‖(x_s k₁ : Euc2) - (x_s k₂ : Euc2)‖)
    (hw0 : ∀ k, 0 < wScale k) (hwMax : ∀ k, wScale k ≤ tubeMaxWidth)
    (U_tube : Fin m → Set Euc4) (φ_tube : Fin m → Euc4 → M)
    (hUt_open : ∀ k, IsOpen (U_tube k))
    (hUt_sub : ∀ k, tubeNeck4D 1 1 (wScale k) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_tube k)
    (hφ_cd : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ_tube k) (U_tube k))
    (hφ_bij : ∀ k, ∀ w ∈ U_tube k, Function.Bijective (fderiv ℝ (chartAt Euc4 (φ_tube k w) ∘ φ_tube k) w))
    (hφ_inj : ∀ k, Set.InjOn (φ_tube k) (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 |
      1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
    (hOuter : ∀ k (z : Euc4), ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      φ_tube k (tubeNeck4D 1 1 (wScale k) z) = C_sc.disc.extMap (affDisc4D (x_s k : Euc2) (r_k k) z))
    (b_tgt : Fin m → FramedDiskBoundary M K)
    (hInner : ∀ k (p : attachingRegion),
      (b_tgt k).flipV.map p =
        φ_tube k (tubeNeck4D 1 1 (wScale k) (euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1.1, p.1.2.1))))
    (G_tgt : ∀ k : Fin m, SmoothModelGrope4D (b_tgt k) (a + 1))
    (hTube_K : ∀ k, Disjoint (φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 |
      1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) K)
    (hTube_pw : Pairwise fun k₁ k₂ => Disjoint
      (φ_tube k₁ '' (tubeNeck4D 1 1 (wScale k₁) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
      (φ_tube k₂ '' (tubeNeck4D 1 1 (wScale k₂) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})))
    (hTube_disj_base : ∀ k, Disjoint
      (φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
      (C_sc.disc.framing '' {p : StandardHandle | ∀ l : Fin m, r_k l ≤ ‖(p.1 : Euc2) - (x_s l : Euc2)‖}))
    (hG_pw : Pairwise fun k₁ k₂ =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_tgt k₁)) (SmoothModelGrope4D.bodyCarrier (G_tgt k₂)))
    (hG_disj_C : ∀ k, Disjoint (SmoothModelGrope4D.bodyCarrier (G_tgt k)) (Set.range C_sc.disc.framing))
    (hG_inter_tube : ∀ k, SmoothModelGrope4D.bodyCarrier (G_tgt k) ∩
      (φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) = Set.range (b_tgt k).map)
    (hG_disj_other_tube : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (SmoothModelGrope4D.bodyCarrier (G_tgt k₁))
      (φ_tube k₂ '' (tubeNeck4D 1 1 (wScale k₂) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})))
    (hG_open_disj_C : ∀ k, Disjoint (SmoothModelGrope4D.openCapsCarrier (G_tgt k)) (Set.range C_sc.disc.framing))
    (hG_open_disj_tubes : ∀ k₁ k₂, Disjoint (SmoothModelGrope4D.openCapsCarrier (G_tgt k₁))
      (φ_tube k₂ '' (tubeNeck4D 1 1 (wScale k₂) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})))
    (hG_open_disj_bodies : ∀ k₁ k₂, Disjoint (SmoothModelGrope4D.openCapsCarrier (G_tgt k₁))
      (SmoothModelGrope4D.bodyCarrier (G_tgt k₂)))
    (V_seam : Set M) (hVseam_open : IsOpen V_seam)
    (hVseam_outer : ∀ k, C_sc.disc.extMap '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - (x_s k : Euc2)‖ = r_k k ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V_seam)
    (hVseam_inner : ∀ k, Set.range (b_tgt k).map ⊆ V_seam)
    (hVseam_K : Disjoint V_seam K)
    (hVseam_openCaps : ∀ k, Disjoint V_seam (SmoothModelGrope4D.openCapsCarrier (G_tgt k))) :
    Nonempty (Step1TubedGropeOut (a := a) (b_B := b_B)
      (C_sc.disc.framing '' {p : StandardHandle | ∀ k : Fin m, r_k k ≤ ‖(p.1 : Euc2) - (x_s k : Euc2)‖})
      (⋃ k : Fin m, φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 |
        1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
      (⋃ k : Fin m, SmoothModelGrope4D.bodyCarrier (G_tgt k))
      V_seam
      (if m = 0 then C_sc.disc.framing '' handleInterior
        else ⋃ k : Fin m, SmoothModelGrope4D.capsCarrier (G_tgt k))
      (if m = 0 then C_sc.disc.framing '' handleInterior
        else ⋃ k : Fin m, SmoothModelGrope4D.openCapsCarrier (G_tgt k))) := by
  by_cases hm0 : m = 0
  · subst hm0
    have hInj : Function.Injective C_sc.disc.framing :=
      fun p₁ p₂ hEq => hCsc_inj (mem_univ p₁) (mem_univ p₂) hEq
    obtain ⟨G_out, hcar, -, hcaps⟩ := upgrade_embedded_cap_to_height_succ a C_sc hInj
    refine ⟨{
      G_out := G_out
      hbody := fun y hy => by
        rcases hcar (subset_union_left hy) with ⟨p, rfl⟩
        exact Or.inl (Or.inl (Or.inl ⟨p, fun k => Fin.elim0 k, rfl⟩))
      hcaps := by simpa using hcaps
      hopenCaps := by simpa using (step1_grope_openCaps_sub_caps G_out).trans hcaps }⟩
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hBaseEq : C_sc.disc.extMap '' (handleToEuc4 ''
        {p : StandardHandle | ∀ l : Fin m, r_k l ≤ ‖(p.1 : Euc2) - (x_s l : Euc2)‖}) =
        C_sc.disc.framing '' {p : StandardHandle | ∀ l : Fin m, r_k l ≤ ‖(p.1 : Euc2) - (x_s l : Euc2)‖} := by
      ext y; constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, (C_sc.disc.extMap_eq p).symm⟩
      · rintro ⟨p, hp, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, C_sc.disc.extMap_eq p⟩
    have hBaseInj : Set.InjOn C_sc.disc.extMap
        (handleToEuc4 '' {p : StandardHandle | ∀ k : Fin m, r_k k ≤ ‖(p.1 : Euc2) - (x_s k : Euc2)‖}) := by
      rintro _ ⟨p₁, -, rfl⟩ _ ⟨p₂, -, rfl⟩ hEq
      rw [C_sc.disc.extMap_eq p₁, C_sc.disc.extMap_eq p₂] at hEq
      exact congrArg handleToEuc4 (hCsc_inj (mem_univ _) (mem_univ _) hEq)
    obtain ⟨G_out, hbody, hcaps, hopen⟩ :=
      smooth_cap_tube_into_gropes hm1 C_sc (fun k => (x_s k : Euc2)) r_k
        hrk0 hxs_in hxs_disj hBaseInj
        (fun _ => 1) wScale (fun _ => zero_lt_one) hw0 hwMax
        U_tube φ_tube hUt_open hUt_sub hφ_cd hφ_bij hφ_inj hOuter
        b_tgt hInner G_tgt hTube_K hTube_pw
        (by rw [hBaseEq]; exact hTube_disj_base)
        hG_pw
        (fun k => (hG_disj_C k).mono_right (by rw [hBaseEq]; exact image_subset_range _ _))
        hG_inter_tube hG_disj_other_tube
        (fun k => (hG_open_disj_C k).mono_right (by rw [hBaseEq]; exact image_subset_range _ _))
        hG_open_disj_tubes hG_open_disj_bodies
        V_seam hVseam_open hVseam_outer hVseam_inner hVseam_K hVseam_openCaps
    refine ⟨{
      G_out := G_out
      hbody := hbody
      hcaps := by simp only [hm0, ↓reduceIte, hcaps]; exact Subset.rfl
      hopenCaps := by simp only [hm0, ↓reduceIte, hopen]; exact Subset.rfl }⟩

end Poincare4DModern.Core
