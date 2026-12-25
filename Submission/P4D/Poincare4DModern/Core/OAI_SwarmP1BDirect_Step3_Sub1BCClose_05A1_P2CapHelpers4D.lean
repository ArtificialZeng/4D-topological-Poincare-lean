import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_05_Step2Assembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03B2b_PairedStage2DualClear4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_PushDownTower4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_InnerGlue4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Step 2 Piece 2 Helpers (`OAI_SwarmP1BDirect_Step3_Sub1BCClose_05A1_P2CapHelpers4D`)

Reusable cap-level helpers for closing `P1BStep3Step2_P2_SpliceClearFinalizeOnTwisted`:
normal-fiber shrinking, inner restriction avoiding the outer annulus and a closed boundary set,
sign/normal-block scaling, and open-room sign-preserving paired `r₂`-clearing
(`sub1BC05A_clear_r2_pairs_in_openRoom`, the `hW_U`-free variant of `FillTwist_03B2b`).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

open private cinfFramedDisc_of_global_smooth_l4 from Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D

/-! ## Section 1 — Local Helper Lemmas (Normal Shrink, Inner Restriction, Sign & Normal-Block Scaling) -/

section Helpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

theorem sub1BC05A_rem34_sub_chart (C : HandleSites) :
    C.remainingPlane (closedDisk (3 / 4)) ⊆ C.planeChartSource := by
  intro z hz
  rw [HandleSites.planeChartSource, C.remainingPlane_iff]
  intro p hp hmem
  exact C.remainingPlane_iff.mp hz p hp (closedDisk_mem.mpr ((closedDisk_mem.mp hmem).trans (by norm_num)))

theorem sub1BC05A_plane_mem_regInt (S : FramedSurface) {z : ℂ}
    (hz_b : z ∈ ball (0 : ℂ) 1) (hz_r : z ∈ S.sites.remainingPlane (closedDisk (3 / 4))) :
    S.sites.planeInclusion z ∈ S.sites.regularInterior :=
  (S.sites.planeInclusion_regularInterior (sub1BC05A_rem34_sub_chart S.sites hz_r)).mpr
    (mem_ball_zero_iff.mp hz_b)

theorem sub1BC05A_sign_scale_right (orient : SmoothOrientation4D M)
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (F₁ : CInfFramedDisc b₁) (F₂ : CInfFramedDisc b₂)
    {r_sub : ℝ} (hr_pos : 0 < r_sub)
    (hScale : ∀ u : Euc2, discCoreMap4D F₁ u = discCoreMap4D F₂ (r_sub • u))
    (α : Euc2 → M) (y x : Euc2) (hEq : α y = discCoreMap4D F₁ x) :
    manifoldTransverseSign4D orient α (discCoreMap4D F₁) y x =
      manifoldTransverseSign4D orient α (discCoreMap4D F₂) y (r_sub • x) := by
  have heq : discCoreMap4D F₁ = discCoreMap4D F₂ ∘ (fun u : Euc2 => r_sub • u) := funext hScale
  have hfd : HasFDerivAt (fun u : Euc2 => r_sub • u) (r_sub • ContinuousLinearMap.id ℝ Euc2) x :=
    (r_sub • ContinuousLinearMap.id ℝ Euc2).hasFDerivAt
  have hdet_pos : 0 < LinearMap.det (fderiv ℝ (fun u : Euc2 => r_sub • u) x).toLinearMap := by
    rw [hfd.fderiv]; exact p1bStep3_det_smul_euc2_pos hr_pos
  have hsrc : discCoreMap4D F₂ (r_sub • x) ∈ (chartAt Euc4 (α y)).source := by
    rw [hEq, hScale]; exact mem_chart_source Euc4 _
  rw [heq, manifoldTransverseSign4D_comp_diffeo_right orient
    (p1bStep3_discCoreMap4D_diffAt F₂ hsrc) hfd.differentiableAt hdet_pos.ne',
    ite_eq_left_iff.mpr fun h => False.elim (h hdet_pos), one_mul]

theorem sub1BC05A_surfSign_congr_nhds (orient : SmoothOrientation4D M)
    (surf : FramedSurface) (Φ : complexTwoSpace → M) {α₁ α₂ : Euc2 → M}
    {u : Euc2} {xi : surf.sites.ambientSurface} (hev : α₁ =ᶠ[𝓝 u] α₂) :
    p1bStep2_surfaceOrientedSign4D orient surf Φ α₁ u xi =
      p1bStep2_surfaceOrientedSign4D orient surf Φ α₂ u xi := by
  unfold p1bStep2_surfaceOrientedSign4D
  split_ifs
  · exact p1bStep3_sign_congr_nhds_left orient hev
  · exact congrArg Neg.neg (p1bStep3_sign_congr_nhds_left orient hev)
  · rfl

/-- Positive radial rescaling of a smooth cap's core map preserves `p1bStep2_surfaceOrientedSign4D`. -/
theorem sub1BC05A_surfSign_scale_cap (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (surf : FramedSurface) (Φ : complexTwoSpace → M)
    {c : ℝ} (hc_pos : 0 < c) (u : Euc2) (xi : surf.sites.ambientSurface) :
    p1bStep2_surfaceOrientedSign4D orient surf Φ (fun z : Euc2 => discCoreMap4D C.disc (c • z)) u xi =
      p1bStep2_surfaceOrientedSign4D orient surf Φ (discCoreMap4D C.disc) (c • u) xi := by
  have heq : (fun z : Euc2 => discCoreMap4D C.disc (c • z)) =
      discCoreMap4D C.disc ∘ (fun z : Euc2 => c • z) := rfl
  have hfd : HasFDerivAt (fun z : Euc2 => c • z) (c • ContinuousLinearMap.id ℝ Euc2) u :=
    (c • ContinuousLinearMap.id ℝ Euc2).hasFDerivAt
  have hdet_pos : 0 < LinearMap.det (fderiv ℝ (fun z : Euc2 => c • z) u).toLinearMap := by
    rw [hfd.fderiv]; exact p1bStep3_det_smul_euc2_pos hc_pos
  have hdiff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D C.disc (c • u)) ∘ discCoreMap4D C.disc) (c • u) :=
    p1bStep3_discCoreMap4D_diffAt C.disc (mem_chart_source Euc4 _)
  have hleft (β : Euc2 → M) (y : Euc2) :
      manifoldTransverseSign4D orient (fun z : Euc2 => discCoreMap4D C.disc (c • z)) β u y =
        manifoldTransverseSign4D orient (discCoreMap4D C.disc) β (c • u) y := by
    rw [heq, manifoldTransverseSign4D_comp_diffeo_left orient hdiff hfd.differentiableAt hdet_pos.ne',
      ite_eq_left_iff.mpr fun h => False.elim (h hdet_pos), one_mul]
  unfold p1bStep2_surfaceOrientedSign4D
  split_ifs
  · exact hleft _ _
  · exact congrArg Neg.neg (hleft _ _)
  · rfl

/-- Normal block scales by `c` under precomposition with `(u, v) ↦ (u, p1bStep2_euc2BallDiffeo 0 c v)`. -/
theorem sub1BC05A_normalBlock_comp_ballDiffeo
    {H H' : Euc4 → Euc4} {u : Euc2} {c : ℝ}
    (hH_diff : DifferentiableAt ℝ H (euc2ProdToEuc4 (u, 0)))
    (hEv : H' =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))]
      fun q => H (euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, p1bStep2_euc2BallDiffeo 0 c (euc4ToEuc2Prod q).2))) :
    normalBlock4D_A8 (fderiv ℝ H' (euc2ProdToEuc4 (u, 0))) =
      c • normalBlock4D_A8 (fderiv ℝ H (euc2ProdToEuc4 (u, 0))) := by
  let G : Euc4 → Euc4 := fun q =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, p1bStep2_euc2BallDiffeo 0 c (euc4ToEuc2Prod q).2)
  let L_G : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((c • ContinuousLinearMap.id ℝ Euc2).comp euc4SndCLM))
  have hG0 : G (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
    simp [G, euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero]
  have hφ_at : HasFDerivAt (p1bStep2_euc2BallDiffeo 0 c) (c • ContinuousLinearMap.id ℝ Euc2)
      (euc4SndCLM (euc2ProdToEuc4 (u, 0))) := by
    have h0 : euc4SndCLM (euc2ProdToEuc4 (u, 0)) = 0 := by simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h0, ← p1bStep2_euc2BallDiffeo_fderiv_zero c]
    exact ((p1bStep2_euc2BallDiffeo_contDiff 0 c).differentiable (by simp) 0).hasFDerivAt
  have hG_has : HasFDerivAt G L_G (euc2ProdToEuc4 (u, 0)) :=
    euc2ProdToEuc4CLM.hasFDerivAt.comp _ (euc4FstCLM.hasFDerivAt.prodMk (hφ_at.comp _ euc4SndCLM.hasFDerivAt))
  have hH_at : HasFDerivAt H (fderiv ℝ H (euc2ProdToEuc4 (u, 0))) (G (euc2ProdToEuc4 (u, 0))) := by
    rw [hG0]; exact hH_diff.hasFDerivAt
  rw [hEv.fderiv_eq]
  change normalBlock4D_A8 (fderiv ℝ (H ∘ G) (euc2ProdToEuc4 (u, 0))) = _
  rw [(hH_at.comp _ hG_has).fderiv]
  apply ContinuousLinearMap.ext; intro w
  have hLGw : L_G (euc2ProdToEuc4 (0, w)) = c • euc2ProdToEuc4 (0, w) := by
    have h1 : L_G (euc2ProdToEuc4 (0, w)) = euc2ProdToEuc4 (0, c • w) := by
      simp [L_G, euc4FstCLM, euc4SndCLM, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : euc2ProdToEuc4 (0, c • w) = c • euc2ProdToEuc4 (0, w) := by
      have hm := euc2ProdToEuc4CLM.map_smul c ((0 : Euc2), w)
      simpa [euc2ProdToEuc4CLM] using hm
    exact h1.trans h2
  change (euc4ToEuc2Prod ((fderiv ℝ H (euc2ProdToEuc4 (u, 0))) (L_G (euc2ProdToEuc4 (0, w))))).2 =
    c • (euc4ToEuc2Prod ((fderiv ℝ H (euc2ProdToEuc4 (u, 0))) (euc2ProdToEuc4 (0, w)))).2
  rw [hLGw, map_smul]
  exact congrArg Prod.snd (euc2ProdToEuc4CLE_A8.symm.map_smul c _)

/-- Uniformly shrink the normal fiber of any `SmoothCap4D b` by `c ∈ (0, 1]`, keeping the exact
same core map and shrinking `range framing` inside `range C.disc.framing`. -/
theorem sub1BC05A_shrink_normal_smoothCap
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∃ (b_c : FramedDiskBoundary M K_obs) (C_c : SmoothCap4D b_c),
      (∀ z : Euc4, C_c.disc.extMap z =
        C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, c • (euc4ToEuc2Prod z).2))) ∧
      (∀ p : StandardHandle, C_c.disc.framing p =
        C.disc.extMap (euc2ProdToEuc4 (p.1.1, c • p.2.1))) ∧
      (∀ u : ClosedD2, C_c.disc.core u = C.disc.core u) ∧
      range C_c.disc.framing ⊆ range C.disc.framing := by
  let sc : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((c • ContinuousLinearMap.id ℝ Euc2).comp euc4SndCLM))
  have hsc_apply (z : Euc4) : sc z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, c • (euc4ToEuc2Prod z).2) := by
    simp [sc, euc4FstCLM, euc4SndCLM, euc2ProdToEuc4CLM]
  have hsc_bij : Function.Bijective sc := by
    let sc_inv : Euc4 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((c⁻¹ • ContinuousLinearMap.id ℝ Euc2).comp euc4SndCLM))
    refine ⟨fun x y hxy => ?_, fun y => ⟨sc_inv y, ?_⟩⟩
    · have h1 := congrArg euc4ToEuc2Prod hxy
      rw [hsc_apply, hsc_apply, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
      have ha : (euc4ToEuc2Prod x).1 = (euc4ToEuc2Prod y).1 := (Prod.mk.inj h1).1
      have hb : (euc4ToEuc2Prod x).2 = (euc4ToEuc2Prod y).2 :=
        smul_right_injective Euc2 hc0.ne' (Prod.mk.inj h1).2
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y, Prod.ext ha hb]
    · rw [hsc_apply]; simp [sc_inv, euc4FstCLM, euc4SndCLM, euc2ProdToEuc4CLM, smul_smul,
        mul_inv_cancel₀ hc0.ne']
  let mapH (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨c • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hc0.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
  have hmapH_inj : Injective mapH := fun p q hEq => by
    have h1 := congrArg (fun x : StandardHandle => x.1) hEq
    have h2 := congrArg (fun x : StandardHandle => x.2.1) hEq
    simp only [mapH] at h1 h2
    exact Prod.ext h1 (Subtype.ext (smul_right_injective Euc2 hc0.ne' h2))
  have hsc_H (p : StandardHandle) : sc (handleToEuc4 p) = handleToEuc4 (mapH p) := by
    rw [hsc_apply]; unfold handleToEuc4 mapH; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  let E_c : Euc4 → M := C.disc.extMap ∘ sc
  have hEc_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_c := C.disc.contMDiff_extMap.comp sc.contDiff.contMDiff
  have hEc_sub : E_c '' (handleToEuc4 '' (Set.univ : Set StandardHandle)) ⊆ range C.disc.framing := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
    exact ⟨mapH p, by change C.disc.framing (mapH p) = C.disc.extMap (sc (handleToEuc4 p)); rw [hsc_H, C.disc.extMap_eq]⟩
  have hEc_bij (p : StandardHandle) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_c (handleToEuc4 p)) ∘ E_c) (handleToEuc4 p)) := by
    have hE_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (C.disc.extMap (sc (handleToEuc4 p))) ∘ C.disc.extMap) (sc (handleToEuc4 p)) :=
      (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        C.disc.contMDiff_extMap.contMDiffAt
    have hch := ((contMDiffAt_iff_contDiffAt.mp hE_at).differentiableAt (by simp)).hasFDerivAt.comp
      (handleToEuc4 p) sc.hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C.disc.extMap (sc (handleToEuc4 p))) ∘ C.disc.extMap) ∘ sc) (handleToEuc4 p))
    rw [hch.fderiv, hsc_H]; exact (C.bij_fderiv (mapH p)).comp hsc_bij
  have hBdy_inj : Injective (fun p : attachingRegion => E_c (handleToEuc4 p.1)) := fun p q hEq => by
    have h1 : E_c (handleToEuc4 p.1) = b.map ⟨mapH p.1, p.2⟩ := by
      change C.disc.extMap (sc (handleToEuc4 p.1)) = _
      rw [hsc_H, C.disc.extMap_eq, C.disc.agrees_boundary ⟨mapH p.1, p.2⟩]
    have h2 : E_c (handleToEuc4 q.1) = b.map ⟨mapH q.1, q.2⟩ := by
      change C.disc.extMap (sc (handleToEuc4 q.1)) = _
      rw [hsc_H, C.disc.extMap_eq, C.disc.agrees_boundary ⟨mapH q.1, q.2⟩]
    have h3 : (⟨mapH p.1, p.2⟩ : attachingRegion) = ⟨mapH q.1, q.2⟩ :=
      b.isEmbedding.injective (h1.symm.trans (hEq.trans h2))
    exact Subtype.ext (hmapH_inj (congrArg Subtype.val h3))
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  let b_c : FramedDiskBoundary M K_obs :=
    { map := fun p => E_c (handleToEuc4 p.1)
      isEmbedding := ((hEc_cd.continuous.comp
        (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding hBdy_inj).isEmbedding
      disjoint_obstacle := (C.disc.disjoint_K.mono_left hEc_sub).mono_left (by
        rintro _ ⟨p, rfl⟩; exact ⟨handleToEuc4 p.1, ⟨p.1, mem_univ _, rfl⟩, rfl⟩) }
  let disc_c : CInfFramedDisc b_c :=
    cinfFramedDisc_of_global_smooth_l4 b_c E_c hEc_cd (fun _ => rfl) (C.disc.disjoint_K.mono_left hEc_sub) hEc_bij
  have hOpen_disj : Disjoint (disc_c.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b_c.map) := by
    rw [disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    have h1 : disc_c.framing p = C.disc.framing (mapH p) := by
      change C.disc.extMap (sc (handleToEuc4 p)) = _
      rw [hsc_H, C.disc.extMap_eq]
    have h2 : b_c.map q = b.map ⟨mapH q.1, q.2⟩ := by
      change C.disc.extMap (sc (handleToEuc4 q.1)) = _
      rw [hsc_H, C.disc.extMap_eq, C.disc.agrees_boundary ⟨mapH q.1, q.2⟩]
    exact disjoint_left.mp C.open_disj_bdy ⟨mapH p, hp, h1.symm⟩ ⟨⟨mapH q.1, q.2⟩, h2.symm.trans hq⟩
  let C_c : SmoothCap4D b_c := ⟨disc_c, hEc_bij, hOpen_disj⟩
  refine ⟨b_c, C_c, fun z => by change C.disc.extMap (sc z) = _; rw [hsc_apply],
    fun p => by change C.disc.extMap (sc (handleToEuc4 p)) = _; rw [hsc_apply]; simp [handleToEuc4],
    fun u => by
      change C.disc.extMap (sc (euc2ProdToEuc4 (u.1, 0))) = C.disc.core u
      rw [hsc_apply]; simp only [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
      exact discCoreMap4D_eq_core C.disc u, ?_⟩
  rintro _ ⟨p, rfl⟩; exact hEc_sub ⟨handleToEuc4 p, ⟨p, mem_univ _, rfl⟩, rfl⟩

/-- Inner restriction `p1bStep2_restrict_smoothCap_inner` followed by normal-fiber shrinking so that:
1. `C_in.disc.framing '' {p | p.1 ∈ OpenD2}` is disjoint from `A_out := C.disc.core '' {w | r_in ≤ ‖w.1‖}`, AND
2. `range b_in.map` is disjoint from any closed `K_bdy_avoid` disjoint from `discCoreMap4D C.disc '' sphere 0 r_in`! -/
theorem sub1BC05A_restrict_smoothCap_inner_avoid
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    {raw : Euc2 → M} {d₀ R₀ r_in : ℝ}
    (hd₀_pos : 0 < d₀) (hd₀_r : d₀ < r_in) (hr_lt1 : r_in < 1) (hR₀_gt1 : 1 < R₀)
    (hCol_match : ∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ < R₀ → C.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw u)
    (hRaw_inj : InjOn raw {u : Euc2 | d₀ < ‖u‖ ∧ ‖u‖ < R₀})
    (hIn_disj_out : Disjoint (C.disc.core '' {u : ClosedD2 | ‖u.1‖ < r_in})
      (C.disc.core '' {w : ClosedD2 | r_in ≤ ‖w.1‖}))
    {K_bdy_avoid : Set M} (hKbdy_cl : IsClosed K_bdy_avoid)
    (hSr_disj_Kbdy : Disjoint (discCoreMap4D C.disc '' Metric.sphere (0 : Euc2) r_in) K_bdy_avoid) :
    ∃ (b_in : FramedDiskBoundary M K_obs) (C_in : SmoothCap4D b_in) (ρ_t : ℝ),
      0 < ρ_t ∧ ρ_t ≤ 1 ∧
      (∀ z : Euc4, C_in.disc.extMap z =
        C.disc.extMap (euc2ProdToEuc4 (r_in • (euc4ToEuc2Prod z).1, ρ_t • (euc4ToEuc2Prod z).2))) ∧
      range C_in.disc.framing ⊆ range C.disc.framing ∧
      Disjoint (C_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (C.disc.core '' {w : ClosedD2 | r_in ≤ ‖w.1‖}) ∧
      Disjoint (range b_in.map) K_bdy_avoid := by
  have hr_pos : 0 < r_in := by linarith
  have hCore_disj_outer : ∀ u : Euc2, ‖u‖ ≤ d₀ →
      discCoreMap4D C.disc u ∉ raw '' {w : Euc2 | r_in ≤ ‖w‖ ∧ ‖w‖ ≤ 1} := by
    intro u hu ⟨w, ⟨hw1, hw2⟩, hwEq⟩
    have hu_mem : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (hu.trans (hd₀_r.le.trans hr_lt1.le))
    have hw_mem : w ∈ ClosedD2 := mem_closedBall_zero_iff.mpr hw2
    have hCw : C.disc.core ⟨w, hw_mem⟩ = raw w := by
      rw [← discCoreMap4D_eq_core]; exact hCol_match w (hd₀_r.trans_le hw1) (hw2.trans_lt hR₀_gt1)
    exact disjoint_left.mp hIn_disj_out
      ⟨⟨u, hu_mem⟩, hu.trans_lt hd₀_r, (discCoreMap4D_eq_core C.disc ⟨u, hu_mem⟩).symm⟩
      ⟨⟨w, hw_mem⟩, hw1, hCw.trans hwEq⟩
  obtain ⟨b₀, C₀, ρ_s, hρs0, hρs1, hC₀_ext, hC₀_sub, _, _⟩ :=
    p1bStep2_restrict_smoothCap_inner C hd₀_pos hd₀_r hr_lt1 hR₀_gt1 hCol_match hRaw_inj hCore_disj_outer
  -- Step 1: Injectivity of `C.disc.extMap` on a thickening of `K_ann := {d₁ ≤ ‖w‖ ≤ 1} ×ˢ {0}`!
  let d₁ : ℝ := (d₀ + r_in) / 2
  have hd₁_gt : d₀ < d₁ := by dsimp [d₁]; linarith
  have hd₁_lt : d₁ < r_in := by dsimp [d₁]; linarith
  let K_ann : Set Euc4 := euc2ProdToEuc4 '' ({w : Euc2 | d₁ ≤ ‖w‖ ∧ ‖w‖ ≤ 1} ×ˢ {(0 : Euc2)})
  have hKann_cpt : IsCompact K_ann :=
    (((isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hw => mem_closedBall_zero_iff.mpr hw.2)).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hKann_inj : InjOn C.disc.extMap K_ann := by
    rintro _ ⟨⟨u, a⟩, ⟨hu, ha⟩, rfl⟩ _ ⟨⟨v, b'⟩, ⟨hv, hb'⟩, rfl⟩ hEq
    have ha0 : a = 0 := ha; have hb0 : b' = 0 := hb'; subst ha0; subst hb0
    rw [hCol_match u (hd₁_gt.trans_le hu.1) (hu.2.trans_lt hR₀_gt1),
      hCol_match v (hd₁_gt.trans_le hv.1) (hv.2.trans_lt hR₀_gt1)] at hEq
    have huv : u = v := hRaw_inj ⟨hd₁_gt.trans_le hu.1, hu.2.trans_lt hR₀_gt1⟩
      ⟨hd₁_gt.trans_le hv.1, hv.2.trans_lt hR₀_gt1⟩ hEq
    rw [huv]
  have hKann_bij : ∀ z ∈ K_ann,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap z) ∘ C.disc.extMap) z) := by
    rintro _ ⟨⟨u, a⟩, ⟨hu, ha⟩, rfl⟩; have ha0 : a = 0 := ha; subst ha0
    exact C.bij_fderiv (⟨u, mem_closedBall_zero_iff.mpr hu.2⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  obtain ⟨U_reg, hUreg_o, hKann_U, _, hUreg_bij⟩ :=
    exists_open_bij_fderiv_of_compact_l4 isOpen_univ (subset_univ _) C.disc.contMDiff_extMap.contMDiffOn hKann_bij
  obtain ⟨W_ann, _, hWann_o, hKann_W, _, hInj_W, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn hUreg_o hKann_cpt hKann_U C.disc.contMDiff_extMap.contMDiffOn hUreg_bij hKann_inj
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := hKann_cpt.exists_thickening_subset_open hWann_o hKann_W
  -- Step 2: Separate `C.disc.core '' closedBall 0 d₁` from `A_out := C.disc.core '' {r_in ≤ ‖w‖}`!
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let A_out : Set M := C.disc.core '' {w : ClosedD2 | r_in ≤ ‖w.1‖}
  have hAout_cl : IsClosed A_out :=
    ((isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)).isCompact.image
      C.disc.core.continuous).isClosed
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_sub⟩ :=
    (((isCompact_closedBall (0 : Euc2) d₁).prod isCompact_singleton).image
      euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
      (hAout_cl.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous) (by
        rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
        have hu1 : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hu).trans (hd₁_lt.le.trans hr_lt1.le))
        exact fun hmem => disjoint_left.mp hIn_disj_out
          ⟨⟨u, hu1⟩, (mem_closedBall_zero_iff.mp hu).trans_lt hd₁_lt, (discCoreMap4D_eq_core C.disc ⟨u, hu1⟩).symm⟩ hmem)
  -- Step 3: Separate `C.disc.core '' sphere 0 r_in` from closed `K_bdy_avoid`!
  obtain ⟨ρ₃, hρ₃_pos, hρ₃_sub⟩ :=
    (((isCompact_sphere (0 : Euc2) r_in).prod isCompact_singleton).image
      euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
      (hKbdy_cl.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous) (by
        rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
        exact disjoint_left.mp hSr_disj_Kbdy ⟨u, hu, rfl⟩)
  -- Step 4: Shrink `C₀` normally by `c ∈ (0, 1]` so `ρ_t := c * ρ_s < min ρ₁ (min ρ₂ ρ₃)`!
  let ρ_goal : ℝ := min (ρ₁ / 2) (min (ρ₂ / 2) (ρ₃ / 2))
  have hρg_pos : 0 < ρ_goal := lt_min (half_pos hρ₁_pos) (lt_min (half_pos hρ₂_pos) (half_pos hρ₃_pos))
  let c : ℝ := min 1 (ρ_goal / ρ_s)
  have hc0 : 0 < c := lt_min zero_lt_one (div_pos hρg_pos hρs0)
  have hc1 : c ≤ 1 := min_le_left _ _
  let ρ_t : ℝ := c * ρ_s
  have hρt0 : 0 < ρ_t := mul_pos hc0 hρs0
  have hρt1 : ρ_t ≤ 1 := by nlinarith
  have hρt_le_g : ρ_t ≤ ρ_goal := by
    have : c ≤ ρ_goal / ρ_s := min_le_right _ _
    exact (mul_le_mul_of_nonneg_right this hρs0.le).trans_eq (div_mul_cancel₀ _ hρs0.ne')
  have hρt_lt1 : ρ_t < ρ₁ := hρt_le_g.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hρ₁_pos))
  have hρt_lt2 : ρ_t < ρ₂ := hρt_le_g.trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hρ₂_pos))
  have hρt_lt3 : ρ_t < ρ₃ := hρt_le_g.trans_lt (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hρ₃_pos))
  obtain ⟨b_in, C_in, hCin_ext₀, hCin_fr₀, _, hCin_sub₀⟩ := sub1BC05A_shrink_normal_smoothCap C₀ hc0 hc1
  have hCin_ext (z : Euc4) : C_in.disc.extMap z =
      C.disc.extMap (euc2ProdToEuc4 (r_in • (euc4ToEuc2Prod z).1, ρ_t • (euc4ToEuc2Prod z).2)) := by
    rw [hCin_ext₀ z, hC₀_ext]; simp [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, ρ_t, mul_comm]
  have hdist_pt (u v : Euc2) (hv : ‖v‖ ≤ 1) :
      dist (euc2ProdToEuc4 (r_in • u, ρ_t • v)) (euc2ProdToEuc4 (r_in • u, 0)) ≤ ρ_t := by
    rw [dist_eq_norm]
    have h := norm_euc2ProdToEuc4_sub_le (r_in • u) (ρ_t • v) (r_in • u) 0
    rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρt0.le] at h
    nlinarith
  refine ⟨b_in, C_in, ρ_t, hρt0, hρt1, hCin_ext, hCin_sub₀.trans hC₀_sub, ?_, ?_⟩
  · rw [disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨w, hw, hwEq⟩
    have hfp : C_in.disc.framing p = C.disc.extMap (euc2ProdToEuc4 (r_in • p.1.1, ρ_t • p.2.1)) := by
      rw [← C_in.disc.extMap_eq p, hCin_ext]; simp [handleToEuc4]
    have hru_lt : ‖r_in • p.1.1‖ < r_in := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le]; nlinarith [mem_ball_zero_iff.mp hp]
    by_cases hd : ‖r_in • p.1.1‖ ≤ d₁
    · have hmem : euc2ProdToEuc4 (r_in • p.1.1, ρ_t • p.2.1) ∈
          Metric.thickening ρ₂ (((Metric.closedBall (0 : Euc2) d₁) ×ˢ {(0 : Euc2)}).image euc2ProdToEuc4) :=
        Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (r_in • p.1.1, 0),
          ⟨(r_in • p.1.1, 0), ⟨mem_closedBall_zero_iff.mpr hd, rfl⟩, rfl⟩,
          (hdist_pt p.1.1 p.2.1 (mem_closedBall_zero_iff.mp p.2.2)).trans_lt hρt_lt2⟩
      exact hρ₂_sub hmem (hfp ▸ ⟨w, hw, hwEq⟩)
    · push Not at hd
      have hpW : euc2ProdToEuc4 (r_in • p.1.1, ρ_t • p.2.1) ∈ W_ann :=
        hρ₁_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (r_in • p.1.1, 0),
          ⟨(r_in • p.1.1, 0), ⟨⟨hd.le, hru_lt.le.trans hr_lt1.le⟩, rfl⟩, rfl⟩,
          (hdist_pt p.1.1 p.2.1 (mem_closedBall_zero_iff.mp p.2.2)).trans_lt hρt_lt1⟩)
      have hwW : euc2ProdToEuc4 (w.1, 0) ∈ W_ann :=
        hKann_W ⟨(w.1, 0), ⟨⟨hd₁_lt.le.trans hw, mem_closedBall_zero_iff.mp w.2⟩, rfl⟩, rfl⟩
      have hEq4 : C.disc.extMap (euc2ProdToEuc4 (r_in • p.1.1, ρ_t • p.2.1)) = C.disc.extMap (euc2ProdToEuc4 (w.1, 0)) := by
        rw [← hfp, ← hwEq, ← discCoreMap4D_eq_core]; rfl
      have hEq_z := hInj_W hpW hwW hEq4
      have hEq_u : r_in • p.1.1 = w.1 :=
        congrArg (fun z => (euc4ToEuc2Prod z).1) hEq_z |>.trans (by simp [euc4ToEuc2Prod_euc2ProdToEuc4])
          |>.symm.trans (by simp [euc4ToEuc2Prod_euc2ProdToEuc4]) |>.symm
      have hw' : r_in ≤ ‖w.1‖ := hw
      linarith [show ‖r_in • p.1.1‖ = ‖w.1‖ from congrArg norm hEq_u]
  · rw [disjoint_left]; rintro _ ⟨p, rfl⟩ hmemK
    have hbp : b_in.map p = C.disc.extMap (euc2ProdToEuc4 (r_in • p.1.1.1, ρ_t • p.1.2.1)) := by
      rw [← C_in.disc.agrees_boundary p, ← C_in.disc.extMap_eq p.1, hCin_ext]; simp [handleToEuc4]
    have hru_eq : ‖r_in • p.1.1.1‖ = r_in := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, mem_sphere_zero_iff_norm.mp p.2, mul_one]
    have hmem : euc2ProdToEuc4 (r_in • p.1.1.1, ρ_t • p.1.2.1) ∈
        Metric.thickening ρ₃ (((Metric.sphere (0 : Euc2) r_in) ×ˢ {(0 : Euc2)}).image euc2ProdToEuc4) :=
      Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (r_in • p.1.1.1, 0),
        ⟨(r_in • p.1.1.1, 0), ⟨mem_sphere_zero_iff_norm.mpr hru_eq, rfl⟩, rfl⟩,
        (hdist_pt p.1.1.1 p.1.2.1 (mem_closedBall_zero_iff.mp p.1.2.2)).trans_lt hρt_lt3⟩
    exact hρ₃_sub hmem (hbp ▸ hmemK)

end Helpers

/-! ## Section 2 — Open-Room Paired `r₂`-Clearing (`sub1BC05A_clear_r2_pairs_in_openRoom`) -/

section PairedClearOpenRoom

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

set_option maxHeartbeats 8000000 in
/-- **Open-Room Paired `r₂`-Clearing (`sub1BC05A_clear_r2_pairs_in_openRoom`)**:
Exact variant of `FillTwist_03B2b.p1bStep3_stage2Dual_clear_r2_pairs_preserving_signSum`
replacing `hW_U : T6.Φ '' T6.W ⊆ U_room` by `hZ_compl_U : U_roomᶜ ⊆ Z_prot`, allowing
`U_room := Ω_star \ A_out'` (which excludes the outer annulus `A_out'`!). -/
theorem sub1BC05A_clear_r2_pairs_in_openRoom
    {l : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet)
    (S : P1BStep3Stage2DualSphere T6 dec i₁)
    {b : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b)
    (hGen : P1BStep2GenericCap P.orient C)
    (hGood : P1BStep2GoodSurfaceHits P.orient C (dec.r₂ i₁).surface T6.Φ)
    (ps : List (ClosedD2 × ClosedD2))
    (hps_nd : (ps.flatMap fun p => [p.1, p.2]).Nodup)
    (hps_eq : {u : ClosedD2 | C.disc.core u ∈ T6.Φ '' (dec.r₂ i₁).surface.image} =
      {u : ClosedD2 | u ∈ ps.flatMap fun p => [p.1, p.2]})
    (hps_opp : ∀ p ∈ ps, ∃ x₁ x₂ : (dec.r₂ i₁).surface.sites.ambientSurface,
      x₁ ∈ (dec.r₂ i₁).surface.sites.regularInterior ∧
      x₂ ∈ (dec.r₂ i₁).surface.sites.regularInterior ∧
      C.disc.core p.1 = T6.Φ ((dec.r₂ i₁).surface.parametrization x₁) ∧
      C.disc.core p.2 = T6.Φ ((dec.r₂ i₁).surface.parametrization x₂) ∧
      p1bStep2_surfaceOrientedSign4D P.orient (dec.r₂ i₁).surface T6.Φ (discCoreMap4D C.disc) p.2.1 x₂ =
        - p1bStep2_surfaceOrientedSign4D P.orient (dec.r₂ i₁).surface T6.Φ (discCoreMap4D C.disc) p.1.1 x₁)
    {U_room Z_prot O_bdy K_keep : Set M}
    (hUroom_o : IsOpen U_room) (hUroom_obs : Disjoint U_room OG.obstacleWExt)
    (hC_open_U : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room)
    (hZ_compl_U : U_roomᶜ ⊆ Z_prot)
    (hS_U : S.closedCarrier ⊆ U_room)
    (hO_open : IsOpen O_bdy) (hO_bdy : range b.map ⊆ O_bdy)
    (hO_Z : O_bdy ⊆ Z_prot) (hK_Z : OG.obstacleWExt ⊆ Z_prot)
    (hZ_disj_reg : Disjoint (closure Z_prot)
      (T6.Φ '' ((dec.r₂ i₁).surface.parametrization '' (dec.r₂ i₁).surface.sites.regularInterior)))
    (hKkeep_cpt : IsCompact K_keep) (hKkeep_Z : K_keep ⊆ Z_prot)
    (hC_disj_Kkeep : Disjoint (range C.disc.core) K_keep)
    (hCbdy_disj_S : Disjoint (range b.map) S.closedCarrier)
    (hS_disj_Kkeep : Disjoint (range S.Δ0.disc.framing ∪ range S.M0.disc.framing ∪ closure S.V_seam)
      (K_keep ∪ range b.map))
    (hKkeep_disj_Fsub : Disjoint (K_keep ∪ range b.map)
      (T6.Φ '' ((dec.r₂ i₁).surface.parametrization '' (dec.r₂ i₁).surface.sites.regularInterior) ∪
        (range S.F_patch.framing \ T6.Φ '' (dec.r₂ i₁).surface.image))) :
    ∃ D_out : SmoothCap4D b,
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room ∧
      ((D_out.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      P1BStep2GenericCap P.orient D_out ∧
      discSelfInterSignSum P.orient D_out.disc = discSelfInterSignSum P.orient C.disc ∧
      Disjoint (range D_out.disc.core) (T6.Φ '' (dec.r₂ i₁).surface.image) ∧
      Disjoint (range D_out.disc.core) K_keep := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let surf := (dec.r₂ i₁).surface
  have hh1_sub_t : (dec.h₁ i₁).support ⊆ T6.tower.support := fun x hx => by
    rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁ hx
  have hr2_sub_W : surf.image ⊆ T6.W :=
    (subset_union_left.trans (p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset).trans
      (hh1_sub_t.trans (subset_union_left.trans T6.base_sub))
  by_cases hNil : ps = []
  · subst hNil
    refine ⟨C, hC_open_U, EventuallyEq.rfl, hGen, rfl, ?_, hC_disj_Kkeep⟩
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ huS
    have hm : u ∈ {v : ClosedD2 | C.disc.core v ∈ T6.Φ '' surf.image} := huS
    rw [hps_eq] at hm; simp at hm
  obtain ⟨r_sub, ρ_n, _, F_sub, z_sub, x_end_sub, hrsub_pos, hrsub_lt1, _, _, hxend_eq, hxe_open,
      hFsub_ext, hz_sub_eq, hF_inj, hF_bij, hF_rng, hF_off_disj, _, _, _, hz_props, hF_transv_plane,
      _, _, _, _, hBall_sub_Fsub⟩ :=
    p1bStep3_stage2Dual_shrinkPatch T6 dec i₁ S
  have hF_core_inj : Injective F_sub.core := fun a b hEq => (Prod.mk.inj (hF_inj hEq)).1
  have hF_core_sub_S : range F_sub.core ⊆ T6.Φ '' surf.image := by
    rintro _ ⟨x, rfl⟩; rw [(hz_props x).2]; have hz := (hz_props x).1
    exact mem_image_of_mem _ (mem_image_of_mem _
      ((surf.sites.planeInclusion_mem_surface_iff (sub1BC05A_rem34_sub_chart surf.sites hz.2)).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)))
  have hFsub_disj_Kb : Disjoint (range F_sub.framing) (K_keep ∪ range b.map) := by
    rw [disjoint_left]; intro y hyF hyKb
    by_cases hyS : y ∈ T6.Φ '' surf.image
    · by_cases hyC : y ∈ range F_sub.core
      · obtain ⟨x, rfl⟩ := hyC
        have hreg : F_sub.core x ∈ T6.Φ '' (surf.parametrization '' surf.sites.regularInterior) := by
          rw [(hz_props x).2]; exact mem_image_of_mem _ (mem_image_of_mem _
            (sub1BC05A_plane_mem_regInt surf (hz_props x).1.1 (hz_props x).1.2))
        exact disjoint_left.mp hKkeep_disj_Fsub hyKb (Or.inl hreg)
      · exact disjoint_left.mp hF_off_disj ⟨hyF, hyC⟩ hyS
    · exact disjoint_left.mp hKkeep_disj_Fsub hyKb (Or.inr ⟨hF_rng hyF, hyS⟩)
  let m : ℕ := ps.length
  let L : List ClosedD2 := ps.flatMap fun p => [p.1, p.2]
  have hL_len : L.length = 2 * m := by
    dsimp [L, m]; induction ps with
    | nil => simp
    | cons _ tl ih => simp [List.flatMap_cons]; omega
  let n : ℕ := L.length
  let y_hit : Fin n → ClosedD2 := fun i => L[i.1]'(i.2)
  have hyhit_inj : Injective y_hit := fun i j hEq =>
    Fin.ext (congrArg Fin.val (List.nodup_iff_injective_getElem.mp hps_nd hEq))
  have hyhit_mem : ∀ i : Fin n, C.disc.core (y_hit i) ∈ T6.Φ '' surf.image := fun i => by
    change y_hit i ∈ {u : ClosedD2 | C.disc.core u ∈ T6.Φ '' surf.image}
    rw [hps_eq]; exact List.getElem_mem i.2
  have hOpen_inf : ({u : ClosedD2 | (u : Euc2) ∈ OpenD2} : Set ClosedD2).Infinite := by
    let g_l : Ioo (0 : ℝ) 1 → ClosedD2 := fun t =>
      ⟨WithLp.toLp 2 ![t.1, (0 : ℝ)], mem_closedBall_zero_iff.mpr (by
        rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.sqrt_sq t.2.1.le, t.2.2.le])⟩
    have hgl_inj : Injective g_l := fun a b hEq => Subtype.ext (by
      simpa [g_l] using congrArg (fun u : ClosedD2 => (u.1 : Euc2) 0) hEq)
    have : Infinite (Ioo (0 : ℝ) 1) := (Ioo_infinite zero_lt_one).to_subtype
    exact (Set.infinite_range_of_injective hgl_inj).mono (by
      rintro _ ⟨t, rfl⟩; simp only [g_l, mem_ofPred_eq, mem_ball_zero_iff]
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.sqrt_sq t.2.1.le, t.2.2])
  let Bad_u : Set ClosedD2 :=
    {⟨x_end_sub, ball_subset_closedBall hxe_open⟩} ∪
      F_sub.core ⁻¹' (range C.disc.core ∩ T6.Φ '' surf.image)
  have hBad_fin : Bad_u.Finite := (finite_singleton _).union
    ((hGood.1.image C.disc.core |>.subset (by
      rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩)).preimage hF_core_inj.injOn)
  obtain ⟨T_fin, hT_sub, hT_card⟩ := (hOpen_inf.sdiff hBad_fin).exists_subset_card_eq n
  let eT : Fin n ≃ T_fin := (Fintype.equivFinOfCardEq (by simp [hT_card])).symm
  let x_t : Fin n → ClosedD2 := fun i => (eT i).1
  have hxt_inj : Injective x_t := fun i₁ i₂ hEq => eT.injective (Subtype.ext hEq)
  have hxt_open : ∀ i : Fin n, (x_t i : Euc2) ∈ OpenD2 := fun i => (hT_sub (eT i).2).1
  have hxt_nend : ∀ i : Fin n, (x_t i : Euc2) ≠ x_end_sub := fun i hEq =>
    (hT_sub (eT i).2).2 (Or.inl (Subtype.ext hEq))
  have hxt_nC : ∀ i : Fin n, F_sub.core (x_t i) ∉ range C.disc.core := fun i hC =>
    (hT_sub (eT i).2).2 (Or.inr ⟨hC, hF_core_sub_S (mem_range_self (x_t i))⟩)
  have hZ_disj_pl : Disjoint (closure Z_prot)
      (T6.Φ '' (surf.parametrization '' (surf.sites.planeInclusion ''
        ((ball (0 : ℂ) 1 ∩ surf.sites.remainingPlane (closedDisk (3 / 4))) \
          ⋃ q : Fin 0, closedBall (Fin.elim0 q) (1 : ℝ))))) :=
    hZ_disj_reg.mono_right (by
      rintro _ ⟨_, ⟨_, ⟨z, ⟨hz, _⟩, rfl⟩, rfl⟩, rfl⟩
      exact mem_image_of_mem _ (mem_image_of_mem _ (sub1BC05A_plane_mem_regInt surf hz.1 hz.2)))
  have hZ_disj_tor : ∀ p ∈ surf.sites.sites, Disjoint (closure Z_prot)
      (T6.Φ '' (surf.parametrization '' (surf.sites.torusInclusion p ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))) := fun p hp =>
    hZ_disj_reg.mono_right (by
      rintro _ ⟨_, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      have htor_src : torusParam w ∈ torusChartSource := fun ⟨a, ha, haEq⟩ =>
        hw.2 ⟨a, ha, torusParam_eq_of_interior
          (openUnitSquare_subset (punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp ha).trans (by norm_num))))
          hw.1 haEq⟩
      have hax : torusParam w ∉ axes := by
        have hav := torusParam_avoids_axes hw.1; rintro (h1 | h2) <;> [exact hav.1 h1; exact hav.2 h2]
      exact mem_image_of_mem _ (mem_image_of_mem _ ((surf.sites.torusInclusion_regularInterior hp htor_src).mpr hax)))
  have hxi0_ex : ∀ i : Fin n, ∃ xi ∈ surf.sites.regularInterior,
      C.disc.core (y_hit i) = T6.Φ (surf.parametrization xi) := fun i =>
    let ⟨_, _, xi, hreg, heq, _⟩ := hGood.2 (y_hit i) (hyhit_mem i); ⟨xi, hreg, heq.symm⟩
  choose xi0 hxi0_reg hxi0_eq using hxi0_ex
  have hSlideLoop : ∀ k : ℕ, k ≤ n →
      ∃ (Φ_k : SmoothDiffeo4D M) (C_k : SmoothCap4D b),
        (∀ x ∉ T6.Φ '' T6.W, Φ_k x = x) ∧
        (∀ x ∈ Z_prot, Φ_k x = x) ∧
        range C_k.disc.framing = Φ_k '' range C.disc.framing ∧
        range C_k.disc.core = Φ_k '' range C.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C_k.disc u = Φ_k (discCoreMap4D C.disc u)) ∧
        P1BStep2GenericCap P.orient C_k ∧
        discSelfInterSignSum P.orient C_k.disc = discSelfInterSignSum P.orient C.disc ∧
        ((C_k.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        P1BStep2GoodSurfaceHits P.orient C_k surf T6.Φ ∧
        {u : ClosedD2 | C_k.disc.core u ∈ T6.Φ '' surf.image} = {u : ClosedD2 | C.disc.core u ∈ T6.Φ '' surf.image} ∧
        (∀ i : Fin n, i.1 < k →
          C_k.disc.core (y_hit i) = F_sub.core (x_t i) ∧
          p1bStep2_surfaceOrientedSign4D P.orient surf T6.Φ (discCoreMap4D C_k.disc) (y_hit i).1
            (surf.sites.planeInclusion (z_sub (x_t i))) =
            p1bStep2_surfaceOrientedSign4D P.orient surf T6.Φ (discCoreMap4D C.disc) (y_hit i).1 (xi0 i)) ∧
        (∀ i : Fin n, k ≤ i.1 →
          C_k.disc.core (y_hit i) = C.disc.core (y_hit i) ∧
          discCoreMap4D C_k.disc =ᶠ[𝓝 (y_hit i).1] discCoreMap4D C.disc) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨SmoothDiffeo4D.refl M, C, fun _ _ => rfl, fun _ _ => rfl,
        by simp [SmoothDiffeo4D.refl], by simp [SmoothDiffeo4D.refl], fun _ => rfl,
        hGen, rfl, EventuallyEq.rfl, hGood, rfl,
        fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => ⟨rfl, EventuallyEq.rfl⟩⟩
    | succ k ih =>
      intro hkle
      obtain ⟨Φ_k, C_k, hΦk_out, hΦk_Z, hFrk, hCok, hCok_pt, hGenk, hsik, hgk, hGoodk, hSetk, hDonek, hRemk⟩ :=
        ih (Nat.le_of_succ_le hkle)
      let idx : Fin n := ⟨k, hkle⟩
      have hC_idx_S : C_k.disc.core (y_hit idx) ∈ T6.Φ '' surf.image := by
        rw [(hRemk idx le_rfl).1]; exact hyhit_mem idx
      have hx₀_eq : C_k.disc.core (y_hit idx) = T6.Φ (surf.parametrization (xi0 idx)) :=
        (hRemk idx le_rfl).1.trans (hxi0_eq idx)
      let x₀ := xi0 idx
      have hx₀_reg := hxi0_reg idx
      let q_tgt : M := F_sub.core (x_t idx)
      let z_tgt : ℂ := z_sub (x_t idx)
      have hqtgt_eq : q_tgt = T6.Φ (surf.parametrization (surf.sites.planeInclusion z_tgt)) := (hz_props (x_t idx)).2
      let X_forb : Set M := (range C_k.disc.core ∩ T6.Φ '' surf.image) \ {C_k.disc.core (y_hit idx)}
      have hXf_fin : X_forb.Finite := (hGoodk.1.image C_k.disc.core |>.subset (by
        rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩)).subset sdiff_subset
      have hp_nX : T6.Φ (surf.parametrization x₀) ∉ X_forb := fun h => h.2 hx₀_eq.symm
      have hq_nX : q_tgt ∉ X_forb := by
        rintro ⟨⟨⟨u, huEq⟩, huS⟩, _⟩
        have hu_mem : u ∈ L := by
          have h1 : u ∈ {v : ClosedD2 | C_k.disc.core v ∈ T6.Φ '' surf.image} :=
            show C_k.disc.core u ∈ T6.Φ '' surf.image by rw [huEq]; exact huS
          rw [hSetk, hps_eq] at h1; exact h1
        obtain ⟨j_nat, hj_lt, hj_eq⟩ := List.getElem_of_mem hu_mem
        let j : Fin n := ⟨j_nat, hj_lt⟩
        have hqt_u : C_k.disc.core (y_hit j) = q_tgt := by dsimp only [y_hit, j]; rw [hj_eq]; exact huEq
        by_cases hjk : j.1 < k
        · rw [(hDonek j hjk).1] at hqt_u
          exact (Nat.ne_of_lt hjk) (congrArg Fin.val (hxt_inj (hF_core_inj hqt_u)))
        · rw [(hRemk j (not_lt.mp hjk)).1] at hqt_u
          exact hxt_nC idx ⟨y_hit j, hqt_u⟩
      have hpq_ne : T6.Φ (surf.parametrization x₀) ≠ q_tgt := fun hEq =>
        hxt_nC idx ⟨y_hit idx, (hRemk idx le_rfl).1.symm.trans (hx₀_eq.trans hEq)⟩
      have hStep : ∃ (Φ_s : SmoothDiffeo4D M) (C_s : SmoothCap4D b) (O_X : Set M),
          IsOpen O_X ∧ X_forb ⊆ O_X ∧
          (∀ x ∉ T6.Φ '' T6.W, Φ_s x = x) ∧ (∀ x ∈ Z_prot, Φ_s x = x) ∧ (∀ x ∈ O_X, Φ_s x = x) ∧
          Φ_s (T6.Φ (surf.parametrization x₀)) = q_tgt ∧
          range C_s.disc.framing = Φ_s '' range C_k.disc.framing ∧
          range C_s.disc.core = Φ_s '' range C_k.disc.core ∧
          (∀ u : Euc2, discCoreMap4D C_s.disc u = Φ_s (discCoreMap4D C_k.disc u)) ∧
          range C_s.disc.core ∩ T6.Φ '' surf.image =
            ((range C_k.disc.core ∩ T6.Φ '' surf.image) \ {T6.Φ (surf.parametrization x₀)}) ∪ {q_tgt} ∧
          P1BStep2GenericCap P.orient C_s ∧
          discSelfInterSignSum P.orient C_s.disc = discSelfInterSignSum P.orient C_k.disc ∧
          ((C_s.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
            (C_k.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
          (∀ u₀ ∈ ClosedD2, discCoreMap4D C_k.disc u₀ = T6.Φ (surf.parametrization x₀) →
            p1bStep2_surfaceOrientedSign4D P.orient surf T6.Φ (discCoreMap4D C_s.disc) u₀ (surf.sites.planeInclusion z_tgt) =
              p1bStep2_surfaceOrientedSign4D P.orient surf T6.Φ (discCoreMap4D C_k.disc) u₀ x₀) := by
        by_cases hpl : ∃ z₀ ∈ ball (0 : ℂ) 1 ∩ surf.sites.remainingPlane (closedDisk (3 / 4)),
            surf.sites.planeInclusion z₀ = x₀
        · obtain ⟨z₀, ⟨hz₀_b, hz₀_r⟩, hz₀_eq⟩ := hpl
          obtain ⟨Φ_s, C_s, O_X, hOX_o, hX_OX, hΦs_out, hΦs_Z, hΦs_OX, hΦsp, hFrs, _, hCos, hCos_pt,
              hHits, hGens, hsis, hgs, hsgns⟩ :=
            p1bStep3_slide_plane_avoiding_balls P.orient C_k surf T6.openW T6.smooth T6.injective T6.regular hr2_sub_W
              Fin.elim0 zero_lt_one (fun q => Fin.elim0 q) (fun q => Fin.elim0 q)
              hz₀_b (hz_props (x_t idx)).1.1 hz₀_r (hz_props (x_t idx)).1.2
              (fun q => Fin.elim0 q) (fun q => Fin.elim0 q)
              T6.openV (image_mono hr2_sub_W) hO_open hO_bdy hO_Z hK_Z
              hXf_fin hZ_disj_pl (hz₀_eq.symm ▸ hx₀_eq ▸ ⟨mem_range_self _, hC_idx_S⟩)
              (hz₀_eq.symm ▸ hx₀_eq ▸ Subset.rfl) (hz₀_eq.symm ▸ hp_nX) (hqtgt_eq ▸ hq_nX) hGenk
          exact ⟨Φ_s, C_s, O_X, hOX_o, hX_OX, hΦs_out, hΦs_Z, hΦs_OX,
            hz₀_eq ▸ hqtgt_eq.symm ▸ hΦsp, hFrs, hCos, hCos_pt,
            hz₀_eq ▸ hqtgt_eq.symm ▸ hHits, hGens, hsis, hgs, hz₀_eq ▸ hsgns⟩
        · have htor : ∃ p ∈ surf.sites.sites, ∃ w₀ ∈ openUnitSquare \ punctureDisk.openDisk,
              surf.sites.torusInclusion p (torusParam w₀) = x₀ := by
            rcases surf.sites.mem_surface_iff.mp hx₀_reg.1.1 with ⟨z, hz, hz_eq⟩ | ⟨p, hp, t, ht, ht_eq⟩
            · exfalso
              have hz_lt : ‖z‖ < 1 := (surf.sites.planeInclusion_mem_interior_iff (surf.sites.puncturedDisk_subset_chart hz)).mp (hz_eq ▸ hx₀_reg.1)
              have hz_rem : z ∈ surf.sites.remainingPlane (closedDisk (3 / 4)) := by
                rw [surf.sites.remainingPlane_iff]; intro q hq hm
                linarith [surf.sites.mem_puncturedPlane_iff.mp hz.2 q hq, closedDisk_mem.mp hm]
              exact hpl ⟨z, ⟨mem_ball_zero_iff.mpr hz_lt, hz_rem⟩, hz_eq⟩
            · have ht_nax : t ∉ axes :=
                (surf.sites.torusInclusion_axisCircles hp (puncturedTorus_subset_chart ht)).not.mp (ht_eq ▸ hx₀_reg.2)
              have ht_im : t ∈ torusParam '' (openUnitSquare \ punctureDisk.openDisk) := by
                rw [puncturedTorus_openUnitSquare]; exact ⟨ht, ht_nax⟩
              obtain ⟨w₀, hw₀, rfl⟩ := ht_im
              exact ⟨p, hp, w₀, hw₀, ht_eq⟩
          obtain ⟨p, hp, w₀, hw₀, hw₀_eq⟩ := htor
          have hOpenSq_conv : Convex ℝ openUnitSquare := by
            intro x hx y hy a b ha hb hab
            simp only [openUnitSquare, mem_ofPred_eq, mem_Ioo, Complex.add_re, Complex.add_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, add_zero] at hx hy ⊢
            refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [lt_min hx.1.1 hy.1.1, max_lt hx.1.2 hy.1.2,
              lt_min hx.2.1 hy.2.1, max_lt hx.2.2 hy.2.2, min_le_left x.re y.re, min_le_right x.re y.re,
              le_max_left x.re y.re, le_max_right x.re y.re, min_le_left x.im y.im, min_le_right x.im y.im,
              le_max_left x.im y.im, le_max_right x.im y.im]
          have hSeam_sq : punctureDisk.parametrize '' unitCircleSet ⊆ openUnitSquare := by
            rintro _ ⟨θ, hθ, rfl⟩
            exact punctureDisk_mem_openUnitSquare ((mem_unitCircleSet.mp hθ).le.trans (by norm_num))
          obtain ⟨θ₀, Φ₁, C₁, O_X1, hθ₀_unit, hmid_nX1, hOX1_o, hX1_OX1, hΦ₁_out, hΦ₁_Z, hΦ₁_OX1, hΦ₁p,
              hFr₁, _, hCo₁, hCo₁_pt, hHit₁, hdp₁, htr₁, hnt₁, hsi₁, hgerm₁, hsign₁⟩ :=
            p1bStep2_slide_torus_to_seam P.orient C_k surf T6.openW T6.smooth T6.injective T6.regular hr2_sub_W hp
              ((isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im))
              hOpenSq_conv Subset.rfl hSeam_sq hw₀.1 hw₀.2
              T6.openV (image_mono hr2_sub_W) hO_open hO_bdy hO_Z hK_Z
              (hXf_fin.union (finite_singleton q_tgt)) (hZ_disj_tor p hp)
              (hw₀_eq.symm ▸ hx₀_eq ▸ ⟨mem_range_self _, hC_idx_S⟩)
              (hw₀_eq.symm ▸ hx₀_eq ▸ subset_union_left)
              (fun h => h.elim (hw₀_eq.symm ▸ hp_nX) (hw₀_eq.symm ▸ hpq_ne))
              hGenk.dp_open hGenk.transverse hGenk.no_triple
          have hdp_fin₁ : {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ C₁.disc.core q.1 = C₁.disc.core q.2}.Finite := by
            refine hGenk.dp_fin.subset fun q ⟨hne, hEq⟩ => ⟨hne, ?_⟩
            have hpt (u : ClosedD2) : C₁.disc.core u = Φ₁ (C_k.disc.core u) := by
              rw [← discCoreMap4D_eq_core C₁.disc u, hCo₁_pt u.1, discCoreMap4D_eq_core C_k.disc u]
            rw [hpt q.1, hpt q.2] at hEq; exact Φ₁.injective hEq
          let z_mid : ℂ := p.parametrize θ₀
          have hzmid_b : z_mid ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr
            (surf.sites.norm_parametrize_lt_one hp (openSeamAnnulus_closedSeamAnnulus (unitCircle_subset_openSeamAnnulus hθ₀_unit)))
          have hzmid_r : z_mid ∈ surf.sites.remainingPlane (closedDisk (3 / 4)) := by
            have hpd := surf.sites.circle_mem_puncturedDisk hp hθ₀_unit
            rw [surf.sites.remainingPlane_iff]; intro q hq hm
            linarith [surf.sites.mem_puncturedPlane_iff.mp hpd.2 q hq, closedDisk_mem.mp hm]
          let mid_pt : M := T6.Φ (surf.parametrization (surf.sites.planeInclusion z_mid))
          have hOther₁ : (range C₁.disc.core ∩ T6.Φ '' surf.image) \ {mid_pt} ⊆ X_forb := by
            rw [hHit₁]; rintro y ⟨(hy | rfl), hne⟩
            · change y ∈ (range C_k.disc.core ∩ T6.Φ '' surf.image) \ {C_k.disc.core (y_hit idx)}
              have hw0' : T6.Φ (surf.parametrization (surf.sites.torusInclusion p (torusParam w₀))) =
                  T6.Φ (surf.parametrization (xi0 idx)) :=
                congrArg (fun x => T6.Φ (surf.parametrization x)) hw₀_eq
              rwa [hx₀_eq, ← hw0']
            · exact (hne rfl).elim
          obtain ⟨Φ₂, C₂, O_X2, hOX2_o, hX_OX2, hΦ₂_out, hΦ₂_Z, hΦ₂_OX2, hΦ₂p, hFr₂, _, hCo₂, hCo₂_pt,
              hHit₂, hGen₂, hsi₂, hgerm₂, hsign₂⟩ :=
            p1bStep3_slide_plane_avoiding_balls P.orient C₁ surf T6.openW T6.smooth T6.injective T6.regular hr2_sub_W
              Fin.elim0 zero_lt_one (fun q => Fin.elim0 q) (fun q => Fin.elim0 q)
              hzmid_b (hz_props (x_t idx)).1.1 hzmid_r (hz_props (x_t idx)).1.2
              (fun q => Fin.elim0 q) (fun q => Fin.elim0 q)
              T6.openV (image_mono hr2_sub_W) hO_open hO_bdy hO_Z hK_Z
              hXf_fin hZ_disj_pl (by rw [hHit₁]; exact Or.inr rfl) hOther₁
              (fun h => hmid_nX1 (Or.inl h)) (hqtgt_eq ▸ hq_nX) ⟨hdp₁, htr₁, hnt₁, hdp_fin₁⟩
          refine ⟨Φ₁.trans Φ₂, C₂, O_X1 ∩ O_X2, hOX1_o.inter hOX2_o,
            subset_inter (subset_union_left.trans hX1_OX1) hX_OX2,
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_out x hx, hΦ₂_out x hx],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_Z x hx, hΦ₂_Z x hx],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_OX1 x hx.1, hΦ₂_OX2 x hx.2],
            by change Φ₂ (Φ₁ _) = q_tgt; rw [← hw₀_eq, hΦ₁p, hΦ₂p, hqtgt_eq],
            by rw [hFr₂, hFr₁, ← image_comp]; rfl,
            by rw [hCo₂, hCo₁, ← image_comp]; rfl,
            fun u => by change discCoreMap4D C₂.disc u = Φ₂ (Φ₁ (discCoreMap4D C_k.disc u)); rw [hCo₂_pt u, hCo₁_pt u],
            ?_, hGen₂, hsi₂.trans hsi₁, hgerm₂.trans hgerm₁, fun u₀ hu₀ hCu₀ => ?_⟩
          · rw [hHit₂, hHit₁, ← hqtgt_eq, ← hw₀_eq]; ext y; simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
            constructor
            · rintro (⟨(⟨hy, hnp⟩ | rfl), hnm⟩ | rfl)
              · exact Or.inl ⟨hy, hnp⟩
              · exact (hnm rfl).elim
              · exact Or.inr rfl
            · rintro (⟨hy, hnp⟩ | rfl)
              · refine Or.inl ⟨Or.inl ⟨hy, hnp⟩, fun h => hmid_nX1 (Or.inl (by
                  change mid_pt ∈ (range C_k.disc.core ∩ T6.Φ '' surf.image) \ {C_k.disc.core (y_hit idx)}
                  have hw0' : T6.Φ (surf.parametrization (surf.sites.torusInclusion p (torusParam w₀))) =
                      T6.Φ (surf.parametrization (xi0 idx)) :=
                    congrArg (fun x => T6.Φ (surf.parametrization x)) hw₀_eq
                  dsimp only [mid_pt]; rw [hx₀_eq, ← hw0', ← h]; exact ⟨hy, hnp⟩))⟩
              · exact Or.inr rfl
          · exact (hsign₂ u₀ hu₀ (by rw [hCo₁_pt u₀, hCu₀, ← hw₀_eq, hΦ₁p])).trans
              (hw₀_eq ▸ hsign₁ u₀ hu₀ (hw₀_eq ▸ hCu₀))
      obtain ⟨Φ_s, C_s, O_X, hOX_o, hX_OX, hΦs_out, hΦs_Z, hΦs_OX, hΦsp, hFrs, hCos, hCos_pt,
          hHits, hGens, hsis, hgs, hsgns⟩ := hStep
      have hCs_pt (u : ClosedD2) : C_s.disc.core u = Φ_s (C_k.disc.core u) := by
        rw [← discCoreMap4D_eq_core C_s.disc u, hCos_pt u.1, discCoreMap4D_eq_core C_k.disc u]
      have hCs_ev_other : ∀ u : ClosedD2, C_k.disc.core u ∈ T6.Φ '' surf.image → u ≠ y_hit idx →
          C_s.disc.core u = C_k.disc.core u ∧ discCoreMap4D C_s.disc =ᶠ[𝓝 u.1] discCoreMap4D C_k.disc := fun u hu hne => by
        have hmX : C_k.disc.core u ∈ X_forb :=
          ⟨⟨mem_range_self u, hu⟩, fun heq => hne ((hGoodk.2 (y_hit idx) hC_idx_S).2.1 u heq)⟩
        refine ⟨(hCs_pt u).trans (hΦs_OX _ (hX_OX hmX)), ?_⟩
        have hcont : Continuous (discCoreMap4D C_k.disc) :=
          C_k.disc.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))
        filter_upwards [(hOX_o.preimage hcont).mem_nhds (show discCoreMap4D C_k.disc u.1 ∈ O_X by
          rw [discCoreMap4D_eq_core C_k.disc u]; exact hX_OX hmX)] with z hz
        rw [hCos_pt z, hΦs_OX _ hz]
      have hSet_s : {u : ClosedD2 | C_s.disc.core u ∈ T6.Φ '' surf.image} =
          {u : ClosedD2 | C.disc.core u ∈ T6.Φ '' surf.image} := by
        rw [← hSetk]; ext u; simp only [mem_ofPred_eq]; constructor
        · intro hm
          have hmem : C_s.disc.core u ∈ range C_s.disc.core ∩ T6.Φ '' surf.image := ⟨mem_range_self u, hm⟩
          rw [hHits] at hmem; rcases hmem with ⟨⟨hxC, hxS⟩, hne⟩ | hqt
          · have hfix : Φ_s (C_s.disc.core u) = C_s.disc.core u :=
              hΦs_OX _ (hX_OX ⟨⟨hxC, hxS⟩, hx₀_eq ▸ hne⟩)
            have heq : C_k.disc.core u = C_s.disc.core u := Φ_s.injective ((hCs_pt u).symm.trans hfix.symm)
            rwa [heq]
          · have heq : C_k.disc.core u = T6.Φ (surf.parametrization x₀) :=
              Φ_s.injective ((hCs_pt u).symm.trans (hqt.trans hΦsp.symm))
            rw [heq, ← hx₀_eq]; exact hC_idx_S
        · intro hm
          by_cases hu : u = y_hit idx
          · rw [hu, hCs_pt, hx₀_eq, hΦsp]; exact hF_core_sub_S (mem_range_self _)
          · rwa [(hCs_ev_other u hm hu).1]
      have hGood_s : P1BStep2GoodSurfaceHits P.orient C_s surf T6.Φ := by
        refine ⟨hSet_s ▸ hGood.1, fun u hu => ?_⟩
        have hu_k : C_k.disc.core u ∈ T6.Φ '' surf.image :=
          show u ∈ {v : ClosedD2 | C_k.disc.core v ∈ T6.Φ '' surf.image} by rw [hSetk, ← hSet_s]; exact hu
        by_cases hiu : u = y_hit idx
        · subst hiu
          obtain ⟨huo, hu_uniq, xi, hxi_reg, hxi_eq, hxi_sign⟩ := hGoodk.2 (y_hit idx) hC_idx_S
          have hxi_eq0 : xi = x₀ := surf.embeddingOn_parametrization.injOn hxi_reg.1.1 hx₀_reg.1.1
            (T6.injective (hr2_sub_W (mem_image_of_mem _ hxi_reg.1.1)) (hr2_sub_W (mem_image_of_mem _ hx₀_reg.1.1))
              (hxi_eq.trans hx₀_eq))
          refine ⟨huo, fun v hv => hu_uniq v (Φ_s.injective ((hCs_pt v).symm.trans (hv.trans (hCs_pt _)))),
            surf.sites.planeInclusion z_tgt, sub1BC05A_plane_mem_regInt surf (hz_props _).1.1 (hz_props _).1.2,
            hqtgt_eq.symm.trans (hΦsp.symm.trans ((congrArg Φ_s hx₀_eq.symm).trans (hCs_pt _).symm)), ?_⟩
          rw [hsgns (y_hit idx).1 (y_hit idx).2 ((discCoreMap4D_eq_core C_k.disc _).trans hx₀_eq), ← hxi_eq0]
          exact hxi_sign
        · obtain ⟨huo, hu_uniq, xi, hxi_reg, hxi_eq, hxi_sign⟩ := hGoodk.2 u hu_k
          have hev := hCs_ev_other u hu_k hiu
          refine ⟨huo, fun v hv => hu_uniq v (Φ_s.injective ((hCs_pt v).symm.trans (hv.trans (hCs_pt u)))),
            xi, hxi_reg, hxi_eq.trans hev.1.symm, ?_⟩
          rwa [sub1BC05A_surfSign_congr_nhds P.orient surf T6.Φ hev.2]
      refine ⟨Φ_k.trans Φ_s, C_s,
        fun x hx => by change Φ_s (Φ_k x) = x; rw [hΦk_out x hx, hΦs_out x hx],
        fun x hx => by change Φ_s (Φ_k x) = x; rw [hΦk_Z x hx, hΦs_Z x hx],
        by rw [hFrs, hFrk, ← image_comp]; rfl,
        by rw [hCos, hCok, ← image_comp]; rfl,
        fun u => by change discCoreMap4D C_s.disc u = Φ_s (Φ_k (discCoreMap4D C.disc u)); rw [hCos_pt u, hCok_pt u],
        hGens, hsis.trans hsik, hgs.trans hgk, hGood_s, hSet_s, fun i hi => ?_, fun i hi => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · have hne : y_hit i ≠ y_hit idx := fun h => (Nat.ne_of_lt hlt) (congrArg Fin.val (hyhit_inj h))
          have hi_k : C_k.disc.core (y_hit i) ∈ T6.Φ '' surf.image := by
            rw [(hDonek i hlt).1]; exact hF_core_sub_S (mem_range_self _)
          have hev := hCs_ev_other (y_hit i) hi_k hne
          refine ⟨hev.1.trans (hDonek i hlt).1, ?_⟩
          exact (sub1BC05A_surfSign_congr_nhds P.orient surf T6.Φ hev.2).trans (hDonek i hlt).2
        · have hie : i = idx := Fin.ext heq; subst hie
          refine ⟨(hCs_pt _).trans (hx₀_eq.symm ▸ hΦsp), ?_⟩
          have h1 := hsgns (y_hit idx).1 (y_hit idx).2 ((discCoreMap4D_eq_core C_k.disc _).trans hx₀_eq)
          exact h1.trans (sub1BC05A_surfSign_congr_nhds P.orient surf T6.Φ (hRemk idx le_rfl).2)
      · have hne : y_hit i ≠ y_hit idx := fun h => by
          have := congrArg Fin.val (hyhit_inj h); dsimp [idx] at this; omega
        have hi_k : C_k.disc.core (y_hit i) ∈ T6.Φ '' surf.image := by
          rw [(hRemk i (Nat.le_of_succ_le hi)).1]; exact hyhit_mem i
        have hev := hCs_ev_other (y_hit i) hi_k hne
        exact ⟨hev.1.trans (hRemk i (Nat.le_of_succ_le hi)).1,
          hev.2.trans (hRemk i (Nat.le_of_succ_le hi)).2⟩
  obtain ⟨Φ_sl, C_sl, _hΦsl_out, hΦsl_Z, hFrsl, hCosl, _hCosl_pt, hGensl, hsisl, hgsl, hGoodsl, hSetsl, hDonesl, _⟩ :=
    hSlideLoop n le_rfl
  -- Key open-room preservation via `hZ_compl_U : U_roomᶜ ⊆ Z_prot` (no `hW_U` needed!):
  have hCsl_open_U : C_sl.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room := by
    rintro _ ⟨p, hp, rfl⟩
    by_contra hnotU
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hFrsl ▸ mem_range_self p
    have hfix : Φ_sl (C_sl.disc.framing p) = C_sl.disc.framing p := hΦsl_Z _ (hZ_compl_U hnotU)
    have hEq_pq : C.disc.framing q = C_sl.disc.framing p := Φ_sl.injective (hq.trans hfix.symm)
    by_cases hqo : (q.1 : Euc2) ∈ OpenD2
    · exact hnotU (hEq_pq ▸ hC_open_U ⟨q, hqo, rfl⟩)
    · have hq1 : ‖(q.1 : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp fun h => hqo (mem_ball_zero_iff.mpr h))
      exact disjoint_left.mp C_sl.open_disj_bdy ⟨p, hp, rfl⟩
        (hEq_pq ▸ ⟨⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩, (C.disc.agrees_boundary _).symm⟩)
  have hCsl_disj_Kkeep : Disjoint (range C_sl.disc.core) K_keep := by
    rw [hCosl, disjoint_left]; rintro _ ⟨y, hyC, rfl⟩ hyK
    exact disjoint_left.mp hC_disj_Kkeep hyC ((Φ_sl.injective (hΦsl_Z _ (hKkeep_Z hyK)).symm) ▸ hyK)
  obtain ⟨σ_F, _hσ_pm, hσ_eq⟩ := p1bStep3_uniDrv_stage2Dual_F_patch_sign S
  have hScale : ∀ u : Euc2, discCoreMap4D F_sub u = discCoreMap4D S.F_patch (r_sub • u) := fun u => by
    change F_sub.extMap (euc2ProdToEuc4 (u, 0)) = S.F_patch.extMap (euc2ProdToEuc4 (r_sub • u, 0))
    rw [hFsub_ext]; simp [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hFsub_sgn : ∀ i : Fin n,
      manifoldTransverseSign4D P.orient (discCoreMap4D F_sub) (discCoreMap4D C_sl.disc) (x_t i).1 (y_hit i).1 =
        σ_F * p1bStep2_surfaceOrientedSign4D P.orient surf T6.Φ (discCoreMap4D C.disc) (y_hit i).1 (xi0 i) := by
    intro i
    have hEq_m : discCoreMap4D C_sl.disc (y_hit i).1 = discCoreMap4D F_sub (x_t i).1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact (hDonesl i i.2).1
    have hrx_o : r_sub • (x_t i).1 ∈ OpenD2 := by
      rw [OpenD2, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hrsub_pos]
      nlinarith [mem_ball_zero_iff.mp (hxt_open i)]
    rw [manifoldTransverseSign4D_swap P.orient hEq_m,
      sub1BC05A_sign_scale_right P.orient F_sub S.F_patch hrsub_pos hScale _ _ _ hEq_m,
      hσ_eq _ _ _ hrx_o (hEq_m.trans (hScale _)),
      ← hz_sub_eq (x_t i) (ball_subset_closedBall hrx_o), (hDonesl i i.2).2]
  have hCsl_transv_F : ∀ i : Fin n,
      manifoldTransverseSign4D P.orient (discCoreMap4D F_sub) (discCoreMap4D C_sl.disc) (x_t i).1 (y_hit i).1 ≠ 0 := by
    intro i
    have hEq_m : discCoreMap4D C_sl.disc (y_hit i).1 = discCoreMap4D F_sub (x_t i).1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact (hDonesl i i.2).1
    rw [manifoldTransverseSign4D_swap P.orient hEq_m]
    obtain ⟨_, _, xi, hxi_reg, hxi_eq, hxi_sign⟩ :=
      hGoodsl.2 (y_hit i) (by rw [(hDonesl i i.2).1]; exact hF_core_sub_S (mem_range_self _))
    have hz := (hz_props (x_t i)).1
    have hz_src := sub1BC05A_rem34_sub_chart surf.sites hz.2
    have hz_s : surf.sites.planeInclusion (z_sub (x_t i)) ∈ surf.sites.surface :=
      (surf.sites.planeInclusion_mem_surface_iff hz_src).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)
    have hxi_eq_z : xi = surf.sites.planeInclusion (z_sub (x_t i)) :=
      surf.embeddingOn_parametrization.injOn hxi_reg.1.1 hz_s
        (T6.injective (hr2_sub_W (mem_image_of_mem _ hxi_reg.1.1)) (hr2_sub_W (mem_image_of_mem _ hz_s))
          (hxi_eq.trans ((hDonesl i i.2).1.trans (hz_props (x_t i)).2)))
    rw [hxi_eq_z, p1bStep2_surfaceOrientedSign4D_plane P.orient surf T6.Φ _ _ hz_src] at hxi_sign
    exact hF_transv_plane (discCoreMap4D C_sl.disc) (y_hit i).1 (x_t i).1 (hxt_open i) hEq_m hxi_sign
  have hPair_get : ∀ j : Fin m,
      y_hit ⟨2 * j.1, by omega⟩ = (ps[j.1]'(j.2)).1 ∧
      y_hit ⟨2 * j.1 + 1, by omega⟩ = (ps[j.1]'(j.2)).2 := by
    have haux : ∀ (qs : List (ClosedD2 × ClosedD2)) (j : ℕ) (hj : j < qs.length),
        (qs.flatMap fun p => [p.1, p.2])[2 * j]'(by
          have hl : (qs.flatMap fun p => [p.1, p.2]).length = 2 * qs.length := by
            induction qs with | nil => simp | cons _ t _ => simp [List.flatMap_cons]; omega
          omega) = (qs[j]'hj).1 ∧
        (qs.flatMap fun p => [p.1, p.2])[2 * j + 1]'(by
          have hl : (qs.flatMap fun p => [p.1, p.2]).length = 2 * qs.length := by
            induction qs with | nil => simp | cons _ t _ => simp [List.flatMap_cons]; omega
          omega) = (qs[j]'hj).2 := by
      intro qs; induction qs with
      | nil => intro j hj; exact (Nat.not_lt_zero _ hj).elim
      | cons hd tl ih =>
        intro j hj; cases j with
        | zero => simp [List.flatMap_cons]
        | succ j' =>
          have h := ih j' (Nat.lt_of_succ_lt_succ hj)
          simpa [List.flatMap_cons, show 2 * (j' + 1) = (2 * j') + 1 + 1 by omega] using h
    intro j; exact haux ps j.1 j.2
  have hPair_opp : ∀ j : Fin m,
      let i1 : Fin n := ⟨2 * j.1, by omega⟩
      let i2 : Fin n := ⟨2 * j.1 + 1, by omega⟩
      manifoldTransverseSign4D P.orient (discCoreMap4D F_sub) (discCoreMap4D C_sl.disc) (x_t i2).1 (y_hit i2).1 =
        - manifoldTransverseSign4D P.orient (discCoreMap4D F_sub) (discCoreMap4D C_sl.disc) (x_t i1).1 (y_hit i1).1 := by
    intro j i1 i2
    rw [hFsub_sgn i1, hFsub_sgn i2, ← mul_neg]
    congr 1
    obtain ⟨x₁, x₂, hx₁_r, hx₂_r, hC1, hC2, hopp⟩ := hps_opp (ps[j.1]'(j.2)) (List.getElem_mem j.2)
    have h1 := (hPair_get j).1; have h2 := (hPair_get j).2
    have hxi1 : xi0 i1 = x₁ := surf.embeddingOn_parametrization.injOn (hxi0_reg i1).1.1 hx₁_r.1.1
      (T6.injective (hr2_sub_W (mem_image_of_mem _ (hxi0_reg i1).1.1)) (hr2_sub_W (mem_image_of_mem _ hx₁_r.1.1))
        ((hxi0_eq i1).symm.trans ((congrArg C.disc.core h1).trans hC1)))
    have hxi2 : xi0 i2 = x₂ := surf.embeddingOn_parametrization.injOn (hxi0_reg i2).1.1 hx₂_r.1.1
      (T6.injective (hr2_sub_W (mem_image_of_mem _ (hxi0_reg i2).1.1)) (hr2_sub_W (mem_image_of_mem _ hx₂_r.1.1))
        ((hxi0_eq i2).symm.trans ((congrArg C.disc.core h2).trans hC2)))
    rw [hxi1, hxi2, h1, h2]; exact hopp
  have hElimPairs : ∀ k : ℕ, k ≤ m →
      ∃ D_k : SmoothCap4D b,
        D_k.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room ∧
        ((D_k.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C_sl.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        P1BStep2GenericCap P.orient D_k ∧
        discSelfInterSignSum P.orient D_k.disc = discSelfInterSignSum P.orient C_sl.disc ∧
        Disjoint (range D_k.disc.core) K_keep ∧
        P1BStep2GoodSurfaceHits P.orient D_k surf T6.Φ ∧
        {u : ClosedD2 | D_k.disc.core u ∈ T6.Φ '' surf.image} =
          {u : ClosedD2 | ∃ i : Fin n, 2 * k ≤ i.1 ∧ u = y_hit i} ∧
        (∀ i : Fin n, 2 * k ≤ i.1 →
          D_k.disc.core (y_hit i) = F_sub.core (x_t i) ∧
          manifoldTransverseSign4D P.orient (discCoreMap4D F_sub) (discCoreMap4D D_k.disc) (x_t i).1 (y_hit i).1 =
            manifoldTransverseSign4D P.orient (discCoreMap4D F_sub) (discCoreMap4D C_sl.disc) (x_t i).1 (y_hit i).1) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨C_sl, hCsl_open_U, EventuallyEq.rfl, hGensl, rfl, hCsl_disj_Kkeep, hGoodsl, ?_,
        fun i _ => ⟨(hDonesl i i.2).1, rfl⟩⟩
      ext u; simp only [mem_ofPred_eq, mul_zero, Nat.zero_le, true_and]
      rw [show (C_sl.disc.core u ∈ T6.Φ '' surf.image) ↔ (u ∈ {v | C_sl.disc.core v ∈ T6.Φ '' surf.image}) from Iff.rfl,
        hSetsl, hps_eq]
      constructor
      · intro hm; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm; exact ⟨⟨j, hj⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact List.getElem_mem i.2
    | succ k ih =>
      intro hkle
      obtain ⟨D_k, hDk_U, hDk_gm, hDk_gen, hDk_si, hDk_K, hDk_good, hDk_hits, hDk_rem⟩ :=
        ih (Nat.le_of_succ_le hkle)
      let j : Fin m := ⟨k, hkle⟩
      let i1 : Fin n := ⟨2 * k, by omega⟩
      let i2 : Fin n := ⟨2 * k + 1, by omega⟩
      have hi12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
      have hxe_nhit : ∀ u : ClosedD2, D_k.disc.core u ≠ discCoreMap4D F_sub x_end_sub := fun u hEq => by
        have hm : u ∈ {v : ClosedD2 | D_k.disc.core v ∈ T6.Φ '' surf.image} :=
          show D_k.disc.core u ∈ T6.Φ '' surf.image by
            rw [hEq, discCoreMap4D_eq_core F_sub ⟨x_end_sub, ball_subset_closedBall hxe_open⟩]
            exact hF_core_sub_S (mem_range_self _)
        rw [hDk_hits] at hm; obtain ⟨i, hi, rfl⟩ := hm
        rw [(hDk_rem i hi).1, discCoreMap4D_eq_core F_sub ⟨x_end_sub, ball_subset_closedBall hxe_open⟩] at hEq
        exact hxt_nend i (congrArg Subtype.val (hF_core_inj hEq))
      have hi1_S : D_k.disc.core (y_hit i1) ∈ T6.Φ '' surf.image :=
        show y_hit i1 ∈ {v : ClosedD2 | D_k.disc.core v ∈ T6.Φ '' surf.image} by
          rw [hDk_hits]; exact ⟨i1, le_rfl, rfl⟩
      have hi2_S : D_k.disc.core (y_hit i2) ∈ T6.Φ '' surf.image :=
        show y_hit i2 ∈ {v : ClosedD2 | D_k.disc.core v ∈ T6.Φ '' surf.image} by
          rw [hDk_hits]; exact ⟨i2, by dsimp [i2]; omega, rfl⟩
      obtain ⟨D_next, hDn_U, hDn_gm, hDn_gen, hDn_si, hDn_K, hDn_good, hDn_hits, hDn_rem⟩ :=
        p1bStep3_stage2Dual_tube_one_opposite_pair T6 dec i₁ S hrsub_pos hrsub_lt1
          F_sub x_end_sub hFsub_ext hF_inj hF_bij hF_rng hF_core_sub_S hF_off_disj
          hBall_sub_Fsub hxend_eq D_k hDk_gen hDk_good
          hUroom_o hUroom_obs hDk_U hS_U hKkeep_cpt hDk_K hCbdy_disj_S hS_disj_Kkeep hFsub_disj_Kb
          (fun h => hi12 (hyhit_inj h)) (fun h => hi12 (hxt_inj h))
          (hDk_good.2 (y_hit i1) hi1_S).1 (hDk_good.2 (y_hit i2) hi2_S).1
          (hxt_open i1) (hxt_open i2)
          (hDk_rem i1 le_rfl).1 (hDk_rem i2 (by dsimp [i2]; omega)).1
          (by rw [(hDk_rem i1 le_rfl).2]; exact hCsl_transv_F i1)
          (by rw [(hDk_rem i2 (by dsimp [i2]; omega)).2, (hDk_rem i1 le_rfl).2]; exact hPair_opp j)
          hxe_nhit
      refine ⟨D_next, hDn_U, hDn_gm.trans hDk_gm, hDn_gen, hDn_si.trans hDk_si, hDn_K, hDn_good, ?_,
        fun i hi => ?_⟩
      · rw [hDn_hits, hDk_hits]; ext u
        simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or, mem_ofPred_eq]
        constructor
        · rintro ⟨⟨i, hge, rfl⟩, hn1, hn2⟩
          refine ⟨i, ?_, rfl⟩
          have h1 : i.1 ≠ 2 * k := fun he => hn1 (congrArg y_hit (Fin.ext he))
          have h2 : i.1 ≠ 2 * k + 1 := fun he => hn2 (congrArg y_hit (Fin.ext he))
          omega
        · rintro ⟨i, hge, rfl⟩
          refine ⟨⟨i, by omega, rfl⟩,
            fun he => by have := congrArg Fin.val (hyhit_inj he); dsimp [i1] at this; omega,
            fun he => by have := congrArg Fin.val (hyhit_inj he); dsimp [i2] at this; omega⟩
      · have hge' : 2 * k ≤ i.1 := by omega
        have hn1 : y_hit i ≠ y_hit i1 := fun he => by have := congrArg Fin.val (hyhit_inj he); dsimp [i1] at this; omega
        have hn2 : y_hit i ≠ y_hit i2 := fun he => by have := congrArg Fin.val (hyhit_inj he); dsimp [i2] at this; omega
        have hi_S : D_k.disc.core (y_hit i) ∈ T6.Φ '' surf.image :=
          show y_hit i ∈ {v : ClosedD2 | D_k.disc.core v ∈ T6.Φ '' surf.image} by
            rw [hDk_hits]; exact ⟨i, hge', rfl⟩
        obtain ⟨hEq_i, hEv_i⟩ := hDn_rem (y_hit i) hi_S hn1 hn2
        exact ⟨hEq_i.trans (hDk_rem i hge').1,
          (p1bStep3_sign_congr_nhds_right P.orient hEv_i).trans (hDk_rem i hge').2⟩
  obtain ⟨D_fin, hDf_U, hDf_gm, hDf_gen, hDf_si, hDf_K, _, hDf_hits, _⟩ := hElimPairs m le_rfl
  refine ⟨D_fin, hDf_U, hDf_gm.trans hgsl, hDf_gen, hDf_si.trans hsisl, ?_, hDf_K⟩
  rw [disjoint_left]; rintro _ ⟨u, rfl⟩ huS
  have hm : u ∈ {v : ClosedD2 | D_fin.disc.core v ∈ T6.Φ '' surf.image} := huS
  rw [hDf_hits] at hm; obtain ⟨i, hi, _⟩ := hm; omega

end PairedClearOpenRoom

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.sub1BC05A_clear_r2_pairs_in_openRoom
#print axioms Poincare4DModern.Core.sub1BC05A_restrict_smoothCap_inner_avoid
