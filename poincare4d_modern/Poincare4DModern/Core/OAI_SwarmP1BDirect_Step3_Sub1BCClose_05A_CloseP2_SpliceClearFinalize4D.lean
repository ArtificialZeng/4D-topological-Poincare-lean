import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_05_Step2Assembly4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03B2b_PairedStage2DualClear4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_PushDownTower4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_InnerGlue4D
import Batteries.Tactic.OpenPrivate

/-!
# Pillar 1B Direct V2 Step 3 — BKKPR Prop. 18.1 Step 2 Piece 2 Closure (`OAI_SwarmP1BDirect_Step3_Sub1BCClose_05A_CloseP2_SpliceClearFinalize4D`)

Unconditionally proves **`P1BStep3Step2_P2_SpliceClearFinalizeOnTwisted`** (Step 2 Phase B) and
reduces `P1BStep3Prop181_Step2_MinusFillsG7` from `k = 2` pieces down to **`k = 1`**
(`step3_prop181_step2_of_P1`):

1. **Normal-fiber shrinking & open-room inner restriction** (`sub1BC05A_shrink_normal_smoothCap`,
   `sub1BC05A_restrict_smoothCap_inner_avoid`): wraps `p1bStep2_restrict_smoothCap_inner` so that
   the restricted inner cap's open framing avoids `A_out' := C.disc.core '' {w | r_in' ≤ ‖w.1‖}`
   and its boundary framing `range b_in.map` avoids any closed `K_bdy_avoid` disjoint from
   `C.disc.core '' {‖w‖ = r_in'}`.
2. **Open-room paired `r₂`-clearing** (`sub1BC05A_clear_r2_pairs_in_openRoom`): exact variant of
   `FillTwist_03B2b.p1bStep3_stage2Dual_clear_r2_pairs_preserving_signSum` replacing `hW_U` with
   `hZ_compl_U : U_roomᶜ ⊆ Z_prot`, so `U_room = Ω_star \ A_out'` keeps `D_out.openInt` strictly
   disjoint from `A_out'` for `p1bStep2_glue_inner_smoothCap`.
3. **Single-branch Stage-2 subtower** (`T_sub`): admissible 5-level subtower keeping only the
   `(-)`-side branch `dec.h₂ i₁ i₂`, hence 100% disjoint from all `(+)`-side `G7_pos` guard sets.
4. **Full Phase-B closure (`p1bStep3_step2_close_P2`)**: Rodrigues splice (`FillTwist_02B`) →
   `r_in'` off `S_clean.closedCarrier` → inner restriction → tower push-down on `T_sub` →
   sign-preserving paired `r₂`-clearing → inner gluing → angle-lift transfer →
   `l4Disk_outletDisk_of_balanced_angleLift`!

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

open private cinfFramedDisc_of_global_smooth_l4 from Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D

/-! ## Section 1 — Local Helper Lemmas (Normal Shrink, Inner Restriction, Sign & Normal-Block Scaling) -/

section Helpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma sub1BC05A_rem34_sub_chart (C : HandleSites) :
    C.remainingPlane (closedDisk (3 / 4)) ⊆ C.planeChartSource := by
  intro z hz
  rw [HandleSites.planeChartSource, C.remainingPlane_iff]
  intro p hp hmem
  exact C.remainingPlane_iff.mp hz p hp (closedDisk_mem.mpr ((closedDisk_mem.mp hmem).trans (by norm_num)))

private lemma sub1BC05A_plane_mem_regInt (S : FramedSurface) {z : ℂ}
    (hz_b : z ∈ ball (0 : ℂ) 1) (hz_r : z ∈ S.sites.remainingPlane (closedDisk (3 / 4))) :
    S.sites.planeInclusion z ∈ S.sites.regularInterior :=
  (S.sites.planeInclusion_regularInterior (sub1BC05A_rem34_sub_chart S.sites hz_r)).mpr
    (mem_ball_zero_iff.mp hz_b)

private lemma sub1BC05A_sign_scale_right (orient : SmoothOrientation4D M)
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

private lemma sub1BC05A_surfSign_congr_nhds (orient : SmoothOrientation4D M)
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
private lemma sub1BC05A_surfSign_scale_cap (orient : SmoothOrientation4D M)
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
private lemma sub1BC05A_normalBlock_comp_ballDiffeo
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
private lemma sub1BC05A_shrink_normal_smoothCap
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
      rw [hsc_apply]; simp [euc4ToEuc2Prod_euc2ProdToEuc4, discCoreMap4D_eq_core], ?_⟩
  rintro _ ⟨p, rfl⟩; exact hEc_sub ⟨handleToEuc4 p, ⟨p, mem_univ _, rfl⟩, rfl⟩

/-- Inner restriction `p1bStep2_restrict_smoothCap_inner` followed by normal-fiber shrinking so that:
1. `C_in.disc.framing '' {p | p.1 ∈ OpenD2}` is disjoint from `A_out := C.disc.core '' {w | r_in ≤ ‖w.1‖}`, AND
2. `range b_in.map` is disjoint from any closed `K_bdy_avoid` disjoint from `discCoreMap4D C.disc '' sphere 0 r_in`! -/
private theorem sub1BC05A_restrict_smoothCap_inner_avoid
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
private theorem sub1BC05A_clear_r2_pairs_in_openRoom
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

/-! ## Section 3 — Tower Support Decomposition & Single-Branch Stage-2 Subtower Helpers -/

section SubtowerHelpers

private lemma sub1BC05A_surf_int_sub_image (S : FramedSurface) : S.interiorImage ⊆ S.image := by
  intro _ h; rw [S.interiorImage_eq_image] at h; rcases h with ⟨u, hu, rfl⟩; exact mem_image_of_mem _ hu.1

private lemma sub1BC05A_stage6_int_eq_h5_int {T : Tower} (dec : SixLevelTowerDecomp T)
    (hAdm : T.Admissible) (a₁ : dec.r₁.Outlet) (a₂ : (dec.r₂ a₁).Outlet)
    (a₃ : (dec.r₃ a₁ a₂).Outlet) (a₄ : (dec.r₄ a₁ a₂ a₃).Outlet)
    (a₅ : (dec.r₅ a₁ a₂ a₃ a₄).Outlet) :
    (dec.r₆ a₁ a₂ a₃ a₄ a₅).interiorSupport = (dec.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ hAdm
  have ha₂ : (Tower.attach (dec.r₂ a₁) (dec.h₂ a₁)).Admissible := dec.eq₂ a₁ ▸ ha₁.sub a₁
  have ha₃ : (Tower.attach (dec.r₃ a₁ a₂) (dec.h₃ a₁ a₂)).Admissible := dec.eq₃ a₁ a₂ ▸ ha₂.sub a₂
  have ha₄ : (Tower.attach (dec.r₄ a₁ a₂ a₃) (dec.h₄ a₁ a₂ a₃)).Admissible := dec.eq₄ a₁ a₂ a₃ ▸ ha₃.sub a₃
  have ha₅ : (Tower.attach (dec.r₅ a₁ a₂ a₃ a₄) (dec.h₅ a₁ a₂ a₃ a₄)).Admissible := dec.eq₅ a₁ a₂ a₃ a₄ ▸ ha₄.sub a₄
  have ha₆ : (Tower.attach (dec.r₆ a₁ a₂ a₃ a₄ a₅) (dec.h₆ a₁ a₂ a₃ a₄ a₅)).Admissible := dec.eq₆ a₁ a₂ a₃ a₄ a₅ ▸ ha₅.sub a₅
  have hst_sup : (dec.h₅ a₁ a₂ a₃ a₄ a₅).support = (dec.r₆ a₁ a₂ a₃ a₄ a₅).support := by
    rw [dec.eq₆ a₁ a₂ a₃ a₄ a₅, Tower.support]
    refine subset_antisymm (union_subset Subset.rfl (iUnion_subset fun o => ?_)) subset_union_left
    rw [dec.leaf₆ a₁ a₂ a₃ a₄ a₅ o]; change (dec.h₆ a₁ a₂ a₃ a₄ a₅ o).attachingBoundary.support ⊆ _
    rw [(ha₆.entry o).framedCircle_image_eq]
    exact ((dec.r₆ a₁ a₂ a₃ a₄ a₅).tips o).trans (dec.r₆ a₁ a₂ a₃ a₄ a₅).nostrict
  rw [(dec.r₆ a₁ a₂ a₃ a₄ a₅).interiorSupport_eq, Tower.interiorSupport, hst_sup, dec.eq₆ a₁ a₂ a₃ a₄ a₅]; rfl

set_option maxHeartbeats 4000000 in
/-- Compactness of `T.support \ (dec.stage6 j).interiorSupport` for any admissible 6-level tower. -/
private lemma sub1BC05A_K_rest_T_isCompact {T : Tower} (dec : SixLevelTowerDecomp T)
    (hAdm : T.Admissible) (j : dec.Stage5Idx) :
    IsCompact (T.support \ (dec.stage6 j).interiorSupport) := by
  classical
  rcases j with ⟨a₁, a₂, a₃, a₄, a₅⟩
  let st := dec.r₆ a₁ a₂ a₃ a₄ a₅
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ hAdm
  have ha₂ : (Tower.attach (dec.r₂ a₁) (dec.h₂ a₁)).Admissible := dec.eq₂ a₁ ▸ ha₁.sub a₁
  have ha₃ : (Tower.attach (dec.r₃ a₁ a₂) (dec.h₃ a₁ a₂)).Admissible := dec.eq₃ a₁ a₂ ▸ ha₂.sub a₂
  have ha₄ : (Tower.attach (dec.r₄ a₁ a₂ a₃) (dec.h₄ a₁ a₂ a₃)).Admissible := dec.eq₄ a₁ a₂ a₃ ▸ ha₃.sub a₃
  have ha₅ : (Tower.attach (dec.r₅ a₁ a₂ a₃ a₄) (dec.h₅ a₁ a₂ a₃ a₄)).Admissible := dec.eq₅ a₁ a₂ a₃ a₄ ▸ ha₄.sub a₄
  have hst_int : st.interiorSupport = (dec.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport :=
    sub1BC05A_stage6_int_eq_h5_int dec hAdm a₁ a₂ a₃ a₄ a₅
  have hch_int {m : StageType} {r_s : TowerStage m} {h_s : r_s.Outlet → Tower}
      (ha : (Tower.attach r_s h_s).Admissible) (o : r_s.Outlet) :
      (h_s o).interiorSupport ⊆ (Tower.attach r_s h_s).interiorSupport := fun x hx =>
    ⟨Tower.child_subset h_s o ((h_s o).nostrict hx), fun hb =>
      disjoint_left.mp (ha.interior_disjoint o) hx (r_s.body (r_s.surface.attachingBoundary_subset_image hb))⟩
  have hst_i4 : st.interiorSupport ⊆ (dec.h₄ a₁ a₂ a₃ a₄).interiorSupport := hst_int ▸ (dec.eq₅ a₁ a₂ a₃ a₄ ▸ hch_int ha₅ a₅)
  have hst_i3 : st.interiorSupport ⊆ (dec.h₃ a₁ a₂ a₃).interiorSupport := hst_i4.trans (dec.eq₄ a₁ a₂ a₃ ▸ hch_int ha₄ a₄)
  have hst_i2 : st.interiorSupport ⊆ (dec.h₂ a₁ a₂).interiorSupport := hst_i3.trans (dec.eq₃ a₁ a₂ ▸ hch_int ha₃ a₃)
  have hst_i1 : st.interiorSupport ⊆ (dec.h₁ a₁).interiorSupport := hst_i2.trans (dec.eq₂ a₁ ▸ hch_int ha₂ a₂)
  have hEq : T.support \ st.interiorSupport =
      dec.r₁.support ∪ (⋃ x : {x : dec.r₁.Outlet // x ≠ a₁}, (dec.h₁ x.1).support) ∪
      (dec.r₂ a₁).support ∪ (⋃ x : {x : (dec.r₂ a₁).Outlet // x ≠ a₂}, (dec.h₂ a₁ x.1).support) ∪
      (dec.r₃ a₁ a₂).support ∪ (⋃ x : {x : (dec.r₃ a₁ a₂).Outlet // x ≠ a₃}, (dec.h₃ a₁ a₂ x.1).support) ∪
      (dec.r₄ a₁ a₂ a₃).support ∪ (⋃ x : {x : (dec.r₄ a₁ a₂ a₃).Outlet // x ≠ a₄}, (dec.h₄ a₁ a₂ a₃ x.1).support) ∪
      (dec.r₅ a₁ a₂ a₃ a₄).support ∪ (⋃ x : {x : (dec.r₅ a₁ a₂ a₃ a₄).Outlet // x ≠ a₅}, (dec.h₅ a₁ a₂ a₃ a₄ x.1).support) := by
    ext x; constructor
    · rintro ⟨hxT, hxn⟩
      rw [dec.eq₁, Tower.support] at hxT
      rcases hxT with h1 | hx1
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))))))
      · rcases mem_iUnion.mp hx1 with ⟨b₁, hb₁⟩
        by_cases h1 : b₁ = a₁
        · subst h1; rw [dec.eq₂ b₁, Tower.support] at hb₁
          rcases hb₁ with h2 | hx2
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2)))))))
          · rcases mem_iUnion.mp hx2 with ⟨b₂, hb₂⟩
            by_cases h2 : b₂ = a₂
            · subst h2; rw [dec.eq₃ b₁ b₂, Tower.support] at hb₂
              rcases hb₂ with h3 | hx3
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3)))))
              · rcases mem_iUnion.mp hx3 with ⟨b₃, hb₃⟩
                by_cases h3 : b₃ = a₃
                · subst h3; rw [dec.eq₄ b₁ b₂ b₃, Tower.support] at hb₃
                  rcases hb₃ with h4 | hx4
                  · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
                  · rcases mem_iUnion.mp hx4 with ⟨b₄, hb₄⟩
                    by_cases h4 : b₄ = a₄
                    · subst h4; rw [dec.eq₅ b₁ b₂ b₃ b₄, Tower.support] at hb₄
                      rcases hb₄ with h5 | hx5
                      · exact Or.inl (Or.inr h5)
                      · rcases mem_iUnion.mp hx5 with ⟨b₅, hb₅⟩
                        by_cases h5 : b₅ = a₅
                        · subst h5
                          rw [hst_int, Tower.interiorSupport] at hxn
                          have hbd : x ∈ (dec.h₅ b₁ b₂ b₃ b₄ b₅).attachingBoundary.support := by
                            by_contra hnb; exact hxn ⟨hb₅, hnb⟩
                          exact Or.inl (Or.inr ((ha₅.contact b₅ ▸ hbd).1))
                        · exact Or.inr (mem_iUnion.mpr ⟨⟨b₅, h5⟩, hb₅⟩)
                    · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨b₄, h4⟩, hb₄⟩)))
                · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨b₃, h3⟩, hb₃⟩)))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨b₂, h2⟩, hb₂⟩)))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨b₁, h1⟩, hb₁⟩)))))))))
    · intro hx
      have hx_disj : ∀ A : Set complexTwoSpace, A ⊆ T.support → Disjoint st.interiorSupport A →
          x ∈ A → x ∈ T.support \ st.interiorSupport := fun A hsub hd hm => ⟨hsub hm, fun hi => disjoint_left.mp hd hi hm⟩
      have hs1_sub : dec.r₁.support ⊆ T.support := fun y hy => by rw [dec.eq₁]; exact Tower.stage _ hy
      have hh1_sub (b₁ : dec.r₁.Outlet) : (dec.h₁ b₁).support ⊆ T.support := fun y hy => by rw [dec.eq₁]; exact Tower.child_subset _ b₁ hy
      have hs2_sub : (dec.r₂ a₁).support ⊆ T.support := (by rw [dec.eq₂ a₁]; exact Tower.stage _ : (dec.r₂ a₁).support ⊆ (dec.h₁ a₁).support).trans (hh1_sub a₁)
      have hh2_sub (b₂ : (dec.r₂ a₁).Outlet) : (dec.h₂ a₁ b₂).support ⊆ T.support := (by rw [dec.eq₂ a₁]; exact Tower.child_subset _ b₂ : (dec.h₂ a₁ b₂).support ⊆ (dec.h₁ a₁).support).trans (hh1_sub a₁)
      have hs3_sub : (dec.r₃ a₁ a₂).support ⊆ T.support := (by rw [dec.eq₃ a₁ a₂]; exact Tower.stage _ : (dec.r₃ a₁ a₂).support ⊆ (dec.h₂ a₁ a₂).support).trans (hh2_sub a₂)
      have hh3_sub (b₃ : (dec.r₃ a₁ a₂).Outlet) : (dec.h₃ a₁ a₂ b₃).support ⊆ T.support := (by rw [dec.eq₃ a₁ a₂]; exact Tower.child_subset _ b₃ : (dec.h₃ a₁ a₂ b₃).support ⊆ (dec.h₂ a₁ a₂).support).trans (hh2_sub a₂)
      have hs4_sub : (dec.r₄ a₁ a₂ a₃).support ⊆ T.support := (by rw [dec.eq₄ a₁ a₂ a₃]; exact Tower.stage _ : (dec.r₄ a₁ a₂ a₃).support ⊆ (dec.h₃ a₁ a₂ a₃).support).trans (hh3_sub a₃)
      have hh4_sub (b₄ : (dec.r₄ a₁ a₂ a₃).Outlet) : (dec.h₄ a₁ a₂ a₃ b₄).support ⊆ T.support := (by rw [dec.eq₄ a₁ a₂ a₃]; exact Tower.child_subset _ b₄ : (dec.h₄ a₁ a₂ a₃ b₄).support ⊆ (dec.h₃ a₁ a₂ a₃).support).trans (hh3_sub a₃)
      have hs5_sub : (dec.r₅ a₁ a₂ a₃ a₄).support ⊆ T.support := (by rw [dec.eq₅ a₁ a₂ a₃ a₄]; exact Tower.stage _ : (dec.r₅ a₁ a₂ a₃ a₄).support ⊆ (dec.h₄ a₁ a₂ a₃ a₄).support).trans (hh4_sub a₄)
      have hh5_sub (b₅ : (dec.r₅ a₁ a₂ a₃ a₄).Outlet) : (dec.h₅ a₁ a₂ a₃ a₄ b₅).support ⊆ T.support := (by rw [dec.eq₅ a₁ a₂ a₃ a₄]; exact Tower.child_subset _ b₅ : (dec.h₅ a₁ a₂ a₃ a₄ b₅).support ⊆ (dec.h₄ a₁ a₂ a₃ a₄).support).trans (hh4_sub a₄)
      rcases hx with (((((((((h1 | hs1) | h2) | hs2) | h3) | hs3) | h4) | hs4) | h5) | hs5)
      · exact hx_disj _ hs1_sub ((ha₁.interior_disjoint a₁).mono_left hst_i1) h1
      · rcases mem_iUnion.mp hs1 with ⟨⟨b₁, hb₁⟩, hm⟩
        exact hx_disj _ (hh1_sub b₁) ((ha₁.sibling_interior_disjoint hb₁.symm).mono_left hst_i1) hm
      · exact hx_disj _ hs2_sub ((ha₂.interior_disjoint a₂).mono_left hst_i2) h2
      · rcases mem_iUnion.mp hs2 with ⟨⟨b₂, hb₂⟩, hm⟩
        exact hx_disj _ (hh2_sub b₂) ((ha₂.sibling_interior_disjoint hb₂.symm).mono_left hst_i2) hm
      · exact hx_disj _ hs3_sub ((ha₃.interior_disjoint a₃).mono_left hst_i3) h3
      · rcases mem_iUnion.mp hs3 with ⟨⟨b₃, hb₃⟩, hm⟩
        exact hx_disj _ (hh3_sub b₃) ((ha₃.sibling_interior_disjoint hb₃.symm).mono_left hst_i3) hm
      · exact hx_disj _ hs4_sub ((ha₄.interior_disjoint a₄).mono_left hst_i4) h4
      · rcases mem_iUnion.mp hs4 with ⟨⟨b₄, hb₄⟩, hm⟩
        exact hx_disj _ (hh4_sub b₄) ((ha₄.sibling_interior_disjoint hb₄.symm).mono_left hst_i4) hm
      · exact hx_disj _ hs5_sub ((ha₅.interior_disjoint a₅).mono_left hst_int.subset) h5
      · rcases mem_iUnion.mp hs5 with ⟨⟨b₅, hb₅⟩, hm⟩
        exact hx_disj _ (hh5_sub b₅) ((ha₅.sibling_interior_disjoint hb₅.symm).mono_left hst_int.subset) hm
  change IsCompact (T.support \ st.interiorSupport)
  rw [hEq]
  exact (((((((((dec.r₁.compact_support.union (isCompact_iUnion fun x => (dec.h₁ x.1).compact_support)).union
    (dec.r₂ a₁).compact_support).union (isCompact_iUnion fun x => (dec.h₂ a₁ x.1).compact_support)).union
    (dec.r₃ a₁ a₂).compact_support).union (isCompact_iUnion fun x => (dec.h₃ a₁ a₂ x.1).compact_support)).union
    (dec.r₄ a₁ a₂ a₃).compact_support).union (isCompact_iUnion fun x => (dec.h₄ a₁ a₂ a₃ x.1).compact_support)).union
    (dec.r₅ a₁ a₂ a₃ a₄).compact_support).union (isCompact_iUnion fun x => (dec.h₅ a₁ a₂ a₃ a₄ x.1).compact_support))

/-- For any admissible tower `T = Tower.attach r h` and child `o`, `(h o).interiorSupport ⊆ T.interiorSupport`. -/
private lemma sub1BC05A_child_interior_sub {m : StageType} {r : TowerStage m} {h : r.Outlet → Tower}
    (ha : (Tower.attach r h).Admissible) (o : r.Outlet) :
    (h o).interiorSupport ⊆ (Tower.attach r h).interiorSupport := fun _ hx =>
  ⟨Tower.child_subset h o ((h o).nostrict hx), fun hb =>
    disjoint_left.mp (ha.interior_disjoint o) hx (r.body (r.surface.attachingBoundary_subset_image hb))⟩

/-- Any `P1BStep2GoodSurfaceHits` holds trivially when `range C.disc.core` is disjoint from `Φ '' S.image`. -/
private lemma sub1BC05A_goodSurfaceHits_of_disjoint
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (S : FramedSurface) (Φ : complexTwoSpace → M)
    (hDisj : Disjoint (range C.disc.core) (Φ '' S.image)) :
    P1BStep2GoodSurfaceHits orient C S Φ :=
  ⟨(finite_empty.subset fun u hu => False.elim (disjoint_left.mp hDisj (mem_range_self u) hu)),
   fun u hu => False.elim (disjoint_left.mp hDisj (mem_range_self u) hu)⟩

/-- Any `P1BStep2GoodTowerHits` holds trivially when `range C.disc.core` is disjoint from `Φ '' T.support`. -/
private lemma sub1BC05A_goodTowerHits_of_disjoint
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (T : Tower) (Φ : complexTwoSpace → M)
    (hDisj : Disjoint (range C.disc.core) (Φ '' T.support)) :
    P1BStep2GoodTowerHits orient C T Φ := by
  induction T with
  | terminal g => exact hDisj
  | @attach m r h ih =>
    refine ⟨sub1BC05A_goodSurfaceHits_of_disjoint orient C r.surface Φ
        (hDisj.mono_right (image_mono (r.body.trans (Tower.stage h)))),
      fun hm p hp => sub1BC05A_goodSurfaceHits_of_disjoint orient C (r.cap p) Φ
        (hDisj.mono_right (image_mono (((r.caps hm hp).trans r.nostrict).trans (Tower.stage h)))),
      fun i => ih i (hDisj.mono_right (image_mono (Tower.child_subset h i)))⟩

/-- `p1bStep2_towerActiveAboveRoot T ⊆ T.interiorSupport` for every admissible tower `T`. -/
private lemma sub1BC05A_activeAboveRoot_sub_interior {T : Tower} (hAdm : T.Admissible) :
    p1bStep2_towerActiveAboveRoot T ⊆ T.interiorSupport := by
  induction T with
  | terminal _ => exact empty_subset _
  | @attach m r h ih =>
    rw [p1bStep2_towerActiveAboveRoot]
    refine union_subset (iUnion_subset fun i => union_subset ?_ ?_) ?_
    · cases hhi : h i with
      | terminal _ => exact empty_subset _
      | attach r_i h_i =>
        refine union_subset ?_ ?_
        · rintro _ ⟨u, hu, rfl⟩
          have h1 : r_i.surface.parametrization u ∈ r_i.surface.interiorImage := by
            rw [r_i.surface.interiorImage_eq_image]; exact mem_image_of_mem _ hu.1
          exact sub1BC05A_child_interior_sub hAdm i (hhi.symm ▸ Tower.stageInterior_subset h_i (Or.inl h1))
        · rw [singleton_subset_iff]
          have hout : r.surface.parametrization (r.surface.sites.generatingCircle i.1.1.1 i.1.2 p1bStep2_unitI) ∈
              (r.outletCircle i).support := by
            rw [(r.outletCircle i).image_eq_range_circle]
            exact ⟨p1bStep2_unitI, by rw [TowerStage.outletCircle, r.surface.circle_outgoingBoundary i.1]; rfl⟩
          exact Tower.stageInterior_subset h (r.tips i hout)
    · exact (ih i (hAdm.sub i)).trans (sub1BC05A_child_interior_sub hAdm i)
    · split_ifs with hm
      · refine iUnion₂_subset fun p hp => union_subset ?_ ?_
        · rintro _ ⟨u, hu, rfl⟩
          exact Tower.stageInterior_subset h (r.caps hm hp (mem_image_of_mem _ hu.1.1))
        · rw [singleton_subset_iff]
          have hout : r.surface.parametrization (r.surface.sites.generatingCircle p .first p1bStep2_unitI) ∈
              (r.surface.outgoingBoundary (⟨p, hp⟩, .first)).support := by
            rw [(r.surface.outgoingBoundary (⟨p, hp⟩, .first)).image_eq_range_circle]
            exact ⟨p1bStep2_unitI, by rw [r.surface.circle_outgoingBoundary (⟨p, hp⟩, .first)]; rfl⟩
          exact Tower.stageInterior_subset h (Or.inl (r.surface.outgoingBoundary_subset_interior _ hout))
      · exact empty_subset _

end SubtowerHelpers

/-! ## Section 4 — Unconditional Closure of Step 2 Piece 2 (`p1bStep3_step2_close_P2`) -/

section CloseP2

set_option maxHeartbeats 12000000 in
/-- **Unconditional Closure of Step 2 Piece 2 (`P1BStep3Step2_P2_SpliceClearFinalizeOnTwisted`)**:
Runs Rodrigues splicing on `(P1.T6₁ k, T6_tw)` → inner restriction at `r_in'` off `S_clean.closedCarrier` →
tower push-down on the admissible single-branch `(-)`-side Stage-2 subtower `T_sub` →
open-room sign-preserving paired `r₂`-clearing (`sub1BC05A_clear_r2_pairs_in_openRoom`) →
inner gluing (`p1bStep2_glue_inner_smoothCap`) → angle-lift transfer →
`l4Disk_outletDisk_of_balanced_angleLift`! -/
theorem p1bStep3_step2_close_P2 : P1BStep3Step2_P2_SpliceClearFinalizeOnTwisted := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 P1 r_L _hr0 _hr1 k T6_tw
    _htow_tw hCol_eq hBase_eq _hL_eq _hW_sub hEqΦ j o t' ht'_bdy w h h_sm hh hgen _hfirst hTw_germ
    a₁ a₄ R₃ ε_bl G_bl b' D' ha₁0 ha₁₄ ha₄1 h1R₃ hεbl hGen' hBal' hG_cd hG_core hG_out hG_bij
    hD'_open_own hD'_foreign hD'_obs hD'_guard hD'_mixed
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  let T6₁ := P1.T6₁ k
  let dec := P1.dec₁ k
  let st := dec.stage6 j.1
  let p := o.1.1
  let anchor : M := T6₁.collar.collarMap p1bStep3_t6_anchorCollarPt
  rcases hj_eq : j.1 with ⟨i₁, i₂, i₃, i₄, i₅⟩
  have hisPlus2_false : dec.isPlus2 i₂ = false := by
    have h1 : dec.isPlus5 j.1 = false := j.2
    rw [hj_eq] at h1; exact h1
  have hst_eq : st = dec.r₆ i₁ i₂ i₃ i₄ i₅ := by dsimp only [st]; rw [hj_eq]
  have hst_sub_T : st.support ⊆ T6₁.tower.support := dec.stage6_subset j.1
  have hst_W : st.support ⊆ T6₁.W := hst_sub_T.trans (subset_union_left.trans T6₁.base_sub)
  have hT6₁_base_sub_W : T6₁.tower.support ∪ T6₁.L ⊆ T6₁.W := T6₁.base_sub
  -- Admissibility chain on `dec`:
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6₁.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have ha₄ : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible := dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
  have ha₅ : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible := dec.eq₅ i₁ i₂ i₃ i₄ ▸ ha₄.sub i₄
  have ha₆ : (Tower.attach (dec.r₆ i₁ i₂ i₃ i₄ i₅) (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible := dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ ha₅.sub i₅
  have hh1_sub_T (b₁ : dec.r₁.Outlet) : (dec.h₁ b₁).support ⊆ T6₁.tower.support :=
    fun y hy => by rw [dec.eq₁]; exact Tower.child_subset dec.h₁ b₁ hy
  have hr2_sub_h1 : (dec.r₂ i₁).support ⊆ (dec.h₁ i₁).support := by
    rw [dec.eq₂ i₁]; exact Tower.stage (dec.h₂ i₁)
  have hh2_sub_h1 (b₂ : (dec.r₂ i₁).Outlet) : (dec.h₂ i₁ b₂).support ⊆ (dec.h₁ i₁).support := by
    rw [dec.eq₂ i₁]; exact Tower.child_subset (dec.h₂ i₁) b₂
  have hr2_surf_eq : (dec.r₂ i₁).support = (dec.r₂ i₁).surface.image :=
    (dec.r₂ i₁).support_of_single_sheet (by simp)
  have hst_sub_h2 : st.support ⊆ (dec.h₂ i₁ i₂).support := by
    rw [hst_eq]
    have h6 : (dec.r₆ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).support := by rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅]; exact Tower.stage _
    have h5 : (dec.h₅ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support := by rw [dec.eq₅ i₁ i₂ i₃ i₄]; exact Tower.child_subset _ i₅
    have h4 : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ (dec.h₃ i₁ i₂ i₃).support := by rw [dec.eq₄ i₁ i₂ i₃]; exact Tower.child_subset _ i₄
    have h3 : (dec.h₃ i₁ i₂ i₃).support ⊆ (dec.h₂ i₁ i₂).support := by rw [dec.eq₃ i₁ i₂]; exact Tower.child_subset _ i₃
    exact ((h6.trans h5).trans h4).trans h3
  have hst_sub_h1 : st.support ⊆ (dec.h₁ i₁).support := hst_sub_h2.trans (hh2_sub_h1 i₂)
  -- Step 0: Build open room `Ω_star := Mixed(12, 40) \ (OG.obstacleWExt ∪ Z_forBase ∪ Z_guard)`.
  let A_for (l : OG.κ) : Set M := if l = k then ∅ else (P1.T6₁ l).baseCarrier
  have hZfor_lf : LocallyFinite A_for :=
    p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega) A_for
      fun l x hx => by
        dsimp only [A_for] at hx; split_ifs at hx with hl
        · exact hx.elim
        · exact p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ l) hx
  let Z_forBase : Set M := ⋃ l : OG.κ, A_for l
  have hZfor_cl : IsClosed Z_forBase := hZfor_lf.isClosed_iUnion fun l => by
    dsimp only [A_for]; split_ifs
    · exact isClosed_empty
    · exact (P1.T6₁ l).isCompact_baseCarrier.isClosed
  let Z_guard : Set M :=
    ⋃ a : Σ l : OG.κ, {s : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal s = true},
      p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2)
  have hZgrd_lf : LocallyFinite (fun a : Σ l : OG.κ, {s : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal s = true} =>
      p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2)) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 3) (m_del := 10) (by omega) (by omega)
      (fun l s => p1bStep3_height2Grope_guardSet (P1.G7_pos l s) (r_L l s))
      (fun l s x hx => P1.G7_pos_mixed l s x (p1bStep3_height2Grope_guardSet_subset_carrier _ _ hx))
  have hZgrd_cl : IsClosed Z_guard := hZgrd_lf.isClosed_iUnion fun a =>
    (p1bStep3_height2Grope_guardSet_isCompact (P1.G7_pos a.1 a.2) (r_L a.1 a.2)).isClosed
  let Ω_star : Set M :=
    {x : M | P1BStep3MixedChain r ε 12 40 x anchor} \ (OG.obstacleWExt ∪ Z_forBase ∪ Z_guard)
  have hΩ_o : IsOpen Ω_star :=
    (p1bStep3_mixedChain_isOpen_left P.continuous_r (Or.inl (by omega)) anchor).sdiff
      ((OG.isClosed_obstacleWExt.union hZfor_cl).union hZgrd_cl)
  have hΩ_obs : Disjoint Ω_star OG.obstacleWExt :=
    disjoint_left.mpr fun _ hx hK => hx.2 (Or.inl (Or.inl hK))
  have hD'_Ω : range D'.disc.core ⊆ Ω_star := by
    intro x hx
    refine ⟨p1bStep3_mixedChain_mono (by omega) (by omega) (hD'_mixed x hx), ?_⟩
    rintro ((hK | hF) | hG)
    · exact disjoint_left.mp hD'_obs hx hK
    · rcases mem_iUnion.mp hF with ⟨l, hl⟩
      dsimp only [A_for] at hl; split_ifs at hl with hlk
      · exact hl
      · exact disjoint_left.mp (hD'_foreign l hlk) hx hl
    · rcases mem_iUnion.mp hG with ⟨⟨l, s⟩, hgs⟩
      exact disjoint_left.mp (hD'_guard l s) hx hgs
  -- Step 1: Local collar chart on `T6_tw` and Rodrigues splice (`FillTwist_02B`)!
  let g_tw : FramedCircle := T6_tw.tower.terminalBoundary t'
  have hg_W : g_tw.support ⊆ T6_tw.W :=
    (T6_tw.tower.outlet_subset t').trans (subset_union_left.trans T6_tw.base_sub)
  obtain ⟨U_col, V_col, Φ_inv, d_c, R_c, ε_c, hUcol_o, hVcol_o, hd_c0, hd_c1, hR_c1, hε_c0,
      hAnn_U, hΨ_cd, hΨ_bij, hΨ_maps, hΦinv_cd, hΦ_left, hΦ_right⟩ :=
    p1bStep3_local_collar_chart_of_embedded T6_tw.openW T6_tw.smooth T6_tw.regular T6_tw.injective g_tw hg_W
  let Ψ_tw : Euc4 → M := T6_tw.Φ ∘ g_tw.chart ∘ complexTwoToEuc4CLE_A8.symm
  have hGerm_tw : Ψ_tw =ᶠ[𝓝ˢ (euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)}))]
      (T6₁.Φ ∘ st.surface.chart ∘ swarmNormalGauge h hh ∘ st.surface.sites.outletChart p.1 .second 1 ∘
        complexTwoToEuc4CLE_A8.symm) := by
    obtain ⟨U_c, hUc_o, hAtt_Uc, hEq_Uc⟩ := mem_nhdsSet_iff_exists.mp hTw_germ
    have hS1_eq : complexTwoToEuc4CLE_A8 '' attachingCircle =
        euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)}) := by
      ext z; constructor
      · rintro ⟨⟨a, b⟩, hab, rfl⟩
        rw [attachingCircle_iff] at hab; rcases hab with ⟨ha1, rfl⟩
        exact ⟨(complexToEuc2CLE_A8 a, 0),
          ⟨mem_sphere_zero_iff_norm.mpr (by rw [complexToEuc2CLE_A8_norm]; exact ha1), rfl⟩,
          by simp [complexTwoToEuc4CLE_A8_apply]⟩
      · rintro ⟨⟨u, v⟩, ⟨hu1, hv0⟩, rfl⟩
        have hv : v = 0 := hv0; subst hv
        refine ⟨(complexToEuc2CLE_A8.symm u, 0), attachingCircle_iff.mpr
          ⟨by rw [complexToEuc2CLE_A8_symm_norm]; exact mem_sphere_zero_iff_norm.mp hu1, rfl⟩, ?_⟩
        simp [complexTwoToEuc4CLE_A8_apply]
    refine Filter.eventually_of_mem (mem_nhdsSet_iff_exists.mpr ⟨complexTwoToEuc4CLE_A8 '' U_c,
      complexTwoToEuc4CLE_A8.toHomeomorph.isOpenMap _ hUc_o, hS1_eq ▸ image_mono hAtt_Uc, Subset.rfl⟩) ?_
    rintro _ ⟨q, hqU, rfl⟩
    change (T6_tw.Φ ∘ g_tw.chart) (complexTwoToEuc4CLE_A8.symm (complexTwoToEuc4CLE_A8 q)) =
      (T6₁.Φ ∘ st.surface.chart ∘ swarmNormalGauge h hh ∘ st.surface.sites.outletChart p.1 .second 1)
        (complexTwoToEuc4CLE_A8.symm (complexTwoToEuc4CLE_A8 q))
    rw [complexTwoToEuc4CLE_A8.symm_apply_apply]
    exact hEq_Uc hqU
  let K_rest_T : Set complexTwoSpace := T6₁.tower.support \ st.interiorSupport
  have hKrestT_cpt : IsCompact K_rest_T := sub1BC05A_K_rest_T_isCompact dec T6₁.admissible j.1
  let Z_rod : Set M := T6₁.Φ '' (K_rest_T ∪ T6₁.L) ∪ range T6₁.collar.collarMap
  have hKrestT_W : K_rest_T ∪ T6₁.L ⊆ T6₁.W :=
    (union_subset_union_left _ sdiff_subset).trans T6₁.base_sub
  have hZrod_cl : IsClosed Z_rod :=
    (((hKrestT_cpt.union T6₁.compactL).image_of_continuousOn
      (T6₁.smooth.continuousOn.mono hKrestT_W)).union
      (isCompact_range T6₁.collar.isEmbedding.continuous)).isClosed
  have hZrod_sub_base : Z_rod ⊆ T6₁.baseCarrier :=
    union_subset_union_left _ (image_mono (union_subset_union_left _ sdiff_subset))
  have hD'_open_Zrod : Disjoint (D'.disc.core '' {u : ClosedD2 | ‖u.1‖ < 1}) Z_rod := by
    rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hZ
    exact hD'_open_own u.1 hu (by rw [discCoreMap4D_eq_core]; exact hZrod_sub_base hZ)
  have hBdy_sub_stInt : (st.surface.outgoingBoundary (p, .second)).support ⊆ st.interiorSupport :=
    fun _ hx => Or.inl (st.surface.outgoingBoundary_subset_interior (p, .second) hx)
  have hBdy_Zrod : Disjoint (T6₁.Φ '' (st.surface.outgoingBoundary (p, .second)).support) Z_rod := by
    rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ (⟨y, hyK | hyL, hyEq⟩ | hyC)
    · have hxy := T6₁.injective (hT6₁_base_sub_W (Or.inl hyK.1))
        (hst_W (st.nostrict (hBdy_sub_stInt hx))) hyEq
      exact hyK.2 (hxy ▸ hBdy_sub_stInt hx)
    · exact disjoint_left.mp (P1.collar_L_shrunk₁ k dec i₁) (Or.inr ⟨y, hyL, hyEq⟩)
        ⟨x, hst_sub_h1 (st.nostrict (hBdy_sub_stInt hx)), rfl⟩
    · exact disjoint_left.mp (P1.collar_L_shrunk₁ k dec i₁) (Or.inl hyC)
        ⟨x, hst_sub_h1 (st.nostrict (hBdy_sub_stInt hx)), rfl⟩
  have hD'_open_st : Disjoint (D'.disc.core '' {u : ClosedD2 | ‖u.1‖ < 1}) (T6₁.Φ '' st.support) := by
    rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨y, hy, hyEq⟩
    exact hD'_open_own u.1 hu (by rw [discCoreMap4D_eq_core, ← hyEq]; exact Or.inl ⟨y, Or.inl (hst_sub_T hy), rfl⟩)
  obtain ⟨b_rod, C_rod, d_t, r_in, R_t, θ, hdc_dt, hdt0, hdt_rin, hrin_lt1, h1Rt, hRt_Rc,
      hCrod_Ω, hCrod_gen, hCrod_bal, hCrod_col, hCrod_reg, hCrod_det, hθ_cd, hθ_trig,
      hCrod_Zrod, hCrod_caps, hCrod_outSt, hCrod_in_out, hCrod_finSt, hCrod_goodSt⟩ :=
    p1bStep3_rodrigues_splice_on_stage6 P.orient st p T6₁.openW T6₁.smooth T6₁.injective T6₁.regular hst_W
      D' ha₁0 ha₁₄ ha₄1 h1R₃ hεbl hGen' hBal' hG_cd hG_core hG_out hG_bij
      hΩ_o hΩ_obs hD'_Ω hZrod_cl hD'_open_Zrod hBdy_Zrod hD'_open_st h h_sm hh hgen
      hUcol_o hVcol_o hd_c0 hd_c1 hR_c1 hε_c0 hAnn_U hΨ_cd hΨ_bij hΨ_maps hΦinv_cd hΦ_left hΦ_right hGerm_tw
  have hrin_pos : 0 < r_in := hdt0.trans hdt_rin
  have hRaw_inj : InjOn (fun u : Euc2 => Ψ_tw (euc2ProdToEuc4 (u, 0))) {u : Euc2 | d_t < ‖u‖ ∧ ‖u‖ < R_t} := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have h1 : euc2ProdToEuc4 (u₁, 0) ∈ U_col :=
      hAnn_U ⟨by simpa using hdc_dt.trans_lt hu₁.1, by simpa using hu₁.2.trans_le hRt_Rc, by simpa using hε_c0⟩
    have h2 : euc2ProdToEuc4 (u₂, 0) ∈ U_col :=
      hAnn_U ⟨by simpa using hdc_dt.trans_lt hu₂.1, by simpa using hu₂.2.trans_le hRt_Rc, by simpa using hε_c0⟩
    have hq := (hΦ_left _ h1).symm.trans ((congrArg Φ_inv hEq).trans (hΦ_left _ h2))
    simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun q => (euc4ToEuc2Prod q).1) hq
  -- Helper: `C_rod` on `{r_in ≤ ‖u‖ < 1}` avoids ALL of `T6₁.baseCarrier`!
  have hCrod_outer_disj_base : ∀ u : Euc2, r_in ≤ ‖u‖ → ‖u‖ < 1 → discCoreMap4D C_rod.disc u ∉ T6₁.baseCarrier := by
    intro u hu1 hu2 hmem
    let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu2.le⟩
    rw [discCoreMap4D_eq_core C_rod.disc uD] at hmem
    rcases hmem with ⟨y, hyT | hyL, hyEq⟩ | hyC
    · by_cases hySt : y ∈ st.interiorSupport
      · rcases hySt with hyS | hyCap
        · exact disjoint_left.mp hCrod_outSt ⟨uD, ⟨hu1, hu2⟩, rfl⟩ ⟨y, sub1BC05A_surf_int_sub_image st.surface hyS, hyEq⟩
        · rcases mem_iUnion₂.mp hyCap with ⟨q, hq, hyq⟩
          exact disjoint_left.mp (hCrod_caps q hq) ⟨uD, hu2, rfl⟩ ⟨y, hyq, hyEq⟩
      · exact disjoint_left.mp hCrod_Zrod ⟨uD, hu2, rfl⟩ (Or.inl ⟨y, Or.inl ⟨hyT, hySt⟩, hyEq⟩)
    · exact disjoint_left.mp hCrod_Zrod ⟨uD, hu2, rfl⟩ (Or.inl ⟨y, Or.inr hyL, hyEq⟩)
    · exact disjoint_left.mp hCrod_Zrod ⟨uD, hu2, rfl⟩ (Or.inr hyC)
  -- Helper: `C_rod.disc.core w` for `‖w‖ = 1` lies in `T6₁.Φ '' g_tw.support`!
  have hCrod_bdy_mem : ∀ w : ClosedD2, ‖w.1‖ = 1 →
      ∃ y ∈ g_tw.support, C_rod.disc.core w = T6₁.Φ y := by
    intro w hw1
    let z : complexTwoSpace := (complexToEuc2CLE_A8.symm w.1, 0)
    have hz_att : z ∈ attachingCircle := attachingCircle_iff.mpr
      ⟨by rw [complexToEuc2CLE_A8_symm_norm]; exact hw1, rfl⟩
    have hz_eq : complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (w.1, 0)) = z := by
      apply Prod.ext <;> simp [z, complexTwoToEuc4CLE_A8]
    have hgtw_sub_T1 : g_tw.support ⊆ T6₁.tower.support := by
      dsimp only [g_tw]; rw [ht'_bdy]; exact (hBdy_sub_stInt.trans st.nostrict).trans hst_sub_T
    refine ⟨g_tw.chart z, ⟨z, hz_att, rfl⟩, ?_⟩
    rw [← discCoreMap4D_eq_core]; change C_rod.disc.extMap (euc2ProdToEuc4 (w.1, 0)) = _
    rw [hCrod_col w.1 (by linarith) (by linarith)]
    change T6_tw.Φ (g_tw.chart (complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (w.1, 0)))) = _
    rw [hz_eq]; exact hEqΦ (Or.inl (hgtw_sub_T1 ⟨z, hz_att, rfl⟩))
  -- Step 2: Pick `r_in' ∈ [r_in, 1)` so `A_out' := C_rod.disc.core '' {w | r_in' ≤ ‖w.1‖}` avoids `S.closedCarrier`!
  let S : P1BStep3Stage2DualSphere T6₁ dec i₁ := P1.S_clean k i₁
  have hS_disj_other_base : Disjoint S.closedCarrier (T6₁.baseCarrier \ T6₁.Φ '' (dec.r₂ i₁).surface.image) := by
    rw [disjoint_left]; intro y hyS ⟨hyB, hyNR⟩
    rcases hyS with ((hΔ | hM) | hV) | hF
    · exact disjoint_left.mp S.Δ_clV_disj_base (Or.inl hΔ) hyB
    · rcases hM with ⟨q, rfl⟩
      obtain ⟨u, _, huEq⟩ := S.M_base_loc q hyB
      rw [← huEq, (S.z_props u).2] at hyNR
      exact hyNR (mem_image_of_mem _ (mem_image_of_mem _
        ((S.z_props u).1.2 |> sub1BC05A_rem34_sub_chart (dec.r₂ i₁).surface.sites |>
          ((dec.r₂ i₁).surface.sites.planeInclusion_mem_surface_iff).mpr <|
          mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (S.z_props u).1.1).le)))
    · exact disjoint_left.mp S.Δ_clV_disj_base (Or.inr hV) hyB
    · exact disjoint_left.mp S.F_disj_other_base hF ⟨hyB, hyNR⟩
  have hgtw_disj_r2 : Disjoint g_tw.support (dec.r₂ i₁).surface.image := by
    dsimp only [g_tw]; rw [ht'_bdy, disjoint_left]; intro x hx hxR
    have hx_i : x ∈ st.interiorSupport := hBdy_sub_stInt hx
    have hx_i2 : x ∈ (dec.h₂ i₁ i₂).interiorSupport := by
      have hst_i : st.interiorSupport = (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport := by
        rw [hst_eq]; exact sub1BC05A_stage6_int_eq_h5_int dec T6₁.admissible i₁ i₂ i₃ i₄ i₅
      exact ((hst_i ▸ (dec.eq₅ i₁ i₂ i₃ i₄ ▸ sub1BC05A_child_interior_sub ha₅ i₅)).trans
        (dec.eq₄ i₁ i₂ i₃ ▸ sub1BC05A_child_interior_sub ha₄ i₄)).trans
        (dec.eq₃ i₁ i₂ ▸ sub1BC05A_child_interior_sub ha₃ i₃) hx_i
    exact disjoint_left.mp (ha₂.interior_disjoint i₂) hx_i2 (hr2_surf_eq ▸ hxR)
  have hCrod_S1_disj_S : Disjoint (discCoreMap4D C_rod.disc '' Metric.sphere (0 : Euc2) 1) S.closedCarrier := by
    rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hyS
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    obtain ⟨y, hyG, hyEq⟩ := hCrod_bdy_mem ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩ hu1
    rw [discCoreMap4D_eq_core C_rod.disc ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, hyEq] at hyS
    have hyG_sub : g_tw.support ⊆ T6₁.tower.support := by
      dsimp only [g_tw]; rw [ht'_bdy]; exact (hBdy_sub_stInt.trans st.nostrict).trans hst_sub_T
    refine disjoint_left.mp hS_disj_other_base hyS ⟨Or.inl ⟨y, Or.inl (hyG_sub hyG), rfl⟩, ?_⟩
    rintro ⟨z, hzR, hzEq⟩
    have hzy := T6₁.injective (hT6₁_base_sub_W (Or.inl (hh1_sub_T i₁ (hr2_sub_h1 (hr2_surf_eq ▸ hzR)))))
      (hT6₁_base_sub_W (Or.inl (hyG_sub hyG))) hzEq
    exact disjoint_left.mp hgtw_disj_r2 (hzy ▸ hyG) hzR
  have hCrod_core_cont : Continuous (discCoreMap4D C_rod.disc) :=
    C_rod.disc.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))
  obtain ⟨δ_S, hδS_pos, hδS_sub⟩ :=
    (isCompact_sphere (0 : Euc2) 1).exists_thickening_subset_open
      (S.isCompact_closedCarrier.isClosed.isOpen_compl.preimage hCrod_core_cont)
      (fun u hu => disjoint_left.mp hCrod_S1_disj_S ⟨u, hu, rfl⟩)
  let r_in' : ℝ := max r_in (1 - min (δ_S / 2) ((1 - r_in) / 2))
  have hrin_le_rin' : r_in ≤ r_in' := le_max_left _ _
  have hrin'_lt1 : r_in' < 1 := max_lt hrin_lt1 (by linarith [lt_min (half_pos hδS_pos) (half_pos (sub_pos.mpr hrin_lt1))])
  have hdt_rin' : d_t < r_in' := hdt_rin.trans_le hrin_le_rin'
  have hrin'_pos : 0 < r_in' := hdt0.trans hdt_rin'
  let A_out' : Set M := C_rod.disc.core '' {w : ClosedD2 | r_in' ≤ ‖w.1‖}
  have hAout'_cpt : IsCompact A_out' :=
    (isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)).isCompact.image C_rod.disc.core.continuous
  have hAout'_disj_S : Disjoint A_out' S.closedCarrier := by
    rw [disjoint_left]; rintro _ ⟨w, hw, rfl⟩ hyS
    have hw_ne : w.1 ≠ 0 := norm_pos_iff.mp (hrin'_pos.trans_le hw)
    have hnorm_unit : ‖‖w.1‖⁻¹ • w.1‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    have hdist_w : dist w.1 (‖w.1‖⁻¹ • w.1) < δ_S := by
      rw [dist_eq_norm]
      have hsub : w.1 - ‖w.1‖⁻¹ • w.1 = (1 - ‖w.1‖⁻¹) • w.1 := by rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs]
      have hw_le1 : ‖w.1‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
      have hpos_w : 0 < ‖w.1‖ := hrin'_pos.trans_le hw
      have h1 : |1 - ‖w.1‖⁻¹| * ‖w.1‖ = 1 - ‖w.1‖ := by
        rw [abs_of_nonpos (sub_nonpos.mpr ((one_le_inv₀ hpos_w).mpr hw_le1))]
        field_simp [hpos_w.ne']; ring
      rw [h1]
      have hge : 1 - min (δ_S / 2) ((1 - r_in) / 2) ≤ ‖w.1‖ := (le_max_right _ _).trans hw
      have hmin : min (δ_S / 2) ((1 - r_in) / 2) ≤ δ_S / 2 := min_le_left _ _
      linarith
    exact hδS_sub (Metric.mem_thickening_iff.mpr ⟨‖w.1‖⁻¹ • w.1, mem_sphere_zero_iff_norm.mpr hnorm_unit, hdist_w⟩)
      (by rwa [discCoreMap4D_eq_core C_rod.disc w])
  have hCrod_in_out' : Disjoint (C_rod.disc.core '' {u : ClosedD2 | ‖u.1‖ < r_in'}) A_out' := by
    rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvEq⟩
    by_cases hu0 : ‖u.1‖ < r_in
    · exact disjoint_left.mp hCrod_in_out ⟨u, hu0, rfl⟩ ⟨v, hrin_le_rin'.trans hv, hvEq⟩
    · have hu_ge : r_in ≤ ‖u.1‖ := not_lt.mp hu0
      have hu_col : C_rod.disc.core u = Ψ_tw (euc2ProdToEuc4 (u.1, 0)) := by
        rw [← discCoreMap4D_eq_core]; exact hCrod_col u.1 (hdt_rin.trans_le hu_ge) ((mem_closedBall_zero_iff.mp u.2).trans_lt h1Rt)
      have hv_col : C_rod.disc.core v = Ψ_tw (euc2ProdToEuc4 (v.1, 0)) := by
        rw [← discCoreMap4D_eq_core]; exact hCrod_col v.1 (hdt_rin'.trans_le hv) ((mem_closedBall_zero_iff.mp v.2).trans_lt h1Rt)
      have huv := hRaw_inj ⟨hdt_rin.trans_le hu_ge, (mem_closedBall_zero_iff.mp u.2).trans_lt h1Rt⟩
        ⟨hdt_rin'.trans_le hv, (mem_closedBall_zero_iff.mp v.2).trans_lt h1Rt⟩ (hu_col.symm.trans (hvEq.symm.trans hv_col))
      linarith [show ‖u.1‖ = ‖v.1‖ from congrArg norm huv]
  -- Step 3: Restrict `C_rod` to `C_in` at `r_in'` avoiding `A_out'` on `OpenD2` and `S.closedCarrier ∪ T6₁.baseCarrier` on `b_in`!
  let K_bdy_avoid : Set M := S.closedCarrier ∪ T6₁.baseCarrier
  have hKbdy_cl : IsClosed K_bdy_avoid := S.isCompact_closedCarrier.isClosed.union T6₁.isCompact_baseCarrier.isClosed
  have hSr_disj_Kbdy : Disjoint (discCoreMap4D C_rod.disc '' Metric.sphere (0 : Euc2) r_in') K_bdy_avoid := by
    rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ (hyS | hyB)
    · have hu1 : ‖u‖ = r_in' := mem_sphere_zero_iff_norm.mp hu
      have huD : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (hu1.le.trans hrin'_lt1.le)
      exact disjoint_left.mp hAout'_disj_S ⟨⟨u, huD⟩, hu1.ge, (discCoreMap4D_eq_core C_rod.disc ⟨u, huD⟩).symm⟩ hyS
    · have hu1 : ‖u‖ = r_in' := mem_sphere_zero_iff_norm.mp hu
      exact hCrod_outer_disj_base u (hrin_le_rin'.trans hu1.ge) (hu1.trans_lt hrin'_lt1) hyB
  obtain ⟨b_in, C_in, ρ_t, hρt0, hρt1, hCin_ext, hCin_sub_rod, hCin_open_disj_Aout', hb_in_disj_Kbdy⟩ :=
    sub1BC05A_restrict_smoothCap_inner_avoid C_rod hdt0 hdt_rin' hrin'_lt1 h1Rt hCrod_col hRaw_inj
      hCrod_in_out' hKbdy_cl hSr_disj_Kbdy
  have hCin_core_eq (u : Euc2) : discCoreMap4D C_in.disc u = discCoreMap4D C_rod.disc (r_in' • u) := by
    change C_in.disc.extMap (euc2ProdToEuc4 (u, 0)) = C_rod.disc.extMap (euc2ProdToEuc4 (r_in' • u, 0))
    rw [hCin_ext]; simp [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hCin_core_lt1 (u : ClosedD2) : ‖r_in' • u.1‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hrin'_pos.le]; nlinarith [mem_closedBall_zero_iff.mp u.2]
  have hCin_core_pt (u : ClosedD2) :
      C_in.disc.core u = C_rod.disc.core ⟨r_in' • u.1, mem_closedBall_zero_iff.mpr (hCin_core_lt1 u).le⟩ := by
    rw [← discCoreMap4D_eq_core, hCin_core_eq, discCoreMap4D_eq_core]
  -- Transfer `P1BStep2GenericCap` and `discSelfInterSignSum = 0` from `C_rod` to `C_in`!
  have hCin_gen : P1BStep2GenericCap P.orient C_in := by
    have hdp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C_in.disc u = discCoreMap4D C_in.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1 := by
      intro u hu v hv hne hEq
      rw [hCin_core_eq, hCin_core_eq] at hEq
      have hne' : r_in' • u ≠ r_in' • v := fun h => hne (smul_right_injective Euc2 hrin'_pos.ne' h)
      have hle_u : ‖r_in' • u‖ ≤ r_in' := by rw [norm_smul, Real.norm_of_nonneg hrin'_pos.le]; nlinarith [mem_closedBall_zero_iff.mp hu]
      have hle_v : ‖r_in' • v‖ ≤ r_in' := by rw [norm_smul, Real.norm_of_nonneg hrin'_pos.le]; nlinarith [mem_closedBall_zero_iff.mp hv]
      have hEqC : C_rod.disc.core ⟨r_in' • u, mem_closedBall_zero_iff.mpr (hle_u.trans hrin'_lt1.le)⟩ =
          C_rod.disc.core ⟨r_in' • v, mem_closedBall_zero_iff.mpr (hle_v.trans hrin'_lt1.le)⟩ := by
        rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq
      by_contra hnot
      have hnorm : ‖r_in' • u‖ = r_in' ∨ ‖r_in' • v‖ = r_in' := by
        by_cases hu1 : ‖u‖ < 1
        · have hv1 : ‖v‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hv) (not_lt.mp fun h => hnot ⟨hu1, h⟩)
          exact Or.inr (by rw [norm_smul, Real.norm_of_nonneg hrin'_pos.le, hv1, mul_one])
        · have hu1' : ‖u‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hu) (not_lt.mp hu1)
          exact Or.inl (by rw [norm_smul, Real.norm_of_nonneg hrin'_pos.le, hu1', mul_one])
      rcases hnorm with hru | hrv
      · by_cases hlt : ‖r_in' • v‖ < r_in'
        · exact disjoint_left.mp hCrod_in_out' ⟨_, hlt, rfl⟩ ⟨_, hru.ge, hEqC.symm⟩
        · have hrv' : ‖r_in' • v‖ = r_in' := le_antisymm hle_v (not_lt.mp hlt)
          exact hne' (hRaw_inj ⟨hru.symm ▸ hdt_rin', hru.symm ▸ (hrin'_lt1.trans h1Rt)⟩
            ⟨hrv'.symm ▸ hdt_rin', hrv'.symm ▸ (hrin'_lt1.trans h1Rt)⟩
            ((hCrod_col _ (hru.symm ▸ hdt_rin') (hru.symm ▸ (hrin'_lt1.trans h1Rt))).symm.trans
              (hEq.trans (hCrod_col _ (hrv'.symm ▸ hdt_rin') (hrv'.symm ▸ (hrin'_lt1.trans h1Rt))))))
      · by_cases hlt : ‖r_in' • u‖ < r_in'
        · exact disjoint_left.mp hCrod_in_out' ⟨_, hlt, rfl⟩ ⟨_, hrv.ge, hEqC⟩
        · have hru' : ‖r_in' • u‖ = r_in' := le_antisymm hle_u (not_lt.mp hlt)
          exact hne' (hRaw_inj ⟨hru'.symm ▸ hdt_rin', hru'.symm ▸ (hrin'_lt1.trans h1Rt)⟩
            ⟨hrv.symm ▸ hdt_rin', hrv.symm ▸ (hrin'_lt1.trans h1Rt)⟩
            ((hCrod_col _ (hru'.symm ▸ hdt_rin') (hru'.symm ▸ (hrin'_lt1.trans h1Rt))).symm.trans
              (hEq.trans (hCrod_col _ (hrv.symm ▸ hdt_rin') (hrv.symm ▸ (hrin'_lt1.trans h1Rt))))))
    have htr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C_in.disc u = discCoreMap4D C_in.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C_in.disc) (discCoreMap4D C_in.disc) u v := by
      intro u hu v hv hne hEq
      have hEq' : discCoreMap4D C_rod.disc (r_in' • u) = discCoreMap4D C_rod.disc (r_in' • v) := by
        simpa only [hCin_core_eq] using hEq
      have htrR := hCrod_gen.transverse (r_in' • u) (mem_closedBall_zero_iff.mpr (hCin_core_lt1 ⟨u, hu⟩).le)
        (r_in' • v) (mem_closedBall_zero_iff.mpr (hCin_core_lt1 ⟨v, hv⟩).le)
        (fun h => hne (smul_right_injective Euc2 hrin'_pos.ne' h)) hEq'
      have hcdR : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C_rod.disc) :=
        C_rod.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
      let e := chartAt Euc4 (discCoreMap4D C_rod.disc (r_in' • u))
      have hfu : DifferentiableAt ℝ (e ∘ discCoreMap4D C_rod.disc) (r_in' • u) :=
        (contMDiffAt_iff_contDiffAt.mp ((contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds
          (mem_chart_source Euc4 _))).comp _ hcdR.contMDiffAt)).differentiableAt (by simp)
      have hfv : DifferentiableAt ℝ (e ∘ discCoreMap4D C_rod.disc) (r_in' • v) :=
        (contMDiffAt_iff_contDiffAt.mp ((contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds
          (hEq' ▸ mem_chart_source Euc4 _))).comp _ hcdR.contMDiffAt)).differentiableAt (by simp)
      have hfun : discCoreMap4D C_in.disc = fun w => discCoreMap4D C_rod.disc (r_in' • w) := funext hCin_core_eq
      rw [hfun]; intro hE2
      have hch1 := (hfu.hasFDerivAt.comp u (r_in' • ContinuousLinearMap.id ℝ Euc2).hasFDerivAt).fderiv
      have hch2 := (hfv.hasFDerivAt.comp v (r_in' • ContinuousLinearMap.id ℝ Euc2).hasFDerivAt).fderiv
      have hsurj : Function.Surjective (r_in' • ContinuousLinearMap.id ℝ Euc2).toLinearMap :=
        fun y => ⟨r_in'⁻¹ • y, by simp [smul_smul, inv_mul_cancel₀ hrin'_pos.ne']⟩
      dsimp only [IsManifoldTransverseAt] at htrR ⊢
      rw [show fderiv ℝ (e ∘ fun w => discCoreMap4D C_rod.disc (r_in' • w)) u = _ from hch1,
          show fderiv ℝ (e ∘ fun w => discCoreMap4D C_rod.disc (r_in' • w)) v = _ from hch2]
      change LinearMap.range ((fderiv ℝ (e ∘ discCoreMap4D C_rod.disc) (r_in' • u)).toLinearMap.comp
          (r_in' • ContinuousLinearMap.id ℝ Euc2).toLinearMap) ⊔
        LinearMap.range ((fderiv ℝ (e ∘ discCoreMap4D C_rod.disc) (r_in' • v)).toLinearMap.comp
          (r_in' • ContinuousLinearMap.id ℝ Euc2).toLinearMap) = ⊤
      rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj),
          LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)]
      exact htrR hE2
    have hnt : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w_p ∈ ClosedD2,
        discCoreMap4D C_in.disc u = discCoreMap4D C_in.disc v →
        discCoreMap4D C_in.disc u = discCoreMap4D C_in.disc w_p → u = v ∨ u = w_p ∨ v = w_p := by
      intro u hu v hv w_p hw h12 h13
      rw [hCin_core_eq, hCin_core_eq] at h12 h13
      rcases hCrod_gen.no_triple (r_in' • u) (mem_closedBall_zero_iff.mpr (hCin_core_lt1 ⟨u, hu⟩).le)
          (r_in' • v) (mem_closedBall_zero_iff.mpr (hCin_core_lt1 ⟨v, hv⟩).le)
          (r_in' • w_p) (mem_closedBall_zero_iff.mpr (hCin_core_lt1 ⟨w_p, hw⟩).le) h12 h13 with h | h | h
      · exact Or.inl (smul_right_injective Euc2 hrin'_pos.ne' h)
      · exact Or.inr (Or.inl (smul_right_injective Euc2 hrin'_pos.ne' h))
      · exact Or.inr (Or.inr (smul_right_injective Euc2 hrin'_pos.ne' h))
    have hfin : {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ C_in.disc.core q.1 = C_in.disc.core q.2}.Finite := by
      let mapP : ClosedD2 × ClosedD2 → ClosedD2 × ClosedD2 := fun q =>
        (⟨r_in' • q.1.1, mem_closedBall_zero_iff.mpr (hCin_core_lt1 q.1).le⟩,
         ⟨r_in' • q.2.1, mem_closedBall_zero_iff.mpr (hCin_core_lt1 q.2).le⟩)
      have hmap_inj : Injective mapP := fun a b hEq => Prod.ext
        (Subtype.ext (smul_right_injective Euc2 hrin'_pos.ne' (congrArg (fun p : ClosedD2 × ClosedD2 => p.1.1) hEq)))
        (Subtype.ext (smul_right_injective Euc2 hrin'_pos.ne' (congrArg (fun p : ClosedD2 × ClosedD2 => p.2.1) hEq)))
      refine (hCrod_gen.dp_fin.preimage hmap_inj.injOn).subset fun q ⟨hne, hEq⟩ => ⟨?_, ?_⟩
      · intro h; exact hne (Subtype.ext (smul_right_injective Euc2 hrin'_pos.ne' (congrArg Subtype.val h)))
      · simpa only [mapP, hCin_core_pt] using hEq
    exact ⟨hdp_open, htr, hnt, hfin⟩
  have hCin_bal : discSelfInterSignSum P.orient C_in.disc = 0 := by
    have hEq_bal : discSelfInterSignSum P.orient C_in.disc = discSelfInterSignSum P.orient C_rod.disc := by
      obtain ⟨_, C_gl0, _, _, _, _, hL, hR, _, _, _, _, hsi_gl⟩ :=
        p1bStep2_glue_inner_smoothCap P.orient C_rod hdt0 hdt_rin' hrin'_lt1 h1Rt hρt0 hρt1
          hCrod_col hCrod_reg hRaw_inj C_in C_in hCin_ext EventuallyEq.rfl
          (fun u hu hmem => by
            rw [hCin_core_pt] at hmem
            have hlt : ‖r_in' • u.1‖ < r_in' := by rw [norm_smul, Real.norm_of_nonneg hrin'_pos.le]; nlinarith
            exact disjoint_left.mp hCrod_in_out' ⟨_, hlt, rfl⟩ hmem) hCin_gen
      have hCore_gl : ∀ u ∈ ClosedD2, discCoreMap4D C_gl0.disc u = discCoreMap4D C_rod.disc u := fun u _ => by
        change C_gl0.disc.extMap (euc2ProdToEuc4 (u, 0)) = C_rod.disc.extMap (euc2ProdToEuc4 (u, 0))
        by_cases hle : ‖u‖ ≤ r_in'
        · rw [hL u hle, hCin_ext]; simp [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hrin'_pos.ne']
        · exact hR u (le_of_not_ge hle)
      exact hsi_gl.symm.trans (l4Disk_preserve_dp_invariants_of_eqCore P.orient C_rod C_gl0 hCore_gl
        hCrod_gen.dp_open hCrod_gen.transverse hCrod_gen.no_triple).2.2.2
    exact hEq_bal.trans hCrod_bal
  -- Step 4: Build admissible single-branch `(-)`-side Stage-2 subtower `T_sub` and verify all push-down hypotheses!
  let h_sub : (dec.r₂ i₁).Outlet → Tower := fun b₂ =>
    if b₂ = i₂ then dec.h₂ i₁ i₂ else Tower.terminal ((dec.r₂ i₁).outletCircle b₂)
  let T_sub : Tower := Tower.attach (dec.r₂ i₁) h_sub
  have hTsub_adm : T_sub.Admissible := by
    refine Tower.Admissible.make (fun b₂ => ?_) (fun b₂ => ?_) (fun b₂ => ?_) (fun a b hab => ?_)
    · dsimp only [h_sub]; split_ifs with h2
      · exact ha₂.sub i₂
      · exact Tower.admissible_leaf
    · dsimp only [h_sub]; split_ifs with h2
      · subst h2; exact ha₂.entry b₂
      · exact SameBoundaryGerm.rfl
    · dsimp only [h_sub]; split_ifs with h2
      · exact ha₂.interior_disjoint i₂
      · exact disjoint_empty_left _
    · dsimp only [h_sub]; split_ifs with ha hb
      · exact (hab (ha.trans hb.symm)).elim
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_left _
  have hTsub_supp_eq : T_sub.support = (dec.r₂ i₁).support ∪ (dec.h₂ i₁ i₂).support := by
    rw [Tower.support]; apply subset_antisymm
    · refine union_subset subset_union_left (iUnion_subset fun b₂ => ?_)
      dsimp only [h_sub]; split_ifs with h2
      · exact subset_union_right
      · exact (((dec.r₂ i₁).tips b₂).trans (dec.r₂ i₁).nostrict).trans subset_union_left
    · refine union_subset subset_union_left ?_
      have h1 : (h_sub i₂).support = (dec.h₂ i₁ i₂).support := by simp [h_sub]
      rw [← h1]; exact (subset_iUnion (fun b₂ => (h_sub b₂).support) i₂).trans subset_union_right
  have hTsub_sub_h1 : T_sub.support ⊆ (dec.h₁ i₁).support :=
    hTsub_supp_eq.symm ▸ union_subset hr2_sub_h1 (hh2_sub_h1 i₂)
  have hTsub_W : T_sub.support ⊆ T6₁.W :=
    hTsub_sub_h1.trans ((hh1_sub_T i₁).trans (subset_union_left.trans T6₁.base_sub))
  -- Verify `T6₁.Φ '' T_sub.support ⊆ Ω_star` (in particular disjoint from ALL `G7_pos l s` guard sets!):
  have hTsub_sub_Ω : T6₁.Φ '' T_sub.support ⊆ Ω_star := by
    rintro _ ⟨x, hxSub, rfl⟩
    have hxT : x ∈ T6₁.tower.support := hh1_sub_T i₁ (hTsub_sub_h1 hxSub)
    have hxU : T6₁.Φ x ∈ H5.U k := p1bStep3_t6_chart_sub_U T6₁ ⟨x, Or.inl hxT, rfl⟩
    refine ⟨p1bStep3_mixedChain_mono (Nat.zero_le 12) (by omega) (p1bStep3_mixedChain_of_mem_H5U T6₁ hxU), ?_⟩
    rintro ((hK | hF) | hG)
    · exact H5.U_sub_ext k hxU hK
    · rcases mem_iUnion.mp hF with ⟨l, hl⟩
      dsimp only [A_for] at hl; split_ifs at hl with hlk
      · exact hl
      · exact disjoint_left.mp (p1bStep3_t6_baseCarrier_pairwise_disjoint P1.T6₁ (Ne.symm hlk))
          (Or.inl ⟨x, Or.inl hxT, rfl⟩) hl
    · rcases mem_iUnion.mp hG with ⟨⟨l, s⟩, hgs⟩
      by_cases hlk : l = k
      · subst hlk
        have hx_base : T6₁.Φ x ∈ T6₁.baseCarrier := Or.inl ⟨x, Or.inl hxT, rfl⟩
        have hx_bdy : T6₁.Φ x ∈ range (P1.G7_pos l s).b.map := by
          by_contra hnb
          exact disjoint_left.mp (P1.G7_pos_open_own l s)
            ⟨p1bStep3_height2Grope_guardSet_subset_carrier _ _ hgs, hnb⟩ hx_base
        have hx_term : T6₁.Φ x ∈ T6₁.Φ '' (T6₁.tower.terminalBoundary s.1).support := by
          rw [← p1bStep3_height2Grope_guardSet_inter_bdy_eq (P1.G7_pos l s) (r_L l s)]
          exact ⟨hgs, hx_bdy⟩
        obtain ⟨y, hyTerm, hyEq⟩ := hx_term
        have hxy := T6₁.injective (hT6₁_base_sub_W (Or.inl (T6₁.tower.outlet_subset s.1 hyTerm)))
          (hT6₁_base_sub_W (Or.inl hxT)) hyEq
        rw [← hxy] at hxSub
        -- Terminal `s` has `isPlusTerminal s.1 = true`, so `dec.isPlus2 sig.1.2.1 = true ≠ false = dec.isPlus2 i₂`!
        let sig := dec.terminalToSigma s.1
        have hsig_pos : dec.isPlus5 sig.1 = true := s.2
        have hy_st6 : y ∈ (dec.stage6 sig.1).interiorSupport := by
          have hs_eq : s.1 = dec.terminalToSigma.symm sig := (dec.terminalToSigma.symm_apply_apply s.1).symm
          have h1 : (T6₁.tower.terminalBoundary s.1).support = ((dec.stage6 sig.1).outletCircle sig.2).support := by
            rw [hs_eq, dec.terminalBoundary_symm sig.1 sig.2]
            have ha₆' : (Tower.attach (dec.stage6 sig.1) (dec.h₆ sig.1.1 sig.1.2.1 sig.1.2.2.1 sig.1.2.2.2.1 sig.1.2.2.2.2)).Admissible := by
              rcases sig.1 with ⟨b₁, b₂, b₃, b₄, b₅⟩
              exact dec.eq₆ b₁ b₂ b₃ b₄ b₅ ▸ (dec.eq₅ b₁ b₂ b₃ b₄ ▸ (dec.eq₄ b₁ b₂ b₃ ▸
                (dec.eq₃ b₁ b₂ ▸ (dec.eq₂ b₁ ▸ ha₁.sub b₁).sub b₂).sub b₃).sub b₄).sub b₅
            exact (ha₆'.entry sig.2).framedCircle_image_eq
          exact (dec.stage6 sig.1).tips sig.2 (h1 ▸ hyTerm)
        rcases hsig_eq : sig.1 with ⟨b₁, b₂, b₃, b₄, b₅⟩
        have hb₂_pos : dec.isPlus2 b₂ = true := by rw [← hsig_eq]; exact hsig_pos
        have ha₂' : (Tower.attach (dec.r₂ b₁) (dec.h₂ b₁)).Admissible := dec.eq₂ b₁ ▸ ha₁.sub b₁
        have ha₃' : (Tower.attach (dec.r₃ b₁ b₂) (dec.h₃ b₁ b₂)).Admissible := dec.eq₃ b₁ b₂ ▸ ha₂'.sub b₂
        have ha₄' : (Tower.attach (dec.r₄ b₁ b₂ b₃) (dec.h₄ b₁ b₂ b₃)).Admissible := dec.eq₄ b₁ b₂ b₃ ▸ ha₃'.sub b₃
        have ha₅' : (Tower.attach (dec.r₅ b₁ b₂ b₃ b₄) (dec.h₅ b₁ b₂ b₃ b₄)).Admissible := dec.eq₅ b₁ b₂ b₃ b₄ ▸ ha₄'.sub b₄
        have ha₆' : (Tower.attach (dec.r₆ b₁ b₂ b₃ b₄ b₅) (dec.h₆ b₁ b₂ b₃ b₄ b₅)).Admissible := dec.eq₆ b₁ b₂ b₃ b₄ b₅ ▸ ha₅'.sub b₅
        have hy_h2_int : y ∈ (dec.h₂ b₁ b₂).interiorSupport := by
          have hy_r6 : y ∈ (dec.r₆ b₁ b₂ b₃ b₄ b₅).interiorSupport := by dsimp [SixLevelTowerDecomp.stage6] at hy_st6; rwa [hsig_eq] at hy_st6
          have hst_i' : (dec.r₆ b₁ b₂ b₃ b₄ b₅).interiorSupport = (dec.h₅ b₁ b₂ b₃ b₄ b₅).interiorSupport :=
            sub1BC05A_stage6_int_eq_h5_int dec T6₁.admissible b₁ b₂ b₃ b₄ b₅
          exact ((hst_i' ▸ (dec.eq₅ b₁ b₂ b₃ b₄ ▸ sub1BC05A_child_interior_sub ha₅' b₅)).trans
            (dec.eq₄ b₁ b₂ b₃ ▸ sub1BC05A_child_interior_sub ha₄' b₄)).trans
            (dec.eq₃ b₁ b₂ ▸ sub1BC05A_child_interior_sub ha₃' b₃) hy_r6
        by_cases hb₁ : b₁ = i₁
        · subst hb₁
          have hb₂_ne : b₂ ≠ i₂ := fun h => by rw [h, hisPlus2_false] at hb₂_pos; cases hb₂_pos
          rw [hTsub_supp_eq] at hxSub
          rcases hxSub with hyR | hyH
          · exact disjoint_left.mp (ha₂.interior_disjoint b₂) hy_h2_int hyR
          · exact disjoint_left.mp (ha₂.sibling_interior_disjoint hb₂_ne) hy_h2_int hyH
        · have hy_h1_int : y ∈ (dec.h₁ b₁).interiorSupport :=
            (dec.eq₂ b₁ ▸ sub1BC05A_child_interior_sub ha₂' b₂) hy_h2_int
          exact disjoint_left.mp (ha₁.sibling_interior_disjoint hb₁) hy_h1_int (hTsub_sub_h1 hxSub)
      · exact disjoint_left.mp (P1.G7_pos_foreign_base l s k hlk)
          (p1bStep3_height2Grope_guardSet_subset_carrier _ _ hgs) (Or.inl ⟨x, Or.inl hxT, rfl⟩)
  -- Build `O_bdy` with `closure O_bdy` disjoint from `K_bdy_avoid = S.closedCarrier ∪ T6₁.baseCarrier`!
  obtain ⟨ε_ob, hεob_pos, hεob_sub⟩ :=
    (isCompact_range b_in.isEmbedding.continuous).exists_thickening_subset_open hKbdy_cl.isOpen_compl
      (disjoint_left.mp hb_in_disj_Kbdy)
  let O_bdy : Set M := Metric.thickening (ε_ob / 2) (range b_in.map)
  have hObdy_o : IsOpen O_bdy := Metric.isOpen_thickening
  have hObdy_sub : range b_in.map ⊆ O_bdy := Metric.self_subset_thickening (half_pos hεob_pos) _
  have hObdy_cl_disj : Disjoint (closure O_bdy) K_bdy_avoid := by
    rw [disjoint_left]; intro y hyCl hyK
    have hyTh : y ∈ Metric.thickening ε_ob (range b_in.map) :=
      (Metric.closure_thickening_subset_cthickening _ _).trans
        (Metric.cthickening_subset_thickening' (half_lt_self hεob_pos) _) hyCl
    exact hεob_sub hyTh hyK
  -- Build `K_rest_T2` (all of `T6₁.tower` outside `T_sub`) and `K_rest_base_sub`:
  let K_rest_T2 : Set complexTwoSpace :=
    dec.r₁.support ∪ (⋃ b₁ : {b₁ : dec.r₁.Outlet // b₁ ≠ i₁}, (dec.h₁ b₁.1).support) ∪
      (⋃ b₂ : {b₂ : (dec.r₂ i₁).Outlet // b₂ ≠ i₂}, (dec.h₂ i₁ b₂.1).support)
  have hKrestT2_cpt : IsCompact K_rest_T2 :=
    (dec.r₁.compact_support.union (isCompact_iUnion fun b₁ => (dec.h₁ b₁.1).compact_support)).union
      (isCompact_iUnion fun b₂ => (dec.h₂ i₁ b₂.1).compact_support)
  have hKrestT2_sub_T : K_rest_T2 ⊆ T6₁.tower.support :=
    union_subset (union_subset (fun y hy => by rw [dec.eq₁]; exact Tower.stage _ hy) (iUnion_subset fun b₁ => hh1_sub_T b₁.1))
      (iUnion_subset fun b₂ => (hh2_sub_h1 b₂.1).trans (hh1_sub_T i₁))
  have hKrestT2_sub_KrestT : K_rest_T2 ⊆ K_rest_T := by
    intro x hx
    refine ⟨hKrestT2_sub_T hx, fun hxSt => ?_⟩
    have hst_i : st.interiorSupport = (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport := by
      rw [hst_eq]; exact sub1BC05A_stage6_int_eq_h5_int dec T6₁.admissible i₁ i₂ i₃ i₄ i₅
    have hst_i2 : st.interiorSupport ⊆ (dec.h₂ i₁ i₂).interiorSupport :=
      ((hst_i ▸ (dec.eq₅ i₁ i₂ i₃ i₄ ▸ sub1BC05A_child_interior_sub ha₅ i₅)).trans
        (dec.eq₄ i₁ i₂ i₃ ▸ sub1BC05A_child_interior_sub ha₄ i₄)).trans
        (dec.eq₃ i₁ i₂ ▸ sub1BC05A_child_interior_sub ha₃ i₃)
    have hst_i1 : st.interiorSupport ⊆ (dec.h₁ i₁).interiorSupport :=
      hst_i2.trans (dec.eq₂ i₁ ▸ sub1BC05A_child_interior_sub ha₂ i₂)
    rcases hx with (h1 | hs1) | hs2
    · exact disjoint_left.mp (ha₁.interior_disjoint i₁) (hst_i1 hxSt) h1
    · rcases mem_iUnion.mp hs1 with ⟨⟨b₁, hb₁⟩, hm⟩
      exact disjoint_left.mp (ha₁.sibling_interior_disjoint hb₁.symm) (hst_i1 hxSt) hm
    · rcases mem_iUnion.mp hs2 with ⟨⟨b₂, hb₂⟩, hm⟩
      exact disjoint_left.mp (ha₂.sibling_interior_disjoint hb₂.symm) (hst_i2 hxSt) hm
  let K_rest_base_sub : Set M := T6₁.Φ '' (K_rest_T2 ∪ T6₁.L) ∪ range T6₁.collar.collarMap
  have hKrestBase_cpt : IsCompact K_rest_base_sub :=
    ((hKrestT2_cpt.union T6₁.compactL).image_of_continuousOn
      (T6₁.smooth.continuousOn.mono ((union_subset_union_left _ hKrestT2_sub_T).trans T6₁.base_sub))).union
      (isCompact_range T6₁.collar.isEmbedding.continuous)
  have hKrestBase_sub_Zrod : K_rest_base_sub ⊆ Z_rod :=
    union_subset_union_left _ (image_mono (union_subset_union_left _ hKrestT2_sub_KrestT))
  -- Verify `Z_ext := O_bdy ∪ OG.obstacleWExt ∪ K_rest_base_sub ∪ A_out'` has closure disjoint from `T6₁.Φ '' p1bStep2_towerActiveAboveRoot T_sub`!
  let Z_ext : Set M := O_bdy ∪ OG.obstacleWExt ∪ K_rest_base_sub ∪ A_out'
  have hAct_sub_h1_int : p1bStep2_towerActiveAboveRoot T_sub ⊆ (dec.h₁ i₁).interiorSupport := by
    have h1 := sub1BC05A_activeAboveRoot_sub_interior hTsub_adm
    intro x hx
    have hxT := h1 hx
    rw [Tower.interiorSupport, hTsub_supp_eq] at hxT
    refine ⟨hTsub_sub_h1 (hTsub_supp_eq.symm ▸ hxT.1), ?_⟩
    exact dec.eq₂ i₁ ▸ hxT.2
  have hAct_sub_Tsub : p1bStep2_towerActiveAboveRoot T_sub ⊆ T_sub.support :=
    (sub1BC05A_activeAboveRoot_sub_interior hTsub_adm).trans T_sub.nostrict
  have hZext_disj_act : Disjoint (closure Z_ext) (T6₁.Φ '' p1bStep2_towerActiveAboveRoot T_sub) := by
    have hcl_eq : closure Z_ext = closure O_bdy ∪ OG.obstacleWExt ∪ K_rest_base_sub ∪ A_out' := by
      simp only [Z_ext, closure_union, OG.isClosed_obstacleWExt.closure_eq, hKrestBase_cpt.isClosed.closure_eq,
        hAout'_cpt.isClosed.closure_eq]
    rw [hcl_eq, disjoint_left]
    rintro y (((hO | hObs) | hKr) | hAo) ⟨x, hxAct, rfl⟩
    · exact disjoint_left.mp hObdy_cl_disj hO (Or.inr (Or.inl ⟨x, Or.inl (hh1_sub_T i₁ (hTsub_sub_h1 (hAct_sub_Tsub hxAct))), rfl⟩))
    · exact H5.U_sub_ext k (p1bStep3_t6_chart_sub_U T6₁ ⟨x, Or.inl (hh1_sub_T i₁ (hTsub_sub_h1 (hAct_sub_Tsub hxAct))), rfl⟩) hObs
    · rcases hKr with ⟨z, hzK | hzL, hzEq⟩ | hzC
      · have hzx := T6₁.injective (hT6₁_base_sub_W (Or.inl (hKrestT2_sub_T hzK))) (hT6₁_W := hTsub_W (hAct_sub_Tsub hxAct)) hzEq
        rw [← hzx] at hxAct
        rcases hzK with (h1 | hs1) | hs2
        · exact disjoint_left.mp (ha₁.interior_disjoint i₁) (hAct_sub_h1_int hxAct) h1
        · rcases mem_iUnion.mp hs1 with ⟨⟨b₁, hb₁⟩, hm⟩
          exact disjoint_left.mp (ha₁.sibling_interior_disjoint hb₁.symm) (hAct_sub_h1_int hxAct) hm
        · rcases mem_iUnion.mp hs2 with ⟨⟨b₂, hb₂⟩, hm⟩
          rw [p1bStep2_towerActiveAboveRoot] at hxAct
          rcases hxAct with hxCh | hxCap
          · rcases mem_iUnion.mp hxCh with ⟨c₂, hc₂⟩
            dsimp only [h_sub] at hc₂
            by_cases hc : c₂ = i₂
            · subst hc; rw [if_pos rfl] at hc₂
              rcases hc₂ with hc_top | hc_rec
              · cases hdec3 : dec.h₂ i₁ c₂ with
                | terminal _ => rw [hdec3] at hc_top; exact hc_top
                | attach r_3 h_3 =>
                  rw [hdec3] at hc_top
                  rcases hc_top with ⟨u, hu, rfl⟩ | hseam
                  · have h1 : r_3.surface.parametrization u ∈ (dec.h₂ i₁ c₂).interiorSupport := by
                      rw [hdec3]; exact Tower.stageInterior_subset h_3 (Or.inl ((r_3.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hu.1)))
                    exact disjoint_left.mp (ha₂.sibling_interior_disjoint hb₂.symm) h1 hm
                  · rw [mem_singleton_iff] at hseam
                    have hout : z ∈ ((dec.r₂ i₁).outletCircle c₂).support := by
                      rw [hseam, ((dec.r₂ i₁).outletCircle c₂).image_eq_range_circle]
                      exact ⟨p1bStep2_unitI, by rw [TowerStage.outletCircle, (dec.r₂ i₁).surface.circle_outgoingBoundary c₂.1]; rfl⟩
                    have hct : z ∈ (dec.h₂ i₁ b₂).attachingBoundary.support :=
                      (ha₂.contact b₂) ▸ ⟨((dec.r₂ i₁).tips c₂ hout |> (dec.r₂ i₁).nostrict), hm⟩
                    rw [(ha₂.entry b₂).framedCircle_image_eq] at hct
                    exact disjoint_left.mp ((dec.r₂ i₁).surface.disjoint_outgoingBoundary (fun h => hb₂ (Subtype.ext h))) hct hout
              · exact disjoint_left.mp (ha₂.sibling_interior_disjoint hb₂.symm)
                  (sub1BC05A_activeAboveRoot_sub_interior (ha₂.sub c₂) hc_rec) hm
            · rw [if_neg hc] at hc₂
              rcases hc₂ with h1 | h2 <;> exact h1.elim
          · simp at hxCap
      · exact disjoint_left.mp (P1.collar_L_shrunk₁ k dec i₁) (Or.inr ⟨z, hzL, hzEq⟩)
          ⟨x, hTsub_sub_h1 (hAct_sub_Tsub hxAct), rfl⟩
      · exact disjoint_left.mp (P1.collar_L_shrunk₁ k dec i₁) (Or.inl hzC)
          ⟨x, hTsub_sub_h1 (hAct_sub_Tsub hxAct), rfl⟩
    · rcases hAo with ⟨w, hw, hwEq⟩
      by_cases hwlt : ‖w.1‖ < 1
      · exact hCrod_outer_disj_base w.1 (hrin_le_rin'.trans hw) hwlt
          (by rw [discCoreMap4D_eq_core C_rod.disc w, hwEq]; exact Or.inl ⟨x, Or.inl (hh1_sub_T i₁ (hTsub_sub_h1 (hAct_sub_Tsub hxAct))), rfl⟩)
      · obtain ⟨y, hyG, hyEq⟩ := hCrod_bdy_mem w (le_antisymm (mem_closedBall_zero_iff.mp w.2) (le_of_not_gt hwlt))
        have hgtw_sub_T1 : g_tw.support ⊆ T6₁.tower.support := by
          dsimp only [g_tw]; rw [ht'_bdy]; exact (hBdy_sub_stInt.trans st.nostrict).trans hst_sub_T
        have hyx := T6₁.injective (hT6₁_base_sub_W (Or.inl (hgtw_sub_T1 hyG))) (hTsub_W (hAct_sub_Tsub hxAct))
          (hyEq.symm.trans hwEq)
        -- Realize `g_tw` as a terminal boundary of `T_sub` to apply `p1bStep2_terminalBoundary_disj_activeAboveRoot`!
        let o_st : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet := hst_eq ▸ o
        let t_sub6 : (dec.h₅ i₁ i₂ i₃ i₄ i₅).Terminal :=
          Equiv.cast (congrArg Tower.Terminal (dec.eq₆ i₁ i₂ i₃ i₄ i₅)).symm
            ⟨o_st, Equiv.cast (congrArg Tower.Terminal (dec.leaf₆ i₁ i₂ i₃ i₄ i₅ o_st)).symm PUnit.unit⟩
        let t_sub5 : (dec.h₄ i₁ i₂ i₃ i₄).Terminal :=
          Equiv.cast (congrArg Tower.Terminal (dec.eq₅ i₁ i₂ i₃ i₄)).symm ⟨i₅, t_sub6⟩
        let t_sub4 : (dec.h₃ i₁ i₂ i₃).Terminal :=
          Equiv.cast (congrArg Tower.Terminal (dec.eq₄ i₁ i₂ i₃)).symm ⟨i₄, t_sub5⟩
        let t_sub3 : (dec.h₂ i₁ i₂).Terminal :=
          Equiv.cast (congrArg Tower.Terminal (dec.eq₃ i₁ i₂)).symm ⟨i₃, t_sub4⟩
        let t_sub : T_sub.Terminal :=
          ⟨i₂, Equiv.cast (congrArg Tower.Terminal (show h_sub i₂ = dec.h₂ i₁ i₂ by simp [h_sub])).symm t_sub3⟩
        have ht_sub_supp : (T_sub.terminalBoundary t_sub).support = g_tw.support := by
          have hcast_b : ∀ {T₁ T₂ : Tower} (e : T₁ = T₂) (u : T₂.Terminal),
              T₁.terminalBoundary (Equiv.cast (congrArg Tower.Terminal e).symm u) = T₂.terminalBoundary u := by
            rintro _ _ rfl _; rfl
          change (h_sub i₂).terminalBoundary _ |> FramedCircle.support = g_tw.support
          rw [hcast_b (show h_sub i₂ = dec.h₂ i₁ i₂ by simp [h_sub]) t_sub3,
            hcast_b (dec.eq₃ i₁ i₂) ⟨i₃, t_sub4⟩,
            hcast_b (dec.eq₄ i₁ i₂ i₃) ⟨i₄, t_sub5⟩,
            hcast_b (dec.eq₅ i₁ i₂ i₃ i₄) ⟨i₅, t_sub6⟩,
            hcast_b (dec.eq₆ i₁ i₂ i₃ i₄ i₅) ⟨o_st, _⟩]
          change ((dec.h₆ i₁ i₂ i₃ i₄ i₅ o_st).terminalBoundary _).support = g_tw.support
          rw [hcast_b (dec.leaf₆ i₁ i₂ i₃ i₄ i₅ o_st) PUnit.unit]
          change (dec.h₆ i₁ i₂ i₃ i₄ i₅ o_st).attachingBoundary.support = g_tw.support
          rw [(ha₆.entry o_st).framedCircle_image_eq]
          have ho_eq : ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o_st).support = (st.outletCircle o).support := by
            generalize hst_eq = heq; cases heq; rfl
          rw [ho_eq, p1bStep3_stage6_outletCircle_eq_outgoing dec j.1 o]
          dsimp only [g_tw]; rw [ht'_bdy]
        exact disjoint_left.mp (p1bStep2_terminalBoundary_disj_activeAboveRoot hTsub_adm t_sub)
          (ht_sub_supp.symm ▸ hyG) (hyx ▸ hxAct)
  -- Verify `P1BStep2GoodTowerHits P.orient C_in T_sub T6₁.Φ`!
  have hCin_disj_Zrod : Disjoint (range C_in.disc.core) Z_rod := by
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ hz
    rw [hCin_core_pt u] at hz
    exact disjoint_left.mp hCrod_Zrod ⟨_, hCin_core_lt1 u, rfl⟩ hz
  have hGood_st_in : P1BStep2GoodSurfaceHits P.orient C_in st.surface T6₁.Φ := by
    have hFin_in : {u : ClosedD2 | C_in.disc.core u ∈ T6₁.Φ '' st.surface.image}.Finite := by
      let mapR : ClosedD2 → ClosedD2 := fun u => ⟨r_in' • u.1, mem_closedBall_zero_iff.mpr (hCin_core_lt1 u).le⟩
      have hmap_inj : Injective mapR := fun a b hEq =>
        Subtype.ext (smul_right_injective Euc2 hrin'_pos.ne' (congrArg Subtype.val hEq))
      refine (hCrod_finSt.preimage hmap_inj.injOn).subset fun u hu => ?_
      rw [hCin_core_pt] at hu
      refine ⟨?_, hu⟩
      change ‖r_in' • u.1‖ < r_in
      by_contra hge
      exact disjoint_left.mp hCrod_outSt ⟨mapR u, ⟨not_lt.mp hge, hCin_core_lt1 u⟩, rfl⟩ hu
    refine ⟨hFin_in, fun u hu => ?_⟩
    rw [hCin_core_pt] at hu
    have hlt_rin : ‖r_in' • u.1‖ < r_in := by
      by_contra hge
      exact disjoint_left.mp hCrod_outSt ⟨⟨r_in' • u.1, mem_closedBall_zero_iff.mpr (hCin_core_lt1 u).le⟩,
        ⟨not_lt.mp hge, hCin_core_lt1 u⟩, rfl⟩ hu
    have hu_open : u.1 ∈ OpenD2 := by
      rw [mem_ball_zero_iff]
      have : r_in' * ‖u.1‖ < r_in := by simpa [norm_smul, Real.norm_of_nonneg hrin'_pos.le] using hlt_rin
      nlinarith [hrin_le_rin']
    obtain ⟨huniqR, x, hx_reg, hx_eq, hx_sign⟩ := hCrod_goodSt
      ⟨r_in' • u.1, mem_closedBall_zero_iff.mpr (hCin_core_lt1 u).le⟩ hlt_rin hu
    refine ⟨hu_open, fun v hv => ?_, x, hx_reg, hx_eq.trans (hCin_core_pt u).symm, ?_⟩
    · rw [hCin_core_pt v, hCin_core_pt u] at hv
      exact Subtype.ext (smul_right_injective Euc2 hrin'_pos.ne' (congrArg Subtype.val (huniqR _ hv)))
    · have hfun : discCoreMap4D C_in.disc = fun z : Euc2 => discCoreMap4D C_rod.disc (r_in' • z) :=
        funext hCin_core_eq
      rw [hfun, sub1BC05A_surfSign_scale_cap P.orient C_rod st.surface T6₁.Φ hrin'_pos u.1 x]
      have hsc2 := sub1BC05A_surfSign_scale_cap P.orient C_rod st.surface T6₁.Φ hrin_pos (r_in⁻¹ • (r_in' • u.1)) x
      rw [smul_smul, mul_inv_cancel₀ hrin_pos.ne', one_smul] at hsc2
      rw [← hsc2]; exact hx_sign
  have hGood_Tsub : P1BStep2GoodTowerHits P.orient C_in T_sub T6₁.Φ := by
    have hdisj_of_Krest {A : Set complexTwoSpace} (hA : A ⊆ K_rest_T) :
        Disjoint (range C_in.disc.core) (T6₁.Φ '' A) :=
      hCin_disj_Zrod.mono_right ((image_mono (hA.trans subset_union_left)).trans subset_union_left)
    have hKrest_all : ∀ {A : Set complexTwoSpace}, A ⊆ T6₁.tower.support → Disjoint st.interiorSupport A →
        A ⊆ K_rest_T := fun hsub hd _ hx => ⟨hsub hx, fun hs => disjoint_left.mp hd hs hx⟩
    have hst_i : st.interiorSupport = (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport := by
      rw [hst_eq]; exact sub1BC05A_stage6_int_eq_h5_int dec T6₁.admissible i₁ i₂ i₃ i₄ i₅
    have hst_i4 : st.interiorSupport ⊆ (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport := hst_i ▸ (dec.eq₅ i₁ i₂ i₃ i₄ ▸ sub1BC05A_child_interior_sub ha₅ i₅)
    have hst_i3 : st.interiorSupport ⊆ (dec.h₃ i₁ i₂ i₃).interiorSupport := hst_i4.trans (dec.eq₄ i₁ i₂ i₃ ▸ sub1BC05A_child_interior_sub ha₄ i₄)
    have hst_i2 : st.interiorSupport ⊆ (dec.h₂ i₁ i₂).interiorSupport := hst_i3.trans (dec.eq₃ i₁ i₂ ▸ sub1BC05A_child_interior_sub ha₃ i₃)
    have hGood_h5 : P1BStep2GoodTowerHits P.orient C_in (dec.h₅ i₁ i₂ i₃ i₄ i₅) T6₁.Φ := by
      rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅]
      refine ⟨hst_eq ▸ hGood_st_in, fun _ q hq => sub1BC05A_goodSurfaceHits_of_disjoint P.orient C_in _ T6₁.Φ ?_,
        fun o' => ?_⟩
      · rw [disjoint_left]; rintro _ ⟨u, rfl⟩ hmem
        rw [hCin_core_pt u] at hmem
        exact disjoint_left.mp (hCrod_caps q (hst_eq ▸ hq)) ⟨_, hCin_core_lt1 u, rfl⟩ (hst_eq ▸ hmem)
      · rw [dec.leaf₆ i₁ i₂ i₃ i₄ i₅ o']
        change Disjoint (range C_in.disc.core) (T6₁.Φ '' (dec.h₆ i₁ i₂ i₃ i₄ i₅ o').attachingBoundary.support)
        rw [(ha₆.entry o').framedCircle_image_eq, disjoint_left]
        rintro _ ⟨u, rfl⟩ ⟨y, hyO, hyEq⟩
        have hyS : y ∈ (dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.image :=
          sub1BC05A_surf_int_sub_image (dec.r₆ i₁ i₂ i₃ i₄ i₅).surface
            ((dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.outgoingBoundary_subset_interior o'.1 hyO)
        obtain ⟨_, _, x, hx_reg, hx_eq, _⟩ := (hst_eq ▸ hGood_st_in).2 u ⟨y, hyS, hyEq⟩
        rw [((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o').image_eq_range_circle] at hyO
        obtain ⟨v, hv⟩ := hyO
        have hxy := T6₁.injective (hst_W (hst_eq ▸ (dec.r₆ i₁ i₂ i₃ i₄ i₅).body (mem_image_of_mem _ hx_reg.1.1)))
          (hst_W (hst_eq ▸ (dec.r₆ i₁ i₂ i₃ i₄ i₅).body hyS)) (hx_eq.trans hyEq.symm)
        have hv_eq : (dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.parametrization
            ((dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.sites.generatingCircle o'.1.1.1 o'.1.2 v) = y := by
          rw [← hv, TowerStage.outletCircle, (dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.circle_outgoingBoundary o'.1]; rfl
        have hux := (dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.embeddingOn_parametrization.injOn hx_reg.1.1
          ((dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.sites.axisCircles_subset_interior
            ((dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.sites.generatingCircle_axisCircles o'.1.1.2 o'.1.2 v)).1
          (hxy.trans hv_eq.symm)
        exact hx_reg.2 (hux ▸ (dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.sites.generatingCircle_axisCircles o'.1.1.2 o'.1.2 v)
    have hGood_h4 : P1BStep2GoodTowerHits P.orient C_in (dec.h₄ i₁ i₂ i₃ i₄) T6₁.Φ := by
      rw [dec.eq₅ i₁ i₂ i₃ i₄]
      refine ⟨sub1BC05A_goodSurfaceHits_of_disjoint P.orient C_in _ T6₁.Φ
          (hdisj_of_Krest (hKrest_all (((dec.r₅ i₁ i₂ i₃ i₄).body.trans (dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.stage _)).trans
            ((dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset _ i₄).trans ((dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ i₃).trans
            ((hh2_sub_h1 i₂).trans (hh1_sub_T i₁))))) ((ha₅.interior_disjoint i₅).mono (hst_i.subset) (dec.r₅ i₁ i₂ i₃ i₄).body))),
        fun h => by cases h, fun b₅ => ?_⟩
      by_cases h5 : b₅ = i₅
      · subst h5; exact hGood_h5
      · exact sub1BC05A_goodTowerHits_of_disjoint P.orient C_in _ T6₁.Φ
          (hdisj_of_Krest (hKrest_all ((dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.child_subset _ b₅).trans
            ((dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset _ i₄).trans ((dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ i₃).trans
            ((hh2_sub_h1 i₂).trans (hh1_sub_T i₁))))) ((ha₅.sibling_interior_disjoint (Ne.symm h5)).mono_left hst_i.subset)))
    have hGood_h3 : P1BStep2GoodTowerHits P.orient C_in (dec.h₃ i₁ i₂ i₃) T6₁.Φ := by
      rw [dec.eq₄ i₁ i₂ i₃]
      refine ⟨sub1BC05A_goodSurfaceHits_of_disjoint P.orient C_in _ T6₁.Φ
          (hdisj_of_Krest (hKrest_all (((dec.r₄ i₁ i₂ i₃).body.trans (dec.eq₄ i₁ i₂ i₃ ▸ Tower.stage _)).trans
            ((dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ i₃).trans ((hh2_sub_h1 i₂).trans (hh1_sub_T i₁))))
            ((ha₄.interior_disjoint i₄).mono hst_i4 (dec.r₄ i₁ i₂ i₃).body))),
        fun h => by cases h, fun b₄ => ?_⟩
      by_cases h4 : b₄ = i₄
      · subst h4; exact hGood_h4
      · exact sub1BC05A_goodTowerHits_of_disjoint P.orient C_in _ T6₁.Φ
          (hdisj_of_Krest (hKrest_all ((dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset _ b₄).trans
            ((dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ i₃).trans ((hh2_sub_h1 i₂).trans (hh1_sub_T i₁))))
            ((ha₄.sibling_interior_disjoint (Ne.symm h4)).mono_left hst_i4)))
    have hGood_h2 : P1BStep2GoodTowerHits P.orient C_in (dec.h₂ i₁ i₂) T6₁.Φ := by
      rw [dec.eq₃ i₁ i₂]
      refine ⟨sub1BC05A_goodSurfaceHits_of_disjoint P.orient C_in _ T6₁.Φ
          (hdisj_of_Krest (hKrest_all (((dec.r₃ i₁ i₂).body.trans (dec.eq₃ i₁ i₂ ▸ Tower.stage _)).trans
            ((hh2_sub_h1 i₂).trans (hh1_sub_T i₁))) ((ha₃.interior_disjoint i₃).mono hst_i3 (dec.r₃ i₁ i₂).body))),
        fun h => by cases h, fun b₃ => ?_⟩
      by_cases h3 : b₃ = i₃
      · subst h3; exact hGood_h3
      · exact sub1BC05A_goodTowerHits_of_disjoint P.orient C_in _ T6₁.Φ
          (hdisj_of_Krest (hKrest_all ((dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ b₃).trans
            ((hh2_sub_h1 i₂).trans (hh1_sub_T i₁))) ((ha₃.sibling_interior_disjoint (Ne.symm h3)).mono_left hst_i3)))
    refine ⟨sub1BC05A_goodSurfaceHits_of_disjoint P.orient C_in _ T6₁.Φ
        (hdisj_of_Krest (hKrest_all (((dec.r₂ i₁).body.trans hr2_sub_h1).trans (hh1_sub_T i₁))
          ((ha₂.interior_disjoint i₂).mono hst_i2 (dec.r₂ i₁).body))),
      fun h => by cases h, fun b₂ => ?_⟩
    dsimp only [h_sub]; split_ifs with h2
    · exact hGood_h2
    · exact hdisj_of_Krest (hKrest_all ((((dec.r₂ i₁).tips b₂).trans (dec.r₂ i₁).nostrict).trans
        (hr2_sub_h1.trans (hh1_sub_T i₁))) ((ha₂.interior_disjoint i₂).mono hst_i2 (((dec.r₂ i₁).tips b₂).trans (dec.r₂ i₁).nostrict)))
  -- Run `p1bStep2_pushDown_tower_to_root` on `T_sub`!
  obtain ⟨Φ_pd, C_in_pd, _, new_pairs, _, _, hΦpd_Ω, hΦpd_Z, _, hFr_pd, _, hCo_pd, _, hGen_pd, hsi_pd,
      hGerm_pd, hDisj_above_pd, hGood_r2_pd, hPairs_nd, _, hPairs_eq_raw, hPairs_opp_raw⟩ :=
    p1bStep2_pushDown_tower_to_root P.orient T6₁.openW T6₁.smooth T6₁.injective T6₁.regular T_sub
      (dec.r₂ i₁) h_sub rfl hTsub_adm hTsub_W C_in hΩ_o hTsub_sub_Ω hObdy_o hObdy_sub
      (subset_union_left.trans (subset_union_left.trans subset_union_left))
      (subset_union_right.trans (subset_union_left.trans subset_union_left))
      hZext_disj_act finite_empty (disjoint_empty_left _) hCin_gen hGood_Tsub
  -- Step 5: Paired `r₂`-clearing (`sub1BC05A_clear_r2_pairs_in_openRoom`) in `U_room := Ω_star \ A_out'`!
  let U_room : Set M := Ω_star \ A_out'
  have hUroom_o : IsOpen U_room := hΩ_o.sdiff hAout'_cpt.isClosed
  have hUroom_obs : Disjoint U_room OG.obstacleWExt := hΩ_obs.mono_left sdiff_subset
  have hCin_pd_open_U : C_in_pd.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} ⊆ U_room := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨_, ⟨q₀, rfl⟩, hq₀⟩ := hFr_pd ▸ mem_range_self q
    refine ⟨?_, ?_⟩
    · by_contra hnotΩ
      have hEq := Φ_pd.injective (hq₀.trans (hΦpd_Ω _ hnotΩ).symm)
      exact hnotΩ (hEq ▸ hCrod_Ω (hCin_sub_rod (mem_range_self q₀)))
    · intro hA
      have hEq := Φ_pd.injective (hq₀.trans (hΦpd_Z _ (Or.inr hA)).symm)
      by_cases hqo : (q₀.1 : Euc2) ∈ OpenD2
      · exact disjoint_left.mp hCin_open_disj_Aout' ⟨q₀, hqo, rfl⟩ (hEq ▸ hA)
      · have hq1 : ‖(q₀.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp q₀.1.2) (not_lt.mp fun h => hqo (mem_ball_zero_iff.mpr h))
        exact disjoint_left.mp C_in_pd.open_disj_bdy ⟨q, hq, rfl⟩
          (hEq ▸ ⟨⟨q₀, mem_sphere_zero_iff_norm.mpr hq1⟩, (C_in.disc.agrees_boundary _).symm⟩)
  have hS_U : S.closedCarrier ⊆ U_room := by
    intro y hyS
    refine ⟨⟨p1bStep3_mixedChain_mono (by omega) (by omega) (P1.S_clean_mixed k i₁ y hyS), ?_⟩,
      disjoint_left.mp hAout'_disj_S.symm hyS⟩
    rintro ((hObs | hFor) | hGrd)
    · rcases hyS with ((hΔ | hM) | hV) | hF
      · exact disjoint_left.mp S.Δ_obs hΔ hObs
      · exact H5.U_sub_ext k (T6₁.image_sub (S.M_clV_sub_W (Or.inl hM))) hObs
      · exact disjoint_left.mp S.V_seam_cl_obs hV hObs
      · exact H5.U_sub_ext k (T6₁.image_sub (S.F_range_sub hF)) hObs
    · rcases mem_iUnion.mp hFor with ⟨l, hl⟩
      dsimp only [A_for] at hl; split_ifs at hl with hlk
      · exact hl
      · exact disjoint_left.mp (P1.S_clean_foreign_base k i₁ l (Ne.symm hlk)) hyS hl
    · rcases mem_iUnion.mp hGrd with ⟨⟨l, s⟩, hgs⟩
      exact disjoint_left.mp (P1.S_clean_disj_G7_pos k i₁ l s) hyS
        (p1bStep3_height2Grope_guardSet_subset_carrier _ _ hgs)
  let K_keep : Set M := K_rest_base_sub ∪ T6₁.Φ '' (dec.h₂ i₁ i₂).support
  have hKkeep_cpt : IsCompact K_keep :=
    hKrestBase_cpt.union ((dec.h₂ i₁ i₂).compact_support.image_of_continuousOn
      (T6₁.smooth.continuousOn.mono (((hh2_sub_h1 i₂).trans (hh1_sub_T i₁)).trans (subset_union_left.trans T6₁.base_sub))))
  have hKkeep_sub_base : K_keep ⊆ T6₁.baseCarrier :=
    union_subset (hKrestBase_sub_Zrod.trans hZrod_sub_base)
      ((image_mono (((hh2_sub_h1 i₂).trans (hh1_sub_T i₁)).trans subset_union_left)).trans subset_union_left)
  let Z_prot : Set M := O_bdy ∪ U_roomᶜ ∪ K_keep
  let R₂_reg : Set M := T6₁.Φ '' ((dec.r₂ i₁).surface.parametrization '' (dec.r₂ i₁).surface.sites.regularInterior)
  have hKkeep_disj_R₂ : Disjoint K_keep R₂_reg := by
    rw [disjoint_left]; intro y hyK ⟨_, ⟨x, hxReg, rfl⟩, hyEq⟩
    have hxR2_int : (dec.r₂ i₁).surface.parametrization x ∈ (dec.r₂ i₁).interiorSupport :=
      Or.inl ((dec.r₂ i₁).surface.interiorImage_eq_image ▸ mem_image_of_mem _ hxReg.1)
    have hxH1_int : (dec.r₂ i₁).surface.parametrization x ∈ (dec.h₁ i₁).interiorSupport :=
      dec.eq₂ i₁ ▸ Tower.stageInterior_subset (dec.h₂ i₁) hxR2_int
    have hxR2_W : (dec.r₂ i₁).surface.parametrization x ∈ T6₁.W :=
      hT6₁_base_sub_W (Or.inl (hh1_sub_T i₁ (hr2_sub_h1 ((dec.r₂ i₁).nostrict hxR2_int))))
    have hdisj_h2 (b₂ : (dec.r₂ i₁).Outlet) (z : complexTwoSpace) (hz : z ∈ (dec.h₂ i₁ b₂).support)
        (hzEq : T6₁.Φ z = T6₁.Φ ((dec.r₂ i₁).surface.parametrization x)) : False := by
      have hzx := T6₁.injective (hT6₁_base_sub_W (Or.inl (hh1_sub_T i₁ (hh2_sub_h1 b₂ hz)))) hxR2_W hzEq
      have hct : (dec.r₂ i₁).surface.parametrization x ∈ (dec.h₂ i₁ b₂).attachingBoundary.support :=
        (ha₂.contact b₂) ▸ ⟨(dec.r₂ i₁).nostrict hxR2_int, hzx ▸ hz⟩
      rw [(ha₂.entry b₂).framedCircle_image_eq, ((dec.r₂ i₁).outletCircle b₂).image_eq_range_circle] at hct
      obtain ⟨v, hv⟩ := hct
      have hv_eq : (dec.r₂ i₁).surface.parametrization
          ((dec.r₂ i₁).surface.sites.generatingCircle b₂.1.1.1 b₂.1.2 v) = (dec.r₂ i₁).surface.parametrization x := by
        rw [← hv, TowerStage.outletCircle, (dec.r₂ i₁).surface.circle_outgoingBoundary b₂.1]; rfl
      have hux := (dec.r₂ i₁).surface.embeddingOn_parametrization.injOn
        ((dec.r₂ i₁).surface.sites.axisCircles_subset_interior
          ((dec.r₂ i₁).surface.sites.generatingCircle_axisCircles b₂.1.1.2 b₂.1.2 v)).1 hxReg.1.1 hv_eq
      exact hxReg.2 (hux ▸ (dec.r₂ i₁).surface.sites.generatingCircle_axisCircles b₂.1.1.2 b₂.1.2 v)
    rcases hyK with (⟨z, hzK | hzL, hzEq⟩ | hzC) | ⟨z, hzH2, hzEq⟩
    · have hzx := T6₁.injective (hT6₁_base_sub_W (Or.inl (hKrestT2_sub_T hzK))) hxR2_W (hzEq.trans hyEq.symm)
      rcases hzK with (h1 | hs1) | hs2
      · exact disjoint_left.mp (ha₁.interior_disjoint i₁) hxH1_int (hzx ▸ h1)
      · rcases mem_iUnion.mp hs1 with ⟨⟨b₁, hb₁⟩, hm⟩
        exact disjoint_left.mp (ha₁.sibling_interior_disjoint hb₁.symm) hxH1_int (hzx ▸ hm)
      · rcases mem_iUnion.mp hs2 with ⟨⟨b₂, _⟩, hm⟩
        exact hdisj_h2 b₂ z hm (hzEq.trans hyEq.symm)
    · exact disjoint_left.mp (P1.collar_L_shrunk₁ k dec i₁) (Or.inr ⟨z, hzL, hzEq⟩)
        (hyEq ▸ ⟨_, hr2_sub_h1 ((dec.r₂ i₁).nostrict hxR2_int), rfl⟩)
    · exact disjoint_left.mp (P1.collar_L_shrunk₁ k dec i₁) (Or.inl hzC)
        (hyEq ▸ ⟨_, hr2_sub_h1 ((dec.r₂ i₁).nostrict hxR2_int), rfl⟩)
    · exact hdisj_h2 i₂ z hzH2 (hzEq.trans hyEq.symm)
  have hZprot_disj_R₂ : Disjoint (closure Z_prot) R₂_reg := by
    have hcl : closure Z_prot = closure O_bdy ∪ U_roomᶜ ∪ K_keep := by
      simp only [Z_prot, closure_union, hUroom_o.isClosed_compl.closure_eq, hKkeep_cpt.isClosed.closure_eq]
    rw [hcl, disjoint_left]; rintro y ((hO | hU) | hK) hR2
    · obtain ⟨_, ⟨x, hxReg, rfl⟩, rfl⟩ := hR2
      exact disjoint_left.mp hObdy_cl_disj hO
        (Or.inr (Or.inl ⟨_, Or.inl (hh1_sub_T i₁ (hr2_sub_h1 ((dec.r₂ i₁).body (mem_image_of_mem _ hxReg.1.1)))), rfl⟩))
    · obtain ⟨_, ⟨x, hxReg, rfl⟩, rfl⟩ := hR2
      apply hU
      refine ⟨hTsub_sub_Ω ⟨_, hTsub_supp_eq.symm ▸ Or.inl ((dec.r₂ i₁).body (mem_image_of_mem _ hxReg.1.1)), rfl⟩, ?_⟩
      rintro ⟨w, hw, hwEq⟩
      by_cases hwlt : ‖w.1‖ < 1
      · exact hCrod_outer_disj_base w.1 (hrin_le_rin'.trans hw) hwlt
          (by rw [discCoreMap4D_eq_core C_rod.disc w, hwEq]
              exact Or.inl ⟨_, Or.inl (hh1_sub_T i₁ (hr2_sub_h1 ((dec.r₂ i₁).body (mem_image_of_mem _ hxReg.1.1)))), rfl⟩)
      · obtain ⟨z, hzG, hzEq⟩ := hCrod_bdy_mem w (le_antisymm (mem_closedBall_zero_iff.mp w.2) (le_of_not_gt hwlt))
        have hgtw_sub_T1 : g_tw.support ⊆ T6₁.tower.support := by
          dsimp only [g_tw]; rw [ht'_bdy]; exact (hBdy_sub_stInt.trans st.nostrict).trans hst_sub_T
        have hzx := T6₁.injective (hT6₁_base_sub_W (Or.inl (hgtw_sub_T1 hzG)))
          (hT6₁_base_sub_W (Or.inl (hh1_sub_T i₁ (hr2_sub_h1 ((dec.r₂ i₁).body (mem_image_of_mem _ hxReg.1.1))))))
          (hzEq.symm.trans hwEq)
        exact disjoint_left.mp hgtw_disj_r2 (hzx ▸ hzG) (mem_image_of_mem _ hxReg.1.1)
    · exact disjoint_left.mp hKkeep_disj_R₂ hK hR2
  have hCin_pd_disj_Kkeep : Disjoint (range C_in_pd.disc.core) K_keep := by
    rw [disjoint_union_right]; refine ⟨?_, ?_⟩
    · rw [hCo_pd, disjoint_left]; rintro _ ⟨y, hyC, rfl⟩ hyKr
      have hfix : Φ_pd y = y := hΦpd_Z y (Or.inl (Or.inr hyKr))
      exact disjoint_left.mp hCin_disj_Zrod hyC (hKrestBase_sub_Zrod (hfix ▸ hyKr))
    · refine hDisj_above_pd.mono_right (image_mono ?_)
      rw [p1bStep2_towerAboveRoot]
      have h1 : (h_sub i₂).support = (dec.h₂ i₁ i₂).support := by simp [h_sub]
      rw [← h1]; exact (subset_iUnion (fun b₂ => (h_sub b₂).support) i₂).trans subset_union_left
  have hS_disj_Kkeep : Disjoint (range S.Δ0.disc.framing ∪ range S.M0.disc.framing ∪ closure S.V_seam)
      (K_keep ∪ range b_in.map) := by
    rw [disjoint_left]; intro y hyS hyKb
    rcases hyKb with hyK | hyB
    · rcases hyS with (hΔ | hM) | hV
      · exact disjoint_left.mp S.Δ_clV_disj_base (Or.inl hΔ) (hKkeep_sub_base hyK)
      · rcases hM with ⟨q, rfl⟩
        obtain ⟨u, _, huEq⟩ := S.M_base_loc q (hKkeep_sub_base hyK)
        have hreg : S.F_patch.core u ∈ R₂_reg := by
          rw [(S.z_props u).2]
          exact mem_image_of_mem _ (mem_image_of_mem _ (sub1BC05A_plane_mem_regInt _ (S.z_props u).1.1 (S.z_props u).1.2))
        exact disjoint_left.mp hKkeep_disj_R₂ hyK (huEq ▸ hreg)
      · exact disjoint_left.mp S.Δ_clV_disj_base (Or.inr hV) (hKkeep_sub_base hyK)
    · exact disjoint_left.mp hb_in_disj_Kbdy hyB (Or.inl (Or.inl hyS))
  have hKkeep_disj_Fsub : Disjoint (K_keep ∪ range b_in.map)
      (R₂_reg ∪ (range S.F_patch.framing \ T6₁.Φ '' (dec.r₂ i₁).surface.image)) := by
    rw [disjoint_left]; rintro y (hyK | hyB) (hyR | ⟨hyF, hyNR⟩)
    · exact disjoint_left.mp hKkeep_disj_R₂ hyK hyR
    · exact disjoint_left.mp S.F_disj_other_base hyF ⟨hKkeep_sub_base hyK, hyNR⟩
    · obtain ⟨_, ⟨x, hxReg, rfl⟩, rfl⟩ := hyR
      exact disjoint_left.mp hb_in_disj_Kbdy hyB
        (Or.inr (Or.inl ⟨_, Or.inl (hh1_sub_T i₁ (hr2_sub_h1 ((dec.r₂ i₁).body (mem_image_of_mem _ hxReg.1.1)))), rfl⟩))
    · exact disjoint_left.mp hb_in_disj_Kbdy hyB (Or.inl (Or.inr hyF))
  have hCin_r2_empty : {u : ClosedD2 | C_in.disc.core u ∈ T6₁.Φ '' (dec.r₂ i₁).surface.image} = ∅ := by
    ext u; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hm; refine disjoint_left.mp hCin_disj_Zrod (mem_range_self u) ?_
    obtain ⟨y, hyR, hyEq⟩ := hm
    have hyNSt : y ∉ st.interiorSupport := fun hyS =>
      disjoint_left.mp (ha₂.interior_disjoint i₂)
        (by
          have hst_i : st.interiorSupport = (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport := by
            rw [hst_eq]; exact sub1BC05A_stage6_int_eq_h5_int dec T6₁.admissible i₁ i₂ i₃ i₄ i₅
          exact ((hst_i ▸ (dec.eq₅ i₁ i₂ i₃ i₄ ▸ sub1BC05A_child_interior_sub ha₅ i₅)).trans
            (dec.eq₄ i₁ i₂ i₃ ▸ sub1BC05A_child_interior_sub ha₄ i₄)).trans
            (dec.eq₃ i₁ i₂ ▸ sub1BC05A_child_interior_sub ha₃ i₃) hyS)
        (hr2_surf_eq ▸ hyR)
    exact Or.inl ⟨y, Or.inl ⟨hh1_sub_T i₁ (hr2_sub_h1 (hr2_surf_eq ▸ hyR)), hyNSt⟩, hyEq⟩
  have hPairs_eq : {u : ClosedD2 | C_in_pd.disc.core u ∈ T6₁.Φ '' (dec.r₂ i₁).surface.image} =
      {u : ClosedD2 | u ∈ new_pairs.flatMap fun p => [p.1, p.2]} := by
    rw [hPairs_eq_raw, hCin_r2_empty, empty_union]
  have hPairs_opp : ∀ q ∈ new_pairs, ∃ x₁ x₂ : (dec.r₂ i₁).surface.sites.ambientSurface,
      x₁ ∈ (dec.r₂ i₁).surface.sites.regularInterior ∧
      x₂ ∈ (dec.r₂ i₁).surface.sites.regularInterior ∧
      C_in_pd.disc.core q.1 = T6₁.Φ ((dec.r₂ i₁).surface.parametrization x₁) ∧
      C_in_pd.disc.core q.2 = T6₁.Φ ((dec.r₂ i₁).surface.parametrization x₂) ∧
      p1bStep2_surfaceOrientedSign4D P.orient (dec.r₂ i₁).surface T6₁.Φ (discCoreMap4D C_in_pd.disc) q.2.1 x₂ =
        - p1bStep2_surfaceOrientedSign4D P.orient (dec.r₂ i₁).surface T6₁.Φ (discCoreMap4D C_in_pd.disc) q.1.1 x₁ := by
    intro q hq
    obtain ⟨s₀, _, w₁, _, w₂, _, hx₁, hx₂, h1, h2, hopp⟩ := hPairs_opp_raw q hq
    exact ⟨_, _, hx₁, hx₂, h1, h2, hopp⟩
  obtain ⟨D_out, hDout_open_U, hDout_germ, hDout_gen, hDout_si, hDout_disj_r2, hDout_disj_Kkeep⟩ :=
    sub1BC05A_clear_r2_pairs_in_openRoom T6₁ dec i₁ S C_in_pd hGen_pd hGood_r2_pd
      new_pairs hPairs_nd hPairs_eq hPairs_opp
      hUroom_o hUroom_obs hCin_pd_open_U (subset_union_right.trans subset_union_left) hS_U
      hObdy_o hObdy_sub (subset_union_left.trans subset_union_left)
      (hUroom_obs.subset_compl_right.trans (subset_union_right.trans subset_union_left))
      hZprot_disj_R₂ hKkeep_cpt subset_union_right hCin_pd_disj_Kkeep
      (hb_in_disj_Kbdy.mono_right subset_union_left) hS_disj_Kkeep hKkeep_disj_Fsub
  have hDout_disj_base : Disjoint (range D_out.disc.core) T6₁.baseCarrier := by
    rw [disjoint_left]; rintro y hyD (⟨z, hzT | hzL, hzEq⟩ | hzC)
    · rw [dec.eq₁, Tower.support] at hzT
      rcases hzT with h1 | hx1
      · exact disjoint_left.mp hDout_disj_Kkeep hyD (Or.inl (Or.inl ⟨z, Or.inl (Or.inl (Or.inl h1)), hzEq⟩))
      · rcases mem_iUnion.mp hx1 with ⟨b₁, hb₁⟩
        by_cases h1 : b₁ = i₁
        · subst h1; rw [dec.eq₂ b₁, Tower.support] at hb₁
          rcases hb₁ with h2 | hx2
          · exact disjoint_left.mp hDout_disj_r2 hyD ⟨z, hr2_surf_eq ▸ h2, hzEq⟩
          · rcases mem_iUnion.mp hx2 with ⟨b₂, hb₂⟩
            by_cases h2 : b₂ = i₂
            · subst h2; exact disjoint_left.mp hDout_disj_Kkeep hyD (Or.inr ⟨z, hb₂, hzEq⟩)
            · exact disjoint_left.mp hDout_disj_Kkeep hyD (Or.inl (Or.inl ⟨z, Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨b₂, h2⟩, hb₂⟩)), hzEq⟩))
        · exact disjoint_left.mp hDout_disj_Kkeep hyD (Or.inl (Or.inl ⟨z, Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨b₁, h1⟩, hb₁⟩))), hzEq⟩))
    · exact disjoint_left.mp hDout_disj_Kkeep hyD (Or.inl (Or.inl ⟨z, Or.inr hzL, hzEq⟩))
    · exact disjoint_left.mp hDout_disj_Kkeep hyD (Or.inl (Or.inr hzC))
  have hDout_open_nAout' : ∀ u : ClosedD2, ‖u.1‖ < 1 → D_out.disc.core u ∉ A_out' := fun u hu =>
    (hDout_open_U ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hu, rfl⟩).2
  have hDout_core_Ω : range D_out.disc.core ⊆ Ω_star := by
    rintro _ ⟨u, rfl⟩
    by_cases hu : ‖u.1‖ < 1
    · exact (hDout_open_U ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hu, rfl⟩).1
    · have hu1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      have hb_mem : D_out.disc.core u ∈ range b_in.map :=
        ⟨⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩,
          (D_out.disc.agrees_boundary _).symm⟩
      rcases hb_mem with ⟨q, hq⟩
      rw [← hq, ← C_in.disc.agrees_boundary q]
      exact hCrod_Ω (hCin_sub_rod (mem_range_self q.1))
  -- Step 6: Glue `D_out` back into `C_rod` at `r_in'`, transfer angle lift `θ`, and build `SwarmLevel4OutletDisk`!
  obtain ⟨b_gl, C_gl, c_norm, hc_pos, _, hCore_gl_eq, hCore_L, hCore_R, hCol_gl, _, hExt_R, hCgl_gen, hCgl_si⟩ :=
    p1bStep2_glue_inner_smoothCap P.orient C_rod hdt0 hdt_rin' hrin'_lt1 h1Rt hρt0 hρt1
      hCrod_col hCrod_reg hRaw_inj C_in D_out hCin_ext (hDout_germ.trans hGerm_pd) hDout_open_nAout' hDout_gen
  have hCgl_bal : discSelfInterSignSum P.orient C_gl.disc = 0 := by
    rw [hCgl_si, hDout_si, hsi_pd, hCin_bal]
  have hCgl_core_Ω : range C_gl.disc.core ⊆ Ω_star := by
    rw [hCore_gl_eq]; refine union_subset hDout_core_Ω ?_
    rintro _ ⟨w, _, rfl⟩; exact hCrod_Ω ⟨(w, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  have hCgl_open_own : ∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D C_gl.disc u ∉ T6₁.baseCarrier := by
    intro u hu
    by_cases hur : ‖u‖ ≤ r_in'
    · change C_gl.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ T6₁.baseCarrier
      rw [hCore_L u hur]
      let u_in : ClosedD2 := ⟨r_in'⁻¹ • u, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrin'_pos.le), inv_mul_le_iff₀ hrin'_pos, mul_one]; exact hur)⟩
      change discCoreMap4D D_out.disc u_in.1 ∉ T6₁.baseCarrier
      rw [discCoreMap4D_eq_core]
      exact disjoint_left.mp hDout_disj_base (mem_range_self u_in)
    · change C_gl.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ T6₁.baseCarrier
      rw [hCore_R u (le_of_not_ge hur)]
      exact hCrod_outer_disj_base u (hrin_le_rin'.trans (le_of_not_ge hur)) hu
  -- Transfer `normalBlock4D_A8` scaling by `c_norm > 0` on `{r_in' < ‖u‖ < R_t}`!
  have hNB_scale (u : Euc2) (hlo : r_in' < ‖u‖) (hhi : ‖u‖ < R_t) :
      normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C_gl.disc.extMap) (euc2ProdToEuc4 (u, 0))) =
        c_norm • normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C_rod.disc.extMap) (euc2ProdToEuc4 (u, 0))) := by
    have huU : euc2ProdToEuc4 (u, 0) ∈ U_col :=
      hAnn_U ⟨by simpa using hdc_dt.trans_lt (hdt_rin'.trans hlo), by simpa using hhi.trans_le hRt_Rc, by simpa using hε_c0⟩
    have huV : C_rod.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_col := by
      rw [hCrod_col u (hdt_rin'.trans hlo) hhi]; exact hΨ_maps huU
    have hH_diff : DifferentiableAt ℝ (Φ_inv ∘ C_rod.disc.extMap) (euc2ProdToEuc4 (u, 0)) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((hΦinv_cd.contMDiffAt (hVcol_o.mem_nhds huV)).comp _ C_rod.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hO_nhds : {q : Euc4 | r_in' < ‖(euc4ToEuc2Prod q).1‖} ∈ 𝓝 (euc2ProdToEuc4 (u, 0)) :=
      (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).mem_nhds
        (by simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hlo)
    refine sub1BC05A_normalBlock_comp_ballDiffeo hH_diff (Filter.eventuallyEq_of_mem hO_nhds fun q hq => ?_)
    change Φ_inv (C_gl.disc.extMap q) = _
    conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod q]
    rw [hExt_R _ _ hq]; rfl
  have hTrig_scale (x a b : ℝ) :
      c_norm * x / Real.sqrt ((c_norm * a) ^ 2 + (c_norm * b) ^ 2) = x / Real.sqrt (a ^ 2 + b ^ 2) := by
    have hsq : (c_norm * a) ^ 2 + (c_norm * b) ^ 2 = c_norm ^ 2 * (a ^ 2 + b ^ 2) := by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg c_norm), Real.sqrt_sq hc_pos.le]
    exact mul_div_mul_left x (Real.sqrt (a ^ 2 + b ^ 2)) hc_pos.ne'
  -- Build literal `SwarmLevel4OutletDisk` on `T6_tw` via `l4Disk_outletDisk_of_balanced_angleLift`!
  obtain ⟨F, hF_core, _⟩ :=
    l4Disk_outletDisk_of_balanced_angleLift P.orient C_gl g_tw T6_tw.Φ (T6_tw.D_o t') (T6_tw.U_mod t')
      (T6_tw.D_diffeo t') (T6_tw.D_germ t') (T6_tw.model_open t') (T6_tw.model_disk t')
      hCgl_gen.dp_open hCgl_gen.transverse hCgl_gen.no_triple hCgl_bal
      hUcol_o hVcol_o hrin'_pos hrin'_lt1 h1Rt hε_c0
      (fun _ hq => hAnn_U ⟨hdc_dt.trans_lt (hdt_rin'.trans hq.1), hq.2.1.trans_le hRt_Rc, hq.2.2⟩)
      hΨ_cd hΨ_bij hΨ_maps hΦinv_cd hΦ_left hΦ_right hCol_gl θ
      (fun u hlo hhi => by
        rw [hNB_scale u hlo hhi]; change 0 < LinearMap.det (c_norm • (normalBlock4D_A8 _).toLinearMap)
        rw [LinearMap.det_smul]; exact mul_pos (pow_pos hc_pos _) (hCrod_det u (hdt_rin'.trans hlo) hhi))
      (hθ_cd.mono fun _ hu => ⟨hdt_rin'.trans hu.1, hu.2⟩)
      (fun u hlo hhi => by
        dsimp only; rw [hNB_scale u hlo hhi]
        simp only [smul_apply, PiLp.smul_apply, smul_eq_mul]; rw [hTrig_scale]
        exact (hθ_trig u (hdt_rin'.trans hlo) hhi).1)
      (fun u hlo hhi => by
        dsimp only; rw [hNB_scale u hlo hhi]
        simp only [smul_apply, PiLp.smul_apply, smul_eq_mul]; rw [hTrig_scale]
        exact (hθ_trig u (hdt_rin'.trans hlo) hhi).2)
      hΩ_o hΩ_obs hCgl_core_Ω
  have hF_core_pt (u : ClosedD2) : F.disc.disc.core u = C_gl.disc.core u := by
    rw [← discCoreMap4D_eq_core, hF_core u.1 u.2, discCoreMap4D_eq_core]
  have hF_range : range F.disc.disc.core = range C_gl.disc.core := by
    ext x; simp only [mem_range, hF_core_pt]
  refine ⟨F, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hCgl_gen.dp_fin.subset fun q ⟨hne, hEq⟩ => ⟨hne, ?_⟩
    rwa [← hF_core_pt q.1, ← hF_core_pt q.2]
  · intro u hu
    rw [hBase_eq]
    have hcm : F.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) = discCoreMap4D C_gl.disc u :=
      hF_core u (mem_closedBall_zero_iff.mpr hu.le)
    rw [hcm]; exact hCgl_open_own u hu
  · intro l hlk
    rw [hF_range, disjoint_left]; intro x hx hxFor
    exact (hCgl_core_Ω hx).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, by simp [A_for, hlk, hxFor]⟩)))
  · rw [hF_range]; exact hΩ_obs.mono_left hCgl_core_Ω
  · intro l s
    rw [hF_range, disjoint_left]; intro x hx hxG
    exact (hCgl_core_Ω hx).2 (Or.inr (mem_iUnion.mpr ⟨⟨l, s⟩, hxG⟩))
  · intro x hx
    rw [hCol_eq]; rw [hF_range] at hx
    exact (hCgl_core_Ω hx).1

end CloseP2

/-! ## Section 5 — Step 2 `k = 1` Reduction (`step3_prop181_step2_of_P1`) -/

/-- **Prop. 18.1 Step 2 `k = 1` Reduction (`step3_prop181_step2_of_P1`)**:
Reduces `P1BStep3Prop181_Step2_MinusFillsG7` unconditionally to the sole remaining Piece 1
(`P1BStep3Step2_P1_BalancedGuardClearCap`), eliminating Piece 2 completely! -/
theorem step3_prop181_step2_of_P1
    (hP1 : P1BStep3Step2_P1_BalancedGuardClearCap) :
    P1BStep3Prop181_Step2_MinusFillsG7 :=
  step3_prop181_step2_of_pieces hP1 p1bStep3_step2_close_P2

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_step2_close_P2
#print axioms Poincare4DModern.Core.step3_prop181_step2_of_P1
