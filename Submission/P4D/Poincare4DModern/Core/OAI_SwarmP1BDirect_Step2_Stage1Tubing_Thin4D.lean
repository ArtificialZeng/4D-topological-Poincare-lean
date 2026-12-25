import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_SignedCapSign4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_Stage1DualGen4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 4A-2d1: Local Normal Thinning of Single-Sphere Tubed Caps (`OAI_SwarmP1BDirect_Step2_Stage1Tubing_Thin4D`)

Wraps `swarmW04CMultiTube` on a singleton `SmoothPipeTubingData` with local normal thinning `scLoc`
supported inside `ball y_D r_out'`, returning an opaque `C' : SmoothCap4D b_C` with preserved
outer framing, collar germ, framing containment, and `C_avoid` disjointness.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

open private cinfFramedDisc_of_global_smooth_l4 from Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D

section LocalThinTubedDisc

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

set_option maxHeartbeats 2400000 in
/-- **Local Normal Thinning of a Single-Sphere Tubed Cap (`p1bStep2_localThin_tubedDisc`)**:
Applies `swarmW04CMultiTube` to a singleton `SmoothPipeTubingData D_m g_m` and composes with the
compactly supported normal-scaling diffeomorphism `scLoc` on `ball y_D r_out'`. -/
theorem p1bStep2_localThin_tubedDisc
    {b_F b_C : FramedDiskBoundary M OG.obstacleWExt}
    (F : CInfFramedDisc b_F) (C : SmoothCap4D b_C) (g : CInfFramedSphere M OG.obstacleWExt)
    (D_m : CInfFramedDisc b_C) (g_m : CInfFramedSphere M OG.obstacleWExt)
    (T : SmoothPipeTubingData D_m g_m)
    {y_D : ClosedD2} {r_supp ρ_use ρ_cap : ℝ}
    (hTx₀ : T.x₀ = y_D.1) (hρlt_rs : T.ρ₀ < r_supp) (hrs_lt : r_supp < ρ_use)
    (hρu_le : ρ_use ≤ ρ_cap) (hTη : T.η ≤ swarmW04CEtaTube)
    (hρ_open : Metric.closedBall y_D.1 ρ_cap ⊆ OpenD2)
    (hDm_core : ∀ u : ClosedD2, D_m.core u = C.disc.core u)
    (hDm_rng : range D_m.framing ⊆ range C.disc.framing)
    (hDm_int : D_m.framing '' handleInterior ⊆ C.disc.framing '' handleInterior)
    (hDm_ext : ∀ x w : Euc2, r_supp ≤ ‖x - y_D.1‖ →
      D_m.extMap (euc2ProdToEuc4 (x, w)) = C.disc.extMap (euc2ProdToEuc4 (x, swarmW07SqWide w)))
    (hDm_fr : ∀ p : StandardHandle, r_supp ≤ ‖(p.1 : Euc2) - y_D.1‖ →
      D_m.framing p = C.disc.framing p)
    (hDm_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D_m.extMap (handleToEuc4 p)) ∘ D_m.extMap) (handleToEuc4 p)))
    (hgm_rng : range g_m.framing ⊆ range g.framing)
    (hgm_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g_m.framing (x, v)) ∘ sphereLocalFramedMap4D g_m x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    {C_avoid : Set M}
    (hImg_in_F : T.pipeChart.imgBall ⊆ range F.framing)
    (hImg_disj_CA : Disjoint T.pipeChart.imgBall C_avoid)
    (hC_disj_g : Disjoint (range g.framing) C_avoid)
    (hb_disj_F : Disjoint (range b_C.map) (range F.framing))
    (hb_disj_g : Disjoint (range b_C.map) (range g.framing)) :
    ∃ (C' : SmoothCap4D b_C) (r_out' : ℝ),
      r_supp < r_out' ∧ r_out' < ρ_use ∧
      (∀ p : StandardHandle, r_out' ≤ ‖(p.1 : Euc2) - y_D.1‖ → C'.disc.framing p = C.disc.framing p) ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = swarmW04CSingleExt T (euc2ProdToEuc4 (u, 0))) ∧
      (∀ u : ClosedD2, T.ρ₀ ≤ ‖u.1 - y_D.1‖ → C'.disc.core u = C.disc.core u) ∧
      (∀ u : Euc2, r_supp < ‖u - y_D.1‖ → discCoreMap4D C'.disc =ᶠ[𝓝 u] discCoreMap4D C.disc) ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ range F.framing ∪ range g.framing ∧
      Disjoint (range C'.disc.framing \ range C.disc.framing) C_avoid ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) := by
  let TU : ∀ _ : Unit, SmoothPipeTubingData D_m g_m := fun _ => T
  have hdisjU : SwarmW04CBallsDisjoint TU := fun _ _ hne => absurd (Subsingleton.elim _ _) hne
  have hηU : ∀ _ : Unit, T.η ≤ swarmW04CEtaTube := fun _ => hTη
  let D' : CInfFramedDisc b_C := swarmW04CMultiTube TU hdisjU hηU
  have hext'_eq : D'.extMap = swarmW04CSingleExt T :=
    funext fun z => swarmW04C_multi_eq_single TU () fun _ h => absurd (Subsingleton.elim _ ()) h
  have hD'_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p)) := fun p => by
    rw [hext'_eq]; exact swarmW07_single_bijective_fderiv hDm_bij hgm_bij T hTη p
  have hD'_rng : range D'.framing ⊆ range C.disc.framing ∪ range F.framing ∪ range g.framing := by
    rintro y hy
    rcases swarmW04CMultiTube_range_subset (T := TU) (hdisj := hdisjU) (hη := hηU) hy with (h | h) | h
    · exact Or.inl (Or.inl (hDm_rng h))
    · obtain ⟨_, h1⟩ := mem_iUnion.mp h; exact Or.inl (Or.inr (hImg_in_F h1))
    · obtain ⟨_, h1⟩ := mem_iUnion.mp h; exact Or.inr (hgm_rng h1)
  have hD'_fr_out : ∀ p : StandardHandle, r_supp ≤ ‖(p.1 : Euc2) - y_D.1‖ →
      D'.framing p = C.disc.framing p := fun p hp =>
    (swarmW04CMultiTube_framing_outside (T := TU) fun _ => by rw [hTx₀]; linarith only [hρlt_rs, hp]).trans (hDm_fr p hp)
  let r_out' : ℝ := (r_supp + ρ_use) / 2
  have hr_supp_pos : 0 < r_supp := lt_trans T.ρ₀_pos hρlt_rs
  have hr_out'_gt : r_supp < r_out' := by dsimp [r_out']; linarith only [hrs_lt]
  have hr_out'_lt_u : r_out' < ρ_use := by dsimp [r_out']; linarith only [hrs_lt]
  have hr_out'_lt : r_out' < ρ_cap := hr_out'_lt_u.trans_le hρu_le
  have hden_s : 0 < r_out' ^ 2 - r_supp ^ 2 := by nlinarith only [hr_supp_pos, hr_out'_gt]
  let s_loc : Euc2 → ℝ := fun x =>
    (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.smoothTransition ((‖x - y_D.1‖ ^ 2 - r_supp ^ 2) / (r_out' ^ 2 - r_supp ^ 2))
  have hs_cd : ContDiff ℝ ∞ s_loc := by
    have hnsq : ContDiff ℝ ∞ (fun x : Euc2 => ‖x - y_D.1‖ ^ 2) := by
      have hEq : (fun x : Euc2 => ‖x - y_D.1‖ ^ 2) = fun x => (x 0 - y_D.1 0) ^ 2 + (x 1 - y_D.1 1) ^ 2 := by
        funext x; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [hEq]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).pow 2)
    exact contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp ((hnsq.sub contDiff_const).div_const _)))
  have hs_bounds (x : Euc2) : (1 / 2 : ℝ) ≤ s_loc x ∧ s_loc x ≤ 1 :=
    ⟨by dsimp [s_loc]; linarith only [Real.smoothTransition.nonneg ((‖x - y_D.1‖ ^ 2 - r_supp ^ 2) / (r_out' ^ 2 - r_supp ^ 2))],
     by dsimp [s_loc]; linarith only [Real.smoothTransition.le_one ((‖x - y_D.1‖ ^ 2 - r_supp ^ 2) / (r_out' ^ 2 - r_supp ^ 2))]⟩
  have hs_half (x : Euc2) (hx : ‖x - y_D.1‖ ≤ r_supp) : s_loc x = 1 / 2 := by
    dsimp [s_loc]; rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hx, norm_nonneg (x - y_D.1)]) hden_s.le)]; ring
  have hs_one (x : Euc2) (hx : r_out' ≤ ‖x - y_D.1‖) : s_loc x = 1 := by
    dsimp [s_loc]; rw [Real.smoothTransition.one_of_one_le ((one_le_div hden_s).mpr (by nlinarith only [hx, norm_nonneg (x - y_D.1), hr_supp_pos, hr_out'_gt]))]; norm_num
  let scLoc : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, s_loc (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)
  let scLocInv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (s_loc (euc4ToEuc2Prod z).1)⁻¹ • (euc4ToEuc2Prod z).2)
  have hsc_cd : ContDiff ℝ ∞ scLoc :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk ((hs_cd.comp euc4FstCLM.contDiff).smul euc4SndCLM.contDiff))
  have hscInv_cd : ContDiff ℝ ∞ scLocInv :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
      (((hs_cd.comp euc4FstCLM.contDiff).inv fun z => by dsimp only [Function.comp_apply]; linarith only [(hs_bounds (euc4FstCLM z)).1]).smul euc4SndCLM.contDiff))
  have hsc_linv (z : Euc4) : scLocInv (scLoc z) = z := by
    have hne : s_loc (euc4ToEuc2Prod z).1 ≠ 0 := by linarith only [(hs_bounds (euc4ToEuc2Prod z).1).1]
    dsimp [scLoc, scLocInv]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hne, one_smul]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hsc_rinv (z : Euc4) : scLoc (scLocInv z) = z := by
    have hne : s_loc (euc4ToEuc2Prod z).1 ≠ 0 := by linarith only [(hs_bounds (euc4ToEuc2Prod z).1).1]
    dsimp [scLoc, scLocInv]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hne, one_smul]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hsc_bij (z : Euc4) : Function.Bijective (fderiv ℝ scLoc z) := by
    have h1 := fderiv_comp z (hscInv_cd.differentiable (by simp) (scLoc z)) (hsc_cd.differentiable (by simp) z)
    have h2 := fderiv_comp (scLoc z) (hsc_cd.differentiable (by simp) (scLocInv (scLoc z))) (hscInv_cd.differentiable (by simp) (scLoc z))
    rw [show scLocInv ∘ scLoc = id from funext hsc_linv, fderiv_id] at h1
    rw [show scLoc ∘ scLocInv = id from funext hsc_rinv, fderiv_id] at h2
    refine ⟨fun a b hab => ?_, fun w => ⟨fderiv ℝ scLocInv (scLoc z) w, ?_⟩⟩
    · have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) h1; have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) h1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb; rw [ha, hb, hab]
    · have hw := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w) h2
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hsc_linv] at hw; exact hw.symm
  let liftP (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨s_loc p.1.1 • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (by linarith only [(hs_bounds p.1.1).1])]
      nlinarith only [(hs_bounds p.1.1).1, (hs_bounds p.1.1).2, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1])⟩)
  have hsc_handle (p : StandardHandle) : scLoc (handleToEuc4 p) = handleToEuc4 (liftP p) := by
    simp [scLoc, handleToEuc4, liftP, euc4ToEuc2Prod_euc2ProdToEuc4]
  let E'' : Euc4 → M := D'.extMap ∘ scLoc
  have hE''_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E'' := D'.contMDiff_extMap.comp hsc_cd.contMDiff
  have hE''_eq_fr (p : StandardHandle) : E'' (handleToEuc4 p) = D'.framing (liftP p) := by
    change D'.extMap (scLoc (handleToEuc4 p)) = _; rw [hsc_handle, D'.extMap_eq]
  have hE''_bdy (p : attachingRegion) : E'' (handleToEuc4 p.1) = b_C.map p := by
    have hfar : r_out' ≤ ‖(p.1.1 : Euc2) - y_D.1‖ := by
      by_contra hlt
      have hlt1 : ‖(p.1.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp (hρ_open (by rw [mem_closedBall, dist_eq_norm]; linarith only [hlt, hr_out'_lt]))
      rw [mem_sphere_zero_iff_norm.mp p.2] at hlt1; exact lt_irrefl _ hlt1
    have hlift : liftP p.1 = p.1 :=
      Prod.ext rfl (Subtype.ext (by change s_loc p.1.1.1 • p.1.2.1 = p.1.2.1; rw [hs_one p.1.1.1 hfar, one_smul]))
    rw [hE''_eq_fr p.1, hlift, hD'_fr_out p.1 (hr_out'_gt.le.trans hfar), C.disc.agrees_boundary p]
  have hE''_disjK : Disjoint (E'' '' (handleToEuc4 '' (Set.univ : Set StandardHandle))) OG.obstacleWExt := by
    refine D'.disjoint_K.mono_left ?_
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; rw [hE''_eq_fr p]; exact mem_range_self _
  have hE''_bij (p : StandardHandle) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E'' (handleToEuc4 p)) ∘ E'') (handleToEuc4 p)) := by
    have hD'_diff : DifferentiableAt ℝ (chartAt Euc4 (D'.extMap (scLoc (handleToEuc4 p))) ∘ D'.extMap) (scLoc (handleToEuc4 p)) :=
      (contMDiffAt_iff_contDiffAt.mp ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        D'.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (D'.extMap (scLoc (handleToEuc4 p))) ∘ D'.extMap) ∘ scLoc) (handleToEuc4 p))
    rw [fderiv_comp (handleToEuc4 p) hD'_diff (hsc_cd.differentiable (by simp) _)]
    have hb1 : Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (scLoc (handleToEuc4 p))) ∘ D'.extMap) (scLoc (handleToEuc4 p))) := by
      rw [hsc_handle]; exact hD'_bij (liftP p)
    exact hb1.comp (hsc_bij (handleToEuc4 p))
  let D'' : CInfFramedDisc b_C := cinfFramedDisc_of_global_smooth_l4 b_C E'' hE''_cd hE''_bdy hE''_disjK hE''_bij
  have hD''_open_disj : Disjoint (D''.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b_C.map) := by
    rw [disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hb
    change E'' (handleToEuc4 p) ∈ range b_C.map at hb; rw [hE''_eq_fr p] at hb
    by_cases hfar : r_supp ≤ ‖(p.1 : Euc2) - y_D.1‖
    · rw [hD'_fr_out (liftP p) hfar] at hb; exact disjoint_left.mp C.open_disj_bdy ⟨liftP p, hp, rfl⟩ hb
    · push Not at hfar
      by_cases hρ : T.ρ₀ ≤ ‖(p.1 : Euc2) - y_D.1‖
      · have h1 : D'.framing (liftP p) = D_m.framing (liftP p) :=
          swarmW04CMultiTube_framing_outside (T := TU) fun _ => by rw [hTx₀]; exact hρ
        have hInt : liftP p ∈ handleInterior := ⟨hp, by
          rw [mem_ball_zero_iff]; change ‖s_loc p.1.1 • p.2.1‖ < 1
          rw [hs_half p.1.1 hfar.le, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith only [mem_closedBall_zero_iff.mp p.2.2]⟩
        exact disjoint_left.mp C.open_disj_bdy ((image_mono (by exact fun _ hq => hq.1)) (hDm_int ⟨liftP p, hInt, rfl⟩)) (h1 ▸ hb)
      · push Not at hρ
        have hmem' : D'.framing (liftP p) ∈ T.pipeChart.imgBall ∪ range g_m.framing := by
          change swarmW04CMultiExt TU (handleToEuc4 (liftP p)) ∈ _
          rw [swarmW04C_multi_eq_single TU () fun _ h => absurd (Subsingleton.elim _ ()) h]
          by_cases h12 : ‖(p.1 : Euc2) - y_D.1‖ ≤ 1 / 2 * T.ρ₀
          · rw [swarmW04C_single_handle_dual T (by rw [hTx₀]; exact h12)]; exact Or.inr (swarmW04C_dual_mem_range T (liftP p))
          · push Not at h12; rw [swarmW04C_single_handle_tube T (by rw [hTx₀]; exact h12.le) (by rw [hTx₀]; exact hρ.le)]
            exact Or.inl (T.pipeChart.scaledEmbed_subset_imgBall T.pipe_scale.le
              ⟨_, (swarmW04C_tube_handle_mem T (by rw [hTx₀]; exact h12.le) (by rw [hTx₀]; exact hρ.le)).1, rfl⟩)
        rcases hmem' with hP | hG
        · exact disjoint_left.mp hb_disj_F hb (hImg_in_F hP)
        · exact disjoint_left.mp hb_disj_g hb (hgm_rng hG)
  let C' : SmoothCap4D b_C := ⟨D'', hE''_bij, hD''_open_disj⟩
  have hC'_fr_out (p : StandardHandle) (hp : r_out' ≤ ‖(p.1 : Euc2) - y_D.1‖) : C'.disc.framing p = C.disc.framing p := by
    change E'' (handleToEuc4 p) = C.disc.framing p
    have hlift : liftP p = p :=
      Prod.ext rfl (Subtype.ext (by change s_loc p.1.1 • p.2.1 = p.2.1; rw [hs_one p.1.1 hp, one_smul]))
    rw [hE''_eq_fr p, hlift, hD'_fr_out p (hr_out'_gt.le.trans hp)]
  have hC'_core_single (u : Euc2) : discCoreMap4D C'.disc u = swarmW04CSingleExt T (euc2ProdToEuc4 (u, 0)) := by
    change D'.extMap (scLoc (euc2ProdToEuc4 (u, 0))) = _
    rw [hext'_eq]; simp [scLoc, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
  have hC'_core_out (u : ClosedD2) (hu : T.ρ₀ ≤ ‖u.1 - y_D.1‖) : C'.disc.core u = C.disc.core u := by
    rw [← discCoreMap4D_eq_core C'.disc u, hC'_core_single u.1, ← hext'_eq]
    change discCoreMap4D D' u.1 = C.disc.core u
    rw [discCoreMap4D_eq_core D' u]
    have h1 : D'.core u = D_m.core u :=
      swarmW04CMultiTube_framing_outside (T := TU) (hdisj := hdisjU) (hη := hηU) fun _ => by rw [hTx₀]; exact hu
    rw [h1, hDm_core]
  have hC'_core_out_ev (u : Euc2) (hu : r_supp < ‖u - y_D.1‖) : discCoreMap4D C'.disc =ᶠ[𝓝 u] discCoreMap4D C.disc := by
    have hO : IsOpen {z : Euc2 | r_supp < ‖z - y_D.1‖} := isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    filter_upwards [hO.mem_nhds hu] with z hz
    rw [hC'_core_single z, ← hext'_eq]
    change D'.extMap (euc2ProdToEuc4 (z, 0)) = C.disc.extMap (euc2ProdToEuc4 (z, 0))
    rw [swarmW04CMultiTube_extMap_outside_handle (T := TU)
      (fun _ => by simp only [TU, swarmW04CRad, euc4ToEuc2Prod_euc2ProdToEuc4, hTx₀]; linarith only [hρlt_rs, hz]) (by simp)]
    rw [hDm_ext z 0 hz.le, swarmW07SqWide_eq_self (by rw [norm_zero]; norm_num)]
  have hC'_rng : range C'.disc.framing ⊆ range C.disc.framing ∪ range F.framing ∪ range g.framing := by
    rintro _ ⟨p, rfl⟩; change E'' (handleToEuc4 p) ∈ _; rw [hE''_eq_fr p]; exact hD'_rng (mem_range_self _)
  have hC'_disjC : Disjoint (range C'.disc.framing \ range C.disc.framing) C_avoid := by
    rw [disjoint_left]; rintro _ ⟨⟨p, rfl⟩, hnotC⟩ hCA
    change E'' (handleToEuc4 p) ∉ range C.disc.framing at hnotC; change E'' (handleToEuc4 p) ∈ C_avoid at hCA
    rw [hE''_eq_fr p] at hnotC hCA
    have hmem' : D'.framing (liftP p) ∈ range D_m.framing ∪ T.pipeChart.imgBall ∪ range g_m.framing := by
      change swarmW04CMultiExt TU (handleToEuc4 (liftP p)) ∈ _
      rw [swarmW04C_multi_eq_single TU () fun _ h => absurd (Subsingleton.elim _ ()) h]
      exact swarmW04C_single_handle_mem T (liftP p)
    rcases hmem' with (hD | hP) | hG
    · exact hnotC (hDm_rng hD)
    · exact disjoint_left.mp hImg_disj_CA hP hCA
    · exact disjoint_left.mp hC_disj_g (hgm_rng hG) hCA
  have hC'_germ : (C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
      (C.disc.extMap ∘ complexTwoToEuc4CLE_A8) := by
    let O_col : Set complexTwoSpace :=
      {q | r_out' < ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 q)).1 - y_D.1‖ ∧
        ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 q)).2‖ < 1}
    have hO_open : IsOpen O_col :=
      (isOpen_lt continuous_const ((euc4FstCLM.continuous.comp complexTwoToEuc4CLE_A8.continuous).sub continuous_const).norm).inter
        (isOpen_lt (euc4SndCLM.continuous.comp complexTwoToEuc4CLE_A8.continuous).norm continuous_const)
    have hO_sub : attachingCircle ⊆ O_col := by
      rintro _ ⟨z, rfl⟩
      have hq1 : ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 (circleInPlane z))).1‖ = 1 := by
        simp [circleInPlane, complexTwoToEuc4CLE_A8, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8_norm]
      have hq2 : (euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 (circleInPlane z))).2 = 0 := by
        simp [circleInPlane, complexTwoToEuc4CLE_A8, euc4ToEuc2Prod_euc2ProdToEuc4]
      refine ⟨?_, by rw [hq2, norm_zero]; exact zero_lt_one⟩
      by_contra hle
      have hlt1 : ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 (circleInPlane z))).1‖ < 1 :=
        mem_ball_zero_iff.mp (hρ_open (by rw [mem_closedBall, dist_eq_norm]; linarith only [hle, hr_out'_lt]))
      linarith only [hq1, hlt1]
    refine Filter.eventually_of_mem (hO_open.mem_nhdsSet.mpr hO_sub) fun q hq => ?_
    set z : Euc4 := complexTwoToEuc4CLE_A8 q; set x : Euc2 := (euc4ToEuc2Prod z).1; set w : Euc2 := (euc4ToEuc2Prod z).2
    have hsc_id : scLoc z = z := by dsimp [scLoc]; rw [hs_one x hq.1.le, one_smul]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
    change D'.extMap (scLoc z) = C.disc.extMap z; rw [hsc_id]
    rw [swarmW04CMultiTube_extMap_outside_handle (T := TU)
      (fun _ => by simp only [TU, swarmW04CRad, hTx₀]; change T.ρ₀ ≤ ‖x - y_D.1‖; linarith only [hρlt_rs, hr_out'_gt, hq.1]) hq.2.le]
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
    change D_m.extMap (euc2ProdToEuc4 (x, w)) = C.disc.extMap (euc2ProdToEuc4 (x, w))
    rw [hDm_ext x w (by linarith only [hr_out'_gt, hq.1]), swarmW07SqWide_eq_self (by nlinarith only [hq.2, norm_nonneg w])]
  exact ⟨C', r_out', hr_out'_gt, hr_out'_lt_u, hC'_fr_out, hC'_core_single, hC'_core_out, hC'_core_out_ev,
    hC'_rng, hC'_disjC, hC'_germ⟩

end LocalThinTubedDisc

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_localThin_tubedDisc
