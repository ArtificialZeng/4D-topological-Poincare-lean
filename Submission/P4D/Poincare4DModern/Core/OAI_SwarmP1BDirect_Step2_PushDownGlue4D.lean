import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_Sub2Reduction4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_Stage1Clear4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2B — Sublemma 2B.3b (`OAI_SwarmP1BDirect_Step2_PushDownGlue4D`)

Proves `p1bStep2_sub3b_clearTwistedStage6Hits_uncond : P1BDirectV2Step2B_Sub3b_ClearTwistedStage6Hits`:
restricts `HC.C` to radius `HC.r_in` via `p1bStep2_restrict_smoothCap_inner` with shrunk normal radius `ρ_s`,
pushes Stage-2..6 hits down to opposite-sign Stage-1 pairs via `p1bStep2_pushDown_stage6_hits_to_stage1_pairs`,
normally thins `C_in2` off `(collar ∪ L) ∪ higher` preserving `core`, `discSelfInterSignSum`, and the
`𝓝ˢ attachingCircle` germ, clears the paired Stage-1 hits with `Δ discSelfInterSignSum = 0` via
`p1bStep2_stage1_clear_paired_hits_preserving_signSum`, re-glues via `p1bStep2_glue_inner_smoothCap`,
and verifies `normalBlock4D_A8` scales by `c_norm > 0` via `p1bStep2_euc2BallDiffeo_fderiv_zero`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

open private cinfFramedDisc_of_global_smooth_l4 from Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D

section PushDownGlueHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Uniformly shrink the normal fiber of a `SmoothCap4D b` by `α ∈ (0, 1]`. -/
private lemma p1bStep2_scaleCapNormal
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ (b' : FramedDiskBoundary M K_obs) (C' : SmoothCap4D b'),
      (∀ z : Euc4, C'.disc.extMap z = C.disc.extMap (scaleV4D α z)) ∧
      range C'.disc.framing ⊆ range C.disc.framing := by
  let sc : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((α • ContinuousLinearMap.id ℝ Euc2).comp euc4SndCLM))
  have hsc_eq (z : Euc4) : sc z = scaleV4D α z := by
    simp [sc, scaleV4D, euc4FstCLM, euc4SndCLM, euc2ProdToEuc4CLM]
  have hsc_bij : Function.Bijective sc := by
    let sc_inv : Euc4 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((α⁻¹ • ContinuousLinearMap.id ℝ Euc2).comp euc4SndCLM))
    refine ⟨fun x y hxy => ?_, fun y => ⟨sc_inv y, ?_⟩⟩
    · have h1 := congrArg euc4ToEuc2Prod hxy
      rw [hsc_eq, hsc_eq] at h1
      simp only [scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
      have ha : (euc4ToEuc2Prod x).1 = (euc4ToEuc2Prod y).1 := (Prod.mk.inj h1).1
      have hb : (euc4ToEuc2Prod x).2 = (euc4ToEuc2Prod y).2 :=
        smul_right_injective Euc2 hα0.ne' (Prod.mk.inj h1).2
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y, Prod.ext ha hb]
    · rw [hsc_eq]; simp [sc_inv, scaleV4D, euc4FstCLM, euc4SndCLM, euc2ProdToEuc4CLM, smul_smul, mul_inv_cancel₀ hα0.ne']
  let mapH (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨α • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hα0.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
  have hsc_H (p : StandardHandle) : sc (handleToEuc4 p) = handleToEuc4 (mapH p) := by
    rw [hsc_eq]; simp [scaleV4D, handleToEuc4, mapH, euc4ToEuc2Prod_euc2ProdToEuc4]
  let E' : Euc4 → M := C.disc.extMap ∘ sc
  have hE'_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E' := C.disc.contMDiff_extMap.comp sc.contDiff.contMDiff
  have hE'_sub : E' '' (handleToEuc4 '' (Set.univ : Set StandardHandle)) ⊆ range C.disc.framing := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
    exact ⟨mapH p, by change C.disc.framing (mapH p) = C.disc.extMap (sc (handleToEuc4 p)); rw [hsc_H, C.disc.extMap_eq]⟩
  have hE'_bij (p : StandardHandle) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E' (handleToEuc4 p)) ∘ E') (handleToEuc4 p)) := by
    have hAt : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (C.disc.extMap (sc (handleToEuc4 p))) ∘ C.disc.extMap) (sc (handleToEuc4 p)) :=
      (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        C.disc.contMDiff_extMap.contMDiffAt
    have hch := ((contMDiffAt_iff_contDiffAt.mp hAt).differentiableAt (by simp)).hasFDerivAt.comp (handleToEuc4 p) sc.hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C.disc.extMap (sc (handleToEuc4 p))) ∘ C.disc.extMap) ∘ sc) (handleToEuc4 p))
    rw [hch.fderiv, hsc_H]; exact (C.bij_fderiv (mapH p)).comp hsc_bij
  have hBdy_eq (p : attachingRegion) : E' (handleToEuc4 p.1) = b.map ⟨mapH p.1, p.2⟩ := by
    change C.disc.extMap (sc (handleToEuc4 p.1)) = _; rw [hsc_H, C.disc.extMap_eq, C.disc.agrees_boundary ⟨mapH p.1, p.2⟩]
  have hBdy_inj : Injective (fun p : attachingRegion => E' (handleToEuc4 p.1)) := fun p q hEq => by
    dsimp only at hEq; rw [hBdy_eq p, hBdy_eq q] at hEq
    have h1 := congrArg handleToEuc4 (congrArg Subtype.val (b.isEmbedding.injective hEq))
    rw [← hsc_H, ← hsc_H] at h1; exact Subtype.ext (isEmbedding_handleToEuc4.injective (hsc_bij.1 h1))
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
  let b' : FramedDiskBoundary M K_obs :=
    { map := fun p => E' (handleToEuc4 p.1)
      isEmbedding := ((hE'_cd.continuous.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding hBdy_inj).isEmbedding
      disjoint_obstacle := (C.disc.disjoint_K.mono_left hE'_sub).mono_left
        (by rintro _ ⟨p, rfl⟩; exact ⟨handleToEuc4 p.1, ⟨p.1, mem_univ _, rfl⟩, rfl⟩) }
  let disc' : CInfFramedDisc b' :=
    cinfFramedDisc_of_global_smooth_l4 b' E' hE'_cd (fun _ => rfl) (C.disc.disjoint_K.mono_left hE'_sub) hE'_bij
  have hOpen_disj : Disjoint (disc'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b'.map) := by
    rw [disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    have hp' : disc'.framing p = C.disc.framing (mapH p) := by
      rw [← disc'.extMap_eq]; change C.disc.extMap (sc (handleToEuc4 p)) = _; rw [hsc_H, C.disc.extMap_eq]
    have h1 : C.disc.framing (mapH p) = b.map ⟨mapH q.1, q.2⟩ := by rw [← hp', ← hq]; exact hBdy_eq q
    exact disjoint_left.mp C.open_disj_bdy ⟨mapH p, hp, rfl⟩ ⟨⟨mapH q.1, q.2⟩, h1.symm⟩
  exact ⟨b', ⟨disc', hE'_bij, hOpen_disj⟩, fun z => congrArg C.disc.extMap (hsc_eq z),
    by rintro _ ⟨p, rfl⟩; exact hE'_sub ⟨handleToEuc4 p, ⟨p, mem_univ _, rfl⟩, rfl⟩⟩

/-- Thin the normal bundle of `C : SmoothCap4D b` into an open set `V` containing both
`range C.disc.core` and `range b.map`, preserving `b`, `discCoreMap4D`, and the `𝓝ˢ attachingCircle` germ. -/
private lemma p1bStep2_thinNormal_into_open_keep_germ
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    {V : Set M} (hVo : IsOpen V) (hCore : range C.disc.core ⊆ V) (hBdy : range b.map ⊆ V) :
    ∃ D : SmoothCap4D b,
      range D.disc.framing ⊆ range C.disc.framing ∧ range D.disc.framing ⊆ V ∧
      discCoreMap4D D.disc = discCoreMap4D C.disc ∧ (∀ u : ClosedD2, D.disc.core u = C.disc.core u) ∧
      ((D.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) := by
  let B_set : Set Euc4 := euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ Metric.closedBall (0 : Euc2) 1)
  have hB_cpt : IsCompact B_set :=
    ((isCompact_sphere (0 : Euc2) 1).prod (isCompact_closedBall (0 : Euc2) 1)).image euc2ProdToEuc4CLM.continuous
  have hB_sub : B_set ⊆ C.disc.extMap ⁻¹' V := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    let p : attachingRegion := ⟨(⟨u, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp hu).le⟩, ⟨v, hv⟩), hu⟩
    change C.disc.extMap (handleToEuc4 p.1) ∈ V
    rw [C.disc.extMap_eq, C.disc.agrees_boundary p]; exact hBdy (mem_range_self p)
  obtain ⟨δ_b, hδb_pos, hδb_sub⟩ := hB_cpt.exists_thickening_subset_open (hVo.preimage C.disc.contMDiff_extMap.continuous) hB_sub
  let R : ℝ := max (1 / 2) (1 - δ_b / 2)
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hR1 : R < 1 := max_lt (by norm_num) (by linarith)
  have hCol : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc2)‖ → C.disc.framing p ∈ V := by
    intro p hp
    have hp_pos : 0 < ‖(p.1 : Euc2)‖ := lt_of_lt_of_le hR0 hp
    let u₁ : Euc2 := (‖(p.1 : Euc2)‖)⁻¹ • p.1.1
    have hu₁ : u₁ ∈ Metric.sphere (0 : Euc2) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le), inv_mul_cancel₀ hp_pos.ne']
    rw [← C.disc.extMap_eq p]; apply hδb_sub
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u₁, p.2.1), ⟨(u₁, p.2.1), ⟨hu₁, p.2.2⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]; unfold handleToEuc4
    have hle := norm_euc2ProdToEuc4_sub_le p.1.1 p.2.1 u₁ p.2.1
    rw [sub_self, norm_zero, add_zero] at hle
    have hdiff : p.1.1 - u₁ = (1 - (‖(p.1 : Euc2)‖)⁻¹) • p.1.1 := by simp [u₁, sub_smul]
    have hnd : ‖p.1.1 - u₁‖ = 1 - ‖(p.1 : Euc2)‖ := by
      have hneg : 1 - (‖(p.1 : Euc2)‖)⁻¹ ≤ 0 := by
        rw [sub_nonpos, one_le_inv₀ hp_pos]; exact mem_closedBall_zero_iff.mp p.1.2
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonpos hneg]; field_simp [hp_pos.ne']; ring
    have hRge : 1 - δ_b / 2 ≤ ‖(p.1 : Euc2)‖ := (le_max_right _ _).trans hp
    nlinarith [hle, hnd, hRge, hδb_pos]
  let L_set : Set Euc4 := euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc2) R ×ˢ {(0 : Euc2)})
  have hL_cpt : IsCompact L_set := ((isCompact_closedBall (0 : Euc2) R).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hL_sub : L_set ⊆ C.disc.extMap ⁻¹' V := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; have hv0 : v = 0 := hv; subst hv0
    let a : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hu).trans hR1.le)⟩
    change C.disc.extMap (handleToEuc4 (a, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ V
    rw [C.disc.extMap_eq]; exact hCore (mem_range_self a)
  obtain ⟨η, hη_pos, hη_sub⟩ := hL_cpt.exists_thickening_subset_open (hVo.preimage C.disc.contMDiff_extMap.continuous) hL_sub
  let ρ : ℝ := min 1 (η / 2)
  have hρ0 : 0 < ρ := lt_min zero_lt_one (half_pos hη_pos)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  let D : SmoothCap4D b := C.thinNormal hρ0 hρ1 hR0 hR1
  refine ⟨D, C.thinNormal_range_subset hρ0 hρ1 hR0 hR1, ?_, ?_, C.thinNormal_core_eq hρ0 hρ1 hR0 hR1, ?_⟩
  · rintro _ ⟨p, rfl⟩
    by_cases hpr : ‖(p.1 : Euc2)‖ ≤ R
    · change (C.thinNormal hρ0 hρ1 hR0 hR1).disc.framing p ∈ V
      rw [C.thinNormal_framing_of_le hρ0 hρ1 hR0 hR1 p hpr]; apply hη_sub
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0), ⟨(p.1.1, 0), ⟨mem_closedBall_zero_iff.mpr hpr, rfl⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]; unfold scaleV4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ • p.2.1) p.1.1 0
      rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρ0.le] at h
      have hρle : ρ ≤ η / 2 := min_le_right _ _
      nlinarith [h, hρle, mem_closedBall_zero_iff.mp p.2.2, hη_pos]
    · let s : ℝ := thinNormalScale ρ R ‖(p.1 : Euc2)‖
      have hs0 : 0 ≤ s := hρ0.le.trans (thinNormalScale_bounds hρ1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
      let q : StandardHandle := (p.1, ⟨s • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hs0]; nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
      change C.disc.framing q ∈ V; exact hCol q (le_of_not_ge hpr)
  · funext u; change C.disc.extMap (thinNormalMap4D ρ R (euc2ProdToEuc4 (u, 0))) = _; rw [thinNormalMap4D_core]; rfl
  · let U_g : Set complexTwoSpace := {z | (1 + R) / 2 < ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 z)).1‖}
    have hUg_o : IsOpen U_g := isOpen_lt continuous_const (continuous_norm.comp (euc4FstCLM.continuous.comp complexTwoToEuc4CLE_A8.continuous))
    have hAtt_sub : attachingCircle ⊆ U_g := by
      rintro ⟨a, w⟩ haw; rw [attachingCircle_iff] at haw
      change (1 + R) / 2 < ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 (a, w))).1‖
      rw [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8_norm, haw.1]; linarith
    exact Filter.eventuallyEq_of_mem (hUg_o.mem_nhdsSet.mpr hAtt_sub) fun z hz => by
      change C.disc.extMap (thinNormalMap4D ρ R (complexTwoToEuc4CLE_A8 z)) = C.disc.extMap (complexTwoToEuc4CLE_A8 z)
      rw [thinNormalMap4D_eq_id_of_ge hR1 (le_of_lt hz)]

/-- Normal block scales by `c` under precomposition with `(u, v) ↦ (u, p1bStep2_euc2BallDiffeo 0 c v)`. -/
private lemma p1bStep2_normalBlock_comp_ballDiffeo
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

/-- Contact of Stage 1 with any higher-stage child lies inside `r₁.surface.parametrization '' axisCircles`. -/
private lemma p1bStep2_stage1_inter_child_sub_axisCircles
    {r₁ : TowerStage .uncapped} {h₁ : r₁.Outlet → Tower}
    (hAdm : (Tower.attach r₁ h₁).Admissible) (i : r₁.Outlet) :
    r₁.surface.image ∩ (h₁ i).support ⊆ r₁.surface.parametrization '' r₁.surface.sites.axisCircles := by
  intro y ⟨hy1, hy2⟩
  have hct : y ∈ (h₁ i).attachingBoundary.support := hAdm.contact i ▸ ⟨r₁.body hy1, hy2⟩
  rw [(hAdm.entry i).framedCircle_image_eq, (r₁.outletCircle i).image_eq_range_circle] at hct
  obtain ⟨v, rfl⟩ := hct
  refine ⟨r₁.surface.sites.generatingCircle i.1.1.1 i.1.2 v,
    r₁.surface.sites.generatingCircle_axisCircles i.1.1.2 i.1.2 v, ?_⟩
  rw [TowerStage.outletCircle, r₁.surface.circle_outgoingBoundary i.1]; rfl

end PushDownGlueHelpers

/-! ## Main Theorem: `p1bStep2_sub3b_clearTwistedStage6Hits_uncond` -/

set_option maxHeartbeats 4000000 in
/-- **Unconditional Proof of Step 2B Sublemma 2B.3b (`P1BDirectV2Step2B_Sub3b_ClearTwistedStage6Hits`)**:
Restricts `HC` to `{‖u‖ ≤ HC.r_in}`, pushes all Stage-2..6 hits down into opposite-sign Stage-1 pairs,
thins normally off `(collar ∪ L) ∪ higher`, clears the Stage-1 pairs with `Δ discSelfInterSignSum = 0`,
re-glues to `{r_in ≤ ‖u‖}`, and preserves the null-winding angle lift `θ` verbatim. -/
theorem p1bStep2_sub3b_clearTwistedStage6Hits_uncond :
    P1BDirectV2Step2B_Sub3b_ClearTwistedStage6Hits := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 R6 k m TW t HC
  let E := (R6 k).extra
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  obtain ⟨r₁, h₁, hT⟩ : ∃ (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower), E.T6.tower = Tower.attach r₁ h₁ := by
    have hlev := E.T6.levels
    cases ht : E.T6.tower with
    | terminal _ => rw [ht] at hlev; simp [Tower.HasLevels, p1bSixLevelBodyPattern] at hlev
    | @attach m₀ r₀ h₀ =>
      rw [ht] at hlev; rcases hlev with ⟨rest, hhead, _⟩
      have hm₀ : m₀ = .uncapped := (by simpa [p1bSixLevelBodyPattern] using congrArg List.head? hhead : StageType.uncapped = m₀).symm
      subst hm₀; exact ⟨r₀, h₀, rfl⟩
  have hAdm_att : (Tower.attach r₁ h₁).Admissible := hT ▸ E.T6.admissible
  let Φcol : Euc4 → M := TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm
  let raw : Euc2 → M := fun u => Φcol (euc2ProdToEuc4 (u, 0))
  have hRaw_inj : InjOn raw {u : Euc2 | HC.d < ‖u‖ ∧ ‖u‖ < HC.R} := fun u hu v hv hEq => by
    have huU : euc2ProdToEuc4 (u, 0) ∈ HC.U_col := HC.hAnn_sub_U ⟨by simpa using hu.1, by simpa using hu.2, by simpa using HC.hεcol⟩
    have hvU : euc2ProdToEuc4 (v, 0) ∈ HC.U_col := HC.hAnn_sub_U ⟨by simpa using hv.1, by simpa using hv.2, by simpa using HC.hεcol⟩
    have h1 := congrArg HC.Φ_inv hEq; rw [HC.hΦ_left _ huU, HC.hΦ_left _ hvU] at h1
    simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun q => (euc4ToEuc2Prod q).1) h1
  let A_out : Set M := HC.C.disc.core '' {w : ClosedD2 | HC.r_in ≤ ‖w.1‖}
  have hAout_eq_raw : A_out = raw '' {w : Euc2 | HC.r_in ≤ ‖w‖ ∧ ‖w‖ ≤ 1} := by
    ext y; constructor
    · rintro ⟨w, hw, rfl⟩
      have hw1 : ‖w.1‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
      exact ⟨w.1, ⟨hw, hw1⟩, by rw [← discCoreMap4D_eq_core]; exact (HC.collar_match w.1 (HC.hd_rin.trans_le hw) (hw1.trans_lt HC.hR_gt1)).symm⟩
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      exact ⟨⟨w, mem_closedBall_zero_iff.mpr hw2⟩, hw1, by rw [← discCoreMap4D_eq_core]; exact HC.collar_match w (HC.hd_rin.trans_le hw1) (hw2.trans_lt HC.hR_gt1)⟩
  have hAout_cpt : IsCompact A_out :=
    (isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)).isCompact.image HC.C.disc.core.continuous
  have hr_pos : 0 < HC.r_in := HC.hd_pos.trans HC.hd_rin
  -- Step 1: Restrict `HC.C` to radius `HC.r_in` and shrink normal fiber `ρ_s ≤ ρ₀`.
  obtain ⟨b_in0, C_in0, ρ₀, hρ0_pos, hρ0_le1, hCin0_eq, hCin0_fr, _, hCin0_disj_raw⟩ :=
    p1bStep2_restrict_smoothCap_inner HC.C HC.hd_pos HC.hd_rin HC.hrin_lt1 HC.hR_gt1
      HC.collar_match hRaw_inj (by rw [← hAout_eq_raw]; exact HC.core_disj_outer)
  let d₁ : ℝ := (HC.d + HC.r_in) / 2
  have hd₁_gt : HC.d < d₁ := by dsimp [d₁]; linarith [HC.hd_rin]
  have hd₁_lt : d₁ < HC.r_in := by dsimp [d₁]; linarith [HC.hd_rin]
  let K_out : Set Euc4 := euc2ProdToEuc4 '' ({u : Euc2 | d₁ ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ×ˢ {(0 : Euc2)})
  have hKout_cpt : IsCompact K_out :=
    (((isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hu => mem_closedBall_zero_iff.mpr hu.2)).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hKout_inj : InjOn HC.C.disc.extMap K_out := by
    rintro _ ⟨⟨u, w₁⟩, ⟨hu, hw₁⟩, rfl⟩ _ ⟨⟨v, w₂⟩, ⟨hv, hw₂⟩, rfl⟩ hEq
    have hw₁0 : w₁ = 0 := hw₁; have hw₂0 : w₂ = 0 := hw₂; subst hw₁0; subst hw₂0
    rw [HC.collar_match u (hd₁_gt.trans_le hu.1) (hu.2.trans_lt HC.hR_gt1),
      HC.collar_match v (hd₁_gt.trans_le hv.1) (hv.2.trans_lt HC.hR_gt1)] at hEq
    have huv : u = v := hRaw_inj ⟨hd₁_gt.trans_le hu.1, hu.2.trans_lt HC.hR_gt1⟩
      ⟨hd₁_gt.trans_le hv.1, hv.2.trans_lt HC.hR_gt1⟩ hEq
    rw [huv]
  have hKout_bij : ∀ z ∈ K_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (HC.C.disc.extMap z) ∘ HC.C.disc.extMap) z) := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
    exact HC.collar_reg u (hd₁_gt.trans_le hu.1) (hu.2.trans_lt HC.hR_gt1)
  obtain ⟨U_reg, hUreg_o, hKout_U, _, hUreg_bij⟩ :=
    exists_open_bij_fderiv_of_compact_l4 isOpen_univ (subset_univ _) HC.C.disc.contMDiff_extMap.contMDiffOn hKout_bij
  obtain ⟨W_out, _, hWout_o, hKout_W, _, hInj_W, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn hUreg_o hKout_cpt hKout_U HC.C.disc.contMDiff_extMap.contMDiffOn hUreg_bij hKout_inj
  obtain ⟨δ_inj, hδinj_pos, hδinj_sub⟩ := hKout_cpt.exists_thickening_subset_open hWout_o hKout_W
  let K_core : Set Euc4 := euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc2) d₁ ×ˢ {(0 : Euc2)})
  have hKcore_cpt : IsCompact K_core := ((isCompact_closedBall (0 : Euc2) d₁).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hKcore_sub : K_core ⊆ HC.C.disc.extMap ⁻¹' A_outᶜ := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩ hmem; have hw0 : w = 0 := hw; subst hw0
    change discCoreMap4D HC.C.disc u ∈ A_out at hmem
    by_cases hud : ‖u‖ ≤ HC.d
    · exact HC.core_disj_outer u hud hmem
    · push Not at hud; rw [hAout_eq_raw] at hmem; obtain ⟨v, ⟨hv1, hv2⟩, hvEq⟩ := hmem
      have hu1 : ‖u‖ ≤ d₁ := mem_closedBall_zero_iff.mp hu
      have hu_ltR : ‖u‖ < HC.R := (hu1.trans (hd₁_lt.le.trans HC.hrin_lt1.le)).trans_lt HC.hR_gt1
      have huv := hRaw_inj ⟨hud, hu_ltR⟩ ⟨HC.hd_rin.trans_le hv1, hv2.trans_lt HC.hR_gt1⟩
        ((HC.collar_match u hud hu_ltR).symm.trans hvEq.symm)
      linarith [huv ▸ hv1]
  obtain ⟨δ_core, hδcore_pos, hδcore_sub⟩ :=
    hKcore_cpt.exists_thickening_subset_open (hAout_cpt.isClosed.isOpen_compl.preimage HC.C.disc.contMDiff_extMap.continuous) hKcore_sub
  let K_bd : Set Euc4 := euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) HC.r_in ×ˢ {(0 : Euc2)})
  have hKbd_cpt : IsCompact K_bd := ((isCompact_sphere (0 : Euc2) HC.r_in).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hBD_cl : IsClosed (E.T6.baseCarrier ∪ range (D.Q.dual k).framing) :=
    (E.T6.isCompact_baseCarrier.union (isCompact_range (D.Q.dual k).framing.continuous)).isClosed
  have hKbd_sub : K_bd ⊆ HC.C.disc.extMap ⁻¹' (E.T6.baseCarrier ∪ range (D.Q.dual k).framing)ᶜ := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩ (hb | hd)
    · have hw0 : w = 0 := hw; subst hw0; have hun : ‖u‖ = HC.r_in := mem_sphere_zero_iff_norm.mp hu
      exact HC.outer_ann_disj_base u hun.ge (hun.symm ▸ HC.hrin_lt1) hb
    · have hw0 : w = 0 := hw; subst hw0; have hun : ‖u‖ = HC.r_in := mem_sphere_zero_iff_norm.mp hu
      let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (hun.le.trans HC.hrin_lt1.le)⟩
      exact disjoint_left.mp HC.outer_ann_disj_dual ⟨uD, hun.ge, (discCoreMap4D_eq_core HC.C.disc uD).symm⟩ hd
  obtain ⟨δ_bd, hδbd_pos, hδbd_sub⟩ :=
    hKbd_cpt.exists_thickening_subset_open (hBD_cl.isOpen_compl.preimage HC.C.disc.contMDiff_extMap.continuous) hKbd_sub
  let δ_min : ℝ := min (δ_inj / 2) (min (δ_core / 2) (δ_bd / 2))
  have hδmin_pos : 0 < δ_min := lt_min (half_pos hδinj_pos) (lt_min (half_pos hδcore_pos) (half_pos hδbd_pos))
  let α : ℝ := min 1 (δ_min / ρ₀)
  have hα0 : 0 < α := lt_min zero_lt_one (div_pos hδmin_pos hρ0_pos)
  have hα1 : α ≤ 1 := min_le_left _ _
  obtain ⟨b_in, C_in, hScaled_eq, hScaled_sub⟩ := p1bStep2_scaleCapNormal C_in0 hα0 hα1
  let ρ_s : ℝ := ρ₀ * α
  have hρs_pos : 0 < ρ_s := mul_pos hρ0_pos hα0
  have hρs_le1 : ρ_s ≤ 1 := by nlinarith
  have hρs_le_δ : ρ_s ≤ δ_min :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hρ0_pos.le).trans_eq (mul_div_cancel₀ _ hρ0_pos.ne')
  have hCin_eq (z : Euc4) : C_in.disc.extMap z =
      HC.C.disc.extMap (euc2ProdToEuc4 (HC.r_in • (euc4ToEuc2Prod z).1, ρ_s • (euc4ToEuc2Prod z).2)) := by
    rw [hScaled_eq z, hCin0_eq]; simp [scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4, ρ_s, mul_smul]
  have hCin_fr_sub : range C_in.disc.framing ⊆ range HC.C.disc.framing := hScaled_sub.trans hCin0_fr
  have hCin_core_eq (u : Euc2) : discCoreMap4D C_in.disc u = discCoreMap4D HC.C.disc (HC.r_in • u) := by
    change C_in.disc.extMap (euc2ProdToEuc4 (u, 0)) = _; rw [hCin_eq, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]; rfl
  have hdist_in (p : StandardHandle) :
      dist (euc2ProdToEuc4 (HC.r_in • p.1.1, ρ_s • p.2.1)) (euc2ProdToEuc4 (HC.r_in • p.1.1, 0)) ≤ ρ_s := by
    rw [dist_eq_norm]
    have h := norm_euc2ProdToEuc4_sub_le (HC.r_in • p.1.1) (ρ_s • p.2.1) (HC.r_in • p.1.1) 0
    rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρs_pos.le] at h
    nlinarith [mem_closedBall_zero_iff.mp p.2.2]
  have hb_disj_base_dual : Disjoint (range b_in.map) (E.T6.baseCarrier ∪ range (D.Q.dual k).framing) := by
    rw [disjoint_left]; rintro _ ⟨p, rfl⟩ hmem
    have hEq : b_in.map p = HC.C.disc.extMap (euc2ProdToEuc4 (HC.r_in • p.1.1.1, ρ_s • p.1.2.1)) := by
      rw [← C_in.disc.agrees_boundary p, ← C_in.disc.extMap_eq p.1, hCin_eq]; simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hEq] at hmem
    refine hδbd_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (HC.r_in • p.1.1.1, 0),
      ⟨(HC.r_in • p.1.1.1, 0), ⟨mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, mem_sphere_zero_iff_norm.mp p.2, mul_one]), rfl⟩, rfl⟩,
      (hdist_in p.1).trans_lt (hρs_le_δ.trans_lt (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδbd_pos)))⟩) hmem
  have hCin_inter_Aout : ∀ y ∈ range C_in.disc.framing, y ∈ A_out → ∃ w : ClosedD2, ‖w.1‖ = 1 ∧ y = C_in.disc.core w := by
    rintro _ ⟨p, rfl⟩ hmem
    have hfp : C_in.disc.framing p = HC.C.disc.extMap (euc2ProdToEuc4 (HC.r_in • p.1.1, ρ_s • p.2.1)) := by
      rw [← C_in.disc.extMap_eq p, hCin_eq]; simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hfp] at hmem
    by_cases hpd : ‖HC.r_in • p.1.1‖ ≤ d₁
    · exfalso; exact hδcore_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (HC.r_in • p.1.1, 0),
        ⟨(HC.r_in • p.1.1, 0), ⟨mem_closedBall_zero_iff.mpr hpd, rfl⟩, rfl⟩,
        (hdist_in p).trans_lt (hρs_le_δ.trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδcore_pos)))⟩) hmem
    · push Not at hpd; obtain ⟨w₀, hw₀_ge, hw₀_eq⟩ := hmem
      have hw₀_ext : HC.C.disc.core w₀ = HC.C.disc.extMap (euc2ProdToEuc4 (w₀.1, 0)) := by rw [← discCoreMap4D_eq_core]; rfl
      rw [hw₀_ext] at hw₀_eq
      have hp_le1 : ‖HC.r_in • p.1.1‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le]; nlinarith [mem_closedBall_zero_iff.mp p.1.2, HC.hrin_lt1]
      have h1W : euc2ProdToEuc4 (HC.r_in • p.1.1, ρ_s • p.2.1) ∈ W_out :=
        hδinj_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (HC.r_in • p.1.1, 0),
          ⟨(HC.r_in • p.1.1, 0), ⟨⟨hpd.le, hp_le1⟩, rfl⟩, rfl⟩,
          (hdist_in p).trans_lt (hρs_le_δ.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδinj_pos)))⟩)
      have h2W : euc2ProdToEuc4 (w₀.1, 0) ∈ W_out :=
        hKout_W ⟨(w₀.1, 0), ⟨⟨hd₁_lt.le.trans hw₀_ge, mem_closedBall_zero_iff.mp w₀.2⟩, rfl⟩, rfl⟩
      have heqp := congrArg euc4ToEuc2Prod (hInj_W h1W h2W hw₀_eq.symm)
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at heqp
      have hv0 : p.2.1 = 0 := smul_right_injective Euc2 hρs_pos.ne' (by simpa using (Prod.mk.inj heqp).2)
      have hu_eq : HC.r_in • p.1.1 = w₀.1 := (Prod.mk.inj heqp).1
      have hp1_norm : ‖p.1.1‖ = 1 := by
        have hge : HC.r_in ≤ HC.r_in * ‖p.1.1‖ := calc
          HC.r_in ≤ ‖w₀.1‖ := hw₀_ge
          _ = ‖HC.r_in • p.1.1‖ := by rw [hu_eq]
          _ = HC.r_in * ‖p.1.1‖ := by rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
        exact le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (by nlinarith)
      exact ⟨p.1, hp1_norm, by rw [hfp, hv0, smul_zero, ← discCoreMap4D_eq_core, hCin_core_eq]; rfl⟩
  have hCin_disj_Aout : ∀ u : ClosedD2, ‖u.1‖ < 1 → C_in.disc.core u ∉ A_out := fun u hu => by
    rw [← discCoreMap4D_eq_core, hCin_core_eq, hAout_eq_raw]
    have he : discCoreMap4D C_in0.disc u.1 = discCoreMap4D HC.C.disc (HC.r_in • u.1) := by
      change C_in0.disc.extMap (euc2ProdToEuc4 (u.1, 0)) = _; rw [hCin0_eq, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]; rfl
    rw [← he]; exact hCin0_disj_raw u.1 hu
  -- `P1BStep2GenericCap` and `discSelfInterSignSum = 0` for `C_in`:
  have hCin_gen : P1BStep2GenericCap P.orient C_in := by
    have hsc_in (u : Euc2) (hu : u ∈ ClosedD2) : HC.r_in • u ∈ ClosedD2 := by
      rw [ClosedD2, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr_pos.le]
      nlinarith [mem_closedBall_zero_iff.mp hu, HC.hrin_lt1]
    have hdp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C_in.disc u = discCoreMap4D C_in.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1 := by
      have hnot1 : ∀ a ∈ ClosedD2, ∀ b ∈ ClosedD2, a ≠ b →
          discCoreMap4D C_in.disc a = discCoreMap4D C_in.disc b → ‖a‖ = 1 → False := by
        intro a ha b hb hab hE ha1; rw [hCin_core_eq, hCin_core_eq] at hE
        have han : ‖HC.r_in • a‖ = HC.r_in := by rw [norm_smul, Real.norm_of_nonneg hr_pos.le, ha1, mul_one]
        have haA : discCoreMap4D HC.C.disc (HC.r_in • a) ∈ A_out :=
          ⟨⟨HC.r_in • a, hsc_in a ha⟩, han.ge, (discCoreMap4D_eq_core HC.C.disc _).symm⟩
        by_cases hbd : ‖HC.r_in • b‖ ≤ HC.d
        · exact HC.core_disj_outer (HC.r_in • b) hbd (hE ▸ haA)
        · push Not at hbd
          have hbr : ‖HC.r_in • b‖ < HC.R := (mem_closedBall_zero_iff.mp (hsc_in b hb)).trans_lt HC.hR_gt1
          have har : ‖HC.r_in • a‖ < HC.R := (mem_closedBall_zero_iff.mp (hsc_in a ha)).trans_lt HC.hR_gt1
          exact hab (smul_right_injective Euc2 hr_pos.ne' (hRaw_inj ⟨by linarith, har⟩ ⟨hbd, hbr⟩
            ((HC.collar_match _ (by linarith) har).symm.trans (hE.trans (HC.collar_match _ hbd hbr)))))
      exact fun u hu v hv huv hEq =>
        ⟨lt_of_le_of_ne (mem_closedBall_zero_iff.mp hu) (hnot1 u hu v hv huv hEq),
         lt_of_le_of_ne (mem_closedBall_zero_iff.mp hv) (hnot1 v hv u hu huv.symm hEq.symm)⟩
    have htr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C_in.disc u = discCoreMap4D C_in.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C_in.disc) (discCoreMap4D C_in.disc) u v := by
      intro u hu v hv huv hEq _
      have hEq' : discCoreMap4D HC.C.disc (HC.r_in • u) = discCoreMap4D HC.C.disc (HC.r_in • v) := by
        rwa [← hCin_core_eq, ← hCin_core_eq]
      have htr0 := HC.generic.transverse (HC.r_in • u) (hsc_in u hu) (HC.r_in • v) (hsc_in v hv)
        (fun h => huv (smul_right_injective Euc2 hr_pos.ne' h)) hEq' hEq'
      let sL : Euc2 →L[ℝ] Euc2 := HC.r_in • ContinuousLinearMap.id ℝ Euc2
      have hsL_surj : Surjective sL := fun y =>
        ⟨HC.r_in⁻¹ • y, by simp [sL, smul_smul, inv_mul_cancel₀ hr_pos.ne']⟩
      have hfun : discCoreMap4D C_in.disc = discCoreMap4D HC.C.disc ∘ sL := funext hCin_core_eq
      have hdiff (w : Euc2) : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D HC.C.disc w) ∘ discCoreMap4D HC.C.disc) w :=
        (contMDiffAt_iff_contDiffAt.mp
          ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp w
            (HC.C.disc.contMDiff_extMap.contMDiffAt.comp w
              (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.contMDiffAt))).differentiableAt (by simp)
      have hrange (w : Euc2) :
          LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D C_in.disc w) ∘ discCoreMap4D C_in.disc) w).toLinearMap =
          LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D HC.C.disc (sL w)) ∘ discCoreMap4D HC.C.disc) (sL w)).toLinearMap := by
        have hch := (hdiff (sL w)).hasFDerivAt.comp w sL.hasFDerivAt
        have hfeq : chartAt Euc4 (discCoreMap4D C_in.disc w) ∘ discCoreMap4D C_in.disc =
            (chartAt Euc4 (discCoreMap4D HC.C.disc (sL w)) ∘ discCoreMap4D HC.C.disc) ∘ sL := by rw [hfun]; rfl
        rw [hfeq, hch.fderiv]
        change LinearMap.range ((fderiv ℝ _ (sL w)).toLinearMap.comp sL.toLinearMap) = _
        rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hsL_surj, Submodule.map_top]
      have hrange2 :
          LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D C_in.disc u) ∘ discCoreMap4D C_in.disc) v).toLinearMap =
          LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D HC.C.disc (sL u)) ∘ discCoreMap4D HC.C.disc) (sL v)).toLinearMap := by
        have hEqs : discCoreMap4D HC.C.disc (sL u) = discCoreMap4D HC.C.disc (sL v) := hEq'
        rw [hEq, hEqs]; exact hrange v
      change LinearMap.range _ ⊔ LinearMap.range _ = ⊤
      rw [hrange u, hrange2]; exact htr0
    have hnt : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C_in.disc u = discCoreMap4D C_in.disc v →
        discCoreMap4D C_in.disc u = discCoreMap4D C_in.disc w → u = v ∨ u = w ∨ v = w := by
      intro u hu v hv w hw huv huw; rw [hCin_core_eq, hCin_core_eq] at huv huw
      rcases HC.generic.no_triple _ (hsc_in u hu) _ (hsc_in v hv) _ (hsc_in w hw) huv huw with h | h | h
      · exact Or.inl (smul_right_injective Euc2 hr_pos.ne' h)
      · exact Or.inr (Or.inl (smul_right_injective Euc2 hr_pos.ne' h))
      · exact Or.inr (Or.inr (smul_right_injective Euc2 hr_pos.ne' h))
    have hfin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C_in.disc.core p.1 = C_in.disc.core p.2}.Finite := by
      let f : ClosedD2 × ClosedD2 → ClosedD2 × ClosedD2 :=
        fun p => (⟨HC.r_in • p.1.1, hsc_in p.1.1 p.1.2⟩, ⟨HC.r_in • p.2.1, hsc_in p.2.1 p.2.2⟩)
      have hf_inj : Injective f := fun p q h => Prod.ext
        (Subtype.ext (smul_right_injective Euc2 hr_pos.ne' (congrArg (fun x => x.1.1) h)))
        (Subtype.ext (smul_right_injective Euc2 hr_pos.ne' (congrArg (fun x => x.2.1) h)))
      refine (HC.generic.dp_fin.preimage hf_inj.injOn).subset fun p hp =>
        ⟨fun h => hp.1 (Subtype.ext (smul_right_injective Euc2 hr_pos.ne' (congrArg Subtype.val h))), ?_⟩
      change HC.C.disc.core ⟨HC.r_in • p.1.1, _⟩ = HC.C.disc.core ⟨HC.r_in • p.2.1, _⟩
      rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, ← hCin_core_eq, ← hCin_core_eq,
        discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hp.2
    exact ⟨hdp_open, htr, hnt, hfin⟩
  have hCin_bal : discSelfInterSignSum P.orient C_in.disc = 0 := by
    obtain ⟨_, C_tmp, _, _, _, _, hL, hR, _, _, _, _, hsi_tmp⟩ :=
      p1bStep2_glue_inner_smoothCap P.orient HC.C HC.hd_pos HC.hd_rin HC.hrin_lt1 HC.hR_gt1
        hρs_pos hρs_le1 HC.collar_match HC.collar_reg hRaw_inj
        C_in C_in hCin_eq Filter.EventuallyEq.rfl hCin_disj_Aout hCin_gen
    have hEq_core : ∀ u ∈ ClosedD2, discCoreMap4D C_tmp.disc u = discCoreMap4D HC.C.disc u := fun u _ => by
      by_cases hu : ‖u‖ ≤ HC.r_in
      · change C_tmp.disc.extMap (euc2ProdToEuc4 (u, 0)) = _; rw [hL u hu]
        change discCoreMap4D C_in.disc (HC.r_in⁻¹ • u) = _
        rw [hCin_core_eq, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      · exact hR u (le_of_not_ge hu)
    have hsi_eq := (l4Disk_preserve_dp_invariants_of_eqCore P.orient HC.C C_tmp hEq_core
      HC.generic.dp_open HC.generic.transverse HC.generic.no_triple).2.2.2
    linarith [HC.balanced]
  let t₀ : E.T6.tower.Terminal := p1bStep2_castTerminal TW.tower_eq t
  have hAout_bdy_mem (w : ClosedD2) (hw1 : ‖w.1‖ = 1) :
      ∃ y ∈ (E.T6.tower.terminalBoundary t₀).support, HC.C.disc.core w = E.T6.Φ y := by
    let z : complexTwoSpace := complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (w.1, 0))
    have hz_eq : complexTwoToEuc4CLE_A8 z = euc2ProdToEuc4 (w.1, 0) := complexTwoToEuc4CLE_A8.apply_symm_apply _
    rw [complexTwoToEuc4CLE_A8_apply] at hz_eq
    have hz_att : z ∈ attachingCircle := attachingCircle_iff.mpr
      ⟨by have hf := congrArg (fun q => (euc4ToEuc2Prod q).1) hz_eq
          simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at hf; rw [← complexToEuc2CLE_A8_norm, hf, hw1],
       by have hs := congrArg (fun q => (euc4ToEuc2Prod q).2) hz_eq
          simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at hs; exact complexToEuc2CLE_A8.injective (by simpa using hs)⟩
    have hbc_eq : TW.T6_tw.tower.terminalBoundary t = E.T6.tower.terminalBoundary t₀ :=
      (p1bStep2_castTerminal_boundary TW.tower_eq t).symm
    let y : complexTwoSpace := (E.T6.tower.terminalBoundary t₀).chart z
    refine ⟨y, ⟨z, hz_att, rfl⟩, ?_⟩
    rw [← discCoreMap4D_eq_core]; change HC.C.disc.extMap (euc2ProdToEuc4 (w.1, 0)) = E.T6.Φ y
    rw [HC.collar_match w.1 (by linarith [HC.hd_rin, HC.hrin_lt1]) (by linarith [HC.hR_gt1])]
    change TW.T6_tw.Φ ((TW.T6_tw.tower.terminalBoundary t).chart z) = E.T6.Φ y
    rw [hbc_eq]; exact TW.phi_eq_on_base (Or.inl (E.T6.tower.outlet_subset t₀ ⟨z, hz_att, rfl⟩))
  -- Step 2: Push Stage-2..6 hits down to opposite-sign Stage-1 pairs.
  have hAout_disj_active : Disjoint A_out (E.T6.Φ '' p1bStep2_towerActiveAboveRoot E.T6.tower) := by
    rw [disjoint_left]; rintro _ ⟨w, hw_ge, rfl⟩ ⟨x, hx_act, hx_eq⟩
    have hx_sub : p1bStep2_towerActiveAboveRoot E.T6.tower ⊆ E.T6.tower.support :=
      (p1bStep2_towerActiveAboveRoot_sub_aboveRoot E.T6.admissible).trans (by
        rw [hT, p1bStep2_towerAboveRoot]; simp only [reduceCtorEq, ↓reduceIte, union_empty]
        exact iUnion_subset fun i => Tower.child_subset h₁ i)
    by_cases hw_lt : ‖w.1‖ < 1
    · exact HC.outer_ann_disj_base w.1 hw_ge hw_lt
        (by rw [discCoreMap4D_eq_core, ← hx_eq]; exact Or.inl (mem_image_of_mem _ (Or.inl (hx_sub hx_act))))
    · obtain ⟨y, hy_supp, hy_eq⟩ := hAout_bdy_mem w (le_antisymm (mem_closedBall_zero_iff.mp w.2) (le_of_not_gt hw_lt))
      have hxy := E.T6.injective (E.T6.base_sub (Or.inl (E.T6.tower.outlet_subset t₀ hy_supp)))
        (E.T6.base_sub (Or.inl (hx_sub hx_act))) (hy_eq.symm.trans hx_eq.symm)
      exact disjoint_left.mp (p1bStep2_terminalBoundary_disj_activeAboveRoot E.T6.admissible t₀) hy_supp (hxy ▸ hx_act)
  have hCin_core_sub : range C_in.disc.core ⊆ range HC.C.disc.core := by
    rintro _ ⟨u, rfl⟩
    refine ⟨⟨HC.r_in • u.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le]; nlinarith [mem_closedBall_zero_iff.mp u.2, HC.hrin_lt1])⟩, ?_⟩
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, hCin_core_eq]
  have hb_disj_higher : ∀ i : r₁.Outlet, Disjoint (range b_in.map) (E.T6.Φ '' (h₁ i).support) := fun i =>
    hb_disj_base_dual.mono_right (subset_union_left.trans' <|
      (image_mono ((Tower.child_subset h₁ i).trans (hT ▸ subset_union_left))).trans subset_union_left)
  obtain ⟨C_in2, pairs, hFr2, hAvoid2, hGerm2, hGen2, hsi2, hCol2, hHigh2,
      hPairs_nd, hPairs_eq, hHits_good, hPairs_opp⟩ :=
    p1bStep2_pushDown_stage6_hits_to_stage1_pairs (R6 k) hT C_in hCin_gen (HC.inner_good_hits C_in hρs_pos hCin_eq)
      ((HC.stage1_clear r₁ h₁ hT).mono_left hCin_core_sub) (HC.collar_L_clear.mono_left hCin_core_sub)
      hAout_cpt hAout_disj_active hb_disj_higher
  -- Step 3: Thin `C_in2` off `K_cl := (collar ∪ L) ∪ higher`, then clear paired Stage-1 hits.
  let K_cl : Set M := (range E.T6.collar.collarMap ∪ E.T6.Φ '' E.T6.L) ∪ ⋃ i : r₁.Outlet, E.T6.Φ '' (h₁ i).support
  have hKcl_cpt : IsCompact K_cl :=
    ((isCompact_range E.T6.collar.isEmbedding.continuous).union
      (E.T6.compactL.image_of_continuousOn (E.T6.smooth.continuousOn.mono (subset_union_right.trans E.T6.base_sub)))).union
      (isCompact_iUnion fun i => (h₁ i).compact_support.image_of_continuousOn
        (E.T6.smooth.continuousOn.mono (((Tower.child_subset h₁ i).trans (hT ▸ Subset.rfl)).trans (subset_union_left.trans E.T6.base_sub))))
  have hKcl_sub_base : K_cl ⊆ E.T6.baseCarrier :=
    union_subset (union_subset subset_union_right ((image_mono subset_union_right).trans subset_union_left))
      (iUnion_subset fun i => (image_mono (((Tower.child_subset h₁ i).trans (hT ▸ Subset.rfl)).trans subset_union_left)).trans subset_union_left)
  obtain ⟨C_in2t, hFr2t_sub, hFr2t_cl, hCore2t_fun, hCore2t_pt, hGerm2t⟩ :=
    p1bStep2_thinNormal_into_open_keep_germ C_in2 hKcl_cpt.isClosed.isOpen_compl
      (disjoint_left.mp (Disjoint.union_right hCol2 (disjoint_iUnion_right.mpr hHigh2)))
      (disjoint_left.mp (hb_disj_base_dual.mono_right (hKcl_sub_base.trans subset_union_left)))
  have hCore2t_eq : C_in2t.disc.core = C_in2.disc.core := DFunLike.ext _ _ hCore2t_pt
  have hsi2t : discSelfInterSignSum P.orient C_in2t.disc = discSelfInterSignSum P.orient C_in2.disc :=
    (l4Disk_preserve_dp_invariants_of_eqCore P.orient C_in2 C_in2t
      (fun u _ => congrFun hCore2t_fun u) hGen2.dp_open hGen2.transverse hGen2.no_triple).2.2.2
  let C_avoid3 : Set M := A_out ∪ K_cl
  have hCA3_dual : Disjoint (range (D.Q.dual k).framing) C_avoid3 :=
    Disjoint.union_right HC.outer_ann_disj_dual.symm
      (Disjoint.union_right (Disjoint.union_right E.dual_collar_clear (audit_p1bStep2_extra_dual_L_clear E))
        (disjoint_iUnion_right.mpr (E.dual_higher_clear r₁ h₁ hT)))
  have hR1_sub_W : r₁.surface.image ⊆ E.T6.W :=
    (r₁.body.trans (Tower.stage h₁)).trans (hT ▸ (subset_union_left.trans E.T6.base_sub))
  have hCA3_inner : Disjoint C_avoid3
      (E.T6.Φ '' r₁.surface.image \ (range E.T6.collar.collarMap ∪ E.T6.Φ '' E.T6.L ∪
        E.T6.Φ '' (r₁.surface.parametrization '' r₁.surface.sites.axisCircles))) := by
    refine Disjoint.union_left ?_ (Disjoint.union_left (disjoint_left.mpr fun _ hy h => h.2 (Or.inl hy)) ?_)
    · rw [disjoint_left]; rintro _ ⟨w, hw_ge, rfl⟩ ⟨⟨x, hx_r1, hx_eq⟩, hx_not⟩
      by_cases hw_lt : ‖w.1‖ < 1
      · exact HC.outer_ann_disj_base w.1 hw_ge hw_lt (by
          rw [discCoreMap4D_eq_core, ← hx_eq]; exact Or.inl (mem_image_of_mem _ (Or.inl (hT ▸ Tower.stage h₁ (r₁.body hx_r1)))))
      · obtain ⟨y, hy_supp, hy_eq⟩ := hAout_bdy_mem w (le_antisymm (mem_closedBall_zero_iff.mp w.2) (le_of_not_gt hw_lt))
        have hxy := E.T6.injective (hR1_sub_W hx_r1) (E.T6.base_sub (Or.inl (E.T6.tower.outlet_subset t₀ hy_supp))) (hx_eq.trans hy_eq)
        let t_att : (Tower.attach r₁ h₁).Terminal := p1bStep2_castTerminal hT t₀
        have hy_att : y ∈ (h₁ t_att.1).support :=
          (h₁ t_att.1).outlet_subset t_att.2 (p1bStep2_castTerminal_boundary hT t₀ ▸ hy_supp)
        exact hx_not (Or.inr ⟨x, p1bStep2_stage1_inter_child_sub_axisCircles hAdm_att t_att.1 ⟨hx_r1, hxy ▸ hy_att⟩, hx_eq⟩)
    · refine disjoint_iUnion_left.mpr fun i => disjoint_left.mpr ?_
      rintro _ ⟨y, hy, rfl⟩ ⟨⟨x, hx_r1, hx_eq⟩, hx_not⟩
      have hxy := E.T6.injective (hR1_sub_W hx_r1) (E.T6.base_sub (Or.inl (hT ▸ Tower.child_subset h₁ i hy))) hx_eq
      exact hx_not (Or.inr ⟨x, p1bStep2_stage1_inter_child_sub_axisCircles hAdm_att i ⟨hx_r1, hxy ▸ hy⟩, hx_eq⟩)
  obtain ⟨C_in3, hGerm3, hFr3, hAvoid3, hR1_clear3, hdp3, htr3, hnt3, hfin3, hsi3⟩ :=
    p1bStep2_stage1_clear_paired_hits_preserving_signSum (R6 k) hT C_in2t
      (by simpa only [hCore2t_fun] using hGen2.dp_open) (by simpa only [hCore2t_fun] using hGen2.transverse)
      (by simpa only [hCore2t_fun] using hGen2.no_triple) (by simpa only [hCore2t_eq] using hGen2.dp_fin)
      pairs hPairs_nd (by simpa only [hCore2t_eq] using hPairs_eq)
      (by simpa only [hCore2t_eq, hCore2t_fun] using hHits_good)
      (by simpa only [hCore2t_eq, hCore2t_fun] using hPairs_opp)
      (hAout_cpt.union hKcl_cpt) hCA3_dual hCA3_inner
      (hb_disj_base_dual.mono_right (subset_union_left.trans' <|
        (image_mono ((r₁.body.trans (Tower.stage h₁)).trans (hT ▸ subset_union_left))).trans subset_union_left))
      (hb_disj_base_dual.mono_right subset_union_right).symm
  have hDisj_outer3 : ∀ u : ClosedD2, ‖u.1‖ < 1 → C_in3.disc.core u ∉ A_out := by
    intro u hu hmem
    have hmf3 : C_in3.disc.core u ∈ range C_in3.disc.framing := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
    have hmf2t : C_in3.disc.core u ∈ range C_in2t.disc.framing := by
      by_contra h; exact disjoint_left.mp hAvoid3 ⟨hmf3, h⟩ (Or.inl hmem)
    have hmf1 : C_in3.disc.core u ∈ range C_in.disc.framing := by
      by_contra h; exact disjoint_left.mp hAvoid2 ⟨hFr2t_sub hmf2t, h⟩ (Or.inl hmem)
    obtain ⟨w, hw1, hEqw⟩ := hCin_inter_Aout _ hmf1 hmem
    have hw_att : (w, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ attachingRegion := mem_sphere_zero_iff_norm.mpr hw1
    have hEq3 : C_in3.disc.core u = C_in3.disc.core w := by
      rw [hEqw]; change C_in.disc.framing _ = C_in3.disc.framing _
      rw [C_in.disc.agrees_boundary ⟨_, hw_att⟩, C_in3.disc.agrees_boundary ⟨_, hw_att⟩]
    linarith [(hdp3 u.1 u.2 w.1 w.2 (fun h => by linarith [h ▸ hw1])
      (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq3)).2]
  have hKcl_clear3 : Disjoint (range C_in3.disc.core) K_cl := by
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ hmem
    have hmf3 : C_in3.disc.core u ∈ range C_in3.disc.framing := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
    have hmf2t : C_in3.disc.core u ∈ range C_in2t.disc.framing := by
      by_contra h; exact disjoint_left.mp hAvoid3 ⟨hmf3, h⟩ (Or.inr hmem)
    exact hFr2t_cl hmf2t hmem
  -- Step 4: Glue `C_in3` back into `HC.C` on `{r_in ≤ ‖u‖}`.
  obtain ⟨b', C', c_norm, hc_pos, hFr', _, hCore_L, hCore_R, hCol', _, hExt_R, hGen', hsi'⟩ :=
    p1bStep2_glue_inner_smoothCap P.orient HC.C HC.hd_pos HC.hd_rin HC.hrin_lt1 HC.hR_gt1
      hρs_pos hρs_le1 HC.collar_match HC.collar_reg hRaw_inj
      C_in C_in3 hCin_eq ((hGerm3.trans hGerm2t).trans hGerm2) hDisj_outer3 ⟨hdp3, htr3, hnt3, hfin3⟩
  have hCore'_sub_Ω : range C'.disc.core ⊆ HC.Ω_star :=
    Set.Subset.trans (fun _ ⟨u, hu⟩ => hu ▸ ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
      (hFr'.trans (union_subset (hFr3.trans (union_subset
        (hFr2t_sub.trans (hFr2.trans (union_subset (hCin_fr_sub.trans HC.framing_sub_Ω) HC.U_sub_Ω)))
        (union_subset HC.U_sub_Ω HC.dual_sub_Ω))) HC.framing_sub_Ω))
  have hOpen_disj : ∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D C'.disc u ∉ TW.T6_tw.baseCarrier := by
    intro u hu; rw [TW.baseCarrier_eq]
    by_cases hur : ‖u‖ ≤ HC.r_in
    · change C'.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ E.T6.baseCarrier; rw [hCore_L u hur]
      let u_in : ClosedD2 := ⟨HC.r_in⁻¹ • u, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_le_iff₀ hr_pos, mul_one]; exact hur)⟩
      change discCoreMap4D C_in3.disc u_in.1 ∉ _; rw [discCoreMap4D_eq_core]
      rintro (⟨y, hyT | hyL, hy_eq⟩ | hyC)
      · rw [hT, Tower.support, r₁.support_of_single_sheet (by simp)] at hyT
        rcases hyT with hy1 | hyH
        · exact disjoint_left.mp hR1_clear3 (mem_range_self u_in) ⟨y, hy1, hy_eq⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hyH
          exact disjoint_left.mp hKcl_clear3 (mem_range_self u_in) (Or.inr (mem_iUnion.mpr ⟨i, ⟨y, hi, hy_eq⟩⟩))
      · exact disjoint_left.mp hKcl_clear3 (mem_range_self u_in) (Or.inl (Or.inr ⟨y, hyL, hy_eq⟩))
      · exact disjoint_left.mp hKcl_clear3 (mem_range_self u_in) (Or.inl (Or.inl hyC))
    · change C'.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ E.T6.baseCarrier
      rw [hCore_R u (le_of_not_ge hur)]; exact HC.outer_ann_disj_base u (le_of_not_ge hur) hu
  -- Step 5: `normalBlock4D_A8` scales by `c_norm > 0`, preserving `A_det_pos`, `θ_cos`, `θ_sin`.
  have hNB_scale (u : Euc2) (hlo : HC.r_in < ‖u‖) (hhi : ‖u‖ < HC.R) :
      normalBlock4D_A8 (fderiv ℝ (HC.Φ_inv ∘ C'.disc.extMap) (euc2ProdToEuc4 (u, 0))) =
        c_norm • normalBlock4D_A8 (fderiv ℝ (HC.Φ_inv ∘ HC.C.disc.extMap) (euc2ProdToEuc4 (u, 0))) := by
    have huU : euc2ProdToEuc4 (u, 0) ∈ HC.U_col :=
      HC.hAnn_sub_U ⟨by simpa using HC.hd_rin.trans hlo, by simpa using hhi, by simpa using HC.hεcol⟩
    have huV : HC.C.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ HC.V_col := by
      rw [HC.collar_match u (HC.hd_rin.trans hlo) hhi]; exact HC.hΦcol_maps huU
    have hH_diff : DifferentiableAt ℝ (HC.Φ_inv ∘ HC.C.disc.extMap) (euc2ProdToEuc4 (u, 0)) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((HC.hΦinv_cd.contMDiffAt (HC.hVcol_o.mem_nhds huV)).comp _ HC.C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hO_nhds : {q : Euc4 | HC.r_in < ‖(euc4ToEuc2Prod q).1‖} ∈ 𝓝 (euc2ProdToEuc4 (u, 0)) :=
      (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).mem_nhds
        (by simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hlo)
    refine p1bStep2_normalBlock_comp_ballDiffeo hH_diff (Filter.eventuallyEq_of_mem hO_nhds fun q hq => ?_)
    change HC.Φ_inv (C'.disc.extMap q) = _
    conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod q]
    rw [hExt_R _ _ hq]; rfl
  have hTrig_scale (x a b : ℝ) :
      c_norm * x / Real.sqrt ((c_norm * a) ^ 2 + (c_norm * b) ^ 2) = x / Real.sqrt (a ^ 2 + b ^ 2) := by
    have hsq : (c_norm * a) ^ 2 + (c_norm * b) ^ 2 = c_norm ^ 2 * (a ^ 2 + b ^ 2) := by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg c_norm), Real.sqrt_sq hc_pos.le]
    exact mul_div_mul_left x (Real.sqrt (a ^ 2 + b ^ 2)) hc_pos.ne'
  exact ⟨{
    b := b', C := C', Ω_star := HC.Ω_star, Ω_open := HC.Ω_open, Ω_ctrl := HC.Ω_ctrl
    Ω_disj_obs := HC.Ω_disj_obs, Ω_disj_foreign := HC.Ω_disj_foreign, core_sub_Ω := hCore'_sub_Ω
    U_col := HC.U_col, V_col := HC.V_col, Φ_inv := HC.Φ_inv, hUcol_o := HC.hUcol_o, hVcol_o := HC.hVcol_o
    d := HC.r_in, R := HC.R, ε_col := HC.ε_col, hd_pos := hr_pos, hd_lt1 := HC.hrin_lt1
    hR_gt1 := HC.hR_gt1, hεcol := HC.hεcol
    hAnn_sub_U := fun _ hq => HC.hAnn_sub_U ⟨HC.hd_rin.trans hq.1, hq.2.1, hq.2.2⟩
    hΦcol_cd := HC.hΦcol_cd, hΦcol_bij := HC.hΦcol_bij, hΦcol_maps := HC.hΦcol_maps
    hΦinv_cd := HC.hΦinv_cd, hΦ_left := HC.hΦ_left, hΦ_right := HC.hΦ_right
    collar_match := hCol', generic := hGen', balanced := by rw [hsi', hsi3, hsi2t, hsi2, hCin_bal]
    open_core_disj_own := hOpen_disj, θ := HC.θ
    A_det_pos := fun u hlo hhi => by
      rw [hNB_scale u hlo hhi]; change 0 < LinearMap.det (c_norm • (normalBlock4D_A8 _).toLinearMap)
      rw [LinearMap.det_smul]; exact mul_pos (pow_pos hc_pos _) (HC.A_det_pos u (HC.hd_rin.trans hlo) hhi)
    θ_cd := HC.θ_cd.mono (by exact fun _ hu => ⟨HC.hd_rin.trans hu.1, hu.2⟩)
    θ_cos := fun u hlo hhi => by
      dsimp only; rw [hNB_scale u hlo hhi]
      simp only [smul_apply, PiLp.smul_apply, smul_eq_mul]; rw [hTrig_scale]
      exact HC.θ_cos u (HC.hd_rin.trans hlo) hhi
    θ_sin := fun u hlo hhi => by
      dsimp only; rw [hNB_scale u hlo hhi]
      simp only [smul_apply, PiLp.smul_apply, smul_eq_mul]; rw [hTrig_scale]
      exact HC.θ_sin u (HC.hd_rin.trans hlo) hhi }⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_sub3b_clearTwistedStage6Hits_uncond
