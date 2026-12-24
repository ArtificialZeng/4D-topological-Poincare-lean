import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_68_ThinTransverseReserve4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_UniqueDonorPole4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ThinBodyModel4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
A literal positive-width parametrization of the transfer donor. The full-width
obstruction concerns the outer radial normal boundary, not the central core.
Thinning does not change the angular puncture or the core, and the entire
thinned literal body avoids both original attaching-region walls and all
original Whitney cores. This does not assert clearance of the full retained
Stage-1 framing or the prescribed glued necks.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- The original full-width B attaching region lies at normal radius one. -/
theorem cdxUltra25_transfer_BSeam_normV (p : attachingRegion) :
    ‖torusThickInvV (torusBasisBMap p)‖ = 1 := by
  unfold torusBasisBMap
  have hθ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D,norm_torusAntiE0]
  have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D,norm_torusAntiE0]
  rw [(torusThickInv_leftInverse hθ (mem_sphere_zero_iff_norm.mp p.2) hv.le).2.2,hv]

/-- At positive width no bigger than one half, the complete literal punctured
model maps into the half-normal domain, not merely the zero section. -/
theorem cdxUltra25_transfer_thin_in_halfNormal {d : ℝ}
    (hd : 0 < d) (hd2 : d ≤ 1/2) :
    torusNormalScale d '' modelPuncturedTorus4D ⊆ cdxUltra25B_halfNormalPuncturedModel := by
  rintro _ ⟨_,⟨⟨⟨θ,φ⟩,v⟩,⟨hq,_⟩,rfl⟩,rfl⟩
  rw [torusNormalScale_torusThickMap (mem_sphere_zero_iff_norm.mp θ.2)
    (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)]
  refine ⟨((θ,φ),d • v.1),⟨hq,?_⟩,rfl⟩
  rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg hd.le]
  exact (mul_le_of_le_one_right hd.le (mem_closedBall_zero_iff.mp v.2)).trans hd2

/-- Even keeping the complete zero-section does not retain any of the
original B-seam parameter values: every positive normal thinning of
radius strictly below one removes them. -/
theorem cdxUltra25_transfer_thin_disj_BSeam {d : ℝ}
    (hd : 0 < d) (hd1 : d < 1) :
    Disjoint (torusNormalScale d '' modelPuncturedTorus4D) (Set.range torusBasisBMap) := by
  rw [Set.disjoint_left]
  rintro _ hz ⟨p,rfl⟩
  have hn := torusNormalScale_normV_le hd hd1.le hz
  rw [cdxUltra25_transfer_BSeam_normV] at hn
  exact (not_le_of_gt hd1) hn

section Actual

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {l : Qv.Q.S.κ} {sgn : Bool} {α w : ℝ}
  {ha : |α| ≤ 1/16} {hw : 0 < w} {hw' : w ≤ 1/32}

/-- The puncture excludes the unique angular parameter with a Whitney-core
hit, independently of the actual normal frame (including full width). -/
theorem cdxUltra25_transfer_puncture_clear_all_WhitneyCores
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α w ha hw hw')
    (m : Qv.Q.S.κ) :
    Disjoint (T.torusMap '' modelPuncturedTorus4D)
      (Set.range (Qv.Q.S.whitney m).core) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_,⟨⟨⟨θ,φ⟩,v⟩,⟨hp,_⟩,rfl⟩,rfl⟩ ⟨u,he⟩
  obtain ⟨_,hθ,hφ⟩ := cdxAstra25_full_donor_hit_angles T θ φ v u he
  change (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 at hp
  rw [hθ,hφ] at hp
  norm_num at hp

/-- The normal-thinned literal donor map has actual smooth regular chart
data on an open neighborhood covering the complete standard model. It
retains the original punctured zero-section and avoids both cap walls
as well as all Whitney cores. -/
theorem cdxUltra25_transfer_thinLiteral_regular_clear
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (hα0 : 0 < α) (hα200 : α ≤ 1/200) (hw8 : w ≤ α/8)
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α w ha hw hw')
    {d : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) :
    let F := T.torusMap ∘ torusNormalScale d
    ∃ U : Set Euc4, IsOpen U ∧ modelPuncturedTorus4D ⊆ U ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U ∧
      (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) ∧
      InjOn F modelPuncturedTorus4D ∧
      F '' modelPuncturedTorusCore = T.torusMap '' modelPuncturedTorusCore ∧
      Disjoint (F '' modelPuncturedTorus4D) (v0AllCapBdy Qv) ∧
      (∀ m, Disjoint (F '' modelPuncturedTorus4D) (Set.range (Qv.Q.S.whitney m).core)) ∧
      HasControlDiameter r (stage4PieceRadius_A3 η) (F '' modelPuncturedTorus4D) := by
  intro F
  let U := torusThickOpenDom ∩ torusNormalScale d ⁻¹' T.torusOpenDom
  have hd1 : d ≤ 1 := hd2.trans (by norm_num)
  have hPsub : torusNormalScale d '' modelPuncturedTorus4D ⊆ modelPuncturedTorus4D := by
    rintro _ ⟨z,hz,rfl⟩
    exact torusNormalScale_mem_torus hd hd1 hz
  have hFsub : F '' modelPuncturedTorus4D ⊆ T.torusMap '' modelPuncturedTorus4D := by
    rw [show F = T.torusMap ∘ torusNormalScale d from rfl, Set.image_comp]
    exact image_mono hPsub
  have hFullSub : F '' modelPuncturedTorus4D ⊆ T.torusMap '' swarmFullThickTorus4D :=
    hFsub.trans (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D)
  refine ⟨U,?_,?_,?_,?_,?_,?_,?_,
    fun m => (cdxUltra25_transfer_puncture_clear_all_WhitneyCores T m).mono_left hFsub,
    T.small.mono hFullSub⟩
  · exact (contDiffOn_torusNormalScale d).continuousOn.isOpen_inter_preimage
      isOpen_torusThickOpenDom T.htor_open
  · intro z hz
    exact ⟨modelPuncturedTorus4D_subset_openDom hz,
      T.htor_dom_full (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
        (torusNormalScale_mem_torus hd hd1 hz))⟩
  · exact T.htor_cd.comp ((contDiffOn_torusNormalScale d).contMDiffOn.mono inter_subset_left)
      fun _ hz => hz.2
  · intro z hz
    let c := chartAt Euc4 (T.torusMap (torusNormalScale d z))
    have hc : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ c (T.torusMap (torusNormalScale d z)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    have hcd : ContDiffAt ℝ ∞ (c ∘ T.torusMap) (torusNormalScale d z) :=
      contMDiffAt_iff_contDiffAt.mp
        (hc.comp _ (T.htor_cd.contMDiffAt (T.htor_open.mem_nhds hz.2)))
    have hs : ContDiffAt ℝ ∞ (torusNormalScale d) z :=
      (contDiffOn_torusNormalScale d).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.1)
    change Function.Bijective (fderiv ℝ ((c ∘ T.torusMap) ∘ torusNormalScale d) z)
    rw [fderiv_comp z (hcd.differentiableAt (by simp)) (hs.differentiableAt (by simp))]
    exact (T.htor_bij _ hz.2).comp (torusNormalScale_bijective_fderiv hd hd1 hz.1)
  · intro x hx y hy he
    exact torusNormalScale_injOn hd hd1 (modelPuncturedTorus4D_subset_openDom hx)
      (modelPuncturedTorus4D_subset_openDom hy) (T.htor_inj_full
        (modelPuncturedTorus4D_subset_swarmFullThickTorus4D (torusNormalScale_mem_torus hd hd1 hx))
        (modelPuncturedTorus4D_subset_swarmFullThickTorus4D (torusNormalScale_mem_torus hd hd1 hy)) he)
  · rw [show F = T.torusMap ∘ torusNormalScale d from rfl, Set.image_comp,torusNormalScale_core_image]
  · apply (cdxUltra25B_lift_halfNormal_clear_fullCapBdy hFull hα0 hα200 hw hw8 T).mono_left
    rw [show F = T.torusMap ∘ torusNormalScale d from rfl, Set.image_comp]
    exact image_mono (cdxUltra25_transfer_thin_in_halfNormal hd hd2)

/-- Exact obstruction, independent of the full-width wall: a positive normal
thinning of the unchanged punctured donor avoids an arbitrary closed obstacle
if and only if its fixed punctured core is already clear of that obstacle. -/
theorem cdxUltra25_transfer_exists_thin_clear_iff_core_clear
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α w ha hw hw')
    {Z : Set M} (hZ : IsClosed Z) :
    (∃ d : ℝ, 0 < d ∧ d ≤ 1 / 2 ∧
      Disjoint ((T.torusMap ∘ torusNormalScale d) '' modelPuncturedTorus4D) Z) ↔
      Disjoint (T.torusMap '' modelPuncturedTorusCore) Z := by
  constructor
  · rintro ⟨d,hd,hd2,hdis⟩
    have hcoreSub : modelPuncturedTorusCore ⊆ modelPuncturedTorus4D := by
      rintro _ ⟨q,hq,rfl⟩
      exact ⟨(q,⟨0,mem_closedBall_self zero_le_one⟩),⟨hq,trivial⟩,rfl⟩
    have h := hdis.mono_left (image_mono hcoreSub)
    rw [Set.image_comp,torusNormalScale_core_image] at h
    exact h
  · intro hclear
    let X := {q : BoundaryS1 × BoundaryS1 // q ∈ torusPunctured2D}
    let : CompactSpace X := isCompact_iff_compactSpace.mp v0_isCompact_torusPunctured2D
    let f : X × ClosedD2 → Euc4 := fun p =>
      torusThickMap p.1.1.1.1 p.1.1.2.1 p.2.1
    have hf (p : X × ClosedD2) : f p ∈ modelPuncturedTorus4D :=
      ⟨(p.1.1,p.2),⟨p.1.2,trivial⟩,rfl⟩
    have hfc : Continuous f := s32c_torusThickMap_continuous.comp
      (((continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))).prodMk
        (continuous_subtype_val.comp continuous_snd))
    let F : C(X × ClosedD2,M) := ⟨T.torusMap ∘ f,
      T.htor_cd.continuousOn.comp_continuous hfc fun p =>
        T.htor_dom_full (modelPuncturedTorus4D_subset_swarmFullThickTorus4D (hf p))⟩
    have hC (q : X) : F (q,⟨0,mem_closedBall_self zero_le_one⟩) ∉ Z :=
      fun hz => Set.disjoint_left.mp hclear ⟨_,⟨q.1,q.2,rfl⟩,rfl⟩ hz
    obtain ⟨e,he,havoid⟩ := SwarmV5.swarm_guide_normal_thinning_avoids_closed F hZ hC
    let d := min (1 / 2 : ℝ) (e / 2)
    have hd : 0 < d := lt_min (by norm_num) (half_pos he)
    have hd2 : d ≤ 1 / 2 := min_le_left _ _
    have hde : d < e := (min_le_right ..).trans_lt (by linarith)
    refine ⟨d,hd,hd2,Set.disjoint_left.mpr ?_⟩
    rintro y ⟨_,⟨⟨⟨θ,φ⟩,v⟩,⟨hq,_⟩,rfl⟩,rfl⟩ hz
    have hv : ‖d • v.1‖ ≤ d := by
      rw [norm_smul,Real.norm_of_nonneg hd.le]
      exact mul_le_of_le_one_right hd.le (mem_closedBall_zero_iff.mp v.2)
    let v' : ClosedD2 := ⟨d • v.1, mem_closedBall_zero_iff.mpr (hv.trans (hd2.trans (by norm_num)))⟩
    have hbad := havoid ⟨(θ,φ),hq⟩ v' (hv.trans_lt hde)
    apply hbad
    change T.torusMap (torusThickMap θ.1 φ.1 (d • v.1)) ∈ Z
    simpa only [Function.comp_apply,torusNormalScale_torusThickMap
      (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
      (mem_closedBall_zero_iff.mp v.2)] using hz

end Actual

#print axioms cdxUltra25_transfer_exists_thin_clear_iff_core_clear
#print axioms cdxUltra25_transfer_BSeam_normV
#print axioms cdxUltra25_transfer_thin_in_halfNormal
#print axioms cdxUltra25_transfer_thin_disj_BSeam
#print axioms cdxUltra25_transfer_puncture_clear_all_WhitneyCores
#print axioms cdxUltra25_transfer_thinLiteral_regular_clear

end Poincare4DModern.Core
