import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_MeridianForeignClear4D

set_option maxSynthPendingDepth 3

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep η_tor η_branch η_arm η_body : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W}

/-- Compact glued source piece closure near the puncture. -/
def cdxUltra25_nearPuncture : Set Euc4 :=
  modelPuncturedTorus4D ∩ {z | ‖torusThickInvTheta z - torusBaseE0‖^2 +
    ‖torusThickInvPhi z - torusBaseE0‖^2 ≤ (5/16 : ℝ)^2}

theorem cdxUltra25_nearPuncture_compact : IsCompact cdxUltra25_nearPuncture := by
  have : CompactSpace modelPuncturedTorus4D :=
    isCompact_iff_compactSpace.mp SwarmV5.swarm_isCompact_modelPuncturedTorus4D
  have hθ : ContinuousOn torusThickInvTheta torusThickOpenDom :=
    continuous_fst.comp_continuousOn contDiffOn_torusThickInv.continuousOn
  have hφ : ContinuousOn torusThickInvPhi torusThickOpenDom :=
    (continuous_fst.comp continuous_snd).comp_continuousOn contDiffOn_torusThickInv.continuousOn
  have hFun : ContinuousOn (fun z => ‖torusThickInvTheta z - torusBaseE0‖^2 +
      ‖torusThickInvPhi z - torusBaseE0‖^2) torusThickOpenDom :=
    ((hθ.sub continuousOn_const).norm.pow 2).add ((hφ.sub continuousOn_const).norm.pow 2)
  have hCont : Continuous (fun z : modelPuncturedTorus4D =>
      ‖torusThickInvTheta z.1 - torusBaseE0‖^2 + ‖torusThickInvPhi z.1 - torusBaseE0‖^2) :=
    hFun.comp_continuous continuous_subtype_val fun z => modelPuncturedTorus4D_subset_openDom z.2
  let S : Set modelPuncturedTorus4D := {z | ‖torusThickInvTheta z.1 - torusBaseE0‖^2 +
    ‖torusThickInvPhi z.1 - torusBaseE0‖^2 ≤ (5/16 : ℝ)^2}
  have hS : IsCompact S := (isClosed_le hCont continuous_const).isCompact
  have hEq : Subtype.val '' S = cdxUltra25_nearPuncture := by
    ext z
    constructor
    · rintro ⟨q,hq,rfl⟩; exact ⟨q.2,hq⟩
    · rintro ⟨hz,hd⟩; exact ⟨⟨z,hz⟩,hd,rfl⟩
  rw [← hEq]
  exact hS.image continuous_subtype_val

/-- Actual glued torus lies in compact near-puncture part or raw shell. -/
theorem cdxUltra25_glued_torus_sub_near_or_shell
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : CdxUltra25WideBranchBodyDataGen η_body GN x)
    (j : Fin B.g) :
    let p : S2BPuncIdx Sel := ⟨x,B.puncEquiv j⟩
    let T := (GN.glued p).torusMap B.ρ_x
    let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
    T '' modelPuncturedTorus4D ⊆ T '' cdxUltra25_nearPuncture ∪ F '' swarmFullThickTorus4D := by
  dsimp only
  let p : S2BPuncIdx Sel := ⟨x,B.puncEquiv j⟩
  let T := (GN.glued p).torusMap B.ρ_x
  let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
  have hρ := (B.hρx_le j).trans (GN.hρcap_le_max p)
  rintro _ ⟨z,hz,rfl⟩
  by_cases hnear : z ∈ cdxUltra25_nearPuncture
  · exact Or.inl ⟨z,hnear,rfl⟩
  · have hFar : ¬ (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5/16) := by
      rintro ⟨hd,hr⟩
      apply hnear
      refine ⟨hz,?_⟩
      change ‖torusThickInvTheta z - torusBaseE0‖^2 + ‖torusThickInvPhi z - torusBaseE0‖^2 ≤ _
      rw [← SwarmV5.torusChordInv_fst_norm_sq hd]
      exact pow_le_pow_left₀ (norm_nonneg _) hr.le 2
    apply Or.inr
    apply GN.hOuter_sub_shell p
    rw [GN.hOuter_eq p]
    rcases (GN.glued p).houter_torus_sub B.hρx0 hρ z hz hFar with h|h
    · exact Or.inl h
    · apply Or.inr
      rcases h with ⟨u,⟨w,hw,rfl⟩,heu⟩
      exact ⟨_,⟨w,⟨hw.1,hw.2.1,hw.2.2.trans (B.hρx_le j)⟩,rfl⟩,heu⟩

/-- Meridian boundary is disjoint from its actual retained base. -/
theorem cdxUltra25_wide_meridian_boundary_disj_retained
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : CdxUltra25WideBranchBodyDataGen η_body GN x) (j : Fin B.g) :
    Disjoint (Set.range (B.bB j).map)
      (B.C'.disc.framing '' {q : StandardHandle | ∀ k : Fin B.g,
        (GN.glued ⟨x,B.puncEquiv k⟩).r ≤ ‖(q.1 : Euc 2)-((B.puncEquiv k).1 : Euc 2)‖}) := by
  let p : S2BPuncIdx Sel := ⟨x,B.puncEquiv j⟩
  let T := (GN.glued p).torusMap B.ρ_x
  let u := ((B.puncEquiv j).1 : Euc 2)
  let δ := (GN.glued p).r
  have hδ : 0 < δ := (GN.glued p).hr_pos
  have hρ := (B.hρx_le j).trans (GN.hρcap_le_max p)
  rw [Set.disjoint_left]
  rintro z ⟨b,hb⟩ ⟨q,hq,hqz⟩
  have hBtor : T (torusBasisBMap b) = z := (B.hbB_eq j b).symm.trans hb
  have hMem : z ∈
      (B.C'.disc.extMap '' (handleToEuc4 '' {q : StandardHandle | ∀ k : Fin B.g,
        (GN.glued ⟨x,B.puncEquiv k⟩).r ≤ ‖(q.1 : Euc 2)-((B.puncEquiv k).1 : Euc 2)‖})) ∩
      (T '' modelPuncturedTorus4D) :=
    ⟨⟨_,⟨q,hq,rfl⟩,(B.C'.disc.extMap_eq q).trans hqz⟩,
      ⟨_,(cdxUltra25_basisB_model_far b).1,hBtor⟩⟩
  rw [B.hbase_inter_torus j] at hMem
  obtain ⟨_,⟨q',hq',rfl⟩,hq'z⟩ := hMem
  change ‖(q'.1 : Euc 2)-u‖ = δ at hq'
  let a : BoundaryS1 := ⟨δ⁻¹ • ((q'.1 : Euc 2)-u), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hδ.le),hq',inv_mul_cancel₀ hδ.ne'])⟩
  let b' : attachingRegion := ⟨(⟨a.1,mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp a.2).le⟩,q'.2),a.2⟩
  have hu : u + δ • a.1 = (q'.1 : Euc 2) := by
    dsimp [a]; rw [smul_smul,mul_inv_cancel₀ hδ.ne',one_smul]; abel
  let seam := (GN.glued p).seamParam a
  have hG := B.hseam_glue j b'
  change B.C'.disc.extMap (euc2ProdToEuc4 (u + δ • a.1,q'.2.1)) =
    T (torusThickMap seam.1.1.1 seam.1.2.1 q'.2.1) at hG
  rw [hu] at hG
  have hGeq : T (torusThickMap seam.1.1.1 seam.1.2.1 q'.2.1) = z :=
    hG.symm.trans hq'z
  have hMod : torusThickMap seam.1.1.1 seam.1.2.1 q'.2.1 ∈ modelPuncturedTorus4D :=
    ⟨(seam.1,q'.2),⟨seam.2.ge,trivial⟩,rfl⟩
  have hEq := (GN.glued p).htor_inj B.hρx0 hρ hMod (cdxUltra25_basisB_model_far b).1
    (hGeq.trans hBtor.symm)
  have hFar := (cdxUltra25_basisB_model_far b).2
  rw [← hEq] at hFar
  obtain ⟨hθ,hφ,_⟩ := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp seam.1.1.2)
    (mem_sphere_zero_iff_norm.mp seam.1.2.2) (mem_closedBall_zero_iff.mp q'.2.2)
  rw [hθ,hφ] at hFar
  have hSeam : ‖seam.1.1.1-torusBaseE0‖^2 + ‖seam.1.2.1-torusBaseE0‖^2 = 1/16 := seam.2
  linarith

#print axioms cdxUltra25_nearPuncture_compact
#print axioms cdxUltra25_glued_torus_sub_near_or_shell
#print axioms cdxUltra25_wide_meridian_boundary_disj_retained
end Poincare4DModern.Core
