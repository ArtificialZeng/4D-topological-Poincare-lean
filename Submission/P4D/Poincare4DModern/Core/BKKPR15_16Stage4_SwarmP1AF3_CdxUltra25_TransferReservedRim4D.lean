import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_TransferReserveBeforeStage14D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_62D_LiteralDonorRimCollar4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
An extension of the *actual transverse* donor (not the free low sweep):
on the jointly selected Stage-1 handoff, the half-normal donor has a
positive inward full-framed collar clear of all actual Stage-1 carriers
and both cap walls, with exact common rim. The book guide cannot reach
the protected receiving pole; this collar supplies a separate legitimate
receiving rim. It does not construct the incoming finger tube.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {l : Qv.Q.S.κ} {sgn : Bool} {α w : ℝ}
  {ha : |α| ≤ 1/16} {hw : 0 < w} {hw' : w ≤ 1/32}

private lemma scaleHalf_mem_full {z : Euc4} (hz : z ∈ swarmFullThickTorus4D) :
    torusNormalScale (1/2) z ∈ swarmFullThickTorus4D := by
  obtain ⟨θ,φ,v,hθ,hφ,hv,rfl⟩ := hz
  rw [torusNormalScale_torusThickMap hθ hφ hv]
  refine ⟨θ,φ,(1/2:ℝ) • v,hθ,hφ,?_,rfl⟩
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
  linarith

private lemma swarmFullThickTorus4D_subset_openDom_full :
    swarmFullThickTorus4D ⊆ torusThickOpenDom :=
  fun _ hz => (swarmFullThickTorus4D_subset_openDom hz).1

private lemma donorLevel_sub_full (d : ℝ) :
    cdxUltra25_donorLevel d ⊆ swarmFullThickTorus4D := by
  rintro _ ⟨⟨p,v⟩,_,rfl⟩
  exact ⟨p.1.1,p.2.1,v.1,mem_sphere_zero_iff_norm.mp p.1.2,
    mem_sphere_zero_iff_norm.mp p.2.2,mem_closedBall_zero_iff.mp v.2,rfl⟩

/-- A positive collar extension of the actual literal half-normal
transverse donor, on any chosen S1 already satisfying the precise
clearances from the joint selection theorem. The full normal disk is
retained in its parameter domain, and the intersection is exactly the
framed standard rim. -/
theorem cdxUltra25_transfer_reserved_actual_rim
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α w ha hw hw')
    (hStage : ∀ k, Disjoint ((T.torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D)
      (S1.T k).stage.toThickened.thickening)
    (hWall : Disjoint ((T.torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D)
      (v0AllCapBdy Qv)) :
    let F := T.torusMap ∘ torusNormalScale (1/2)
    let B := F '' modelPuncturedTorus4D
    let H := F ∘ torusChordMap
    ∃ d : ℝ, 0 < d ∧ d < 1/16 ∧ InjOn H (cdxUltra25_literalDonorCollarDom d) ∧
      H '' cdxUltra25_literalDonorCollarDom d ∩ B = H '' cdxUltra25_literalDonorRimDom ∧
      (∀ k, Disjoint (B ∪ H '' cdxUltra25_literalDonorCollarDom d)
        (S1.T k).stage.toThickened.thickening) ∧
      Disjoint (B ∪ H '' cdxUltra25_literalDonorCollarDom d) (v0AllCapBdy Qv) ∧
      HasControlDiameter r (stage4PieceRadius_A3 η) (B ∪ H '' cdxUltra25_literalDonorCollarDom d) := by
  intro F B H
  let Z := (⋃ k, (S1.T k).stage.toThickened.thickening) ∪ v0AllCapBdy Qv
  have hZ : IsClosed Z :=
    ((extra05E_stage1_thickening_lf S1).isClosed_iUnion fun k =>
      (S1.T k).stage.toThickened.isCompact_thickening.isClosed).union (v0AllCapBdy_isClosed Qv)
  have hBZ : Disjoint B Z := (disjoint_iUnion_right.mpr hStage).union_right hWall
  let X := (BoundaryS1 × BoundaryS1) × ClosedD2
  let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0:Euc2) 1)
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  let f : X → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2.1
  have hf (p : X) : f p ∈ swarmFullThickTorus4D :=
    ⟨_,_,_,mem_sphere_zero_iff_norm.mp p.1.1.2,mem_sphere_zero_iff_norm.mp p.1.2.2,
      mem_closedBall_zero_iff.mp p.2.2,rfl⟩
  have hfc : Continuous f := s32c_torusThickMap_continuous.comp
    (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hFcon : ContinuousOn F swarmFullThickTorus4D :=
    T.htor_cd.continuousOn.comp
      ((contDiffOn_torusNormalScale (1/2)).continuousOn.mono swarmFullThickTorus4D_subset_openDom_full)
      (fun _ hz => T.htor_dom_full (scaleHalf_mem_full hz))
  let Bad := (F ∘ f) ⁻¹' Z
  have hBad : IsCompact Bad := (hZ.preimage (hFcon.comp_continuous hfc hf)).isCompact
  let score : X → ℝ := fun p => cdxUltra25_donorScore p.1
  have hs : Continuous score :=
    ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
      (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)).comp continuous_fst
  obtain ⟨d,hd,hd',hKeep⟩ : ∃ d : ℝ, 0 < d ∧ d < 1/16 ∧
      ∀ p : X, d ≤ score p → F (f p) ∉ Z := by
    by_cases hN : Bad.Nonempty
    · obtain ⟨p,hp,hmax⟩ := hBad.exists_isMaxOn hN hs.continuousOn
      have hlt : score p < 1/16 := by
        by_contra! h
        have hpB : f p ∈ modelPuncturedTorus4D := ⟨p,⟨h,trivial⟩,rfl⟩
        exact Set.disjoint_left.mp hBZ ⟨_,hpB,rfl⟩ hp
      have hge : 0 ≤ score p := by unfold score cdxUltra25_donorScore; positivity
      refine ⟨(score p+1/16)/2,by linarith,by linarith,?_⟩
      intro q hq hqZ
      have hh := hmax (show q ∈ Bad from hqZ)
      change score q ≤ score p at hh
      linarith
    · exact ⟨1/32,by norm_num,by norm_num,fun _ _ h => hN ⟨_,h⟩⟩
  have hInj : InjOn F (cdxUltra25_donorLevel d) := by
    intro x hx y hy h
    apply torusNormalScale_injOn (show (0:ℝ)<1/2 by norm_num) (by norm_num)
      (swarmFullThickTorus4D_subset_openDom_full (donorLevel_sub_full d hx))
      (swarmFullThickTorus4D_subset_openDom_full (donorLevel_sub_full d hy))
    exact T.htor_inj_full (scaleHalf_mem_full (donorLevel_sub_full d hx))
      (scaleHalf_mem_full (donorLevel_sub_full d hy)) h
  obtain ⟨hHI,hRim,hsub⟩ := cdxUltra25_literalDonor_exactRim hd'.le F hInj
  have hDis : Disjoint (F '' cdxUltra25_donorLevel d) Z := by
    rw [Set.disjoint_left]
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩ hbad
    exact hKeep p hp.1 hbad
  have hsmall : HasControlDiameter r (stage4PieceRadius_A3 η) (F '' cdxUltra25_donorLevel d) := by
    apply T.small.mono
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,scaleHalf_mem_full (donorLevel_sub_full d hz),rfl⟩
  refine ⟨d,hd,hd',hHI,hRim,?_,?_,hsmall.mono hsub⟩
  · intro k
    exact hDis.mono hsub ((subset_iUnion (fun k => (S1.T k).stage.toThickened.thickening) k).trans
      subset_union_left)
  · exact hDis.mono hsub subset_union_right

#print axioms cdxUltra25_transfer_reserved_actual_rim
end Poincare4DModern.Core
