import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02G_CountableExteriorTubeFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02_SpliceRimsTo02F1AndTopCaps4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Pairwise disjoint exterior tubes for both flanks of all selected crossings. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private partnerBase_finite from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D
open private donorTubeObstacle_closed from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02C_AssignedExteriorDonorTubes4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- With the donor banks and incoming rays fixed, choose all their exterior
annuli simultaneously.  The maps at the two meridian circles are preserved
while the whole closed annuli are pairwise disjoint and locally finite. -/
theorem cdxAstraV3B_assigned_disjoint_exterior_tubes
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (hw : ∀ k, Disjoint (S1.B.swarmRetainedBase S1.ρ k) (v0AllCapBdy Qv))
    (θ : Bool × S2BPuncIdx Sel → BoundaryS1)
    {Z : Set M} (hZ : IsClosed Z)
    (hClear : ∀ k, Disjoint (S1.B.swarmRetainedBase S1.ρ k) Z) :
    ∃ A : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M,
      Pairwise (Disjoint on fun i => (A i).F '' cdx25B_annulus) ∧
      LocallyFinite (fun i => (A i).F '' cdx25B_annulus) ∧
      (∀ i b p, Disjoint ((A i).F '' cdx25B_annulus)
        ((((R b).torus p).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D)) ∧
      ∀ i : Bool × S2BPuncIdx Sel,
        let idx := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
        let k := idx.1
        ∃ (z : ClosedD2) (t ρ : ℝ),
          (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (z.1,0)) =
            ((R i.1).torus i.2).torusMap (torusChordMap 0) ∧
          1/4-1/1024 < t ∧ t < 1/4 ∧ 1 < ρ ∧ ρ < 9/8 ∧
          (∀ u : BoundaryS1, (A i).F (euc2ProdToEuc4 (u.1,0)) =
            (S1.t k).torusMap idx.2.1
              (torusChordMap (euc2ProdToEuc4 (t • (θ i).1,ρ • u.1)))) ∧
          (∀ u : BoundaryS1, (A i).F (euc2ProdToEuc4 ((3/2:ℝ) • u.1,0)) =
            (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (z.1,ρ • u.1))) ∧
          Disjoint ((A i).F '' cdx25B_annulus)
            ((cdxAstraV3B_donorTubeObstacle sep ∪ Z) ∪ ⋃ l, (S1.T l).stage.toThickened.thickening) ∧
          (A i).F '' cdx25B_annulus ⊆ interior (S1.B.N k) ∧
          HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill))
            ((A i).F '' cdx25B_annulus) := by
  classical
  let J := Bool × S2BPuncIdx Sel
  let idx (i : J) := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
  let k (i : J) := (idx i).1
  let _ : Countable (S2BPuncIdx Sel) :=
    countable_of_locallyFinite_nonempty (R false).properties.2.1 fun p =>
      (cdxSolUltra_fullDonor_controlledEnvelope (R false) p).2.2.mono inter_subset_right
  have poles (i : J) : ∃ z : ClosedD2, ‖z.1‖ < 1/2 ∧
      (S1.B.base (k i)).F (S1.ρ (k i)) (euc2ProdToEuc4 (z.1,0)) =
        ((R i.1).torus i.2).torusMap (torusChordMap 0) ∧
      ∀ j, (S1.δ (k i)).1 j < ‖z.1 - (S1.C (k i)).u j‖ := by
    obtain ⟨z,hz,hpole,hzc,_,_⟩ := (R i.1).properties.2.2.2.2.2 i.2
    exact ⟨z,hz.trans (Qv.Q.bandStart_lt_half _),(S1.B.swarmF_core_eq S1.ρ _ z).trans hpole,hzc⟩
  choose z hz hpole hzc using poles
  let body (b : Bool) (p : S2BPuncIdx Sel) :=
    (((R b).torus p).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D
  let allBodies := ⋃ b, ⋃ p, body b p
  have bodyClosed (b p) : IsClosed (body b p) :=
    (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((R b).torus p).htor_cd.continuousOn.comp
        ((contDiffOn_torusNormalScale (1/2)).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
        (fun _ hz => ((R b).torus p).htor_dom_full
          (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
            (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz))))).isClosed
  have bodyLF (b) : LocallyFinite (body b) := (R b).properties.2.1.subset fun p => by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,modelPuncturedTorus4D_subset_swarmFullThickTorus4D
      (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz),rfl⟩
  have closedBodies : IsClosed allBodies :=
    isClosed_iUnion_of_finite fun b => (bodyLF b).isClosed_iUnion (bodyClosed b)
  have clearBodies (l) : Disjoint (S1.B.swarmRetainedBase S1.ρ l) allBodies := by
    apply disjoint_iUnion_right.mpr
    intro b
    apply disjoint_iUnion_right.mpr
    intro p
    obtain ⟨_,_,_,_,_,_,_,_,_,hStage,_,_,_⟩ := cdxSolUltra_receivingAnnulus_fullWallClear (R b) p
    apply ((hStage l).mono_left subset_union_left).symm.mono_left
    rw [S1.stage1_thickening_eq]
    exact subset_union_left
  have hObs (l : Qv.Q.S.κ) : Disjoint (S1.B.swarmRetainedBase S1.ρ l)
      (cdxAstraV3B_donorTubeObstacle sep ∪ Z) :=
    ((((S1.B.base l).chartOK (S1.ρ l)).2.2.2.2.2.1.union_right (hw l)).union_right
      (disjoint_iUnion_right.mpr fun m => sep.hM1_clear_retBase m l)).union_right (hClear l)
  obtain ⟨A,hDisj,hLF,hA⟩ := cdxAstraV3B_disjoint_halfway_exterior_tubes H k
    (fun i => (idx i).2.1) (fun i => (idx i).2.2) θ (fun i => (z i).1) hz hzc
    (fun _ => (cdxAstraV3B_donorTubeObstacle sep ∪ Z) ∪ allBodies)
    (fun _ => (donorTubeObstacle_closed.union hZ).union closedBodies)
    (fun i => (hObs (k i)).union_right (clearBodies (k i)))
  have fibers (l : Qv.Q.S.κ) : {i : J | k i = l}.Finite :=
    ((Set.finite_univ : (Set.univ : Set Bool).Finite).prod (partnerBase_finite Sel l)).subset
      (fun _ h => ⟨Set.mem_univ _, h⟩)
  refine ⟨A,hDisj,hLF fibers,?_,fun i => ?_⟩
  · intro i b p
    obtain ⟨_,_,_,_,_,_,_,_,hD,_,_⟩ := hA i
    exact hD.mono_right (fun _ h => Or.inl (Or.inr
      (mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨p,h⟩⟩)))
  obtain ⟨t,ρ,ht,ht',hρ,hρ',hI,hO,hD,hN,hBudget⟩ := hA i
  exact ⟨z i,t,ρ,hpole i,ht,ht',hρ,hρ',hI,hO,
    hD.mono_right (union_subset_union_left _ subset_union_left),hN,hBudget⟩

#print axioms cdxAstraV3B_assigned_disjoint_exterior_tubes
end Poincare4DModern.Core
