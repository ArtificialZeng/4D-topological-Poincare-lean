import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02_SpliceRimsTo02F1AndTopCaps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04B0_DonorNormalExpandAndPoleMatch4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
Allow incoming full framed collars to have arbitrarily small positive
normal widths and either reflection bit at each actual receiving donor.
The receiving collar expands to the literal half-normal donor boundary.
Its image still lies in the certified wall-free, Stage-1-free positive
reserve annulus. This does not turn a pair of core-circle equalities
into a full framed seam.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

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

/-- A single receiving radius works for every positive input normal
width at most one and every reflection convention. The full framed
collar expands to the assigned donor outer rim, and the entire joined
donor and collar retain all wall, body, and diameter guarantees. -/
theorem cdxSolUltra_assignedDonor_variableWidth_receivingCollar
    (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) :
    let T := D.torus p
    let F := T.torusMap ∘ torusNormalScale (1/2)
    let B := F '' modelPuncturedTorus4D
    let H := F ∘ torusChordMap
    ∃ c : ℝ, 0 < c ∧ c < 1/4 ∧
      ∀ (d : ℝ), 0 < d → d ≤ 1 → ∀ (bq bw : Bool), ∃ A : Cdx25B2RegularAnnulus M,
        (∀ q : attachingRegion, A.F (handleToEuc4 q.1) =
          H (euc2ProdToEuc4 (c • tgReflX2D bq q.1.1.1,d • tgReflX2D bw q.1.2.1))) ∧
        (∀ q : attachingRegion,
          A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
          H (euc2ProdToEuc4 ((1/4:ℝ) • tgReflX2D bq q.1.1.1,tgReflX2D bw q.1.2.1))) ∧
        Disjoint (A.F '' cdx25B_openAnnulus) B ∧
        (∀ k, Disjoint (B ∪ A.F '' cdx25B_annulus) (S1.T k).stage.toThickened.thickening) ∧
        Disjoint (B ∪ A.F '' cdx25B_annulus) (v0AllCapBdy Qv) ∧
        Disjoint (B ∪ A.F '' cdx25B_annulus) (v6StepDKbB Qv) ∧
        HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill))
          (B ∪ A.F '' cdx25B_annulus) ∧
        B ∪ A.F '' cdx25B_annulus ⊆ T.torusMap '' swarmFullThickTorus4D := by
  intro T F B H
  have hs : B ⊆ T.torusMap '' modelPuncturedTorus4D := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,torusNormalScale_mem_torus (by norm_num : (0:ℝ) < 1/2) (by norm_num) hz,rfl⟩
  obtain ⟨a,ha,ha',_,_,hSt,hW,hSmall⟩ := cdxUltra25_transfer_reserved_actual_rim T
    (fun k => (D.properties.2.2.1 p k).mono_left hs) (D.properties.2.2.2.2.1 p)
  let c := 3/16+a
  have hc : 0 < c := by dsimp [c]; linarith
  have hc' : c < 1/4 := by dsimp [c]; linarith
  have hca : a ≤ c^2 := by
    have h := mul_nonneg (show 0 ≤ 1/16-a by linarith) (show 0 ≤ 9/16-a by linarith)
    dsimp [c]; nlinarith
  refine ⟨c,hc,hc',fun d hd hd' bq bw => ?_⟩
  obtain ⟨A,hIn,hOut,hSub,hFull,hOpen⟩ :=
    sub24Prot_04B0_donor_collar_expand T hc hc' hd hd' bq bw
  have hCollar : A.F '' cdx25B_annulus ⊆ H '' cdxUltra25_literalDonorCollarDom a := by
    rintro x hx
    obtain ⟨z,hz,rfl⟩ := hSub hx
    refine ⟨z,⟨hca.trans (by nlinarith [hz.1,norm_nonneg (euc4ToEuc2Prod z).1]),hz.2⟩,rfl⟩
  have hTot : B ∪ A.F '' cdx25B_annulus ⊆ B ∪ H '' cdxUltra25_literalDonorCollarDom a :=
    union_subset_union_right _ hCollar
  exact ⟨A,hIn,hOut,hOpen,fun k => (hSt k).mono_left hTot,hW.mono_left hTot,
    (hW.mono_left hTot).mono_right swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy,
    hSmall.mono hTot,union_subset (hs.trans (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D)) hFull⟩

#print axioms cdxSolUltra_assignedDonor_variableWidth_receivingCollar

end Poincare4DModern.Core
