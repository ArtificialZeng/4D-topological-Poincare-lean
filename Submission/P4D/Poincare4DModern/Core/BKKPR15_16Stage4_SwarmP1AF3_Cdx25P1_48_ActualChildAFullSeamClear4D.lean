import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_47_ActualChildATruncationReservation4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_03A2_Stage0ParCapFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR18_28KirbyStageHomeo4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Stronger than truncation: the A and B attaching regions on a
thickened punctured torus are separated in the normal direction.
Thus even the entire closed actual ChildA family avoids every B seam,
and may be preserved while selecting the regular B departures. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private sub24_torusBasisA_disj_basisB from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_03A2_Stage0ParCapFamily4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv} {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}

theorem cdx25p1_meridianSeam_eq_literal_bB
    (D : CdxUltra25SelectedWideBodyData Sel) (i : Cdx25p1SelectedBodyPuncIdx D) :
    cdx25p1_meridianSeam D (cdx25p1_selectedPunc D i.1 i.2) =
      Set.range ((D.Body.branch i.1).bB i.2).map := by
  let x := i.1
  let j := D.f x i.2
  let p := cdx25p1_selectedPunc D x i.2
  unfold cdx25p1_meridianSeam
  congr 1
  funext q
  change cdxUltra25_widePlanTEnd D.W.old p (D.GN.glued p).sgnV1 (torusBasisBMap q) =
    ((D.Body.branch x).bB i.2).map q
  rw [(D.hSelected x i.2).2.1,(D.B.branch x).hbB_eq j q]
  exact ((D.GN.glued p).hbasisB_eq (D.B.branch x).hρx0
    (((D.B.branch x).hρx_le j).trans (D.GN.hρcap_le_max p)) q).symm

/-- The entire A boundary and entire B boundary, on any two actual
punctures, are disjoint. For the same puncture the crucial separation
is the disjoint full attaching regions in the injective torus chart. -/
theorem cdx25p1_literal_bA_bB_disjoint
    (D : CdxUltra25SelectedWideBodyData Sel)
    (i k : Cdx25p1SelectedBodyPuncIdx D) :
    Disjoint (Set.range ((D.Body.branch i.1).bA i.2).map)
      (Set.range ((D.Body.branch k.1).bB k.2).map) := by
  rcases i with ⟨x,i⟩
  rcases k with ⟨y,k⟩
  let j := D.f x i
  let l := D.f y k
  rw [(D.hSelected x i).1,(D.hSelected y k).2.1]
  change Disjoint (Set.range ((D.B.branch x).bA j).map) (Set.range ((D.B.branch y).bB l).map)
  let T (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (D.B.branch x).g) :=
    (D.GN.glued ⟨x,(D.B.branch x).puncEquiv j⟩).torusMap (D.B.branch x).ρ_x
  have hA : Set.range ((D.B.branch x).bA j).map ⊆ T x j '' modelPuncturedTorus4D := by
    rintro _ ⟨q,rfl⟩
    exact ⟨_,torusBasisAMap_mem_model q,((D.B.branch x).hbA_eq j q).symm⟩
  have hB : Set.range ((D.B.branch y).bB l).map ⊆ T y l '' modelPuncturedTorus4D := by
    rintro _ ⟨q,rfl⟩
    exact ⟨_,(cdxUltra25_basisB_model_far q).1,((D.B.branch y).hbB_eq l q).symm⟩
  have hTor (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Fin (D.B.branch z).g) :
      T z m '' modelPuncturedTorus4D ⊆ (D.B.branch z).bodyEnv := by
    rw [(D.B.branch z).hBody_eq]
    exact (Set.subset_iUnion (fun j => T z j '' modelPuncturedTorus4D) m).trans subset_union_right
  by_cases hxy : x = y
  · subst y
    by_cases hjl : j = l
    · rw [← hjl] at hB ⊢
      rw [Set.disjoint_left]
      rintro _ ⟨a,rfl⟩ ⟨b,he⟩
      have hEq : T x j (torusBasisBMap b) = T x j (torusBasisAMap a) := by
        simpa only [(D.B.branch x).hbA_eq,(D.B.branch x).hbB_eq,T] using he
      let p : S2BPuncIdx Sel := ⟨x,(D.B.branch x).puncEquiv j⟩
      have hRaw := (D.GN.glued p).htor_inj (D.B.branch x).hρx0
        (((D.B.branch x).hρx_le j).trans (D.GN.hρcap_le_max p))
        (cdxUltra25_basisB_model_far b).1 (torusBasisAMap_mem_model a) hEq
      exact Set.disjoint_left.mp sub24_torusBasisA_disj_basisB ⟨a,rfl⟩ ⟨b,hRaw⟩
    · exact ((D.B.branch x).htor_pw hjl).mono hA hB
  · exact (D.B.hBody_pw hxy).mono (hA.trans (hTor x j)) (hB.trans (hTor y l))

def cdx25p1_actualChildAFullUnion (D : CdxUltra25SelectedWideBodyData Sel)
    (A : Extra05ESub25ChildAData D.Body) : Set M :=
  ⋃ i : Cdx25p1SelectedBodyPuncIdx D, Set.range (A.CA i.1 i.2).disc.framing

theorem cdx25p1_actualChildAFull_closed_clear_meridianSeams
    (D : CdxUltra25SelectedWideBodyData Sel) (A : Extra05ESub25ChildAData D.Body) :
    IsClosed (cdx25p1_actualChildAFullUnion D A) ∧
      ∀ i : Cdx25p1SelectedBodyPuncIdx D,
        Disjoint (cdx25p1_meridianSeam D (cdx25p1_selectedPunc D i.1 i.2))
          (cdx25p1_actualChildAFullUnion D A) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  refine ⟨(cdx25p1_actualChildA_full_lf D A).isClosed_iUnion
    (fun i => (isCompact_range (A.CA i.1 i.2).disc.framing.continuous).isClosed),?_⟩
  intro i
  refine disjoint_iUnion_right.mpr fun k => ?_
  rw [Set.disjoint_left]
  rintro z hz ⟨q,hq⟩
  have hzbody := cdx25p1_meridianSeam_subset_body D i hz
  by_cases hqint : ‖(q.1 : Euc 2)‖ < 1
  · exact Set.disjoint_left.mp (A.hOpen_disj_body k.1 k.2 i.1)
      ⟨q,mem_ball_zero_iff.mpr hqint,hq⟩ hzbody
  · let b : attachingRegion := ⟨q,mem_sphere_zero_iff_norm.mpr
      (le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (le_of_not_gt hqint))⟩
    have hA : z ∈ Set.range ((D.Body.branch k.1).bA k.2).map :=
      ⟨b,((A.CA k.1 k.2).disc.agrees_boundary b).symm.trans hq⟩
    rw [cdx25p1_meridianSeam_eq_literal_bB] at hz
    exact Set.disjoint_left.mp (cdx25p1_literal_bA_bB_disjoint D k i) hA hz

#print axioms cdx25p1_meridianSeam_eq_literal_bB
#print axioms cdx25p1_literal_bA_bB_disjoint
#print axioms cdx25p1_actualChildAFullUnion
#print axioms cdx25p1_actualChildAFull_closed_clear_meridianSeams
end Poincare4DModern.Core
