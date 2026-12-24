import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_07_SphereV2Refinement4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00C3_StraightenShiftedNeck4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A localized shifted sphere supplies the V2 arrival-centerline
clearance directly from its neck chart and the fact that all hits
against the Round-1 B-cores lie in its two cap sheets. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

theorem cdx25B2_neck_centerline_clear
    {Z_body : Set M} {k : Qv.Q.S.κ}
    (S_fin : CInfFramedSphere M (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hBody : Disjoint (Set.range S_fin.framing) Z_body)
    (hStage : ∀ l : Qv.Q.S.κ, l ≠ k →
      Disjoint (Set.range S_fin.framing) (S1.T l).stage.toThickened.thickening)
    (hOwn : ∀ j : Fin (S1.C k).g,
      Disjoint (Set.range S_fin.framing) ((S1.t k).torusMap j '' modelPuncturedTorus4D))
    (hCol : ∀ l : Qv.Q.S.κ,
      Disjoint (Set.range S_fin.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap))
    (hLocal : Disjoint (Set.range S_fin.framing) (s2bLocalFillGropeUnion S1))
    (hNS : ∀ m : Qv.Q.S.κ,
      Disjoint (Set.range S_fin.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (hHits : ∀ (m : Qv.Q.S.κ) (q : SphereS2) (v : ClosedD2),
      S_fin.core q = (sep.M_B1 m).disc.core v → ∃ (s : Bool) (u : ClosedD2),
        q = swarmContractionCapParam s u)
    (q : SphereS2) (hq : |q.1 2| < 1/2) :
    S_fin.core q ∉ cdx25B2_sphereArrivalObs sep Z_body k := by
  have hCore : S_fin.core q ∈ Set.range S_fin.core := ⟨q,rfl⟩
  have hFr : S_fin.core q ∈ Set.range S_fin.framing := S_fin.range_core_subset hCore
  intro h
  rcases h with (((((hW|hB)|hT)|hC)|hL)|hE)
  · exact Set.disjoint_left.mp S_fin.disjoint_K hFr hW
  · exact Set.disjoint_left.mp hBody hFr hB
  · rcases hT with hT | hT
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hT
      exact Set.disjoint_left.mp (hStage l.1 l.2) hFr hl
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hT
      exact Set.disjoint_left.mp (hOwn j) hFr hj
  · obtain ⟨l,hl⟩ := mem_iUnion.mp hC
    exact Set.disjoint_left.mp (hCol l) hFr hl
  · exact Set.disjoint_left.mp hLocal hFr hL
  · obtain ⟨m,hm⟩ := mem_iUnion.mp hE
    rw [cdx25B2_exactDualCore_eq (sep := sep)] at hm
    rcases hm with hN | ⟨v,hv⟩
    · exact Set.disjoint_left.mp (hNS m) hCore hN
    · obtain ⟨s,u,he⟩ := hHits m q v hv.symm
      subst q
      cases s
      · have h := swarmContractionCapParam_z_false u
        exact not_lt_of_ge (by rw [abs_of_nonpos (by linarith [h])]; linarith : 1/2 ≤ |(swarmContractionCapParam false u).1 2|) hq
      · have h := swarmContractionCapParam_z_true u
        exact not_lt_of_ge (by rw [abs_of_nonneg (by linarith [h])]; exact h : 1/2 ≤ |(swarmContractionCapParam true u).1 2|) hq

#print axioms cdx25B2_neck_centerline_clear
end Poincare4DModern.Core
