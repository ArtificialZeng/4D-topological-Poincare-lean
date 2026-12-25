import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_16_BoundaryContact4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

def Cdx24NormalFaceClear (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Prop :=
  (∀ l j, ¬ S1.isParTorus l j →
    Disjoint (cdx24LocalNormalFace S1 l j) (S1.B.swarmRetainedBase S1.ρ l)) ∧
  (∀ l j m, ¬ S1.isParTorus l j → m ≠ l →
    Disjoint (cdx24LocalNormalFace S1 l j) (S1.T m).stage.toThickened.thickening) ∧
  (∀ l j j', ¬ S1.isParTorus l j → S1.isParTorus l j' →
    Disjoint (cdx24LocalNormalFace S1 l j) ((S1.t l).torusMap j' '' modelPuncturedTorus4D))

theorem cdx24_normalFaceClear_of_closedLoc
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hCL : V0Stage1ClosedLocalFillClear S1) :
    Cdx24NormalFaceClear S1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro l j hn
    exact (hCL.hLoc_disj_ret l j hn).mono_left
      (Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1)))
  · intro l j m hn hml
    exact (hCL.hLoc_disj_foreign_stage1 l j m hn hml).mono_left
      (Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le)))
  · intro l j j' hn hj'
    exact (hCL.hLoc_disj_own_parTor l j j' hn hj').mono_left
      (Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le)))

theorem cdx24_closedLoc_iff_normalFace_of_probe
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (kp : R2BKeptBaseProbe Qv hLift)
    (hProbe : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) kp.Z_kept) :
    V0Stage1ClosedLocalFillClear S1 ↔ Cdx24NormalFaceClear S1 :=
  ⟨cdx24_normalFaceClear_of_closedLoc S1,
   fun h => cdx24_closedLocalFill_of_normalFace S1 kp hProbe h.1 h.2.1 h.2.2⟩

end

/-- Input repair localized to the three strict-radial outer-normal-face contacts.
It has the original V3 quantifier order, and is not asserted here. -/
def Cdx24Stage1NormalFaceForce : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∃ Z : Set M, IsClosed Z ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z) ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z) ∧
      ∀ (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
        (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3 ε Z S1 → Cdx24NormalFaceClear S1

/-- Exact equivalence: force the normal-face contacts away, and the kept-base probe
supplies all the other closed-local-fill obligations for the same arbitrary S1. -/
theorem cdx24_closedLocForce_iff_normalFaceForce :
    Cdx24Stage1ClosedLocForce ↔ Cdx24Stage1NormalFaceForce := by
  constructor
  · intro hForce η_fill M _ _ _ _ r K ι P Qv hLift hFull
    obtain ⟨Z, hz, hw, hc, h⟩ := hForce η_fill Qv hLift hFull
    exact ⟨Z, hz, hw, hc, fun ε S1 hClear => cdx24_normalFaceClear_of_closedLoc S1 (h ε S1 hClear)⟩
  · intro hForce η_fill M _ _ _ _ r K ι P Qv hLift hFull
    obtain ⟨Z, hz, hw, hc, h⟩ := hForce η_fill Qv hLift hFull
    obtain ⟨kp⟩ := r2b_exists_keptBaseProbe Qv hLift
    refine ⟨Z ∪ kp.Z_kept, hz.union kp.hClosed, fun k => (hw k).union_right (kp.hDisj_whitney k),
      fun k => (hc k).union_right (kp.hDisj_collar k), ?_⟩
    intro ε S1 hClear
    have hClearZ : V0Stage1ClearV3 ε Z S1 :=
      v0Stage1ClearV3_mono_Z Set.subset_union_left hClear
    have hKp : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) kp.Z_kept :=
      fun m => (hClear.1.2.2.2.2.1 m).mono_right Set.subset_union_right
    exact (cdx24_closedLoc_iff_normalFace_of_probe S1 kp hKp).2 (h ε S1 hClearZ)

/-- Exact V3 endpoint retaining the two-wall and output repair premises. The middle premise
has been localized to actual normal-face contacts, with no change to the frozen V3 leaf. -/
theorem cdx24_sub24_v3_of_wallPreclear_normalFaces_and_restore
    (hWall : Cdx24TwoWallPreclear)
    (hFace : Cdx24Stage1NormalFaceForce)
    (hRestore : Cdx24RestoreSeparatedCaps) :
    V0Sub2_4_Round1CapSeparation_V3 :=
  cdx24_sub24_v3_of_wallPreclear_and_repairs hWall
    (cdx24_closedLocForce_iff_normalFaceForce.mpr hFace) hRestore

#print axioms cdx24_normalFaceClear_of_closedLoc
#print axioms cdx24_closedLoc_iff_normalFace_of_probe
#print axioms cdx24_closedLocForce_iff_normalFaceForce
#print axioms cdx24_sub24_v3_of_wallPreclear_normalFaces_and_restore
end Poincare4DModern.Core
