import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_17_ExposedNormalFaces4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- The remaining normal-face force, in the selected ClosedLoc input interface. -/
def Cdx24P2ExposedNormalFaceForce : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∃ Z : Set M, IsClosed Z ∧
      (∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z) ∧
      (∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z) ∧
      ∀ (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
        (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3_ClosedLoc ε Z S1 → Cdx24P2ExposedNormalFacesClear S1

theorem cdx24P2_exposedContactForce_of_normalFaceForce
    (h : Cdx24P2ExposedNormalFaceForce) : Cdx24P2ExposedContactForce := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull
  obtain ⟨Z,hc,hw,hcol,hForce⟩ := h η_fill Qv hLift hFull
  obtain ⟨kp⟩ := r2b_exists_keptBaseProbe Qv hLift
  refine ⟨Z ∪ kp.Z_kept,hc.union kp.hClosed,
    fun k => (hw k).union_right (kp.hDisj_whitney k),
    fun k => (hcol k).union_right (kp.hDisj_collar k),?_⟩
  intro ε S1 hClear
  have hZ : Z ⊆ Z ∪ kp.Z_kept := Set.subset_union_left
  have hProbe : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) kp.Z_kept :=
    fun l => (hClear.1.1.2.2.2.2.1 l).mono_right Set.subset_union_right
  exact (cdx24P2_exposedContactsClear_iff_normalFaces hFull S1 kp hProbe).2
    (hForce ε S1 (v0Stage1ClearV3_closedLoc_mono_Z hZ hClear))

theorem cdx24P2_sub24_closedLoc_of_exposedNormalFaceForce
    (h : Cdx24P2ExposedNormalFaceForce) : V0Sub2_4_Round1CapSeparation_V3_ClosedLoc :=
  cdx24P2_sub24_closedLoc_of_exposedContactForce (cdx24P2_exposedContactForce_of_normalFaceForce h)

theorem cdx24P2_hP1A_v3_of_exposedNormalFaceForce_sub25
    (h : Cdx24P2ExposedNormalFaceForce)
    (h25 : V0Sub2_5_Stage2GropeResolution_V3) : Poincare4DModern.Core.hP1A_v3 :=
  v0d_hP1A_v3_of_sub24ClosedLoc_sub25V3_extraFull
    (cdx24P2_sub24_closedLoc_of_exposedNormalFaceForce h) h25

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- The guarded sweep is fully discharged for the actual exterior guard,
without a further geometric premise on the parallel move. Full parameter
coverage, which is not part of this proposition, remains a separate test. -/
theorem cdx24P2_actualExterior_guardedParStep
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe : probe.Z_probe ⊆ Z_extra)
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅) :
    Cdx24ParTorSweepStepGuarded η_fill Qv hLift S1 sph (cdx24P2ExteriorUnion S1) :=
  cdx24P2_guardedParStep_of_postGuard hFull oc probe S1 hCar hProbe hCr hClear sph
    (cdx24P2_actualExterior_postGuard S1 hClear.1.2.2.1 hClear.1.1.2.2.1 hClear.2)

theorem cdx24P2_actualExterior_stepCOracle
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe : probe.Z_probe ⊆ Z_extra)
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅) :
    Cdx24StepCOracleSweep η_fill Qv hLift S1 sph (cdx24P2ExteriorUnion S1) :=
  cdx24P2_stepC_oracle_of_postGuard hFull oc probe S1 hCar hProbe hCr hClear sph
    (cdx24P2_actualExterior_postGuard S1 hClear.1.2.2.1 hClear.1.1.2.2.1 hClear.2)
end

#print axioms cdx24P2_exposedContactForce_of_normalFaceForce
#print axioms cdx24P2_sub24_closedLoc_of_exposedNormalFaceForce
#print axioms cdx24P2_hP1A_v3_of_exposedNormalFaceForce_sub25
#print axioms cdx24P2_actualExterior_guardedParStep
#print axioms cdx24P2_actualExterior_stepCOracle
end Poincare4DModern.Core
