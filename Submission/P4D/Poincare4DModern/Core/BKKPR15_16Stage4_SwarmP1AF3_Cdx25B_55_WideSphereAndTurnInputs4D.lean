import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_54_V14SelectedChildB4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! All nongeometric inputs to the localized sphere on the actual wide
body follow from its own fields. The turn-ready chart on the same
body is instantiated at the actual partner puncture. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Pointwise
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}




theorem cdx25B_wide_dualSphereV2_on_body
    (hDual : S31CSub25DualSpherePieceV2)
    (B : CdxUltra25WideBodyData GN)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (k : Qv.Q.S.κ) :
    Nonempty (S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k) := by
  obtain ⟨own,hOwn⟩ := hClear.2.2.2
  have hNS (m l : Qv.Q.S.κ) (hml : m ≠ l) :
      Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
    sub25Seal_retBase_clear_foreignNeckSlab_of_clearV3 probe hClear m l hml
  have hBodyExact (m : Qv.Q.S.κ) : Disjoint (⋃ y, (B.branch y).bodyEnv)
      (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
    disjoint_iUnion_left.mpr fun y => ((B.branch y).hBody_clear_MA1_exact m).mono_right subset_union_right
  exact hDual η_fill Qv hLift hFull outCaps own S1 hOwn hNS sep _
    B.hBody_union_cl hBodyExact (cdx25B_wide_body_clear_retained B) k

theorem cdx25B_wide_turn_ready
    (B : CdxUltra25WideBodyData GN)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv)
      (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1)
    (z : BoundaryS1) {T : ℝ} (hT : 0 < T) :
    let t := s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1
    ∃ U_mer : Set M, IsOpen U_mer ∧
      (S1.T t.1).stage.toThickened.thickening ⊆ U_mer ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) U_mer ∧
      ∃ Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) t.1,
        Sph'.D_sph.disc.core = Sph.D_sph.disc.core ∧
        discCoreMap4D Sph'.D_sph.disc = discCoreMap4D Sph.D_sph.disc ∧
        ∃ A : Cdx25BTurnReadyChart M, A.CarrierValid (⋃ y, (B.branch y).bodyEnv) t.1 Sph' t.2.1 z T U_mer := by
  intro t
  obtain ⟨U,hU,hRoom,hSmall,hSeg⟩ := cdx25B_wide_base_segment B hFull probe hClear x j Sph z hT
  obtain ⟨Sph',hCore,hMap,A,hA⟩ := cdx25B_carrier_turn_ready_chart _ t.1 Sph t.2.1 z T U hSeg
  exact ⟨U,hU,hRoom,hSmall,Sph',hCore,hMap,A,hA⟩

theorem cdx25B_wide_simultaneous_endpoint_data
    (B : CdxUltra25WideBodyData GN)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv)
      (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1)
    (z : BoundaryS1) {T : ℝ} (hT : 0 < T) :
    let t := s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1
    ∃ U_mer : Set M, IsOpen U_mer ∧
      (S1.T t.1).stage.toThickened.thickening ⊆ U_mer ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) U_mer ∧
      ∃ Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) t.1,
        Sph'.D_sph.disc.core = Sph.D_sph.disc.core ∧
        discCoreMap4D Sph'.D_sph.disc = discCoreMap4D Sph.D_sph.disc ∧
        ∃ A : Cdx25BTurnReadyChart M, A.CarrierValid (⋃ y, (B.branch y).bodyEnv) t.1 Sph' t.2.1 z T U_mer ∧
          ∃ d : ℝ, Cdx25BWideExitReady B x j Sph' d := by
  intro t
  obtain ⟨U,hU,hRoom,hSmall,Sph',hCore,hMap,A,hA⟩ :=
    cdx25B_wide_turn_ready B hFull probe hClear x j Sph z hT
  exact ⟨U,hU,hRoom,hSmall,Sph',hCore,hMap,A,hA,cdx25B_wide_exit_ready_exists B x j Sph'⟩

end Pointwise
#print axioms cdx25B_wide_dualSphereV2_on_body
#print axioms cdx25B_wide_turn_ready
#print axioms cdx25B_wide_simultaneous_endpoint_data
end Poincare4DModern.Core
