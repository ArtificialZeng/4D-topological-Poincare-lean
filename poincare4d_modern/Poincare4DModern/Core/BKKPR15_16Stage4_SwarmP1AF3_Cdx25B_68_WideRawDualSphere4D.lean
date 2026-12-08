import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_55_WideSphereAndTurnInputs4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00D2B_LocalizedRawSphere4D

/-! The now-compiled raw sphere is actually constructed at the partner
of the specified real puncture of the wide body. The closed body carrier
and exact-core clearance are taken from the same B. No input sphere or
dual-sphere factory is required for this raw geometric stage. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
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




theorem cdx25B_wide_raw_dual_sphere_at_puncture
    (B : CdxUltra25WideBodyData GN)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g) :
    let t := s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1
    Nonempty (S31SLocRawSphere (η_sixth := s31sSixthCapRadius η_fill) Qv hLift S1 sep
      (⋃ y, (B.branch y).bodyEnv) t.1) := by
  intro t
  obtain ⟨own,hOwn⟩ := hClear.2.2.2
  have hNS (m l : Qv.Q.S.κ) (hml : m ≠ l) :
      Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
    sub25Seal_retBase_clear_foreignNeckSlab_of_clearV3 probe hClear m l hml
  have hBodyExact (m : Qv.Q.S.κ) : Disjoint (⋃ y, (B.branch y).bodyEnv)
      (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
    disjoint_iUnion_left.mpr fun y => ((B.branch y).hBody_clear_MA1_exact m).mono_right subset_union_right
  exact s31s_build_locRawSphere η_fill Qv hLift hFull outCaps own S1 hOwn hNS sep _
    B.hBody_union_cl hBodyExact t.1

end Pointwise
#print axioms cdx25B_wide_raw_dual_sphere_at_puncture
end Poincare4DModern.Core
