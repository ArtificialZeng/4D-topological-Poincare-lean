import R10FStatementsR42

/-! The upper-diagonal producer feeds B8. The recognition consumer already
takes B8, so the diagonal witnesses are not an independent premise here. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.R42

open FiniteBranchingPlumbingTower (LevelTree)
open JointAssociation JointAssociationR4 ActualBetaDesignR4
open ThreadingContract (OpenCollar)
open Corrected (FramedTower RelativeOpenStandard)

theorem relativeStandard_of_sphere {N Y : Type} [TopologicalSpace N] [MetricSpace Y]
    {Q : LevelTree} {F : FramedTower N Q} {hQ : CoreCassonTarget.NoTerminalVertices Q}
    (S : R41.SourceChoice Q hQ) (A : Corrected.MarkedStageChoice F)
    (L : R41.CollarLift A.collar S.source)
    {O : OrderedAssociation S.source.tree} (M : MeetingR4 O S.source.defining Y)
    (C : R41.FullCollarBinding M (R41.placementOf A S.source L))
    (g : BetaInteriorGeometryR4 M.B)
    (Source : SphereSourceLeaf M.B S.defining_actual)
    (B8 : R10F.SphereControlOn M.B Source.chart
      (targetOnPlacement S.source S.defining_actual A L M C g)) :
    Nonempty (RelativeOpenStandard (R41.placementOf A S.source L)) := by
  obtain ⟨X, metric, ⟨m⟩⟩ := R41.retainedMetricModel hQ S
  letI := metric
  have hs : betaSphereControlTargetR4 M.B :=
    ⟨Source.chart, targetOnPlacement S.source S.defining_actual A L M C g, B8⟩
  have hβ := R10F.betaRecognitionR4_of_sphereControl M.B M.r X m g hs
  obtain ⟨a, _, ha⟩ := R41.FullCollarBinding.alpha_relative M C (fun _ => 1)
    continuous_const (fun _ => zero_lt_one)
  obtain ⟨b, _, hb⟩ := hβ.2 (fun _ => 1) continuous_const (fun _ => zero_lt_one)
  refine ⟨⟨b.trans a.symm, fun u => ?_⟩⟩
  change a.symm (b ((R41.placementOf A S.source L).collar u)) = u.val
  apply a.injective
  rw [Homeomorph.apply_symm_apply, ha _ (mem_range_self u)]
  have hmem : (R41.placementOf A S.source L).collar u ∈ range M.B.collar :=
    ⟨C.delta u, (C.collar_model u).symm⟩
  exact (hb _ hmem).trans ((R41.FullCollarBinding.collar_commutes M C u).symm)

end Poincare4D.R10F.R42
