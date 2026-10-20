import OriginalChartBallBarrier

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCriticalBeltBarrier
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport
open FramedSphereTransport NormalTubeParallelTransversality ActualTubeParallelAmbientIsotopy
open ActualIndexTwoAttachingTubeClearance ActualNormalTubeObstacleAvoidance
open ActualCommonLevelNext ActualCriticalSurgeryComplement

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {a b c₂ cQ : ℝ}
  {R : RegularBand U g a b}
  (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g)
  (h₂ : c₂+(handleRadius D₂)^2/2 ∈ Icc a b)
  (Dq : MorseChart 5 2 two_le_five cQ fiveModel g)
  (hq : cQ-handleHeight Dq ∈ Icc a b)
  (B : SmoothTransportFamily U g hg a b R)

/-- The previously produced actual WHOLE moved p-belt misses a genuine compact,
closed SAME-Dq chart ball in the original W. The radius and avoidance are
outputs of the actual Sard/tube-clearance producer, not desired input certificates. -/
theorem exists_actual_next_belt_barrier {ε : ℝ} (hε : 0 < ε) :
    let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hq
    ∃ a' : NormalBall (handleRadius D₂),
      ‖a'.val‖ < ε ∧ ‖a'.val‖ < handleRadius D₂/4 ∧
      IsCompact (range (movedBeltAtNext D₂ h₂ Dq hq B a')) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < handleRadius Dq ∧
        0 < barrierRadius Dq ρ ∧
        2 * handleHeight Dq < (barrierRadius Dq ρ)^2 ∧
        (barrierRadius Dq ρ)^2 < 2 * handleHeight Dq + 2 * ρ^2 ∧
        barrierRadius Dq ρ < Dq.R ∧ barrierRadius Dq ρ < Dq.smoothRadius ∧
        IsCompact (closedChartBall Dq (barrierRadius Dq ρ)) ∧
        IsClosed (closedChartBall Dq (barrierRadius Dq ρ)) ∧
        Disjoint (range (fun u => (movedBeltAtNext D₂ h₂ Dq hq B a' u).val))
          (closedChartBall Dq (barrierRadius Dq ρ)) := by
  let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hq
  obtain ⟨a',ha',har,_hend,hcompact,_hdis,ρ,hρ,_hρr,hρlt,_hopen,_hzero,hclear,_hrest⟩ :=
    exists_actual_next_attaching_tube_clearance D₂ h₂ Dq hq B hε
  have hb := barrierRadius_bounds Dq hρ hρlt
  have hrad := barrierRadius_lt_chart_radii Dq hρ hρlt
  refine ⟨a',ha',har,hcompact,ρ,hρ,hρlt,barrierRadius_pos Dq ρ,hb.1,hb.2.1,
    hrad.1,hrad.2,closedChartBall_compact Dq hrad.1.le,
    closedChartBall_closed Dq hrad.1.le,?_⟩
  have hav := closedChartBall_avoids_cleared_set Dq hρ hρlt hb.2.1.le
    (range (movedBeltAtNext D₂ h₂ Dq hq B a')) hclear
  simpa only [←Set.range_comp,Function.comp_def] using hav

end Poincare4D.ActualCriticalBeltBarrier
