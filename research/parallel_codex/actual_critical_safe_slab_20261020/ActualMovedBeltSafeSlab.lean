import OriginalSafeSlabField
import ActualNextBeltBarrier

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCriticalSafeSlab
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport
open FramedSphereTransport NormalTubeParallelTransversality ActualTubeParallelAmbientIsotopy
open ActualIndexTwoAttachingTubeClearance ActualNormalTubeObstacleAvoidance
open ActualCommonLevelNext ActualCriticalSurgeryComplement ActualCriticalBeltBarrier
open CountableMorseSupplier ActualCriticalShellField ActualRadialExteriorPatch
open ProperJointHandles OriginalSmoothSphereTubes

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

/-- The previous actual Sard/tube-clearance/barrier construction puts the
WHOLE moved incoming p-belt inside the constructed actual compact safe slab.
Only the incoming trace of the chart ball is reconstructed in the tube. -/
theorem exists_actual_next_belt_safe_slab {ε : ℝ} (hε : 0<ε) :
    let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hq
    ∃a' : NormalBall (handleRadius D₂),
      ‖a'.val‖<ε ∧ ‖a'.val‖<handleRadius D₂/4 ∧
      IsCompact (range (fun u => (movedBeltAtNext D₂ h₂ Dq hq B a' u).val)) ∧
      ∃ρ : ℝ, 0<ρ ∧ ρ<handleRadius Dq ∧
        range (fun u => (movedBeltAtNext D₂ h₂ Dq hq B a' u).val) ⊆ safeSlab Dq ρ := by
  let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hq
  obtain ⟨a',ha',har,hcompact,ρ,hρ,hρr,_hbpos,_hblow,_hbup,_hbR,_hbs,_hbcomp,_hbclosed,havoid⟩ :=
    exists_actual_next_belt_barrier D₂ h₂ Dq hq B hε
  have hc : IsCompact (range (fun u => (movedBeltAtNext D₂ h₂ Dq hq B a' u).val)) := by
    simpa only [←Set.range_comp,Function.comp_def] using hcompact.image continuous_subtype_val
  refine ⟨a',ha',har,hc,ρ,hρ,hρr,?_⟩
  apply incoming_set_subset_safeSlab Dq ρ _ ?_ havoid
  rintro x ⟨u,rfl⟩
  exact (movedBeltAtNext D₂ h₂ Dq hq B a' u).property

end Poincare4D.ActualCriticalSafeSlab
