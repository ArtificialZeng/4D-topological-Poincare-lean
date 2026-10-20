import TransverseParallelSlices

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NormalTubeParallelTransversality
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport OriginalSmoothSphereTubes
open FramedSphereTransport TransverseSphereIntersections

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {a b : ℝ}
  {R : RegularBand U g a b} {c₂ c₃ : ℝ}
  (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g)
  (h₂ : c₂+(handleRadius D₂)^2/2∈Icc a b)
  (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
  (h₃ : c₃-handleHeight D₃∈Icc a b)
  (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t∈Icc a b)

/-- A NEW parallel slice in the SAME actual old belt tube, followed by the
SAME actual B. It is not falsely equated with the original zero sphere. -/
def actualBandParallelBeltSphere (a' : NormalBall (handleRadius D₂)) :
    CellBoundary 3→FullLevel U g t := by
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg t ht
  exact normalSlice (transportedTubeOpen (B.maps _ h₂ t ht) (beltTubeOpen U g D₂))
    (bandBeltTube D₂ h₂ B t ht) a'

omit [T2Space P] in
/-- Literal original-point formula for every produced normal slice. -/
theorem actualBandParallelBeltSphere_apply (a' : NormalBall (handleRadius D₂)) (u : CellBoundary 3) :
    actualBandParallelBeltSphere D₂ h₂ B t ht a' u=
      B.maps _ h₂ t ht (beltTubeMap D₂ (a',u)) := by
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg t ht
  exact bandBeltTube_apply_val D₂ h₂ B t ht (a',u)

omit [T2Space P] in
/-- At normal zero the full literal sphere is exactly the OLD original
transported belt sphere, not just pointwise a replacement model. -/
theorem actualBandParallelBeltSphere_zero :
    actualBandParallelBeltSphere D₂ h₂ B t ht ⟨0,by simpa using beltNormalRadius_pos D₂⟩=
      bandBeltSphere D₂ h₂ B t ht := by
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg t ht
  exact bandBeltTube_zero_section D₂ h₂ B t ht

/-- Original-D/B consumer with no caller-supplied transverse map, normal
regular value, target frame or finite-set certificate. Both canonical level
and genuine tube are supplied by the existing original geometric producers. -/
theorem exists_actual_band_transverse_belt_slice {ε : ℝ} (hε : 0<ε) :
    let _ := bandLevelChartedSpace R hg t ht
    let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
      (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
    ∃a' : NormalBall (handleRadius D₂),‖a'.val‖<ε ∧
      (∀u v (h : actualBandParallelBeltSphere D₂ h₂ B t ht a' u=bandAttachingSphere D₃ h₃ B t ht v),
        MeetTransverseAt (actualBandParallelBeltSphere D₂ h₂ B t ht a')
          (bandAttachingSphere D₃ h₃ B t ht) u v h) ∧
      {q : CellBoundary 3×CellBoundary 3 |
        actualBandParallelBeltSphere D₂ h₂ B t ht a' q.1=bandAttachingSphere D₃ h₃ B t ht q.2}.Finite ∧
      (range (actualBandParallelBeltSphere D₂ h₂ B t ht a')∩range (bandAttachingSphere D₃ h₃ B t ht)).Finite := by
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg t ht
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
    (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
  exact exists_small_finite_transverse_parallel_slice
    (transportedTubeOpen (B.maps _ h₂ t ht) (beltTubeOpen U g D₂)) (bandBeltTube D₂ h₂ B t ht)
    (bandAttachingSphere D₃ h₃ B t ht) (bandAttachingSphere_smooth D₃ h₃ B t ht)
    (beltNormalRadius_pos D₂) (bandAttachingFrame D₃ h₃ B t ht) hε

end Poincare4D.NormalTubeParallelTransversality
