import FiniteTransverseSphereIntersections

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.TransverseSphereIntersections
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport OriginalSmoothSphereTubes
open FramedSphereTransport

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

/-- Direct genuine original sphere consumer: SAME actual produced regular
band flow, SAME old belt/attaching maps and SAME canonical target atlas.
All immersion and frame data are supplied internally by the actual tube
construction. Only the actual transverse-position condition remains.
This does not produce global transverse position or cross critical values. -/
theorem actual_band_belt_attaching_meetings_finite :
    let _ := bandLevelChartedSpace R hg t ht
    let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
      (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
    (∀u v (h : bandBeltSphere D₂ h₂ B t ht u=bandAttachingSphere D₃ h₃ B t ht v),
      MeetTransverseAt (bandBeltSphere D₂ h₂ B t ht) (bandAttachingSphere D₃ h₃ B t ht) u v h)→
    {q : CellBoundary 3×CellBoundary 3 |
      bandBeltSphere D₂ h₂ B t ht q.1=bandAttachingSphere D₃ h₃ B t ht q.2}.Finite := by
  let _ := bandLevelChartedSpace R hg t ht
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
    (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
  change (∀u v (h : bandBeltSphere D₂ h₂ B t ht u=bandAttachingSphere D₃ h₃ B t ht v),
    MeetTransverseAt (bandBeltSphere D₂ h₂ B t ht) (bandAttachingSphere D₃ h₃ B t ht) u v h)→
    {q : CellBoundary 3×CellBoundary 3 |
      bandBeltSphere D₂ h₂ B t ht q.1=bandAttachingSphere D₃ h₃ B t ht q.2}.Finite
  intro htrans
  exact finite_transverse_parameter_meetings
    (bandBeltSphere D₂ h₂ B t ht) (bandAttachingSphere D₃ h₃ B t ht)
    (bandBeltSphere_smooth D₂ h₂ B t ht) (bandAttachingSphere_smooth D₃ h₃ B t ht)
    (bandBeltSphere_closedEmbedding D₂ h₂ B t ht)
    (bandBeltFrame D₂ h₂ B t ht) (bandAttachingFrame D₃ h₃ B t ht) htrans

end Poincare4D.TransverseSphereIntersections
