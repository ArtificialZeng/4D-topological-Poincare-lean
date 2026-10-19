import ActualBandAttachingFraming

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.FramedSphereTransport
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {a b : ℝ}
  {R : RegularBand U g a b} {c : ℝ}
  (D : MorseChart 5 3 three_le_five c fiveModel g)
  (hs : c-handleHeight D∈Icc a b)
  (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t∈Icc a b)

/-- Entire OLD attaching tube, retaining its exact original normal coordinates,
transported to the independently specified image open set in the new level. -/
def bandAttachingTube :
    let _ := bandLevelChartedSpace R hg (c-handleHeight D) hs
    let _ := bandLevelChartedSpace R hg t ht
    NormalSphereProduct (handleRadius D) ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯
      transportedTubeOpen (B.maps _ hs t ht) (attachingTubeOpen U g D) := by
  let _ := bandLevelChartedSpace R hg (c-handleHeight D) hs
  let _ := bandLevelChartedSpace R hg t ht
  exact transportedTubeDiffeomorph (B.maps _ hs t ht) (attachingTubeOpen U g D)
    (actualIndexThreeAttachingTubeDiffeomorph U g hg D
      (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs))

@[simp] theorem bandAttachingTube_apply_val (z : NormalSphereProduct (handleRadius D)) :
    let _ := bandLevelChartedSpace R hg (c-handleHeight D) hs
    let _ := bandLevelChartedSpace R hg t ht
    (bandAttachingTube D hs B t ht z).val=B.maps _ hs t ht (attachingTubeMap D z) := by
  let _ := bandLevelChartedSpace R hg (c-handleHeight D) hs
  let _ := bandLevelChartedSpace R hg t ht
  change B.maps _ hs t ht
    ((actualIndexThreeAttachingTubeDiffeomorph U g hg D
      (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)) z).val=_
  rw [actualIndexThreeAttachingTubeDiffeomorph_apply_val]

/-- Whole actual zero-section identity, not only equality at selected points. -/
theorem bandAttachingTube_zero_section :
    let _ := bandLevelChartedSpace R hg (c-handleHeight D) hs
    let _ := bandLevelChartedSpace R hg t ht
    tubeZeroSphere (beltNormalRadius_pos D)
      (transportedTubeOpen (B.maps _ hs t ht) (attachingTubeOpen U g D)) (bandAttachingTube D hs B t ht)=
      bandAttachingSphere D hs B t ht := by
  let _ := bandLevelChartedSpace R hg (c-handleHeight D) hs
  let _ := bandLevelChartedSpace R hg t ht
  change tubeZeroSphere (beltNormalRadius_pos D) _
    (transportedTubeDiffeomorph (B.maps _ hs t ht) (attachingTubeOpen U g D)
      (actualIndexThreeAttachingTubeDiffeomorph U g hg D
        (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)))=_
  rw [transportedTube_zero_section,actualAttachingZeroSphere_eq]
  rfl

/-- Physical end membership remains exactly that of the SAME original tube point. -/
theorem bandAttachingTube_ends (z : NormalSphereProduct (handleRadius D)) :
    let _ := bandLevelChartedSpace R hg (c-handleHeight D) hs
    let _ := bandLevelChartedSpace R hg t ht
    ((bandAttachingTube D hs B t ht z).val.val∈range (bottom (U:Set P)) ↔
      (attachingTubeMap D z).val∈range (bottom (U:Set P))) ∧
    ((bandAttachingTube D hs B t ht z).val.val∈range (top (U:Set P)) ↔
      (attachingTubeMap D z).val∈range (top (U:Set P))) := by
  let _ := bandLevelChartedSpace R hg (c-handleHeight D) hs
  let _ := bandLevelChartedSpace R hg t ht
  rw [bandAttachingTube_apply_val]
  exact B.ends _ hs t ht (attachingTubeMap D z)

/-- The target inverse retains the SAME old normal-coordinate inverse;
only the actual band map is undone first. -/
theorem bandAttachingTube_inverse_original_coordinates :
    let _ := bandLevelChartedSpace R hg (c-handleHeight D) hs
    let _ := bandLevelChartedSpace R hg t ht
    ∀y : transportedTubeOpen (B.maps _ hs t ht) (attachingTubeOpen U g D),
      (bandAttachingTube D hs B t ht).symm y=
        attachingTubeInverseOnOpen U g D ⟨(B.maps _ hs t ht).symm y.val,by
          obtain ⟨x,hx,hxy⟩ := y.property
          rw [←hxy,Diffeomorph.symm_apply_apply]
          exact hx⟩ := by
  let _ := bandLevelChartedSpace R hg (c-handleHeight D) hs
  let _ := bandLevelChartedSpace R hg t ht
  change ∀y : transportedTubeOpen (B.maps _ hs t ht) (attachingTubeOpen U g D), _
  intro y
  rfl

end Poincare4D.FramedSphereTransport
