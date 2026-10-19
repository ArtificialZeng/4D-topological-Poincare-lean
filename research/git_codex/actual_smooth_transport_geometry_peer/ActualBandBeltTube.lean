import ActualBandBeltFraming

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
  (D : MorseChart 5 2 two_le_five c fiveModel g)
  (hs : c+(handleRadius D)^2/2∈Icc a b)
  (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t∈Icc a b)

/-- Entire OLD belt tube, retaining its exact original normal coordinates,
transported to the independently specified image open set in the new level. -/
def bandBeltTube :
    let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
    let _ := bandLevelChartedSpace R hg t ht
    NormalSphereProduct (handleRadius D) ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯
      transportedTubeOpen (B.maps _ hs t ht) (beltTubeOpen U g D) := by
  let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
  let _ := bandLevelChartedSpace R hg t ht
  exact transportedTubeDiffeomorph (B.maps _ hs t ht) (beltTubeOpen U g D)
    (actualIndexTwoBeltTubeDiffeomorph U g hg D
      (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs))

@[simp] theorem bandBeltTube_apply_val (z : NormalSphereProduct (handleRadius D)) :
    let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
    let _ := bandLevelChartedSpace R hg t ht
    (bandBeltTube D hs B t ht z).val=B.maps _ hs t ht (beltTubeMap D z) := by
  let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
  let _ := bandLevelChartedSpace R hg t ht
  change B.maps _ hs t ht
    ((actualIndexTwoBeltTubeDiffeomorph U g hg D
      (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)) z).val=_
  rw [actualIndexTwoBeltTubeDiffeomorph_apply_val]

/-- Whole actual zero-section identity, not only equality at selected points. -/
theorem bandBeltTube_zero_section :
    let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
    let _ := bandLevelChartedSpace R hg t ht
    tubeZeroSphere (beltNormalRadius_pos D)
      (transportedTubeOpen (B.maps _ hs t ht) (beltTubeOpen U g D)) (bandBeltTube D hs B t ht)=
      bandBeltSphere D hs B t ht := by
  let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
  let _ := bandLevelChartedSpace R hg t ht
  change tubeZeroSphere (beltNormalRadius_pos D) _
    (transportedTubeDiffeomorph (B.maps _ hs t ht) (beltTubeOpen U g D)
      (actualIndexTwoBeltTubeDiffeomorph U g hg D
        (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)))=_
  rw [transportedTube_zero_section,actualBeltZeroSphere_eq]
  rfl

/-- Physical end membership remains exactly that of the SAME original tube point. -/
theorem bandBeltTube_ends (z : NormalSphereProduct (handleRadius D)) :
    let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
    let _ := bandLevelChartedSpace R hg t ht
    ((bandBeltTube D hs B t ht z).val.val∈range (bottom (U:Set P)) ↔
      (beltTubeMap D z).val∈range (bottom (U:Set P))) ∧
    ((bandBeltTube D hs B t ht z).val.val∈range (top (U:Set P)) ↔
      (beltTubeMap D z).val∈range (top (U:Set P))) := by
  let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
  let _ := bandLevelChartedSpace R hg t ht
  rw [bandBeltTube_apply_val]
  exact B.ends _ hs t ht (beltTubeMap D z)

/-- The target inverse retains the SAME old normal-coordinate inverse;
only the actual band map is undone first. -/
theorem bandBeltTube_inverse_original_coordinates :
    let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
    let _ := bandLevelChartedSpace R hg t ht
    ∀y : transportedTubeOpen (B.maps _ hs t ht) (beltTubeOpen U g D),
      (bandBeltTube D hs B t ht).symm y=
        beltTubeInverseOnOpen U g D ⟨(B.maps _ hs t ht).symm y.val,by
          obtain ⟨x,hx,hxy⟩ := y.property
          rw [←hxy,Diffeomorph.symm_apply_apply]
          exact hx⟩ := by
  let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
  let _ := bandLevelChartedSpace R hg t ht
  change ∀y : transportedTubeOpen (B.maps _ hs t ht) (beltTubeOpen U g D), _
  intro y
  rfl

end Poincare4D.FramedSphereTransport
