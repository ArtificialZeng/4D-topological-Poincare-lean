import OriginalSphereProducerTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualOriginalSphereIdentification
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport
open FramedSphereTransport TransverseSphereIntersections NormalTubeParallelTransversality
open CleanSphereArcs ActualSphereCoorientationIndex CanonicalSphereArcNormal
open ActualEndpointIntersectionCoefficients ActualTransverseSphereCornerChart
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace


/-- Both complete original sphere maps and their native derivatives are
identified, not just selected endpoint values or one-dimensional arc jets. -/
theorem originalSphereIdentificationTarget_holds : originalSphereIdentificationTarget := by
  intro P _ _ _ _ U g hg a b R c₂ c₃ D₂ h₂ D₃ h₃ B t ht ε hε
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
  let _ := bandLevelChartedSpace R hg t ht
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
    (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
  let O := transportedTubeOpen (B.maps _ h₂ t ht) (beltTubeOpen U g D₂)
  let T := bandBeltTube D₂ h₂ B t ht
  let Q := transportedTubeOpen (B.maps _ h₃ t ht) (attachingTubeOpen U g D₃)
  let S := bandAttachingTube D₃ h₃ B t ht
  let z₃ : NormalBall (handleRadius D₃) := ⟨0,by simpa using beltNormalRadius_pos D₃⟩
  have hgmap : bandAttachingSphere D₃ h₃ B t ht = normalSlice Q S z₃ :=
    (bandAttachingTube_zero_section D₃ h₃ B t ht).symm
  obtain ⟨v,hv,htrans,hfinite,_⟩ := exists_actual_band_transverse_belt_slice D₂ h₂ D₃ h₃ B t ht hε
  let f := originalParallelBeltFamily D₂ h₂ B t ht v
  let k := originalAttachingFamily D₃ h₃ B t ht
  have hf : (fun u => f (cellBoundary3Sphere u)) = normalSlice O T v := by
    funext u
    change actualBandParallelBeltSphere D₂ h₂ B t ht v
      (cellBoundary3Sphere.symm (cellBoundary3Sphere u)) = _
    rw [cellBoundary3Sphere.symm_apply_apply]
    rfl
  have hk : (fun u => k (cellBoundary3Sphere u)) = normalSlice Q S z₃ := by
    funext u
    change bandAttachingSphere D₃ h₃ B t ht
      (cellBoundary3Sphere.symm (cellBoundary3Sphere u)) = _
    rw [cellBoundary3Sphere.symm_apply_apply,hgmap]
  refine ⟨v,hv,?_,?_,?_,?_,?_,htrans,hfinite⟩
  · intro u
    rfl
  · intro u
    exact congrFun hgmap (cellBoundary3Sphere.symm u)
  · intro u
    change mfderiv _ _ (fun w => f (cellBoundary3Sphere w)) u = _
    rw [hf]
  · intro u
    change mfderiv _ _ (fun w => k (cellBoundary3Sphere w)) u = _
    rw [hk]
  · intro γ s
    change integerSign (arcReadingDet
      ((mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S)
        ((fun u => f (cellBoundary3Sphere u)) (γ s))).comp
        (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (fun w => f (cellBoundary3Sphere w)) (γ s))) γ s) = _
    rw [hf]
    rfl

/-- Internally produce ONE genuine smooth band flow before all sphere and slice
choices, using the actual original compact-sublevel transport supplier. -/
theorem originalSphereProducerTarget_holds : originalSphereProducerTarget := by
  intro P _ _ _ _ U g hg a b R hsub
  obtain ⟨B⟩ := exists_actual_smooth_level_transport (R:=R) (hg:=hg) hsub
  refine ⟨B,?_⟩
  intro c₂ c₃ D₂ h₂ D₃ h₃ t ht ε hε
  exact originalSphereIdentificationTarget_holds P U g hg a b R c₂ c₃ D₂ h₂ D₃ h₃ B t ht ε hε

#print axioms originalSphereProducerTarget_holds

#print axioms originalSphereIdentificationTarget_holds
end Poincare4D.ActualOriginalSphereIdentification
