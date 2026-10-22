import RelativeNormalTarget
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeNormalCoordinates
open ActualNativeTwistFitting ActualPrescribedFramingConsumerSpec
open ActualSmoothNormalTrivialization ActualSmoothNormalQuotientBundle
open ActualWholeBoundaryInteger ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming ActualWhitneyCircle
open ActualWholeWhitneyBoundarySection ActualImmersionNormalFrame ActualNormalQuotientBundle
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open SameRichCollarGenericDisk ActualLowerWhitneyRepresentative CanonicalSphereArcNormal
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualNativeTwistRoom
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ→CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set (ℝ×ℝ)}
  {B : ProtectedGenericDisk W.collar F N}



open ActualWhitneyBoundaryExtension

/-- Assemble the ACTUAL integer data with the supplied genuine smooth
coordinates retained literally. Reuses the existing loop/obstruction theorems;
no favorable integer, extension, or independent replacement coordinates. -/
theorem integer_data_with_coordinates
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d) (S0 : Set ℂ)
    (e : S0 ≃ₜ ClosedDisk) (sigma : ActualBoundarySection d S0 e)
    (C : SmoothNormalCoordinateData d hd S0) :
    ∃ J : ActualIntegerFramingData d hd S0 e sigma,
      J.coordinates=C ∧ ∀ (z : S0) (q : DiskNormalQuotient d z),
        (J.diskCoordinates ⟨z,q⟩).2=(diskTrivialization C ⟨z,q⟩).2 := by
  let t := diskTrivialization C
  have ht : t.baseSet=univ := rfl
  have hl := diskTrivialization_linear C
  letI := hl
  have hc : Continuous (fun u : Circle=>(t ⟨boundaryBase e u,sigma.value u⟩).2) :=
    (t.continuousOn.comp_continuous sigma.continuous_value
      (fun _=>t.mem_source.mpr (by rw [ht];trivial))).snd
  let c : C(Circle,Punctured) :=
    ⟨fun u=>⟨(t ⟨boundaryBase e u,sigma.value u⟩).2,
      coordinate_nonzero t ht _ _ (sigma.nonzero u)⟩,hc.subtype_mk _⟩
  have hext : HasNonzeroExtension sigma ↔ c.Nullhomotopic := by
    rw [boundaryExtensionObstructionTarget_holds d S0 e t ht hl sigma]
    constructor
    · rintro ⟨c',hc',hnull⟩
      have heq : c'=c := by
        apply ContinuousMap.ext
        intro u
        apply Subtype.ext
        exact hc' u
      exact heq ▸ hnull
    · intro hnull
      exact ⟨c,fun _=>rfl,hnull⟩
  obtain ⟨wind⟩ := integerLoopTarget_holds c
  let J : ActualIntegerFramingData d hd S0 e sigma := {
    coordinates := C
    diskCoordinates := t
    disk_baseSet := ht
    disk_linear := hl
    coordinate_restrict := diskTrivialization_restrict C
    loop := c
    loop_value := fun _=>rfl
    winding := wind
    extension_iff := hext.trans wind.null_iff
  }
  exact ⟨J,rfl,fun _ _=>rfl⟩

end Poincare4D.ActualRelativeNormalCoordinates
