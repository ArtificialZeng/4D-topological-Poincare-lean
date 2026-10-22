import HomotopyBoundarySection

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualHomotopyZeroExtension
open DifferentialGeometry.Topology ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualNormalQuotientBundle ActualSmoothNormalQuotientBundle ActualSmoothNormalTrivialization
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualIntegerFramingObstruction ActualWholeWhitneyBoundarySection ActualWholeBoundaryInteger
open ActualSmoothPrescribedBoundaryGerm WholeWhitneyCollar
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open ActualSmoothZeroExtension

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {e : Lens ≃ₜ ClosedDisk}

variable {hd : ContMDiff IPlane JFour ∞ d}
  {sigma : ActualBoundarySection d complexLens (sameSourceDiskHomeo e)}

/-- The actual new boundary loop in the ORIGINAL supplied D coordinates. -/
def sectionCoordinateLoop
    (D : ActualIntegerFramingData d hd complexLens (sameSourceDiskHomeo e) sigma)
    (tau : ActualBoundarySection d complexLens (sameSourceDiskHomeo e)) : C(Circle,Punctured) := by
  letI := D.disk_linear
  have hc : Continuous (fun w : Circle =>
      (D.diskCoordinates ⟨boundaryBase (sameSourceDiskHomeo e) w,tau.value w⟩).2) :=
    (D.diskCoordinates.continuousOn.comp_continuous tau.continuous_value
      (fun w => D.diskCoordinates.mem_source.mpr (by rw [D.disk_baseSet];trivial))).snd
  exact ⟨fun w => ⟨(D.diskCoordinates ⟨boundaryBase (sameSourceDiskHomeo e) w,tau.value w⟩).2,
    coordinate_nonzero D.diskCoordinates D.disk_baseSet _ _ (tau.nonzero w)⟩,hc.subtype_mk _⟩

@[simp] theorem sectionCoordinateLoop_value
    (D : ActualIntegerFramingData d hd complexLens (sameSourceDiskHomeo e) sigma)
    (tau : ActualBoundarySection d complexLens (sameSourceDiskHomeo e)) (w : Circle) :
    (sectionCoordinateLoop D tau w).val=
      (D.diskCoordinates ⟨boundaryBase (sameSourceDiskHomeo e) w,tau.value w⟩).2 := rfl

/-- Sealed genuine obstruction equivalence applied to the new literal section
and the SAME original trivialization; no nullhomotopy is assumed. -/
theorem section_extension_iff_null
    (D : ActualIntegerFramingData d hd complexLens (sameSourceDiskHomeo e) sigma)
    (tau : ActualBoundarySection d complexLens (sameSourceDiskHomeo e)) :
    HasNonzeroExtension tau ↔ (sectionCoordinateLoop D tau).Nullhomotopic := by
  rw [boundaryExtensionObstructionTarget_holds d complexLens (sameSourceDiskHomeo e)
    D.diskCoordinates D.disk_baseSet D.disk_linear tau]
  constructor
  · rintro ⟨c,hc,hnull⟩
    have heq : c=sectionCoordinateLoop D tau := by
      apply ContinuousMap.ext
      intro w
      apply Subtype.ext
      exact hc w
    exact heq ▸ hnull
  · intro hnull
    exact ⟨sectionCoordinateLoop D tau,fun _ => rfl,hnull⟩

/-- Actual integer data for another prescribed section, retaining EVERY original
coordinate and producing its true winding data from the genuine loop API. -/
def resectionIntegerData
    (D : ActualIntegerFramingData d hd complexLens (sameSourceDiskHomeo e) sigma)
    (tau : ActualBoundarySection d complexLens (sameSourceDiskHomeo e)) :
    ActualIntegerFramingData d hd complexLens (sameSourceDiskHomeo e) tau := by
  let W := Classical.choice (integerLoopTarget_holds (sectionCoordinateLoop D tau))
  exact {
    coordinates := D.coordinates
    diskCoordinates := D.diskCoordinates
    disk_baseSet := D.disk_baseSet
    disk_linear := D.disk_linear
    coordinate_restrict := D.coordinate_restrict
    loop := sectionCoordinateLoop D tau
    loop_value := fun _ => rfl
    winding := W
    extension_iff := (section_extension_iff_null D tau).trans W.null_iff }

@[simp] theorem resectionIntegerData_coordinates
    (D : ActualIntegerFramingData d hd complexLens (sameSourceDiskHomeo e) sigma)
    (tau : ActualBoundarySection d complexLens (sameSourceDiskHomeo e)) :
    (resectionIntegerData D tau).coordinates=D.coordinates := rfl

@[simp] theorem resectionIntegerData_loop
    (D : ActualIntegerFramingData d hd complexLens (sameSourceDiskHomeo e) sigma)
    (tau : ActualBoundarySection d complexLens (sameSourceDiskHomeo e)) :
    (resectionIntegerData D tau).loop=sectionCoordinateLoop D tau := rfl

end Poincare4D.ActualHomotopyZeroExtension
