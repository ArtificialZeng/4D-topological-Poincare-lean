import SameCoordinateSectionData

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

/-- A REAL homotopy of punctured coordinate loops, obtained by applying the
ORIGINAL D trivialization to the supplied jointly continuous fiberwise homotopy.
Its base is exactly frontierBase(circleFrontier e he w)=boundaryBase E w. -/
def coordinateFiberHomotopy (he : BoundaryComparison e)
    (D : ActualIntegerFramingData d hd complexLens (sameSourceDiskHomeo e) sigma)
    (u : ∀ z : ℂ,TangentSpace JFour (d z))
    (H : ∀ t : unitInterval,∀ p : Frontier,DiskNormalQuotient d (frontierBase p))
    (hH : Continuous (fun q : unitInterval × Frontier =>
      (⟨frontierBase q.2,H q.1 q.2⟩ : NormalTotal d complexLens)))
    (hHn : ∀ t p,H t p≠0)
    (h0 : ∀ w : Circle,H 0 (circleFrontier e he w)=sigma.value w)
    (h1 : ∀ p : Frontier,H 1 p=Submodule.Quotient.mk (u (frontierBase p))) :
    ContinuousMap.Homotopy D.loop
      (sectionCoordinateLoop D (nativeGermBoundarySection he u H hH hHn h1)) := by
  letI := D.disk_linear
  have hp : Continuous (fun q : unitInterval × Circle => (q.1,circleFrontier e he q.2)) :=
    continuous_fst.prodMk ((circleFrontier_continuous e he).comp continuous_snd)
  have hc := (D.diskCoordinates.continuousOn.comp_continuous (hH.comp hp)
    (fun q => D.diskCoordinates.mem_source.mpr (by rw [D.disk_baseSet];trivial))).snd
  refine {
    toFun := fun q => ⟨(D.diskCoordinates
      ⟨frontierBase (circleFrontier e he q.2),H q.1 (circleFrontier e he q.2)⟩).2,
      coordinate_nonzero D.diskCoordinates D.disk_baseSet _ _ (hHn q.1 _)⟩
    continuous_toFun := hc.subtype_mk _
    map_zero_left := ?_
    map_one_left := ?_ }
  · intro w
    apply Subtype.ext
    change (D.diskCoordinates ⟨frontierBase (circleFrontier e he w),
      H 0 (circleFrontier e he w)⟩).2=(D.loop w).val
    rw [h0 w]
    exact (D.loop_value w).symm
  · intro w
    apply Subtype.ext
    change (D.diskCoordinates ⟨frontierBase (circleFrontier e he w),
      H 1 (circleFrontier e he w)⟩).2=_
    rw [h1]
    rfl

/-- Actual zero is transported by the proved punctured homotopy and the sealed
nullhomotopy/winding equivalence. No signed-integer equality is assumed. -/
theorem winding_zero_of_actual_homotopy {c₀ c₁ : C(Circle,Punctured)}
    (F : ContinuousMap.Homotopy c₀ c₁) (hz : integerWinding c₀=0) :
    integerWinding c₁=0 := by
  obtain ⟨p,hp⟩ := (integerWinding_null_iff c₀).mpr hz
  apply (integerWinding_null_iff c₁).mp
  exact ⟨p,(show c₁.Homotopic c₀ from ⟨F.symm⟩).trans hp⟩

/-- The NEW actual section's genuine winding zero is DERIVED from the ORIGINAL
D.loop zero and supplied fiber homotopy, in the SAME original coordinates. -/
theorem actual_germ_winding_zero (he : BoundaryComparison e)
    (D : ActualIntegerFramingData d hd complexLens (sameSourceDiskHomeo e) sigma)
    (u : ∀ z : ℂ,TangentSpace JFour (d z))
    (H : ∀ t : unitInterval,∀ p : Frontier,DiskNormalQuotient d (frontierBase p))
    (hH : Continuous (fun q : unitInterval × Frontier =>
      (⟨frontierBase q.2,H q.1 q.2⟩ : NormalTotal d complexLens)))
    (hHn : ∀ t p,H t p≠0)
    (h0 : ∀ w : Circle,H 0 (circleFrontier e he w)=sigma.value w)
    (h1 : ∀ p : Frontier,H 1 p=Submodule.Quotient.mk (u (frontierBase p)))
    (hz : integerWinding D.loop=0) :
    integerWinding (resectionIntegerData D (nativeGermBoundarySection he u H hH hHn h1)).loop=0 := by
  change integerWinding (sectionCoordinateLoop D (nativeGermBoundarySection he u H hH hHn h1))=0
  exact winding_zero_of_actual_homotopy (coordinateFiberHomotopy he D u H hH hHn h0 h1) hz

end Poincare4D.ActualHomotopyZeroExtension
