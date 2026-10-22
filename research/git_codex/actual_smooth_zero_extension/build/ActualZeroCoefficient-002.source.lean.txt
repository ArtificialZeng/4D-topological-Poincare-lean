import SmoothZeroExtensionTarget
import ContinuousCollarAdjustment

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualSmoothZeroExtension
open DifferentialGeometry.Topology ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualNormalQuotientBundle ActualSmoothNormalQuotientBundle ActualSmoothNormalTrivialization
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualIntegerFramingObstruction ActualWholeWhitneyBoundarySection ActualWholeBoundaryInteger
open ActualSmoothPrescribedBoundaryGerm WholeWhitneyCollar
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

def physicalBoundary : Set ℂ := Set.range (fun p : Frontier => (frontierBase p : ℂ))

theorem physicalBoundary_compact : IsCompact physicalBoundary := by
  letI : CompactSpace Frontier := isCompact_iff_compactSpace.mp physicalFrontier_compact
  exact isCompact_range frontierBase_isClosedEmbedding.continuous

theorem physicalBoundary_subset : physicalBoundary⊆complexLens := by
  rintro z ⟨p,rfl⟩
  exact (frontierBase p).property

theorem fullLens_compact (e : Lens ≃ₜ ClosedDisk) : IsCompact complexLens := by
  letI : CompactSpace complexLens := (sameSourceDiskHomeo e).symm.compactSpace
  simpa only [Subtype.range_coe_subtype,Set.ofPred_mem_eq] using
    (isCompact_range (continuous_subtype_val : Continuous (Subtype.val : complexLens → ℂ)))

theorem fullLens_nonempty : complexLens.Nonempty :=
  ⟨frontierBase (lowerFrontier 0),(frontierBase (lowerFrontier 0)).property⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {hd : ContMDiff IPlane JFour ∞ d}
  {e : Lens ≃ₜ ClosedDisk} {sigma : ActualBoundarySection d complexLens (sameSourceDiskHomeo e)}

/-- SAME given disk and moving smooth coordinates, with literal quotient value. -/
theorem coefficient_disk_value (D : ActualIntegerFramingData d hd complexLens (sameSourceDiskHomeo e) sigma)
    (u : ∀ z : ℂ,TangentSpace JFour (d z)) (z : complexLens) :
    originalCoefficient D.coordinates u z=(D.diskCoordinates ⟨z,Submodule.Quotient.mk (u z)⟩).2 := by
  rw [D.coordinate_restrict,globalTrivialization_apply]
  exact originalCoefficient_on_room D.coordinates u ⟨z,D.coordinates.room.contains z.property⟩

/-- Integer zero ACTUALLY produces the continuous nonzero full-disk extension
via the sealed equivalence. Its coefficient retains the given native germ on
EVERY physical frontier point. There is no whole-disk extension input. -/
theorem actual_zero_continuous_coefficient
    (he : BoundaryComparison e)
    (D : ActualIntegerFramingData d hd complexLens (sameSourceDiskHomeo e) sigma)
    (u : ∀ z : ℂ,TangentSpace JFour (d z))
    (hb : ∀ w : Circle,
      (Submodule.Quotient.mk (u (boundaryBase (sameSourceDiskHomeo e) w)) :
        DiskNormalQuotient d (boundaryBase (sameSourceDiskHomeo e) w))=sigma.value w)
    (hz : integerWinding D.loop=0) :
    ∃ f : C(complexLens,ℂ),(∀ z,f z≠0) ∧
      ∀ p : Frontier,f (frontierBase p)=originalCoefficient D.coordinates u (frontierBase p) := by
  obtain ⟨τ,hτ,hn,hbτ⟩ := (actual_extension_iff_integer_zero D).mpr hz
  let f : C(complexLens,ℂ) := ⟨fun z => (D.diskCoordinates ⟨z,τ z⟩).2,
    (D.diskCoordinates.continuousOn.comp_continuous hτ
      (fun z => D.diskCoordinates.mem_source.mpr (by rw [D.disk_baseSet];trivial))).snd⟩
  refine ⟨f,?_,?_⟩
  · intro z hf
    letI := D.disk_linear
    let L := D.diskCoordinates.linearEquivAt ℝ z (by rw [D.disk_baseSet];trivial)
    apply hn z
    apply L.injective
    exact hf.trans (map_zero L).symm
  · intro p
    obtain ⟨w,rfl⟩ := circleFrontier_surjective e he p
    change (D.diskCoordinates ⟨boundaryBase (sameSourceDiskHomeo e) w,
      τ (boundaryBase (sameSourceDiskHomeo e) w)⟩).2=_
    rw [hbτ w,←hb w]
    exact (coefficient_disk_value D u (boundaryBase (sameSourceDiskHomeo e) w)).symm

end Poincare4D.ActualSmoothZeroExtension
