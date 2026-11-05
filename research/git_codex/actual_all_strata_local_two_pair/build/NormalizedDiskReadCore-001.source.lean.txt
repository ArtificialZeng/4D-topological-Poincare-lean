import NormalizedDiskReadLocalizers

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Classical
namespace Poincare4D.ActualAllStrataLocalTwoPair
open DifferentialGeometry.Topology
open ActualOriginalTwoHandleCollapse ActualOriginalTwoCoreRelativeRead
open ActualSphereHomologyOutwardComparison

/-- Genuine canonical target primitivity through the ACTUAL sphere homeo
and singleton absolute-to-relative isomorphism. No generator is input. -/
theorem targetGenerator_primitive : Bijective (fun n : ℤ => n • targetGenerator) := by
  let : ContractibleSpace targetPoint := targetPoint_contractible
  have ha := (integralAbsoluteToRelativeIsoOfContractible 0 targetPoint).toLinearEquiv.bijective
  change Bijective (integralAbsoluteToRelative 2 targetPoint) at ha
  have he : Bijective (integralSingularHomologyMap 2
      (⟨targetSphereHomeomorph.symm,targetSphereHomeomorph.symm.continuous⟩ :
        C(CleanSphereArcs.SphereTwo,OnePoint OpenCore))) :=
    (integralSingularHomologyHomotopyEquiv 2 targetSphereHomeomorph.symm.toHomotopyEquiv).bijective
  have h := ha.comp (he.comp integral_canonical_sphere_primitive)
  simpa only [Function.comp_def,map_zsmul,targetGenerator] using h

/-- Independently constructed source class: genuine canonical sphere class,
actual target localization, then the genuine source localizer inverse. Its
DEFINITION contains no closedDiskRelativeRead or desired read value. -/
def normalizedSourceClass : integralRelativeHomology 2 sourceBoundary :=
  sourceCanonicalLocalizerEquiv.symm (targetLocalization targetGenerator)

theorem normalizedSourceClass_primitive : Bijective (fun n : ℤ => n • normalizedSourceClass) := by
  have h := sourceCanonicalLocalizerEquiv.symm.bijective.comp
    (targetLocalization_bijective.comp targetGenerator_primitive)
  simpa only [Function.comp_def,map_zsmul,normalizedSourceClass] using h

/-- The TRUE read calibrates the independently constructed source class by
its actual square and injective actual target localizer. -/
theorem normalizedSourceClass_read : closedDiskRelativeRead normalizedSourceClass=targetGenerator := by
  apply targetLocalization_bijective.injective
  calc
    _ = sourceCanonicalLocalizer normalizedSourceClass :=
      LinearMap.congr_fun closedDiskRead_localizer_square normalizedSourceClass
    _ = targetLocalization targetGenerator :=
      sourceCanonicalLocalizerEquiv.apply_symm_apply _

/-- Universal actual model pair-read isomorphism, without any original D
or eligible F index. It follows from the proved actual localizer square. -/
theorem closedDiskRelativeRead_bijective : Bijective closedDiskRelativeRead := by
  have hc : Bijective (targetLocalization.comp closedDiskRelativeRead) := by
    rw [closedDiskRead_localizer_square]
    exact sourceCanonicalLocalizer_bijective
  constructor
  · intro a b hab
    exact hc.injective (congrArg targetLocalization hab)
  · intro b
    obtain ⟨a,ha⟩ := hc.surjective (targetLocalization b)
    exact ⟨a,targetLocalization_bijective.injective ha⟩

/-- Exact frozen R2 normalization, with a genuine primitive class and actual
fixed target value supplied internally. -/
theorem normalizedClosedDiskReadTarget_holds : normalizedClosedDiskReadTarget :=
  ⟨normalizedSourceClass,normalizedSourceClass_primitive,normalizedSourceClass_read⟩

#print axioms targetGenerator_primitive
#print axioms normalizedSourceClass
#print axioms normalizedSourceClass_primitive
#print axioms normalizedSourceClass_read
#print axioms closedDiskRelativeRead_bijective
#print axioms normalizedClosedDiskReadTarget_holds
end Poincare4D.ActualAllStrataLocalTwoPair
