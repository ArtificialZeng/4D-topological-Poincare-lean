import NormalizedDiskReadTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Classical
namespace Poincare4D.ActualAllStrataLocalTwoPair
open DifferentialGeometry.Topology
open ActualOriginalTwoHandleCollapse ActualOriginalTwoCoreRelativeRead

def sourceFinitePairMap :
    integralRelativeHomology 2 ({readOrigin}ᶜ : Set OpenCore) →ₗ[ℤ]
      integralRelativeHomology 2 sourcePuncturedDisk :=
  integralRelativeHomologyMap 2 sourceInteriorInclusion sourceInteriorInclusion_puncture_maps

def targetFinitePairMap :
    integralRelativeHomology 2 ({readOrigin}ᶜ : Set OpenCore) →ₗ[ℤ]
      integralRelativeHomology 2 targetPunctured :=
  integralRelativeHomologyMap 2 targetFiniteInclusion targetFiniteInclusion_puncture_maps

def sourceFinitePairEquiv :
    integralRelativeHomology 2 ({readOrigin}ᶜ : Set OpenCore) ≃ₗ[ℤ]
      integralRelativeHomology 2 sourcePuncturedDisk :=
  LinearEquiv.ofBijective sourceFinitePairMap sourceInteriorInclusion_local_bijective

/-- Canonical source-to-sphere localizer built ONLY from actual original
source localization and the two genuine finite open-inclusion local maps. -/
def sourceCanonicalLocalizer : integralRelativeHomology 2 sourceBoundary →ₗ[ℤ]
    integralRelativeHomology 2 targetPunctured :=
  targetFinitePairMap.comp (sourceFinitePairEquiv.symm.toLinearMap.comp sourceLocalization)

theorem sourceCanonicalLocalizer_bijective : Bijective sourceCanonicalLocalizer :=
  targetFiniteInclusion_local_bijective.comp
    (sourceFinitePairEquiv.symm.bijective.comp sourceLocalization_bijective)

def sourceCanonicalLocalizerEquiv : integralRelativeHomology 2 sourceBoundary ≃ₗ[ℤ]
    integralRelativeHomology 2 targetPunctured :=
  LinearEquiv.ofBijective sourceCanonicalLocalizer sourceCanonicalLocalizer_bijective

/-- The SAME actual fixed read on its literal punctured source/target pairs. -/
def normalizedPuncturedRead : integralRelativeHomology 2 sourcePuncturedDisk →ₗ[ℤ]
    integralRelativeHomology 2 targetPunctured :=
  integralRelativeHomologyMap 2 closedDiskReadMap closedDiskReadMap_puncture_maps

/-- The entire real finite-function identity induces its actual pair-map square. -/
theorem normalizedPuncturedRead_comp_source :
    normalizedPuncturedRead.comp sourceFinitePairMap=targetFinitePairMap := by
  unfold normalizedPuncturedRead sourceFinitePairMap targetFinitePairMap
  rw [←integralRelativeHomologyMap_comp]
  simp only [closedDiskReadMap_comp_interior]

theorem normalizedPuncturedRead_eq : normalizedPuncturedRead=
    targetFinitePairMap.comp sourceFinitePairEquiv.symm.toLinearMap := by
  ext z
  have hc := LinearMap.congr_fun normalizedPuncturedRead_comp_source (sourceFinitePairEquiv.symm z)
  change normalizedPuncturedRead (sourceFinitePairEquiv (sourceFinitePairEquiv.symm z))=
    targetFinitePairMap (sourceFinitePairEquiv.symm z) at hc
  rw [sourceFinitePairEquiv.apply_symm_apply] at hc
  exact hc

/-- The TRUE closedDiskRead commutes with the independent source/target
localizers. No successful comparison equation is an input. -/
theorem closedDiskRead_localizer_square :
    targetLocalization.comp closedDiskRelativeRead=sourceCanonicalLocalizer := by
  have hs : targetLocalization.comp closedDiskRelativeRead=
      normalizedPuncturedRead.comp sourceLocalization := by
    unfold targetLocalization closedDiskRelativeRead normalizedPuncturedRead sourceLocalization
    rw [←integralRelativeHomologyMap_comp,←integralRelativeHomologyMap_comp]
    rfl
  rw [hs,normalizedPuncturedRead_eq]
  rfl

#print axioms sourceCanonicalLocalizer_bijective
#print axioms normalizedPuncturedRead_comp_source
#print axioms closedDiskRead_localizer_square
end Poincare4D.ActualAllStrataLocalTwoPair
