import RegularDifferential

#check @LashofFormalSpatialGerms.ambientDifferential
#check @LashofFormalSpatialGerms.regularDifferential
#check @LashofFormalSpatialGerms.regularDifferential_reparam
#check @LashofFormalGermSSet.differential
#check @LashofFormalGermSSet.differential_restriction

#print axioms LashofFormalSpatialGerms.internalDomain
#print axioms LashofFormalSpatialGerms.internalDomain_isOpen
#print axioms LashofFormalSpatialGerms.internalPoint
#print axioms LashofFormalSpatialGerms.internalPoint_of_mem
#print axioms LashofFormalSpatialGerms.internalPoint_base
#print axioms LashofFormalSpatialGerms.internalPoint_continuousOn
#print axioms LashofFormalSpatialGerms.internalPoint_section
#print axioms LashofFormalSpatialGerms.internalPoint_injOn
#print axioms LashofFormalSpatialGerms.ambientDifferential
#print axioms LashofFormalSpatialGerms.ambientDifferential_second_mem
#print axioms LashofFormalSpatialGerms.ambientDifferential_apply
#print axioms LashofFormalSpatialGerms.regularDifferentialRepresentative
#print axioms LashofFormalSpatialGerms.regularDifferential_agrees
#print axioms LashofFormalSpatialGerms.regularDifferential
#print axioms LashofFormalSpatialGerms.regularDifferential_germ
#print axioms LashofFormalSpatialGerms.regularDifferential_restrictRepresentative
#print axioms LashofFormalSpatialGerms.regularDifferential_restrict
#print axioms LashofFormalSpatialGerms.regularDifferential_reparam_agrees
#print axioms LashofFormalSpatialGerms.regularDifferential_reparam
#print axioms LashofFormalGermSSet.differential
#print axioms LashofFormalGermSSet.differential_app
#print axioms LashofFormalGermSSet.differential_restriction

noncomputable section
open Set Topology
open LashofHandleContract (RegularFamily)
open LashofFormalSpatialGerms

/-- A literal nonempty original-space calibration, with no supplied formal data. -/
def originalInclusionGerm : FormalGerm (E := ℝ) Unit ℝ ℝ (univ : Set ℝ) :=
  regularDifferential (LashofRegularGerms.germ
    (LashofRegularGerms.inclusion (⊤ : TopologicalSpace.Opens ℝ) (subset_univ _)))

/-- The ambient M × M value is retained, rather than replaced by a U × U type. -/
example (U : TopologicalSpace.Opens ℝ) (z : FamilyTotal (E := ℝ) Unit ℝ U)
    (hy : z.val.2.2 ∈ U) :
    (ambientDifferential U (RegularFamily.inclusion Unit U)).toFun z = z.val.2 := by
  rw [ambientDifferential_apply U (RegularFamily.inclusion Unit U) z hy]
  exact Prod.ext z.property rfl

#print axioms originalInclusionGerm
