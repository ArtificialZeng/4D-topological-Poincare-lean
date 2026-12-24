import Submission.P4D.Port436
import Submission.P4D.FormalModelIndependence
import Submission.P4D.RegularDifferential

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The original differential is independent of the tangent model. The two
near-diagonal sources chosen by differentiation need not be equal; agreement
is proved on their actual intersection, retaining all physical values. -/
noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory
open scoped ContinuousMap
open LashofFormalSpatialGerms

namespace LashofFormalModelIndependence

variable {E E' : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  [TopologicalSpace E'] [AddCommGroup E'] [IsTopologicalAddGroup E']
  {P M Q : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
  [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace.MetrizableSpace M]
  [ChartedSpace E M] [ChartedSpace E Q] [ChartedSpace E' M] [ChartedSpace E' Q]
  {X : Set M}

local instance domainParacompact (U : TopologicalSpace.Opens M) :
    ParacompactSpace (P × U) := by
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  infer_instance

/-- Whole-section agreement of the actual differentiated representatives.
No equality between the independently chosen differential sources is used. -/
theorem changeRepresentative_differential_agrees
    (f : LashofRegularGerms.Representative P M Q X) :
    UniformlyAgree
      (changeRepresentative (E' := E') (regularDifferentialRepresentative (E := E) f))
      (regularDifferentialRepresentative (E := E') f) := by
  let F := changeRepresentative (E' := E') (regularDifferentialRepresentative (E := E) f)
  let G := regularDifferentialRepresentative (E := E') f
  let S : Set (FamilyTotal (E := E') P M f.domain) :=
    (F.map.source ∩ G.map.source) ∩ internalDomain (E := E') f.domain
  have hS : IsOpen S := (F.map.open_source.inter G.map.open_source).inter
    (internalDomain_isOpen f.domain)
  have hs (b : P × f.domain) :
      (FamilyBundle (E := E') P M f.domain).sectionMap b ∈ S :=
    ⟨⟨F.map.section_mem_source b,G.map.section_mem_source b⟩,b.2.property⟩
  refine ⟨f.domain,f.contains,le_rfl,le_rfl,S,hS,hs,?_⟩
  intro z hz
  change totalInclusion (E := E') (le_refl f.domain) z ∈ F.map.source ∧
    totalInclusion (E := E') (le_refl f.domain) z ∈ G.map.source ∧
    F.map.toFun (totalInclusion (E := E') (le_refl f.domain) z) =
      G.map.toFun (totalInclusion (E := E') (le_refl f.domain) z)
  rw [totalInclusion_id]
  refine ⟨hz.1.1,hz.1.2,?_⟩
  change (ambientDifferential (E := E) f.domain f.family).toFun z =
    (ambientDifferential (E := E') f.domain f.family).toFun z
  rw [ambientDifferential_apply (E := E) f.domain f.family z hz.2,
    ambientDifferential_apply (E := E') f.domain f.family z hz.2]

/-- Actual original quotient equality, for every original regular germ. -/
theorem changeGerm_differential (f : LashofRegularGerms.Germ P M Q X) :
    changeGerm (E' := E') (regularDifferential (E := E) f) =
      regularDifferential (E := E') f := by
  induction f using Quotient.inductionOn with
  | h f => exact Quotient.sound (changeRepresentative_differential_agrees f)

/-- The actual differential commutes with the model isomorphism in every
simplicial degree, without changing the original regular germ complex. -/
theorem differential_square (X : Set M) :
    LashofFormalGermSSet.differential (E := E) M Q X ≫
        (modelIso (E := E) (E' := E') (Q := Q) X).hom =
      LashofFormalGermSSet.differential (E := E') M Q X := by
  ext n f
  exact changeGerm_differential f

end LashofFormalModelIndependence
#print axioms LashofFormalModelIndependence.changeRepresentative_differential_agrees
#print axioms LashofFormalModelIndependence.changeGerm_differential
#print axioms LashofFormalModelIndependence.differential_square
