import Submission.P4D.Port436
import Submission.P4D.CommonFaceRepresentatives
import Submission.P4D.ClosedRepresentativePasting

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open PunctureSmoothing.Microbundle.HornSpatial
open LashofFormalSpatialGerms

namespace LashofFormalHornAssembly

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  {P H M Q : Type*} [TopologicalSpace P] [TopologicalSpace H]
  [TopologicalSpace M] [TopologicalSpace Q] [ChartedSpace E M] [ChartedSpace E Q]
  {K : Set M}

def parameterTotalHomeomorph (e : P ≃ₜ H) (U : TopologicalSpace.Opens M) :
    FamilyTotal (E := E) P M U ≃ₜ FamilyTotal (E := E) H M U where
  toFun := parameterTotal ⟨e,e.continuous⟩ U
  invFun := parameterTotal ⟨e.symm,e.symm.continuous⟩ U
  left_inv z := by
    apply Subtype.ext
    exact Prod.ext (Prod.ext (e.symm_apply_apply _) rfl) rfl
  right_inv z := by
    apply Subtype.ext
    exact Prod.ext (Prod.ext (e.apply_symm_apply _) rfl) rfl
  continuous_toFun := (parameterTotal ⟨e,e.continuous⟩ U).continuous
  continuous_invFun := (parameterTotal ⟨e.symm,e.symm.continuous⟩ U).continuous

/-- The actual total space over a parameter subset, with its induced topology. -/
def parameterRestrictionHomeomorph (C : Set H) (U : TopologicalSpace.Opens M) :
    FamilyTotal (E := E) C M U ≃ₜ
      {z : FamilyTotal (E := E) H M U | z.val.1.1 ∈ C} where
  toFun z := ⟨⟨((z.val.1.1.val,z.val.1.2),z.val.2),z.property⟩,z.val.1.1.property⟩
  invFun z := ⟨((⟨z.val.val.1.1,z.property⟩,z.val.val.1.2),z.val.val.2),z.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def overlapTotalHomeomorph (C : Set H) (e : P ≃ₜ C) (U : TopologicalSpace.Opens M) :
    FamilyTotal (E := E) P M U ≃ₜ
      {z : FamilyTotal (E := E) H M U | z.val.1.1 ∈ C} :=
  (parameterTotalHomeomorph e U).trans (parameterRestrictionHomeomorph C U)

/-- An open source on a genuine parameter overlap has an ambient open
representative, including the entire section over that overlap. -/
theorem exists_ambient_parameter_source (C : Set H) (e : P ≃ₜ C)
    (U : TopologicalSpace.Opens M) (S : Set (FamilyTotal (E := E) P M U))
    (hS : IsOpen S) (hs : ∀ b, (FamilyBundle (E := E) P M U).sectionMap b ∈ S) :
    ∃ O : Set (FamilyTotal (E := E) H M U), IsOpen O ∧
      (∀ b : H × U, b.1 ∈ C → (FamilyBundle (E := E) H M U).sectionMap b ∈ O) ∧
      ∀ z (hz : z.val.1.1 ∈ C), z ∈ O →
        (overlapTotalHomeomorph (E := E) C e U).symm ⟨z,hz⟩ ∈ S := by
  let eT := overlapTotalHomeomorph (E := E) C e U
  obtain ⟨O,hO,he⟩ := isOpen_induced_iff.mp (hS.preimage eT.symm.continuous)
  have hm (z : {z : FamilyTotal (E := E) H M U | z.val.1.1 ∈ C}) :
      z.val ∈ O ↔ eT.symm z ∈ S := by
    change z ∈ Subtype.val ⁻¹' O ↔ z ∈ eT.symm ⁻¹' S
    rw [he]
  refine ⟨O,hO,?_,fun z hz h => (hm ⟨z,hz⟩).mp h⟩
  intro b hb
  apply (hm ⟨(FamilyBundle (E := E) H M U).sectionMap b,hb⟩).mpr
  exact hs (e.symm ⟨b.1,hb⟩,b.2)

def parameterClosedBase (C : Set H) (V : TopologicalSpace.Opens M) : Set (H × V) :=
  Prod.fst ⁻¹' C

def closedParameterBase (C : Set H) (a : C(C,P))
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    C(parameterClosedBase C V, P × U) :=
  ⟨fun b => (a ⟨b.val.1,b.property⟩,⟨b.val.2.val,hVU b.val.2.property⟩),by fun_prop⟩

def closedParameterTotal (C : Set H) (a : C(C,P))
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    C(PullbackTotal (FamilyBundle (E := E) H M V)
      (⟨Subtype.val,continuous_subtype_val⟩ : C(parameterClosedBase C V,H × V)),
      FamilyTotal (E := E) P M U) :=
  ⟨fun z => ⟨(closedParameterBase C a hVU z.val.1,z.val.2.val.2),by
      change z.val.1.val.2.val = z.val.2.val.2.1
      exact (congrArg (fun b : H × V => b.2.val) z.property).trans z.val.2.property⟩,
    by fun_prop⟩

theorem closedParameterTotal_section (C : Set H) (a : C(C,P))
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) (b : parameterClosedBase C V) :
    closedParameterTotal (E := E) C a hVU
      ((pullback (FamilyBundle (E := E) H M V)
        (⟨Subtype.val,continuous_subtype_val⟩ : C(parameterClosedBase C V,H × V))).sectionMap b) =
      (FamilyBundle (E := E) P M U).sectionMap (closedParameterBase C a hVU b) := rfl

/-- A face representative on the actual closed restriction of the whole
horn bundle. Only the parameter and spatial subtype tags change. -/
def closedParameterRepresentative (C : Set H) (a : C(C,P))
    (R : FormalRepresentative (E := E) P M Q K)
    {V : TopologicalSpace.Opens M} (hVU : V ≤ R.domain) :
    BundleMapRepresentative
      (pullback (FamilyBundle (E := E) H M V)
        (⟨Subtype.val,continuous_subtype_val⟩ : C(parameterClosedBase C V,H × V)))
      (tangentMicrobundle (E := E) (M := Q)) (R.base.comp (closedParameterBase C a hVU)) := by
  let L := closedParameterTotal (E := E) C a hVU
  refine
    { source := L ⁻¹' R.map.source
      open_source := R.map.open_source.preimage L.continuous
      section_mem_source := ?_
      toFun := R.map.toFun ∘ L
      continuousOn_toFun := R.map.continuousOn_toFun.comp L.continuous.continuousOn (fun _ hz => hz)
      map_section := ?_
      projection_eq := ?_
      fibre_injective := ?_ }
  · intro b
    change closedParameterTotal C a hVU _ ∈ R.map.source
    rw [closedParameterTotal_section]
    exact R.map.section_mem_source _
  · intro b
    change R.map.toFun (closedParameterTotal C a hVU _) = _
    rw [closedParameterTotal_section,R.map.map_section]
    rfl
  · intro z hz
    exact R.map.projection_eq (L z) hz
  · intro b x hx y hy heq
    have hxy := R.map.fibre_injective (closedParameterBase C a hVU b)
      ⟨hx.1,congrArg (closedParameterBase C a hVU) hx.2⟩
      ⟨hy.1,congrArg (closedParameterBase C a hVU) hy.2⟩ heq
    apply Subtype.ext
    refine Prod.ext (hx.2.trans hy.2.symm) ?_
    apply Subtype.ext
    refine Prod.ext ?_ (congrArg (fun z : FamilyTotal (E := E) P M R.domain => z.val.2) hxy)
    exact x.property.symm.trans ((congrArg Subtype.val (hx.2.trans hy.2.symm)).trans y.property)

end LashofFormalHornAssembly
