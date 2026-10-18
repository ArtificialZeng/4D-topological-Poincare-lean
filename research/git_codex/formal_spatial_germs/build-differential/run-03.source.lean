import FormalSpatialGerms
import ActualRegularDifferential
import RegularFamilyGerms
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Topology.EMetricSpace.Paracompact

/-! The actual differential on uniform spatial germs. The internal differential
has tangent fibre U × U. Its ambient adapter below retains M × M and restricts
the SECOND physical point to U on its actual source. The two bundle types are
not identified. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofHandleContract (RegularFamily AgreeNear)

namespace LashofFormalSpatialGerms

variable {E P M Q : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q] [ChartedSpace E M] [ChartedSpace E Q]

/-- The actual ambient tangent points whose second physical point still lies
in the original open domain. -/
def internalDomain (U : TopologicalSpace.Opens M) : Set (FamilyTotal (E := E) P M U) :=
  {z | z.val.2.2 ∈ U}

theorem internalDomain_isOpen (U : TopologicalSpace.Opens M) :
    IsOpen (internalDomain (E := E) (P := P) U) :=
  U.isOpen.preimage (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))

/-- This is an actual change of TOTAL SPACE on the open set where it is
defined. Outside that set the zero section is only a harmless total default. -/
def internalPoint (U : TopologicalSpace.Opens M)
    (z : FamilyTotal (E := E) P M U) : LashofActualDifferential.FamilyTangent E P U := by
  classical
  exact if hy : z.val.2.2 ∈ U then
    ⟨(z.val.1,(z.val.1.2,⟨z.val.2.2,hy⟩)),rfl⟩
  else
    (pullback (tangentMicrobundle (E := E) (M := U))
      (ContinuousMap.snd : C(P × U,U))).sectionMap z.val.1

theorem internalPoint_of_mem (U : TopologicalSpace.Opens M)
    (z : FamilyTotal (E := E) P M U) (hy : z.val.2.2 ∈ U) :
    internalPoint (E := E) U z = ⟨(z.val.1,(z.val.1.2,⟨z.val.2.2,hy⟩)),rfl⟩ := by
  unfold internalPoint
  rw [dite_eq_left hy]

@[simp]
theorem internalPoint_base (U : TopologicalSpace.Opens M)
    (z : FamilyTotal (E := E) P M U) :
    (internalPoint (E := E) U z).val.1 = z.val.1 := by
  classical
  unfold internalPoint
  split_ifs <;> rfl

theorem internalPoint_continuousOn (U : TopologicalSpace.Opens M) :
    ContinuousOn (internalPoint (E := E) (P := P) U) (internalDomain (E := E) U) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let J : C(internalDomain (E := E) (P := P) U,
      LashofActualDifferential.FamilyTangent E P U) :=
    { toFun := fun z => ⟨(z.val.val.1,(z.val.val.1.2,⟨z.val.val.2.2,z.property⟩)),rfl⟩
      continuous_toFun := by fun_prop }
  exact J.continuous.congr (fun z => (internalPoint_of_mem U z.val z.property).symm)

@[simp]
theorem internalPoint_section (U : TopologicalSpace.Opens M) (b : P × U) :
    internalPoint (E := E) U ((FamilyBundle (E := E) P M U).sectionMap b) =
      (pullback (tangentMicrobundle (E := E) (M := U))
        (ContinuousMap.snd : C(P × U,U))).sectionMap b := by
  rw [internalPoint_of_mem U _ b.2.property]
  rfl

theorem internalPoint_injOn (U : TopologicalSpace.Opens M) :
    InjOn (internalPoint (E := E) (P := P) U) (internalDomain (E := E) U) := by
  intro z hz w hw he
  rw [internalPoint_of_mem U z hz,internalPoint_of_mem U w hw] at he
  have hb := congrArg (fun v : LashofActualDifferential.FamilyTangent E P U => v.val.1) he
  have hy := congrArg (fun v : LashofActualDifferential.FamilyTangent E P U =>
    v.val.2.2.val) he
  apply Subtype.ext
  exact Prod.ext hb (Prod.ext
    (z.property.symm.trans ((congrArg (fun b : P × U => b.2.val) hb).trans w.property)) hy)

/-- The real open-subtype derivative, extended only as a total function outside
its source. Its source explicitly requires both membership in U and membership
in the internal derivative's PRODUCED near-diagonal source. -/
def ambientDifferential (U : TopologicalSpace.Opens M)
    [T2Space (P × U)] [ParacompactSpace (P × U)] (g : RegularFamily P U Q) :
    BundleMapRepresentative (FamilyBundle (E := E) P M U)
      (tangentMicrobundle (E := E) (M := Q)) g.eval := by
  let D := LashofActualDifferential.differential (E := E) g
  let J := internalPoint (E := E) (P := P) U
  let A := internalDomain (E := E) (P := P) U
  let S := A ∩ J ⁻¹' D.source
  refine
    { source := S
      open_source := (internalPoint_continuousOn (E := E) (P := P) U).isOpen_inter_preimage
        (internalDomain_isOpen (E := E) (P := P) U) D.open_source
      section_mem_source := ?_
      toFun := D.toFun ∘ J
      continuousOn_toFun := D.continuousOn_toFun.comp
        ((internalPoint_continuousOn (E := E) (P := P) U).mono inter_subset_left)
        (fun _ hz => hz.2)
      map_section := ?_
      projection_eq := ?_
      fibre_injective := ?_ }
  · intro b
    refine ⟨b.2.property,?_⟩
    change internalPoint (E := E) U ((FamilyBundle (E := E) P M U).sectionMap b) ∈ D.source
    rw [internalPoint_section]
    exact D.section_mem_source b
  · intro b
    change D.toFun (internalPoint (E := E) U
      ((FamilyBundle (E := E) P M U).sectionMap b)) = _
    rw [internalPoint_section,D.map_section]
  · intro z hz
    change (D.toFun (J z)).1 = g.eval z.val.1
    have h := D.projection_eq (J z) hz.2
    change (D.toFun (J z)).1 = g.eval (J z).val.1 at h
    rw [internalPoint_base] at h
    exact h
  · intro b z hz w hw he
    apply internalPoint_injOn U hz.1.1 hw.1.1
    apply D.fibre_injective b ⟨hz.1.2,?_⟩ ⟨hw.1.2,?_⟩ he
    · change (J z).val.1 = b
      rw [internalPoint_base]
      exact hz.2
    · change (J w).val.1 = b
      rw [internalPoint_base]
      exact hw.2

theorem ambientDifferential_second_mem (U : TopologicalSpace.Opens M)
    [T2Space (P × U)] [ParacompactSpace (P × U)] (g : RegularFamily P U Q)
    (z : FamilyTotal (E := E) P M U) (hz : z ∈ (ambientDifferential U g).source) :
    z.val.2.2 ∈ U := hz.1

/-- On its actual domain the value is the two ORIGINAL spatial evaluations. -/
theorem ambientDifferential_apply (U : TopologicalSpace.Opens M)
    [T2Space (P × U)] [ParacompactSpace (P × U)] (g : RegularFamily P U Q)
    (z : FamilyTotal (E := E) P M U) (hy : z.val.2.2 ∈ U) :
    (ambientDifferential U g).toFun z =
      (g.eval z.val.1,g.eval (z.val.1.1,⟨z.val.2.2,hy⟩)) := by
  change (LashofActualDifferential.differential (E := E) g).toFun
    (internalPoint (E := E) U z) = _
  rw [LashofActualDifferential.differential_apply,internalPoint_of_mem U z hy]

end LashofFormalSpatialGerms
