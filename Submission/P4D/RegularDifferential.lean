import Submission.P4D.Port436
import Submission.P4D.FormalGermSSet
import Submission.P4D.ActualRegularDifferential
import Submission.P4D.RegularFamilyGerms
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Topology.EMetricSpace.Paracompact

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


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

section UniformSpatialGerms

variable [CompactSpace P] [T2Space P] [TopologicalSpace.MetrizableSpace M]

-- The chosen metric induces the ORIGINAL topology. It is used only to obtain
-- paracompactness on every actual open domain, not to replace any germ type.
local instance domainParacompact (U : TopologicalSpace.Opens M) :
    ParacompactSpace (P × U) := by
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  infer_instance

/-- Differentiate the actual family on its original representative domain,
and retain the original base map and the ambient tangent microbundle. -/
def regularDifferentialRepresentative {X : Set M}
    (f : LashofRegularGerms.Representative P M Q X) :
    FormalRepresentative (E := E) P M Q X where
  domain := f.domain
  contains := f.contains
  base := f.family.eval
  map := ambientDifferential f.domain f.family

/-- A single original spatial agreement neighborhood yields one common open
neighborhood of the WHOLE zero section, uniformly over all parameters. -/
theorem regularDifferential_agrees {X : Set M}
    (f g : LashofRegularGerms.Representative P M Q X)
    (h : AgreeNear X f.family.eval g.family.eval) :
    UniformlyAgree (regularDifferentialRepresentative (E := E) f)
      (regularDifferentialRepresentative (E := E) g) := by
  obtain ⟨W,hXW,hWf,hWg,he⟩ := h
  let Df := ambientDifferential (E := E) f.domain f.family
  let Dg := ambientDifferential (E := E) g.domain g.family
  let Jf := totalInclusion (E := E) (P := P) hWf
  let Jg := totalInclusion (E := E) (P := P) hWg
  let S : Set (FamilyTotal (E := E) P M W) :=
    ((Jf ⁻¹' Df.source) ∩ (Jg ⁻¹' Dg.source)) ∩ internalDomain (E := E) W
  have hS : IsOpen S :=
    ((Df.open_source.preimage Jf.continuous).inter
      (Dg.open_source.preimage Jg.continuous)).inter (internalDomain_isOpen W)
  refine ⟨W,hXW,hWf,hWg,S,hS,?_,?_⟩
  · intro b
    refine ⟨⟨?_,?_⟩,b.2.property⟩
    · change totalInclusion (E := E) hWf
        ((FamilyBundle (E := E) P M W).sectionMap b) ∈ Df.source
      rw [totalInclusion_section]
      exact Df.section_mem_source _
    · change totalInclusion (E := E) hWg
        ((FamilyBundle (E := E) P M W).sectionMap b) ∈ Dg.source
      rw [totalInclusion_section]
      exact Dg.section_mem_source _
  · intro z hz
    refine ⟨hz.1.1,hz.1.2,?_⟩
    change Df.toFun (totalInclusion (E := E) hWf z) =
      Dg.toFun (totalInclusion (E := E) hWg z)
    have hy : z.val.2.2 ∈ W := hz.2
    rw [ambientDifferential_apply f.domain f.family (totalInclusion hWf z) (hWf hy),
      ambientDifferential_apply g.domain g.family (totalInclusion hWg z) (hWg hy)]
    exact Prod.ext (he z.val.1.1 z.val.1.2) (he z.val.1.1 ⟨z.val.2.2,hy⟩)

/-- The actual differential descends to the actual uniform SPATIAL quotient.
No formal realization, prescribed filler or fixed global base map is assumed. -/
def regularDifferential {X : Set M} (f : LashofRegularGerms.Germ P M Q X) :
    FormalGerm (E := E) P M Q X :=
  Quotient.map (regularDifferentialRepresentative (E := E))
    (fun f g h => regularDifferential_agrees f g h) f

@[simp]
theorem regularDifferential_germ {X : Set M}
    (f : LashofRegularGerms.Representative P M Q X) :
    regularDifferential (E := E) (LashofRegularGerms.germ f) =
      germ (regularDifferentialRepresentative (E := E) f) := rfl

/-- Shrinking only the distinguished spatial set leaves this actual
representative unchanged, so differentiation respects this restriction. -/
theorem regularDifferential_restrictRepresentative {X K : Set M} (hXK : X ⊆ K)
    (f : LashofRegularGerms.Representative P M Q K) :
    regularDifferentialRepresentative (E := E)
      (⟨f.domain,hXK.trans f.contains,f.family⟩ : LashofRegularGerms.Representative P M Q X) =
      restrictRepresentative hXK (regularDifferentialRepresentative (E := E) f) := rfl

/-- Spatial restriction uses the already-defined actual regular restriction. -/
theorem regularDifferential_restrict {X K : Set M} (hXK : X ⊆ K)
    (f : LashofRegularGerms.Germ P M Q K) :
    regularDifferential (E := E) (LashofLocalGermRestriction.restrict hXK f) =
      restrict hXK (regularDifferential (E := E) f) := by
  induction f using Quotient.inductionOn with
  | h f => rfl

/-- Parameter pullback may change the chosen differential source, but the two
actual representatives agree on the intersection of those produced sources. -/
theorem regularDifferential_reparam_agrees {P' : Type*} [TopologicalSpace P']
    [CompactSpace P'] [T2Space P'] {X : Set M}
    (f : LashofRegularGerms.Representative P M Q X) (a : C(P',P)) :
    UniformlyAgree (regularDifferentialRepresentative (E := E) (f.reparam a))
      ((regularDifferentialRepresentative (E := E) f).reparam a) := by
  let F := regularDifferentialRepresentative (E := E) (f.reparam a)
  let G := (regularDifferentialRepresentative (E := E) f).reparam a
  let S := F.map.source ∩ G.map.source
  refine ⟨f.domain,f.contains,le_rfl,le_rfl,S,
    F.map.open_source.inter G.map.open_source,?_,?_⟩
  · intro b
    exact ⟨F.map.section_mem_source b,G.map.section_mem_source b⟩
  · intro z hz
    change totalInclusion (E := E) (le_refl f.domain) z ∈ F.map.source ∧
      totalInclusion (E := E) (le_refl f.domain) z ∈ G.map.source ∧
      F.map.toFun (totalInclusion (E := E) (le_refl f.domain) z) =
        G.map.toFun (totalInclusion (E := E) (le_refl f.domain) z)
    rw [totalInclusion_id]
    refine ⟨hz.1,hz.2,?_⟩
    have hy : z.val.2.2 ∈ f.domain :=
      ambientDifferential_second_mem f.domain (f.family.reparam a) z hz.1
    change (ambientDifferential f.domain (f.family.reparam a)).toFun z =
      (ambientDifferential f.domain f.family).toFun (parameterTotal a f.domain z)
    rw [ambientDifferential_apply f.domain (f.family.reparam a) z hy,
      ambientDifferential_apply f.domain f.family (parameterTotal a f.domain z) hy]
    rfl

/-- The genuine quotient differential is natural under arbitrary continuous
maps between compact Hausdorff parameter spaces, including all simplex faces. -/
theorem regularDifferential_reparam {P' : Type*} [TopologicalSpace P']
    [CompactSpace P'] [T2Space P'] {X : Set M}
    (f : LashofRegularGerms.Germ P M Q X) (a : C(P',P)) :
    regularDifferential (E := E) (LashofRegularGerms.reparam f a) =
      reparam (regularDifferential (E := E) f) a := by
  induction f using Quotient.inductionOn with
  | h f => exact Quotient.sound (regularDifferential_reparam_agrees f a)

end UniformSpatialGerms

end LashofFormalSpatialGerms

open CategoryTheory Opposite
open scoped Simplicial

namespace LashofFormalGermSSet

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]

/-- The actual simplicial differential. Coordinate-simplex parameters are
compact Hausdorff; every action is the original continuous parameter pullback. -/
def differential (M Q : Type*) [TopologicalSpace M] [TopologicalSpace Q]
    [TopologicalSpace.MetrizableSpace M] [ChartedSpace E M] [ChartedSpace E Q]
    (X : Set M) : LashofRegularGermSSet.regular M Q X ⟶ formal (E := E) M Q X where
  app _ := ↾fun f => LashofFormalSpatialGerms.regularDifferential (E := E) f
  naturality _ _ a := by
    ext f
    exact LashofFormalSpatialGerms.regularDifferential_reparam f
      (LashofRegularGermSSet.parameterMap a.unop)

variable {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]
    [TopologicalSpace.MetrizableSpace M] [ChartedSpace E M] [ChartedSpace E Q]
    {X K : Set M}

@[simp]
theorem differential_app {n : SimplexCategoryᵒᵖ}
    (f : (LashofRegularGermSSet.regular M Q X).obj n) :
    (differential (E := E) M Q X).app n f =
      LashofFormalSpatialGerms.regularDifferential (E := E) f := rfl

/-- The literal regular/formal spatial restriction square commutes. -/
theorem differential_restriction (hXK : X ⊆ K) :
    LashofRegularGermSSet.restriction (Q := Q) hXK ≫ differential (E := E) M Q X =
      differential (E := E) M Q K ≫ restriction (E := E) (Q := Q) hXK := by
  ext n f
  exact LashofFormalSpatialGerms.regularDifferential_restrict hXK f

end LashofFormalGermSSet
