import FormalGermSSet

/-! Actual contravariant transport of the original ambient formal germs
through an open partial homeomorphism of source manifolds. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofFormalSpatialGerms

namespace LashofFormalSourceChart

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  {P P' N M Q : Type*} [TopologicalSpace P] [TopologicalSpace P']
  [TopologicalSpace N] [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace E N] [ChartedSpace E M] [ChartedSpace E Q]

/-- Only points where the ORIGINAL chart and representative domain apply. -/
def sourceDomain (e : OpenPartialHomeomorph N M) (U : TopologicalSpace.Opens M) :
    TopologicalSpace.Opens N := ⟨e.source ∩ e ⁻¹' U,e.isOpen_inter_preimage U.isOpen⟩

def sourceBase (e : OpenPartialHomeomorph N M) (U : TopologicalSpace.Opens M) :
    C(P × sourceDomain e U,P × U) :=
  ⟨fun z => (z.1,⟨e z.2.val,z.2.property.2⟩),
    continuous_fst.prodMk ((e.continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_snd) (fun z => z.2.property.1)).subtype_mk _)⟩

/-- The actual physical pair. This total function is continuous on the
explicit open subset where the second point also lies in the chart source. -/
def sourceTotal (e : OpenPartialHomeomorph N M) (U : TopologicalSpace.Opens M)
    (z : FamilyTotal (E := E) P N (sourceDomain e U)) :
    FamilyTotal (E := E) P M U :=
  ⟨((z.val.1.1,⟨e z.val.1.2.val,z.val.1.2.property.2⟩),
    (e z.val.1.2.val,e z.val.2.2)),rfl⟩

def admissible (e : OpenPartialHomeomorph N M) (U : TopologicalSpace.Opens M) :
    Set (FamilyTotal (E := E) P N (sourceDomain e U)) := {z | z.val.2.2 ∈ e.source}

theorem admissible_isOpen (e : OpenPartialHomeomorph N M) (U : TopologicalSpace.Opens M) :
    IsOpen (admissible (E := E) (P := P) e U) :=
  e.open_source.preimage (by fun_prop)

theorem sourceTotal_continuousOn (e : OpenPartialHomeomorph N M)
    (U : TopologicalSpace.Opens M) :
    ContinuousOn (sourceTotal (E := E) (P := P) e U) (admissible (E := E) e U) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hx : Continuous (fun z : admissible (E := E) (P := P) e U =>
      e z.val.val.1.2.val) :=
    e.continuousOn.comp_continuous (by fun_prop) (fun z => z.val.val.1.2.property.1)
  have hy : Continuous (fun z : admissible (E := E) (P := P) e U =>
      e z.val.val.2.2) :=
    e.continuousOn.comp_continuous (by fun_prop) (fun z => z.property)
  exact (((by fun_prop : Continuous (fun z : admissible (E := E) (P := P) e U =>
    z.val.val.1.1)).prodMk (hx.subtype_mk _)).prodMk (hx.prodMk hy)).subtype_mk _

@[simp] theorem sourceTotal_section (e : OpenPartialHomeomorph N M)
    (U : TopologicalSpace.Opens M) (b : P × sourceDomain e U) :
    sourceTotal (E := E) e U ((FamilyBundle (E := E) P N (sourceDomain e U)).sectionMap b) =
      (FamilyBundle (E := E) P M U).sectionMap (sourceBase e U b) := by
  apply Subtype.ext
  rfl

/-- Source pullback on a true representative, with the exact two required
open-source conditions. The second-point chart condition is indispensable. -/
def pullbackRepresentative (e : OpenPartialHomeomorph N M) {X : Set N}
    (hX : X ⊆ e.source) (F : FormalRepresentative (E := E) P M Q (e '' X)) :
    FormalRepresentative (E := E) P N Q X where
  domain := sourceDomain e F.domain
  contains := fun x hx => ⟨hX hx,F.contains (mem_image_of_mem e hx)⟩
  base := F.base.comp (sourceBase e F.domain)
  map :=
    { source := admissible (E := E) e F.domain ∩ sourceTotal e F.domain ⁻¹' F.map.source
      open_source := (sourceTotal_continuousOn e F.domain).isOpen_inter_preimage
        (admissible_isOpen e F.domain) F.map.open_source
      section_mem_source := by
        intro b
        refine ⟨b.2.property.1,?_⟩
        change sourceTotal e F.domain _ ∈ F.map.source
        rw [sourceTotal_section]
        exact F.map.section_mem_source _
      toFun := F.map.toFun ∘ sourceTotal e F.domain
      continuousOn_toFun := F.map.continuousOn_toFun.comp
        ((sourceTotal_continuousOn e F.domain).mono inter_subset_left) (fun _ hz => hz.2)
      map_section := by
        intro b
        change F.map.toFun (sourceTotal e F.domain _) = _
        rw [sourceTotal_section,F.map.map_section]
        rfl
      projection_eq := fun z hz => F.map.projection_eq (sourceTotal e F.domain z) hz.2
      fibre_injective := by
        intro b z hz w hw he
        have hpair := F.map.fibre_injective (sourceBase e F.domain b)
          ⟨hz.1.2,congrArg (sourceBase e F.domain) hz.2⟩
          ⟨hw.1.2,congrArg (sourceBase e F.domain) hw.2⟩ he
        have hb : z.val.1 = w.val.1 := hz.2.trans hw.2.symm
        have hx := congrArg (fun b : P × sourceDomain e F.domain => b.2.val) hb
        have hy : z.val.2.2 = w.val.2.2 := e.injOn hz.1.1 hw.1.1
          (congrArg (fun z : FamilyTotal (E := E) P M F.domain => z.val.2.2) hpair)
        apply Subtype.ext
        exact Prod.ext hb (Prod.ext (z.property.symm.trans (hx.trans w.property)) hy) }

#print axioms pullbackRepresentative

end LashofFormalSourceChart
