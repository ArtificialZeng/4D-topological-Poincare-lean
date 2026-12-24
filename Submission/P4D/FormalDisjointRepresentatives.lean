import Submission.P4D.Port436
import Submission.P4D.DisjointOpenPasting

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofFormalSpatialGerms LashofFormalTotalOpen

namespace LashofFormalDisjointRepresentatives
variable {E P M Q : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q] [ChartedSpace E M] [ChartedSpace E Q]

/-- Change only the spatial tag of a real total point. -/
def shrink {U W : TopologicalSpace.Opens M}
    (z : FamilyTotal (E := E) P M W) (hz : z.val.1.2.val ∈ U) :
    FamilyTotal (E := E) P M U :=
  ⟨((z.val.1.1,⟨z.val.1.2.val,hz⟩),z.val.2),z.property⟩

@[simp] theorem inclusion_shrink {U W : TopologicalSpace.Opens M} (hUW : U ≤ W)
    (z : FamilyTotal (E := E) P M W) (hz : z.val.1.2.val ∈ U) :
    totalInclusion (E := E) hUW (shrink z hz) = z := by
  apply Subtype.ext
  rfl

@[simp] theorem shrink_inclusion {U W : TopologicalSpace.Opens M} (hUW : U ≤ W)
    (z : FamilyTotal (E := E) P M U) :
    shrink (totalInclusion (E := E) hUW z) z.val.1.2.property = z := by
  apply Subtype.ext
  rfl

/-- Pasting actual representatives on disjoint open spatial domains. Sources
are transported openly, and the original fibrewise injections are preserved. -/
theorem exists_glue_union (U V : TopologicalSpace.Opens M)
    (hUV : Disjoint (U : Set M) V)
    (f : C(P × U,Q)) (g : C(P × V,Q))
    (F : BundleMapRepresentative (FamilyBundle (E := E) P M U)
      (tangentMicrobundle (E := E) (M := Q)) f)
    (G : BundleMapRepresentative (FamilyBundle (E := E) P M V)
      (tangentMicrobundle (E := E) (M := Q)) g) :
    ∃ (h : C(P × ↥(U ⊔ V),Q))
      (H : BundleMapRepresentative (FamilyBundle (E := E) P M (U ⊔ V))
        (tangentMicrobundle (E := E) (M := Q)) h),
      (∀ z ∈ F.source, totalInclusion (E := E) le_sup_left z ∈ H.source ∧
        H.toFun (totalInclusion (E := E) le_sup_left z) = F.toFun z) ∧
      (∀ z ∈ G.source, totalInclusion (E := E) le_sup_right z ∈ H.source ∧
        H.toFun (totalInclusion (E := E) le_sup_right z) = G.toFun z) := by
  classical
  let W := U ⊔ V
  let BU : Set (P × W) := {b | b.2.val ∈ U}
  let BV : Set (P × W) := {b | b.2.val ∈ V}
  have hBU : IsOpen BU := U.isOpen.preimage (continuous_subtype_val.comp continuous_snd)
  have hBV : IsOpen BV := V.isOpen.preimage (continuous_subtype_val.comp continuous_snd)
  have hBUV : Disjoint BU BV := disjoint_left.mpr (fun _ hU hV => disjoint_left.mp hUV hU hV)
  let f' : C(BU,Q) := ⟨fun b => f (b.val.1,⟨b.val.2.val,b.property⟩),
    f.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      (((continuous_subtype_val.comp continuous_snd).comp continuous_subtype_val).subtype_mk _))⟩
  let g' : C(BV,Q) := ⟨fun b => g (b.val.1,⟨b.val.2.val,b.property⟩),
    g.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      (((continuous_subtype_val.comp continuous_snd).comp continuous_subtype_val).subtype_mk _))⟩
  obtain ⟨h,hU,hV⟩ := LashofDisjointOpenPasting.exists_glue BU BV hBU hBV hBUV
    (fun b => b.2.property) f' g'
  let jU := totalInclusion (E := E) (P := P) (show U ≤ W from le_sup_left)
  let jV := totalInclusion (E := E) (P := P) (show V ≤ W from le_sup_right)
  let S := jU '' F.source ∪ jV '' G.source
  have hS : IsOpen S := ((totalInclusion_open le_sup_left).isOpenMap _ F.open_source).union
    ((totalInclusion_open le_sup_right).isOpenMap _ G.open_source)
  have hs (b : P × W) : (FamilyBundle (E := E) P M W).sectionMap b ∈ S := by
    rcases b.2.property with hb | hb
    · exact Or.inl ⟨(FamilyBundle (E := E) P M U).sectionMap (b.1,⟨b.2.val,hb⟩),
        F.section_mem_source _,totalInclusion_section le_sup_left _⟩
    · exact Or.inr ⟨(FamilyBundle (E := E) P M V).sectionMap (b.1,⟨b.2.val,hb⟩),
        G.section_mem_source _,totalInclusion_section le_sup_right _⟩
  let SU : Set S := {z | z.val.val.1.2.val ∈ U}
  let SV : Set S := {z | z.val.val.1.2.val ∈ V}
  have hSU : IsOpen SU := U.isOpen.preimage
    (continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp
      (continuous_subtype_val.comp continuous_subtype_val))))
  have hSV : IsOpen SV := V.isOpen.preimage
    (continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp
      (continuous_subtype_val.comp continuous_subtype_val))))
  have hSUV : Disjoint SU SV := disjoint_left.mpr (fun _ hU hV => disjoint_left.mp hUV hU hV)
  let kU : C(SU,FamilyTotal (E := E) P M U) :=
    ⟨fun z => shrink z.val.val z.property, by
      dsimp only [shrink]
      fun_prop⟩
  let kV : C(SV,FamilyTotal (E := E) P M V) :=
    ⟨fun z => shrink z.val.val z.property, by
      dsimp only [shrink]
      fun_prop⟩
  have hkU (z : SU) : kU z ∈ F.source := by
    rcases z.val.property with ⟨u,hu,he⟩ | ⟨v,hv,he⟩
    · have he' : kU z = u := by
        apply (totalInclusion_open (E := E) (P := P) (show U ≤ W from le_sup_left)).injective
        exact (inclusion_shrink le_sup_left z.val.val z.property).trans he.symm
      exact he' ▸ hu
    · have hzV : z.val.val.val.1.2.val ∈ V := by rw [← he]; exact v.val.1.2.property
      exact (disjoint_left.mp hUV z.property hzV).elim
  have hkV (z : SV) : kV z ∈ G.source := by
    rcases z.val.property with ⟨u,hu,he⟩ | ⟨v,hv,he⟩
    · have hzU : z.val.val.val.1.2.val ∈ U := by rw [← he]; exact u.val.1.2.property
      exact (disjoint_left.mp hUV hzU z.property).elim
    · have he' : kV z = v := by
        apply (totalInclusion_open (E := E) (P := P) (show V ≤ W from le_sup_right)).injective
        exact (inclusion_shrink le_sup_right z.val.val z.property).trans he.symm
      exact he' ▸ hv
  let fS : C(SU,Q × Q) := ⟨F.toFun ∘ kU,
    F.continuousOn_toFun.comp_continuous kU.continuous hkU⟩
  let gS : C(SV,Q × Q) := ⟨G.toFun ∘ kV,
    G.continuousOn_toFun.comp_continuous kV.continuous hkV⟩
  obtain ⟨v,vU,vV⟩ := LashofDisjointOpenPasting.exists_glue SU SV hSU hSV hSUV
    (fun z => z.val.val.1.2.property) fS gS
  let out : FamilyTotal (E := E) P M W → Q × Q := fun z =>
    if hz : z ∈ S then v ⟨z,hz⟩ else (h z.val.1,h z.val.1)
  have hout (z : S) : out z.val = v z := by simp only [out,dite_eq_left z.property]
  have houtU (z : FamilyTotal (E := E) P M U) (hz : z ∈ F.source) :
      out (jU z) = F.toFun z := by
    have hmem : jU z ∈ S := Or.inl ⟨z,hz,rfl⟩
    exact (hout ⟨jU z,hmem⟩).trans (vU ⟨⟨jU z,hmem⟩,z.val.1.2.property⟩)
  have houtV (z : FamilyTotal (E := E) P M V) (hz : z ∈ G.source) :
      out (jV z) = G.toFun z := by
    have hmem : jV z ∈ S := Or.inr ⟨z,hz,rfl⟩
    exact (hout ⟨jV z,hmem⟩).trans (vV ⟨⟨jV z,hmem⟩,z.val.1.2.property⟩)
  have houtU' (z : FamilyTotal (E := E) P M W) (hz : z ∈ S)
      (hb : z.val.1.2.val ∈ U) :
      shrink z hb ∈ F.source ∧ out z = F.toFun (shrink z hb) :=
    ⟨hkU ⟨⟨z,hz⟩,hb⟩,(hout ⟨z,hz⟩).trans (vU ⟨⟨z,hz⟩,hb⟩)⟩
  have houtV' (z : FamilyTotal (E := E) P M W) (hz : z ∈ S)
      (hb : z.val.1.2.val ∈ V) :
      shrink z hb ∈ G.source ∧ out z = G.toFun (shrink z hb) :=
    ⟨hkV ⟨⟨z,hz⟩,hb⟩,(hout ⟨z,hz⟩).trans (vV ⟨⟨z,hz⟩,hb⟩)⟩
  let H : BundleMapRepresentative (FamilyBundle (E := E) P M W)
      (tangentMicrobundle (E := E) (M := Q)) h := {
    source := S
    open_source := hS
    section_mem_source := hs
    toFun := out
    continuousOn_toFun := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact v.continuous.congr (fun z => (hout z).symm)
    map_section := by
      intro b
      rcases b.2.property with hb | hb
      · have he := houtU ((FamilyBundle (E := E) P M U).sectionMap (b.1,⟨b.2.val,hb⟩))
          (F.section_mem_source _)
        rw [totalInclusion_section,F.map_section] at he
        exact he.trans (congrArg (tangentMicrobundle (E := E) (M := Q)).sectionMap
          (hU ⟨b,hb⟩).symm)
      · have he := houtV ((FamilyBundle (E := E) P M V).sectionMap (b.1,⟨b.2.val,hb⟩))
          (G.section_mem_source _)
        rw [totalInclusion_section,G.map_section] at he
        exact he.trans (congrArg (tangentMicrobundle (E := E) (M := Q)).sectionMap
          (hV ⟨b,hb⟩).symm)
    projection_eq := by
      intro z hz
      rcases z.val.1.2.property with hb | hb
      · obtain ⟨hm,he⟩ := houtU' z hz hb
        rw [he,F.projection_eq _ hm]
        exact (hU ⟨z.val.1,hb⟩).symm
      · obtain ⟨hm,he⟩ := houtV' z hz hb
        rw [he,G.projection_eq _ hm]
        exact (hV ⟨z.val.1,hb⟩).symm
    fibre_injective := by
      intro b x hx y hy he
      have hxb : x.val.1 = b := hx.2
      have hyb : y.val.1 = b := hy.2
      rcases b.2.property with hb | hb
      · have hxu : x.val.1.2.val ∈ U := by rw [hxb]; exact hb
        have hyu : y.val.1.2.val ∈ U := by rw [hyb]; exact hb
        obtain ⟨hxm,hxe⟩ := houtU' x hx.1 hxu
        obtain ⟨hym,hye⟩ := houtU' y hy.1 hyu
        have hsxy := F.fibre_injective (b.1,⟨b.2.val,hb⟩)
          ⟨hxm,by change (shrink x hxu).val.1 = (b.1,⟨b.2.val,hb⟩); exact Prod.ext (congrArg (fun c : P × W => c.1) hxb) (Subtype.ext (congrArg (fun c : P × W => c.2.val) hxb))⟩
          ⟨hym,by change (shrink y hyu).val.1 = (b.1,⟨b.2.val,hb⟩); exact Prod.ext (congrArg (fun c : P × W => c.1) hyb) (Subtype.ext (congrArg (fun c : P × W => c.2.val) hyb))⟩
          (hxe.symm.trans (he.trans hye))
        exact (inclusion_shrink le_sup_left x hxu).symm.trans
          ((congrArg jU hsxy).trans (inclusion_shrink le_sup_left y hyu))
      · have hxv : x.val.1.2.val ∈ V := by rw [hxb]; exact hb
        have hyv : y.val.1.2.val ∈ V := by rw [hyb]; exact hb
        obtain ⟨hxm,hxe⟩ := houtV' x hx.1 hxv
        obtain ⟨hym,hye⟩ := houtV' y hy.1 hyv
        have hsxy := G.fibre_injective (b.1,⟨b.2.val,hb⟩)
          ⟨hxm,by change (shrink x hxv).val.1 = (b.1,⟨b.2.val,hb⟩); exact Prod.ext (congrArg (fun c : P × W => c.1) hxb) (Subtype.ext (congrArg (fun c : P × W => c.2.val) hxb))⟩
          ⟨hym,by change (shrink y hyv).val.1 = (b.1,⟨b.2.val,hb⟩); exact Prod.ext (congrArg (fun c : P × W => c.1) hyb) (Subtype.ext (congrArg (fun c : P × W => c.2.val) hyb))⟩
          (hxe.symm.trans (he.trans hye))
        exact (inclusion_shrink le_sup_right x hxv).symm.trans
          ((congrArg jV hsxy).trans (inclusion_shrink le_sup_right y hyv)) }
  exact ⟨h,H,(fun z hz => ⟨Or.inl ⟨z,hz,rfl⟩,houtU z hz⟩),
    (fun z hz => ⟨Or.inr ⟨z,hz,rfl⟩,houtV z hz⟩)⟩

end LashofFormalDisjointRepresentatives
#print axioms LashofFormalDisjointRepresentatives.exists_glue_union

#print axioms LashofFormalDisjointRepresentatives.shrink
#print axioms LashofFormalDisjointRepresentatives.inclusion_shrink
#print axioms LashofFormalDisjointRepresentatives.shrink_inclusion
