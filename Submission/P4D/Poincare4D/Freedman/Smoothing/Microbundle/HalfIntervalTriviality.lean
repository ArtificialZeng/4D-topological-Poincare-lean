import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.BundleRetractionLift
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.PullbackBundleMaps
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.BundleMapLocalEquivalence
import Mathlib.Topology.UnitInterval

noncomputable section

noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped ContinuousMap unitInterval
namespace PunctureSmoothing.Microbundle

variable {E B T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace B] [TopologicalSpace T]

private def inclusion (C : Set B) : C(C,B) := ⟨Subtype.val,continuous_subtype_val⟩

/-- The restriction's actual pullback total space, identified with the original
part of the total space over C. No ambient openness of C is needed. -/
private def restrictedTotalHomeomorph (ξ : Microbundle E B T) (C : Set B) :
    PullbackTotal ξ (inclusion C) ≃ₜ (ξ.projection ⁻¹' C) := by
  let f : PullbackTotal ξ (inclusion C)→ (ξ.projection ⁻¹' C) := fun z=>
    ⟨z.val.2,by
      change ξ.projection z.val.2∈C
      have hz : (z.val.1:B)=ξ.projection z.val.2 := z.property
      rw [←hz]
      exact z.val.1.property⟩
  let g : (ξ.projection ⁻¹' C)→ PullbackTotal ξ (inclusion C) :=
    fun z=>⟨(⟨ξ.projection z.val,z.property⟩,z.val),rfl⟩
  have hf : Continuous f := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    exact ((ξ.projection.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
      continuous_subtype_val
  refine {
    toFun := f
    invFun := g
    continuous_toFun := hf
    continuous_invFun := hg
    left_inv := ?_
    right_inv := fun _=>rfl }
  intro z
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact (show (z.val.1:B)=ξ.projection z.val.2 from z.property).symm
  · rfl

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem exists_piece_lift (ξ : Microbundle E B T) (C : Set B)
    (r : C(B,B)) (hrC : ∀b∈C,r b∈C)
    (g : GermEquiv (pullback ξ (inclusion C)) (trivial E C)) :
    ∃(V : Set T) (G : T→ T), IsOpen V ∧
      (∀b∈C,ξ.sectionMap b∈V) ∧
      ContinuousOn G (ξ.projection ⁻¹' C ∩ V) ∧
      (∀b∈C,G (ξ.sectionMap b)=ξ.sectionMap (r b)) ∧
      (∀z,ξ.projection z∈C→ z∈V→ ξ.projection (G z)=r (ξ.projection z)) ∧
      (∀b∈C,InjOn G (V ∩ ξ.projection ⁻¹' {b})) ∧
      (∀z,ξ.projection z∈C→ z∈V→ r (ξ.projection z)=ξ.projection z→ G z=z) := by
  classical
  let rC : C(C,C) := ⟨fun b=>⟨r b.val,hrC b.val b.property⟩,
    (r.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let L := g.liftBaseMap rC
  let e := restrictedTotalHomeomorph ξ C
  have ho : IsOpen ((e.symm : (ξ.projection ⁻¹' C)→ PullbackTotal ξ (inclusion C)) ⁻¹' L.source) :=
    L.open_source.preimage e.symm.continuous
  obtain ⟨V,hV,hVe⟩ := isOpen_induced_iff.mp ho
  have hm (z : ξ.projection ⁻¹' C) : z.val∈V ↔ e.symm z∈L.source := by
    change z∈Subtype.val ⁻¹' V ↔ z∈e.symm ⁻¹' L.source
    rw [hVe]
  let G : T→ T := fun z=>if hz : ξ.projection z∈C then (L.toFun (e.symm ⟨z,hz⟩)).val.2 else z
  have hG (z : T) (hz : ξ.projection z∈C) :
      G z=(L.toFun (e.symm ⟨z,hz⟩)).val.2 := by simp only [G,dite_eq_left hz]
  have hsec (b : B) (hb : b∈C) :
      e.symm ⟨ξ.sectionMap b,by change ξ.projection (ξ.sectionMap b)∈C;rw [ξ.projection_section];exact hb⟩ =
        (pullback ξ (inclusion C)).sectionMap ⟨b,hb⟩ := by
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (ξ.projection_section b)) rfl
  have hs (b : B) (hb : b∈C) : ξ.sectionMap b∈V := by
    apply (hm ⟨ξ.sectionMap b,by change ξ.projection (ξ.sectionMap b)∈C;rw [ξ.projection_section];exact hb⟩).mpr
    rw [hsec b hb]
    exact L.section_mem_source ⟨b,hb⟩
  refine ⟨V,G,hV,hs,?_,?_,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    let S : Set T := ξ.projection ⁻¹' C ∩ V
    let j : S→ PullbackTotal ξ (inclusion C) :=
      fun z=>e.symm ⟨z.val,z.property.1⟩
    have hj : Continuous j := e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
    have hjs (z : S) : j z∈L.source :=
      (hm ⟨z.val,z.property.1⟩).mp z.property.2
    have hc := (continuous_snd.comp continuous_subtype_val).comp
      (L.continuousOn_toFun.domRestrict.comp (hj.subtype_mk hjs))
    exact hc.congr (fun z=>(hG z.val z.property.1).symm)
  · intro b hb
    rw [hG _ (by rw [ξ.projection_section];exact hb),hsec b hb]
    exact congrArg (fun z : PullbackTotal ξ (inclusion C)=>z.val.2) (L.map_section ⟨b,hb⟩)
  · intro z hz hVz
    rw [hG z hz]
    have hp := L.projection_eq (e.symm ⟨z,hz⟩) ((hm ⟨z,hz⟩).mp hVz)
    exact (L.toFun (e.symm ⟨z,hz⟩)).property.symm.trans (congrArg Subtype.val hp)
  · intro b hb x hx y hy he
    have hCx : ξ.projection x∈C := (show ξ.projection x=b from hx.2) ▸ hb
    have hCy : ξ.projection y∈C := (show ξ.projection y=b from hy.2) ▸ hb
    let X := e.symm ⟨x,hCx⟩
    let Y := e.symm ⟨y,hCy⟩
    have hX : X∈L.source := (hm ⟨x,hCx⟩).mp hx.1
    have hY : Y∈L.source := (hm ⟨y,hCy⟩).mp hy.1
    have hXp : (pullback ξ (inclusion C)).projection X=⟨b,hb⟩ := Subtype.ext hx.2
    have hYp : (pullback ξ (inclusion C)).projection Y=⟨b,hb⟩ := Subtype.ext hy.2
    have he' : L.toFun X=L.toFun Y := by
      apply Subtype.ext
      apply Prod.ext
      · exact (L.projection_eq X hX).trans ((congrArg rC (hXp.trans hYp.symm)).trans
          (L.projection_eq Y hY).symm)
      · exact (hG x hCx).symm.trans (he.trans (hG y hCy))
    exact congrArg (fun z : PullbackTotal ξ (inclusion C)=>z.val.2)
      (L.fibre_injective ⟨b,hb⟩ ⟨hX,hXp⟩ ⟨hY,hYp⟩ he')
  · intro z hz hVz hfixed
    rw [hG z hz]
    have hfix : rC ((pullback ξ (inclusion C)).projection (e.symm ⟨z,hz⟩))=
        (pullback ξ (inclusion C)).projection (e.symm ⟨z,hz⟩) := Subtype.ext hfixed
    exact congrArg (fun z : PullbackTotal ξ (inclusion C)=>z.val.2)
      (g.liftBaseMap_eq_self rC ((hm ⟨z,hz⟩).mp hVz) hfix)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Actual lift-and-paste over a closed two-piece cover. Only the second
restriction is trivialized. The resulting lift fixes every point over C0 in
its actual representative source, not merely its section. -/
theorem exists_lift_of_closed_retraction_cover (ξ : Microbundle E B T)
    (C0 C1 : Set B) (hC0 : IsClosed C0) (hC1 : IsClosed C1)
    (hcover : C0∪C1=univ) (r : C(B,B))
    (hfixed : ∀b∈C0,r b=b) (hr1 : ∀b∈C1,r b∈C1)
    (g1 : GermEquiv (pullback ξ (⟨Subtype.val,continuous_subtype_val⟩ : C(C1,B)))
      (trivial E C1)) :
    ∃G : BundleMapRepresentative ξ ξ r,
      ∀z∈G.source,ξ.projection z∈C0→ G.toFun z=z := by
  classical
  obtain ⟨V,G,hV,hs,hG,hGs,hGp,hGi,hGfix⟩ := exists_piece_lift ξ C1 r hr1 g1
  let C : Bool→ Set B := fun i=>cond i C1 C0
  let O : Bool→ Set T := fun i=>cond i V univ
  let F : Bool→ T→ T := fun i=>cond i G id
  have hC : ∀i,IsClosed (C i) := by intro i;cases i;exact hC0;exact hC1
  have hcov : ⋃i,C i=univ := by
    apply eq_univ_iff_forall.mpr
    intro b
    have hb : b∈C0 ∪ C1 := by rw [hcover];exact mem_univ _
    rcases hb with hb|hb
    · exact mem_iUnion.mpr ⟨false,hb⟩
    · exact mem_iUnion.mpr ⟨true,hb⟩
  have hO : ∀i,IsOpen (O i) := by intro i;cases i;exact isOpen_univ;exact hV
  have hOs : ∀i b,b∈C i→ ξ.sectionMap b∈O i := by
    intro i b hb
    cases i
    · exact mem_univ _
    · exact hs b hb
  have hcont : ∀i,ContinuousOn (F i) (ξ.projection ⁻¹' C i ∩ O i) := by
    intro i
    cases i
    · exact continuous_id.continuousOn
    · exact hG
  have hsec : ∀i b,b∈C i→ F i (ξ.sectionMap b)=ξ.sectionMap (r b) := by
    intro i b hb
    cases i
    · change ξ.sectionMap b=ξ.sectionMap (r b)
      rw [hfixed b hb]
    · exact hGs b hb
  have hproj : ∀i z,ξ.projection z∈C i→ z∈O i→
      ξ.projection (F i z)=r (ξ.projection z) := by
    intro i z hz ho
    cases i
    · exact (hfixed (ξ.projection z) hz).symm
    · exact hGp z hz ho
  have hinj : ∀i b,b∈C i→ InjOn (F i) (O i ∩ ξ.projection ⁻¹' {b}) := by
    intro i b hb
    cases i
    · exact Function.injective_id.injOn
    · exact hGi b hb
  have heq : ∀i j z,ξ.projection z∈C i→ ξ.projection z∈C j→
      z∈O i→ z∈O j→ z∈(univ : Set T)→ F i z=F j z := by
    intro i j z hi hj hOi hOj _
    cases i <;> cases j
    · rfl
    · exact (hGfix z hj hOj (hfixed _ hi)).symm
    · exact hGfix z hi hOi (hfixed _ hj)
    · rfl
  obtain ⟨R,hR⟩ := BundleMapRepresentative.exists_pasting ξ ξ r C hC
    (locallyFinite_of_finite C) hcov O hO hOs (fun _ _=>univ)
    (fun _ _=>isOpen_univ) (fun _ _ _ _ _=>mem_univ _) F hcont hsec hproj hinj heq
  exact ⟨R,fun z hz hbase=>hR false z hz hbase⟩

private def pullbackTrivialGermEquiv {A : Type*} [TopologicalSpace A] (f : C(A,B)) :
    GermEquiv (pullback (trivial E B) f) (trivial E A) where
  chart := (pullbackTrivialHomeomorph f).toOpenPartialHomeomorph
  section_mem_source _ := mem_univ _
  map_section _ := rfl
  projection_eq _ _ := rfl

/-- Genuine Milnor 6.7 in a form usable for arbitrary subintervals and
repeated subdivision points: a two-closed-piece retraction cover with both
restricted germs trivial has trivial whole germ. No global lift is an input. -/
theorem isTrivial_of_closed_retraction_cover (ξ : Microbundle E B T)
    (C0 C1 : Set B) (hC0 : IsClosed C0) (hC1 : IsClosed C1)
    (hcover : C0∪C1=univ) (r : C(B,B))
    (hfixed : ∀b∈C0,r b=b) (hr0 : ∀b,r b∈C0) (hr1 : ∀b∈C1,r b∈C1)
    (ht0 : (pullback ξ (⟨Subtype.val,continuous_subtype_val⟩ : C(C0,B))).IsTrivial)
    (ht1 : (pullback ξ (⟨Subtype.val,continuous_subtype_val⟩ : C(C1,B))).IsTrivial) :
    ξ.IsTrivial := by
  obtain ⟨g0⟩ := ht0
  obtain ⟨g1⟩ := ht1
  obtain ⟨G,_⟩ := exists_lift_of_closed_retraction_cover ξ C0 C1 hC0 hC1 hcover r hfixed hr1 g1
  let r0 : C(B,C0) := ⟨fun b=>⟨r b,hr0 b⟩,r.continuous.subtype_mk _⟩
  let i0 : C(C0,B) := ⟨Subtype.val,continuous_subtype_val⟩
  have hcomp : i0.comp r0=r := ContinuousMap.ext (fun _=>rfl)
  have ecomp := pullbackCompositionGermEquiv ξ i0 r0
  rw [hcomp] at ecomp
  let e := (G.pullback (ContinuousMap.id B) r (fun _=>rfl)).toGermEquivOfIdentityBase
  exact ⟨(pullbackIdentityGermEquiv ξ).symm.trans
    (e.trans (ecomp.symm.trans ((g0.pullback r0).trans (pullbackTrivialGermEquiv r0))))⟩

/-- The literal interval version, for EVERY cut (including 0 and 1).
Both restrictions are the actual subtype pullbacks; no open extension of
their trivializations is assumed. -/
theorem isTrivial_of_two_interval_restrictions {A : Type*} [TopologicalSpace A]
    (ξ : Microbundle E (A×unitInterval) T) (cut : unitInterval)
    (ht0 : (pullback ξ (⟨Subtype.val,continuous_subtype_val⟩ :
      C({p : A×unitInterval | p.2≤cut},A×unitInterval))).IsTrivial)
    (ht1 : (pullback ξ (⟨Subtype.val,continuous_subtype_val⟩ :
      C({p : A×unitInterval | cut≤p.2},A×unitInterval))).IsTrivial) : ξ.IsTrivial := by
  let C0 : Set (A×unitInterval) := {p | p.2≤cut}
  let C1 : Set (A×unitInterval) := {p | cut≤p.2}
  let r : C(A×unitInterval,A×unitInterval) :=
    ⟨fun p=>(p.1,min p.2 cut),continuous_fst.prodMk (continuous_snd.min continuous_const)⟩
  apply isTrivial_of_closed_retraction_cover ξ C0 C1
    (isClosed_le continuous_snd continuous_const) (isClosed_le continuous_const continuous_snd)
    _ r _ _ _ ht0 ht1
  · exact eq_univ_iff_forall.mpr (fun p=>le_total p.2 cut)
  · intro p hp
    exact Prod.ext rfl (min_eq_left hp)
  · intro p
    change min p.2 cut≤cut
    exact min_le_right p.2 cut
  · intro p hp
    change cut≤min p.2 cut
    exact le_min hp le_rfl

end PunctureSmoothing.Microbundle
