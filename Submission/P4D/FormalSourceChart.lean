import Submission.P4D.Port436
import Submission.P4D.FormalGermSSet

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual contravariant transport of the original ambient formal germs
through an open partial homeomorphism of source manifolds. -/
noncomputable section
set_option autoImplicit false
universe u
open Set Topology CategoryTheory
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofFormalSpatialGerms

namespace LashofFormalSourceChart

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  {P P' Q : Type*} {N M : Type u} [TopologicalSpace P] [TopologicalSpace P']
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

omit [ChartedSpace E M] in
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
def pullbackRepresentativeTo (e : OpenPartialHomeomorph N M) {X : Set N} {Y : Set M}
    (hX : X ⊆ e.source) (hXY : MapsTo e X Y)
    (F : FormalRepresentative (E := E) P M Q Y) :
    FormalRepresentative (E := E) P N Q X where
  domain := sourceDomain e F.domain
  contains := fun x hx => ⟨hX hx,F.contains (hXY hx)⟩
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

/-- The requested image-set specialization, with no change of germ carrier. -/
def pullbackRepresentative (e : OpenPartialHomeomorph N M) {X : Set N}
    (hX : X ⊆ e.source) (F : FormalRepresentative (E := E) P M Q (e '' X)) :
    FormalRepresentative (E := E) P N Q X :=
  pullbackRepresentativeTo e hX (fun _ hx => mem_image_of_mem e hx) F

theorem sourceTotal_inclusion (e : OpenPartialHomeomorph N M)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    (z : FamilyTotal (E := E) P N (sourceDomain e V)) :
    sourceTotal e U (totalInclusion (E := E)
      (show sourceDomain e V ≤ sourceDomain e U from fun _ hx => ⟨hx.1,hVU hx.2⟩) z) =
      totalInclusion (E := E) hVU (sourceTotal e V z) := by
  apply Subtype.ext
  rfl

/-- Uniform agreement pulls back on one actual common spatial neighborhood
and one open neighborhood of its whole original ambient section. -/
theorem pullbackRepresentativeTo_agrees (e : OpenPartialHomeomorph N M)
    {X : Set N} {Y : Set M} (hX : X ⊆ e.source) (hXY : MapsTo e X Y)
    {F G : FormalRepresentative (E := E) P M Q Y} (h : UniformlyAgree F G) :
    UniformlyAgree (pullbackRepresentativeTo e hX hXY F)
      (pullbackRepresentativeTo e hX hXY G) := by
  obtain ⟨W,hYW,hWF,hWG,S,hS,hs,he⟩ := h
  let V := sourceDomain e W
  have hXV : X ⊆ V := fun _ hx => ⟨hX hx,hYW (hXY hx)⟩
  have hVF : V ≤ sourceDomain e F.domain := fun _ hx => ⟨hx.1,hWF hx.2⟩
  have hVG : V ≤ sourceDomain e G.domain := fun _ hx => ⟨hx.1,hWG hx.2⟩
  let T : Set (FamilyTotal (E := E) P N V) :=
    admissible (E := E) e W ∩ sourceTotal e W ⁻¹' S
  have hT : IsOpen T := (sourceTotal_continuousOn e W).isOpen_inter_preimage
    (admissible_isOpen e W) hS
  have ht (b : P × V) : (FamilyBundle (E := E) P N V).sectionMap b ∈ T := by
    refine ⟨b.2.property.1,?_⟩
    change sourceTotal e W _ ∈ S
    rw [sourceTotal_section]
    exact hs _
  refine ⟨V,hXV,hVF,hVG,T,hT,ht,?_⟩
  intro z hz
  have hv := he (sourceTotal e W z) hz.2
  change (totalInclusion (E := E) hVF z ∈ admissible e F.domain ∧
      sourceTotal e F.domain (totalInclusion (E := E) hVF z) ∈ F.map.source) ∧
    (totalInclusion (E := E) hVG z ∈ admissible e G.domain ∧
      sourceTotal e G.domain (totalInclusion (E := E) hVG z) ∈ G.map.source) ∧
    F.map.toFun (sourceTotal e F.domain (totalInclusion (E := E) hVF z)) =
      G.map.toFun (sourceTotal e G.domain (totalInclusion (E := E) hVG z))
  rw [sourceTotal_inclusion e hWF,sourceTotal_inclusion e hWG]
  exact ⟨⟨hz.1,hv.1⟩,⟨hz.1,hv.2.1⟩,hv.2.2⟩

/-- Actual source pullback on the original formal germ quotient. -/
def pullbackTo (e : OpenPartialHomeomorph N M) {X : Set N} {Y : Set M}
    (hX : X ⊆ e.source) (hXY : MapsTo e X Y)
    (F : FormalGerm (E := E) P M Q Y) : FormalGerm (E := E) P N Q X :=
  Quotient.map (pullbackRepresentativeTo e hX hXY)
    (fun _ _ h => pullbackRepresentativeTo_agrees e hX hXY h) F

/-- The image-set pullback asked for by source-chart transport. -/
def pullback (e : OpenPartialHomeomorph N M) {X : Set N}
    (hX : X ⊆ e.source) (F : FormalGerm (E := E) P M Q (e '' X)) :
    FormalGerm (E := E) P N Q X :=
  pullbackTo e hX (fun _ hx => mem_image_of_mem e hx) F

@[simp] theorem pullbackTo_germ (e : OpenPartialHomeomorph N M)
    {X : Set N} {Y : Set M} (hX : X ⊆ e.source) (hXY : MapsTo e X Y)
    (F : FormalRepresentative (E := E) P M Q Y) :
    pullbackTo e hX hXY (germ F) = germ (pullbackRepresentativeTo e hX hXY F) := rfl

/-- Parameter pullback commutes with actual source pullback. In particular
no compactness or injectivity of the continuous parameter map is needed. -/
theorem pullbackTo_reparam (e : OpenPartialHomeomorph N M)
    {X : Set N} {Y : Set M} (hX : X ⊆ e.source) (hXY : MapsTo e X Y)
    (F : FormalGerm (E := E) P M Q Y) (a : C(P',P)) :
    pullbackTo e hX hXY (reparam F a) = reparam (pullbackTo e hX hXY F) a := by
  induction F using Quotient.inductionOn with
  | h F =>
    apply Quotient.sound
    let R := pullbackRepresentativeTo e hX hXY (F.reparam a)
    refine ⟨R.domain,R.contains,le_rfl,le_rfl,R.map.source,
      R.map.open_source,R.map.section_mem_source,?_⟩
    intro z hz
    simp only [totalInclusion_id]
    exact ⟨hz,hz,rfl⟩

theorem pullback_reparam (e : OpenPartialHomeomorph N M) {X : Set N}
    (hX : X ⊆ e.source) (F : FormalGerm (E := E) P M Q (e '' X)) (a : C(P',P)) :
    pullback e hX (reparam F a) = reparam (pullback e hX F) a :=
  pullbackTo_reparam e hX _ F a

/-- Double chart pullback has an original base domain contained in U. -/
theorem symmDomain_le (e : OpenPartialHomeomorph N M) (U : TopologicalSpace.Opens M) :
    sourceDomain e.symm (sourceDomain e U) ≤ U := by
  intro x hx
  have h := hx.2.2
  change e (e.symm x) ∈ U at h
  rwa [e.right_inv hx.1] at h

/-- The actual ambient physical pair is restored, wherever its second
point is in the inverse chart source. -/
theorem sourceTotal_symm_sourceTotal (e : OpenPartialHomeomorph N M)
    (U : TopologicalSpace.Opens M)
    (z : FamilyTotal (E := E) P M (sourceDomain e.symm (sourceDomain e U)))
    (hy : z.val.2.2 ∈ e.target) :
    sourceTotal e U (sourceTotal e.symm (sourceDomain e U) z) =
      totalInclusion (E := E) (symmDomain_le e U) z := by
  apply Subtype.ext
  exact Prod.ext (Prod.ext rfl (Subtype.ext (e.right_inv z.val.1.2.property.1)))
    (Prod.ext ((e.right_inv z.val.1.2.property.1).trans z.property) (e.right_inv hy))

/-- Both chart pullbacks cancel on the ORIGINAL uniform germ quotient.
No global source chart or equality of whole representative domains is needed. -/
theorem pullbackTo_symm (e : OpenPartialHomeomorph N M) {X : Set N} {Y : Set M}
    (hX : X ⊆ e.source) (hY : Y ⊆ e.target)
    (hXY : MapsTo e X Y) (hYX : MapsTo e.symm Y X)
    (F : FormalGerm (E := E) P M Q Y) :
    pullbackTo e.symm hY hYX (pullbackTo e hX hXY F) = F := by
  induction F using Quotient.inductionOn with
  | h F =>
    apply Quotient.sound
    let R := pullbackRepresentativeTo e hX hXY F
    let S := pullbackRepresentativeTo e.symm hY hYX R
    have hSF : S.domain ≤ F.domain := symmDomain_le e F.domain
    let T : Set (FamilyTotal (E := E) P M S.domain) :=
      admissible (E := E) e.symm R.domain ∩ totalInclusion (E := E) hSF ⁻¹' F.map.source
    have hT : IsOpen T := (admissible_isOpen e.symm R.domain).inter
      (F.map.open_source.preimage (totalInclusion (E := E) hSF).continuous)
    have ht (b : P × S.domain) :
        (FamilyBundle (E := E) P M S.domain).sectionMap b ∈ T := by
      refine ⟨b.2.property.1,?_⟩
      change totalInclusion (E := E) hSF _ ∈ F.map.source
      rw [totalInclusion_section]
      exact F.map.section_mem_source _
    refine ⟨S.domain,S.contains,le_rfl,hSF,T,hT,ht,?_⟩
    intro z hz
    have hc := sourceTotal_symm_sourceTotal e F.domain z hz.1
    have hsource : z ∈ S.map.source := by
      change z.val.2.2 ∈ e.target ∧
        (e.symm z.val.2.2 ∈ e.source ∧
          sourceTotal e F.domain (sourceTotal e.symm R.domain z) ∈ F.map.source)
      refine ⟨hz.1,e.map_target hz.1,?_⟩
      change sourceTotal e F.domain (sourceTotal e.symm (sourceDomain e F.domain) z) ∈ F.map.source
      rw [hc]
      exact hz.2
    simp only [totalInclusion_id]
    refine ⟨hsource,hz.2,?_⟩
    change F.map.toFun (sourceTotal e F.domain (sourceTotal e.symm (sourceDomain e F.domain) z)) = _
    rw [hc]
    rfl

/-- Source pullback is an actual morphism of the EXISTING formal germ
simplicial sets, including every face and degeneracy. -/
def pullbackMapTo (e : OpenPartialHomeomorph N M) {X : Set N} {Y : Set M}
    (hX : X ⊆ e.source) (hXY : MapsTo e X Y) :
    LashofFormalGermSSet.formal (E := E) M Q Y ⟶
      LashofFormalGermSSet.formal (E := E) N Q X where
  app _ := ↾fun F => pullbackTo e hX hXY F
  naturality _ _ f := by
    ext F
    exact pullbackTo_reparam e hX hXY F (LashofRegularGermSSet.parameterMap f.unop)

/-- The true chart-pair isomorphism, with explicit original source/target
sets. Only the actual partial-homeomorphism inverse is used. -/
def sourceIsoTo (e : OpenPartialHomeomorph N M) {X : Set N} {Y : Set M}
    (hX : X ⊆ e.source) (hY : Y ⊆ e.target)
    (hXY : MapsTo e X Y) (hYX : MapsTo e.symm Y X) :
    LashofFormalGermSSet.formal (E := E) M Q Y ≅
      LashofFormalGermSSet.formal (E := E) N Q X where
  hom := pullbackMapTo e hX hXY
  inv := pullbackMapTo e.symm hY hYX
  hom_inv_id := by
    ext n F
    exact pullbackTo_symm e hX hY hXY hYX F
  inv_hom_id := by
    ext n F
    exact pullbackTo_symm e.symm hY hX hYX hXY F

/-- The requested exact image-set chart isomorphism, with the original
formal germ definitions on both manifolds. -/
def sourceIso (e : OpenPartialHomeomorph N M) {X : Set N} (hX : X ⊆ e.source) :
    LashofFormalGermSSet.formal (E := E) M Q (e '' X) ≅
      LashofFormalGermSSet.formal (E := E) N Q X := by
  have hY : e '' X ⊆ e.target := by
    rintro y ⟨x,hx,rfl⟩
    exact e.map_source (hX hx)
  have hYX : MapsTo e.symm (e '' X) X := by
    rintro y ⟨x,hx,rfl⟩
    simpa only [e.left_inv (hX hx)] using hx
  exact sourceIsoTo e hX hY (fun _ hx => mem_image_of_mem e hx) hYX

#print axioms pullbackRepresentative
#print axioms pullbackRepresentativeTo_agrees
#print axioms pullback
#print axioms pullback_reparam
#print axioms pullbackTo_symm
#print axioms pullbackMapTo
#print axioms sourceIsoTo
#print axioms sourceIso

end LashofFormalSourceChart
