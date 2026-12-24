import Submission.P4D.Port436
import Submission.P4D.OverlapNeighborhoods
import Submission.P4D.FormalClosedRebase
import Submission.P4D.FormalUnionExt

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open PunctureSmoothing.Microbundle.HornSpatial
open LashofFormalSpatialGerms LashofFormalClosedRebase
open LashofFormalDisjointRepresentatives

namespace LashofFormalClosedGluing
variable {E P M Q : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q] [ChartedSpace E M] [ChartedSpace E Q] {X Y : Set M}

/-- Genuine formal uniform germs paste from equality on the closed overlap.
P remains arbitrary; the original whole parameter and ambient tangent points
are retained. No full-domain equality or pre-existing glued object is assumed. -/
theorem exists_unique_union_germ [NormalSpace M]
    (hX : IsClosed X) (hY : IsClosed Y)
    (f : FormalGerm (E := E) P M Q X) (g : FormalGerm (E := E) P M Q Y)
    (hfg : restrict inter_subset_left f = restrict inter_subset_right g) :
    ∃! G : FormalGerm (E := E) P M Q (X ∪ Y),
      restrict subset_union_left G = f ∧ restrict subset_union_right G = g := by
  obtain ⟨fr,rfl⟩ := exists_representative f
  obtain ⟨gr,rfl⟩ := exists_representative g
  obtain ⟨W,hXYW,hWf,hWg,S,hS,hs,he⟩ := (germ_eq_iff _ _).mp hfg
  obtain ⟨U,V,hXU,hYV,hUf,hVg,hUV⟩ := LashofOverlapNeighborhoods.exists_pair
    hX hY W.isOpen hXYW fr.domain gr.domain fr.contains gr.contains
  obtain ⟨u,hu,hXu,hcu⟩ := normal_exists_closure_subset hX U.isOpen hXU
  obtain ⟨v,hv,hYv,hcv⟩ := normal_exists_closure_subset hY V.isOpen hYV
  let N : TopologicalSpace.Opens M := ⟨u ∪ v,hu.union hv⟩
  let C : Bool → Set (P × N) := fun b => if b then {a | a.2.val ∈ closure v}
    else {a | a.2.val ∈ closure u}
  have hCc : ∀ b, IsClosed (C b) := by
    intro b
    cases b <;> exact isClosed_closure.preimage (continuous_subtype_val.comp continuous_snd)
  have hcover : ⋃ b, C b = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro a
    rcases a.2.property with ha | ha
    · exact ⟨false,subset_closure ha⟩
    · exact ⟨true,subset_closure ha⟩
  let j0 : C(C false,P × fr.domain) :=
    ⟨fun a => (a.val.1,⟨a.val.2.val,hUf (hcu a.property)⟩), by fun_prop⟩
  let j1 : C(C true,P × gr.domain) :=
    ⟨fun a => (a.val.1,⟨a.val.2.val,hVg (hcv a.property)⟩), by fun_prop⟩
  let fb : ∀ b, C(C b,Q) := fun b => by
    cases b
    · exact fr.base.comp j0
    · exact gr.base.comp j1
  let R0 := restrictedRepresentative (tangentMicrobundle (E := E) (M := M))
    (tangentMicrobundle (E := E) (M := Q)) (spatialProjection P N)
    (spatialProjection P fr.domain) (C false) j0 (fun _ => rfl) fr.base fr.map
  let R1 := restrictedRepresentative (tangentMicrobundle (E := E) (M := M))
    (tangentMicrobundle (E := E) (M := Q)) (spatialProjection P N)
    (spatialProjection P gr.domain) (C true) j1 (fun _ => rfl) gr.base gr.map
  let R : ∀ b, BundleMapRepresentative
      (pullback (FamilyBundle (E := E) P M N)
        (⟨Subtype.val,continuous_subtype_val⟩ : C(C b,P × N)))
      (tangentMicrobundle (E := E) (M := Q)) (fb b) := fun b => by
    cases b
    · exact R0
    · exact R1
  let O : Bool → Bool → Set (FamilyTotal (E := E) P M N) :=
    fun b c => if b = c then univ else liftSet W N S
  have hO : ∀ b c, IsOpen (O b c) := by
    intro b c
    by_cases h : b = c
    · simp only [O,ite_eq_left h]; exact isOpen_univ
    · simp only [O,ite_eq_right h]; exact liftSet_open W N hS
  have hsO : ∀ b c (a : P × N), a ∈ C b → a ∈ C c →
      (FamilyBundle (E := E) P M N).sectionMap a ∈ O b c := by
    intro b c a hb hc
    cases b <;> cases c
    · exact mem_univ _
    · exact liftSet_section W N S hs a (hUV ⟨hcu hb,hcv hc⟩)
    · exact liftSet_section W N S hs a (hUV ⟨hcu hc,hcv hb⟩)
    · exact mem_univ _
  have hcompat : ∀ b c (z : FamilyTotal (E := E) P M N)
      (hb : (FamilyBundle (E := E) P M N).projection z ∈ C b)
      (hc : (FamilyBundle (E := E) P M N).projection z ∈ C c), z ∈ O b c →
      (R b).toFun (closedRestrictionPoint (FamilyBundle (E := E) P M N) (C b) z hb) =
      (R c).toFun (closedRestrictionPoint (FamilyBundle (E := E) P M N) (C c) z hc) := by
    intro b c z hb hc hz
    cases b <;> cases c
    · rfl
    · have hw : z.val.1.2.val ∈ W := hUV ⟨hcu hb,hcv hc⟩
      have hmem := (liftSet_iff W N S z hw).mp hz
      exact (he (shrink z hw) hmem).2.2
    · have hw : z.val.1.2.val ∈ W := hUV ⟨hcu hc,hcv hb⟩
      have hmem := (liftSet_iff W N S z hw).mp hz
      exact (he (shrink z hw) hmem).2.2.symm
    · rfl
  obtain ⟨b,H,hH⟩ := glue_finite_closed_representatives
    (FamilyBundle (E := E) P M N) (tangentMicrobundle (E := E) (M := Q))
    C hCc hcover fb R O hO hsO hcompat
  have hcontains : X ∪ Y ⊆ N :=
    union_subset (fun _ hx => Or.inl (hXu hx)) (fun _ hy => Or.inr (hYv hy))
  let G : FormalRepresentative (E := E) P M Q (X ∪ Y) := ⟨N,hcontains,b,H⟩
  let U' : TopologicalSpace.Opens M := ⟨u,hu⟩
  let V' : TopologicalSpace.Opens M := ⟨v,hv⟩
  have huN : U' ≤ N := fun _ hx => Or.inl hx
  have hvN : V' ≤ N := fun _ hx => Or.inr hx
  have huf : U' ≤ fr.domain := fun _ hx => hUf (hcu (subset_closure hx))
  have hvg : V' ≤ gr.domain := fun _ hx => hVg (hcv (subset_closure hx))
  have hGX : restrict subset_union_left (germ G) = germ fr := by
    apply (germ_eq_iff _ _).mpr
    let J := totalInclusion (E := E) (P := P) huN
    refine ⟨U',hXu,huN,huf,J ⁻¹' H.source,H.open_source.preimage J.continuous,?_,?_⟩
    · intro a
      change J ((FamilyBundle (E := E) P M U').sectionMap a) ∈ H.source
      rw [totalInclusion_section]
      exact H.section_mem_source _
    · intro z hz
      have hzC : (FamilyBundle (E := E) P M N).projection (J z) ∈ C false :=
        subset_closure z.val.1.2.property
      have hh := hH false (J z) hz hzC
      exact ⟨hz,hh.1.2,hh.2⟩
  have hGY : restrict subset_union_right (germ G) = germ gr := by
    apply (germ_eq_iff _ _).mpr
    let J := totalInclusion (E := E) (P := P) hvN
    refine ⟨V',hYv,hvN,hvg,J ⁻¹' H.source,H.open_source.preimage J.continuous,?_,?_⟩
    · intro a
      change J ((FamilyBundle (E := E) P M V').sectionMap a) ∈ H.source
      rw [totalInclusion_section]
      exact H.section_mem_source _
    · intro z hz
      have hzC : (FamilyBundle (E := E) P M N).projection (J z) ∈ C true :=
        subset_closure z.val.1.2.property
      have hh := hH true (J z) hz hzC
      exact ⟨hz,hh.1.2,hh.2⟩
  refine ⟨germ G,⟨hGX,hGY⟩,?_⟩
  intro G' hG'
  exact LashofFormalSeparatedGerms.union_germ_ext G' (germ G)
    (hG'.1.trans hGX.symm) (hG'.2.trans hGY.symm)

end LashofFormalClosedGluing
#print axioms LashofFormalClosedGluing.exists_unique_union_germ
