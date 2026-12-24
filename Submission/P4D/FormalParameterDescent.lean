import Submission.P4D.Port436
import Submission.P4D.ClosedParameterRepresentatives

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Equality of actual formal germs descends along a finite closed parameter
cover. The proof constructs a single open spatial neighborhood and a single
open section neighborhood for the whole original parameter space. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofFormalSpatialGerms LashofFormalHornAssembly

namespace LashofFormalParameterDescent

variable {E P M Q ι : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q] [ChartedSpace E M] [ChartedSpace E Q] [Finite ι]
  {X : Set M}

/-- Finite closed parameter restrictions jointly detect literal formal-germ
equality. No global representative agreement is supplied. -/
theorem eq_of_finite_closed_cover (C : ι → Set P)
    (hC : ∀ j, IsClosed (C j)) (hcover : ⋃ j, C j = univ)
    (F G : FormalGerm (E := E) P M Q X)
    (heq : ∀ j, reparam F (⟨Subtype.val,continuous_subtype_val⟩ : C(C j,P)) =
      reparam G (⟨Subtype.val,continuous_subtype_val⟩ : C(C j,P))) : F = G := by
  classical
  induction F using Quotient.inductionOn with
  | h F =>
    induction G using Quotient.inductionOn with
    | h G =>
      have hw (j : ι) : UniformlyAgree
          (F.reparam (⟨Subtype.val,continuous_subtype_val⟩ : C(C j,P)))
          (G.reparam (⟨Subtype.val,continuous_subtype_val⟩ : C(C j,P))) :=
        (germ_eq_iff _ _).mp (heq j)
      choose W hXW hWF hWG S hS hs hvalue using hw
      let V : TopologicalSpace.Opens M :=
        ⟨(F.domain : Set M) ∩ G.domain ∩ ⋂ j, (W j : Set M),
          (F.domain.isOpen.inter G.domain.isOpen).inter
            (isOpen_iInter_of_finite fun j => (W j).isOpen)⟩
      have hXV : X ⊆ V := fun x hx =>
        ⟨⟨F.contains hx,G.contains hx⟩,mem_iInter.mpr (fun j => hXW j hx)⟩
      have hVF : V ≤ F.domain := fun _ hx => hx.1.1
      have hVG : V ≤ G.domain := fun _ hx => hx.1.2
      have hVW (j : ι) : V ≤ W j := fun _ hx => mem_iInter.mp hx.2 j
      let L (j : ι) := totalInclusion (E := E) (P := C j) (hVW j)
      have hsL (j : ι) (b : C j × V) :
          (FamilyBundle (E := E) (C j) M V).sectionMap b ∈ L j ⁻¹' S j := by
        change totalInclusion (hVW j) ((FamilyBundle (E := E) (C j) M V).sectionMap b) ∈ S j
        rw [totalInclusion_section]
        exact hs j _
      choose O hO hsO hOO using fun j =>
        exists_ambient_parameter_source (E := E) (C j) (Homeomorph.refl (C j)) V
          (L j ⁻¹' S j) ((hS j).preimage (L j).continuous) (hsL j)
      let B (j : ι) : Set (FamilyTotal (E := E) P M V) := {z | z.val.1.1 ∈ C j}
      have hB (j : ι) : IsClosed (B j) := (hC j).preimage (by fun_prop)
      let T : Set (FamilyTotal (E := E) P M V) := ⋂ j, (B j)ᶜ ∪ O j
      have hT : IsOpen T := isOpen_iInter_of_finite fun j => (hB j).isOpen_compl.union (hO j)
      have hsT (b : P × V) : (FamilyBundle (E := E) P M V).sectionMap b ∈ T := by
        apply mem_iInter.mpr
        intro j
        by_cases hj : b.1 ∈ C j
        · exact Or.inr (hsO j b hj)
        · exact Or.inl hj
      apply Quotient.sound
      refine ⟨V,hXV,hVF,hVG,T,hT,hsT,?_⟩
      intro z hz
      have hzcover : z.val.1.1 ∈ ⋃ j, C j := by rw [hcover];exact mem_univ _
      obtain ⟨j,hj⟩ := mem_iUnion.mp hzcover
      have hzO : z ∈ O j := (mem_iInter.mp hz j).resolve_left (not_not.mpr hj)
      have hzS := hOO j z hj hzO
      have hv := hvalue j
        (L j ((overlapTotalHomeomorph (E := E) (C j) (Homeomorph.refl (C j)) V).symm ⟨z,hj⟩)) hzS
      exact hv

end LashofFormalParameterDescent

#print axioms LashofFormalParameterDescent.eq_of_finite_closed_cover
