import FormalHornRestriction

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofFormalSpatialGerms LashofFormalHornRestriction

#check @LashofFormalHornRestriction.exists_horn_extension
#print axioms LashofFormalHornRestriction.transportRepresentative
#print axioms LashofFormalHornRestriction.exists_native_representative_extension
#print axioms LashofFormalHornRestriction.exists_native_horn_extension
#print axioms LashofFormalHornRestriction.exists_horn_extension

private def originalIdentity (P : Type*) [TopologicalSpace P] (X : Set ℝ) :
    FormalRepresentative (E := ℝ) P ℝ ℝ X where
  domain := ⊤
  contains := subset_univ _
  base := ⟨fun z => z.2.val,by fun_prop⟩
  map :=
    { source := univ
      open_source := isOpen_univ
      section_mem_source := fun _ => mem_univ _
      toFun := fun z => z.val.2
      continuousOn_toFun := (continuous_snd.comp continuous_subtype_val).continuousOn
      map_section := fun _ => rfl
      projection_eq := fun z _ => z.property.symm
      fibre_injective := by
        intro b x hx y hy he
        apply Subtype.ext
        exact Prod.ext (hx.2.trans hy.2.symm) he }

/-- A literal one-simplex horn and a nonempty closed X in the original ℝ.
The actual ambient identity data supply both inputs; no filler is supplied. -/
example :
    ∃ F : FormalGerm (E := ℝ) (LashofSimplexHornPair.Simplex 0) ℝ ℝ univ,
      reparam F (LashofLocalGermRestriction.hornInclusion 0 0) =
        germ (originalIdentity (LashofSimplexHornPair.horn 0 0) univ) ∧
      restrict (subset_univ ({0} : Set ℝ)) F =
        germ (originalIdentity (LashofSimplexHornPair.Simplex 0) {0}) := by
  apply exists_horn_extension 0 0 (subset_univ _) isClosed_singleton
  apply Quotient.sound
  refine ⟨⊤,subset_univ _,le_rfl,le_rfl,univ,isOpen_univ,(fun _ => mem_univ _),?_⟩
  intro z _hz
  exact ⟨mem_univ _,mem_univ _,rfl⟩
