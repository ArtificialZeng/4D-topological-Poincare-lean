import PrescribedSeedTarget
import ActualPairRepresentatives
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualRepairedCapPrescribedSeedCompatibility
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open ActualOriginalFiniteMixedPlumbing ActualOriginalFiniteSelfPlumbing OriginalRawGenericWhitneyFilling

/-- The existing matching-endpoint argument, factored for a FIXED already
selected representative set. It does not choose or reorient new representatives. -/
theorem matching_endpoints_fixed {A : Type} (mate : A → A) (hm : Involutive mate)
    (R : Set A) (horbit : ∀ x,(x∈R ∨ mate x∈R) ∧ ¬(x∈R ∧ mate x∈R)) :
    Bijective (SimultaneousSphereArcs.matchingEndpoints mate R) := by
  constructor
  · intro x y he
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (Subtype.ext he)
      | inr b =>
        have hh : a.val=mate b.val := he
        exact False.elim ((horbit b.val).2 ⟨b.property,hh ▸ a.property⟩)
    | inr a =>
      cases y with
      | inl b =>
        have hh : mate a.val=b.val := he
        exact False.elim ((horbit a.val).2 ⟨a.property,hh.symm ▸ b.property⟩)
      | inr b => exact congrArg Sum.inr (Subtype.ext (hm.injective he))
  · intro x
    rcases (horbit x).1 with hx|hx
    · exact ⟨Sum.inl ⟨x,hx⟩,rfl⟩
    · exact ⟨Sum.inr ⟨mate x,hx⟩,hm x⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {f g : ℂ → X} {S C : Set ℂ} {Q : FiniteMixedPlumbingFamily f g S C}
omit [T2Space X] [IsManifold JFour ∞ X]

def selectedSelfPair (SF : FiniteSelfPlumbingFamily f g S C Q) (q : SelfCenters f S) : selfPairs f S :=
  ⟨(SF.leftPoint q,SF.rightPoint q),SF.left_mem q,SF.right_mem q,SF.source_distinct q,
    (SF.left_value q).trans (SF.right_value q).symm⟩

theorem selectedSelfPair_injective (SF : FiniteSelfPlumbingFamily f g S C Q) :
    Injective (selectedSelfPair SF) := by
  intro q q' he
  apply Subtype.ext
  exact (SF.left_value q).symm.trans
    ((congrArg (fun p : selfPairs f S=>f p.val.1) he).trans (SF.left_value q'))

def selectedRepresentatives (SF : FiniteSelfPlumbingFamily f g S C Q) : Set (selfPairs f S) :=
  range (selectedSelfPair SF)

def selectedPhysicalEquiv (SF : FiniteSelfPlumbingFamily f g S C Q) :
    selectedRepresentatives SF ≃ SelfCenters f S :=
  (Equiv.ofInjective (selectedSelfPair SF) (selectedSelfPair_injective SF)).symm

theorem selectedPair_of_equiv (SF : FiniteSelfPlumbingFamily f g S C Q)
    (i : selectedRepresentatives SF) : selectedSelfPair SF (selectedPhysicalEquiv SF i)=i.val :=
  Equiv.apply_ofInjective_symm (selectedSelfPair_injective SF) i

theorem selected_physical_labels (SF : FiniteSelfPlumbingFamily f g S C Q)
    (i : selectedRepresentatives SF) :
    (selectedPhysicalEquiv SF i).val=f i.val.val.1 ∧
    i.val.val.1=SF.leftPoint (selectedPhysicalEquiv SF i) ∧
    i.val.val.2=SF.rightPoint (selectedPhysicalEquiv SF i) := by
  have he := selectedPair_of_equiv SF i
  have hl : SF.leftPoint (selectedPhysicalEquiv SF i)=i.val.val.1 :=
    congrArg (fun p : selfPairs f S=>p.val.1) he
  have hr : SF.rightPoint (selectedPhysicalEquiv SF i)=i.val.val.2 :=
    congrArg (fun p : selfPairs f S=>p.val.2) he
  exact ⟨(SF.left_value (selectedPhysicalEquiv SF i)).symm.trans (congrArg f hl),hl.symm,hr.symm⟩

theorem selected_images_injective (SF : FiniteSelfPlumbingFamily f g S C Q) :
    Injective (fun i : selectedRepresentatives SF=>f i.val.val.1) := by
  intro i j he
  apply (selectedPhysicalEquiv SF).injective
  apply Subtype.ext
  exact (selected_physical_labels SF i).1.trans (he.trans (selected_physical_labels SF j).1.symm)

theorem selected_representatives_finite (SF : FiniteSelfPlumbingFamily f g S C Q) :
    (selectedRepresentatives SF).Finite := by
  let : Fintype (SelfCenters f S) := SF.finite_images.fintype
  exact finite_range (selectedSelfPair SF)

theorem selected_image_range (SF : FiniteSelfPlumbingFamily f g S C Q) :
    range (fun i : selectedRepresentatives SF=>f i.val.val.1)=doublePointImages f S := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.val.val.1,⟨i.val.val,i.val.property,rfl⟩,rfl⟩
  · intro hx
    let q : SelfCenters f S := ⟨x,hx⟩
    refine ⟨(selectedPhysicalEquiv SF).symm q,?_⟩
    exact ((selected_physical_labels SF ((selectedPhysicalEquiv SF).symm q)).1).symm.trans
      (congrArg Subtype.val ((selectedPhysicalEquiv SF).apply_symm_apply q))

theorem selected_orbits (SF : FiniteSelfPlumbingFamily f g S C Q)
    (hNo : selfTriples f S=∅) (mate : selfPairs f S → selfPairs f S)
    (_hm : Involutive mate) (hne : ∀ p,mate p≠p)
    (hswap : ∀ p,(mate p).val=Prod.swap p.val) :
    ∀ p,(p∈selectedRepresentatives SF ∨ mate p∈selectedRepresentatives SF) ∧
      ¬(p∈selectedRepresentatives SF ∧ mate p∈selectedRepresentatives SF) := by
  intro p
  constructor
  · let q : SelfCenters f S := ⟨f p.val.1,⟨p.val.1,⟨p.val,p.property,rfl⟩,rfl⟩⟩
    have hh := actual_self_pair_eq_or_swap f S hNo (selectedSelfPair SF q).val p.val
      (selectedSelfPair SF q).property p.property (SF.left_value q)
    rcases hh with hp|hp
    · left
      exact ⟨q,Subtype.ext hp.symm⟩
    · right
      refine ⟨q,Subtype.ext ?_⟩
      rw [hswap,hp,Prod.swap_swap]
  · rintro ⟨hp,hmp⟩
    have hi : (⟨p,hp⟩ : selectedRepresentatives SF)=⟨mate p,hmp⟩ := by
      apply selected_images_injective SF
      have hfst := congrArg Prod.fst (hswap p)
      change (mate p).val.1=p.val.2 at hfst
      exact p.property.2.2.2.trans (congrArg f hfst.symm)
    exact hne p (congrArg Subtype.val hi).symm
end Poincare4D.ActualRepairedCapPrescribedSeedCompatibility
