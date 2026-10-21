import SimultaneousOriginalSheets
import FiniteMatchingRepresentatives

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped unitInterval
namespace Poincare4D.SimultaneousSphereArcs
open CleanSphereArcs ActualWhitneyCircle
universe u

/-- Original-sheet Final: one representative per involution orbit, with
simultaneously disjoint whole boundary unions and avoidance of the ENTIRE
actual intersection by every arc interior. -/
theorem simultaneousSheetArcsTarget_holds : simultaneousSheetArcsTarget.{u} := by
  intro V _ _ f g hf hg hfinite mate hm hn
  classical
  let T := ↥(range f ∩ range g : Set V)
  let _ : Fintype T := hfinite.fintype
  obtain ⟨R,horbit,hbij⟩ := finite_matching_representatives mate hm hn
  let _ : Fintype R := Fintype.ofFinite R
  let e : R ⊕ R → V := fun z => (matchingEndpoints mate R z).val
  have he : Injective e := Subtype.val_injective.comp hbij.injective
  have hcover : range e=range f ∩ range g := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨z,rfl⟩
      exact (matchingEndpoints mate R z).property
    · intro hx
      obtain ⟨z,hz⟩ := hbij.surjective ⟨x,hx⟩
      exact ⟨z,congrArg Subtype.val hz⟩
  obtain ⟨A,hA,hdisj⟩ := original_sheets_of_endpoint_enumeration f g hf hg e he hcover
  exact ⟨R,horbit,A,hA,hdisj⟩

end Poincare4D.SimultaneousSphereArcs

#print axioms Poincare4D.SimultaneousSphereArcs.simultaneousSheetArcsTarget_holds
