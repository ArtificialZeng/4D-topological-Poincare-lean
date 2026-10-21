import SmoothOriginalSheetPairs

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.SmoothDisjointSphereArcs
open CleanSphereArcs ActualWhitneyCircle
universe u v w
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    (V : Type w) [TopologicalSpace V] [ChartedSpace H V]
    [T2Space V] [IsManifold J ∞ V]

/-- Original smooth-sheet Final, with the actual extensions retained. -/
theorem smoothOriginalSheetsTarget_holds : smoothOriginalSheetsTarget J V := by
  intro f g hf hg hfs hgs hfr hgr hfinite mate hm hn
  classical
  let T := ↥(range f ∩ range g : Set V)
  let _ : Fintype T := hfinite.fintype
  obtain ⟨R,horbit,hbij⟩ := SimultaneousSphereArcs.finite_matching_representatives mate hm hn
  let _ : Fintype R := Fintype.ofFinite R
  let e : R ⊕ R → V := fun z => (SimultaneousSphereArcs.matchingEndpoints mate R z).val
  have he : Injective e := Subtype.val_injective.comp hbij.injective
  have hcover : range e=range f ∩ range g := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨z,rfl⟩
      exact (SimultaneousSphereArcs.matchingEndpoints mate R z).property
    · intro hx
      obtain ⟨z,hz⟩ := hbij.surjective ⟨x,hx⟩
      exact ⟨z,congrArg Subtype.val hz⟩
  obtain ⟨A,hA,hdisj⟩ := smooth_sheets_of_endpoint_enumeration f g hf hg hfs hgs hfr hgr e he hcover
  exact ⟨R,horbit,A,hA,hdisj⟩

end Poincare4D.SmoothDisjointSphereArcs

#print axioms Poincare4D.SmoothDisjointSphereArcs.smoothOriginalSheetsTarget_holds
