import NativeCompactDiskWorkingCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeInteriorWorkingRegion
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold JFour ∞ X]

/-- Smoothness of an actual lifted source map follows from the original
native composite; no new smooth lift is assumed. -/
theorem native_working_map_smooth
    {E H Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace Z] [ChartedSpace H Z]
    {I : ModelWithCorners ℝ E H}
    (V : Opens (nativeInteriorOpen X)) (fV : Z → V)
    (h : ContMDiff I JFour ∞ (fun z => (fV z).val.val)) :
    letI := nativeInteriorAtlas X
    ContMDiff I IFour ∞ fV := by
  let D := DifferentialGeometry.Manifold.interiorAtlasDiffeomorph JFour ∞
    (M := nativeInteriorOpen X)
  have hold : ContMDiff I JFour ∞ (fun z => (fV z).val) :=
    (ContMDiff.subtypeVal_comp_iff (nativeInteriorOpen X) _).mp h
  letI := nativeInteriorAtlas X
  have hfull : ContMDiff I IFour ∞ (fun z => (fV z).val) := D.contMDiff.comp hold
  exact (ContMDiff.subtypeVal_comp_iff V fV).mp hfull

/-- The original point-valued inclusion of the chosen region is genuinely injective. -/
theorem native_working_inclusion_injective (V : Opens (nativeInteriorOpen X)) :
    Injective (fun v : V => v.val.val) :=
  Subtype.val_injective.comp Subtype.val_injective

#print axioms native_working_map_smooth
#print axioms native_working_inclusion_injective
end Poincare4D.NativeInteriorWorkingRegion
