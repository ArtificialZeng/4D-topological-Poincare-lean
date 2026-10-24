import OriginalDiskSourceCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalC3TransverseAssembly
open Set Metric Function Topology unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualTruncatedThirdCoreIncidence
open ThreeStageSmoothAtlas.Incoming (ieSet)

/-- Descend the ORIGINAL continuous map through the actual disk-cylinder gluing.
Choice only selects a representative; agreement on every gluing fiber supplies
well-definedness, and the proved quotient property supplies continuity. -/
theorem originalDiskSourceTarget_holds : originalDiskSourceTarget := by
  intro T w
  have hq := diskGluing_quotient T w
  let f : OriginalExpandedDisk T w → ieSet T (T.children 1 w).1 :=
    truncC3Map T w ∘ surjInv hq.surjective
  have hf : ∀ x, f (originalDiskGluing T w x) = truncC3Map T w x := by
    intro x
    exact originalMap_agrees_on_gluing T w _ _ (surjInv_eq hq.surjective _)
  have heq : f ∘ originalDiskGluing T w = truncC3Map T w := funext hf
  have hc : Continuous f := hq.continuous_iff.mpr (heq ▸ continuous_truncC3Map T w)
  refine ⟨hq,originalMap_agrees_on_gluing T w,originalHit_unique_gluing T w,f,hc,hf,?_⟩
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := hq.surjective x
    exact ⟨y,(hf y).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨originalDiskGluing T w x,hf x⟩

/-- The literal frozen raw target, supplied by the proof rather than an input. -/
theorem originalDiskSource_exact_consumer :
  ∀ (T : LevelTree) (w : Vertex T 2),
    IsQuotientMap (originalDiskGluing T w) ∧
    (∀ x y, originalDiskGluing T w x = originalDiskGluing T w y →
      truncC3Map T w x = truncC3Map T w y) ∧
    (∀ y, originalDiskGluing T w y = originalDiskGluing T w (originalHit T w) ↔
      y = originalHit T w) ∧
    ∃ f : OriginalExpandedDisk T w → ieSet T (T.children 1 w).1,
      Continuous f ∧
      (∀ x, f (originalDiskGluing T w x) = truncC3Map T w x) ∧
      range f = range (truncC3Map T w) := originalDiskSourceTarget_holds

end Poincare4D.ActualOriginalC3TransverseAssembly
#print axioms Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskSourceTarget_holds
#print axioms Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskSource_exact_consumer
