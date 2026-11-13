import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false
open Set
namespace Poincare4D.ActualOriginalCapFingerJointData

/-- The 1+2 small avoiding translation conclusion has no unrestricted 2+2 analogue. -/
def twoPlaneTranslationObstruction : Prop :=
  ∀ v : ℂ × ℂ,
    ¬ Disjoint ((fun z : ℂ => ((0 : ℂ),z) + v) '' univ)
      ((fun w : ℂ => (w,(0 : ℂ))) '' univ)

theorem twoPlaneTranslationObstruction_holds : twoPlaneTranslationObstruction := by
  intro v h
  have hA : (v.1,(0 : ℂ)) ∈ (fun z : ℂ => ((0 : ℂ),z) + v) '' univ := by
    refine ⟨-v.2,mem_univ _,?_⟩
    ext <;> simp
  have hB : (v.1,(0 : ℂ)) ∈ (fun w : ℂ => (w,(0 : ℂ))) '' univ :=
    ⟨v.1,mem_univ _,rfl⟩
  exact Set.disjoint_left.mp h hA hB

end Poincare4D.ActualOriginalCapFingerJointData
