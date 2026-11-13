import ActualAlphaDesignQuotient
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAlphaDesign
open Set
open Poincare4D.IdealHandleModel

theorem actualAlphaRecognition_holds : actualAlphaRecognitionTarget := by
  intro T hT S hS θ hA
  obtain ⟨hexists,hcanonical,hall⟩ := idealTheorem81_holds (pathDesignOf S) θ hA
  refine ⟨hexists,hcanonical,?_⟩
  intro Y _ q hq
  obtain ⟨hproper,hrelative⟩ := hall q hq
  refine ⟨hproper,hrelative,?_⟩
  intro C i hi
  obtain ⟨a,_,hfix⟩ := hrelative (fun _ => 1) continuous_const (fun _ => zero_lt_one)
  exact ⟨a,fun c => hfix (i c) (hi (mem_range_self c))⟩

end Poincare4D.ActualAlphaDesign
