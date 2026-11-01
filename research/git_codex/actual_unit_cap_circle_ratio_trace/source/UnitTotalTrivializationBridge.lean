import Mathlib.Topology.FiberBundle.Trivialization

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitTotalTrivializationBridge
open Set Bundle

/-- A genuine full-base trivialization is continuous on the entire total space.
This generic statement deliberately contains no cap, dependent native fibre,
integer data or coordinate-family unification. -/
theorem continuous_full_trivialization
    {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Z]
    {proj : Z → B} (e : Trivialization F proj) (he : e.baseSet=univ) :
    Continuous (e : Z → B × F) := by
  have hs : e.source=univ := by rw [e.source_eq,he,preimage_univ]
  rw [←continuousOn_univ,←hs]
  exact e.toOpenPartialHomeomorph.continuousOn

/-- Coordinate evaluation composed with a real continuous total-space map. -/
theorem continuous_full_trivialization_snd_comp
    {B F Z A : Type*} [TopologicalSpace B] [TopologicalSpace F]
    [TopologicalSpace Z] [TopologicalSpace A] {proj : Z → B}
    (e : Trivialization F proj) (he : e.baseSet=univ)
    (f : A → Z) (hf : Continuous f) :
    Continuous (fun a : A => (e (f a)).2) :=
  ((continuous_full_trivialization e he).comp hf).snd
end Poincare4D.ActualUnitTotalTrivializationBridge
#print axioms Poincare4D.ActualUnitTotalTrivializationBridge.continuous_full_trivialization
#print axioms Poincare4D.ActualUnitTotalTrivializationBridge.continuous_full_trivialization_snd_comp
