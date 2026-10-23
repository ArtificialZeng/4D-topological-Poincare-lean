import NativeBoundarySourceControlTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
namespace Poincare4D.ActualNativeBoundarySourceControl
open WhitneyBoundaryRealization WhitneyBoundaryConsumer CleanArcRealization
open CoreReembedding CoreReembedding.BoundaryWhitneyMove
open CoreReembedding.FiniteWhitneyCancellation ActualNativeBoundaryDataAssembly

/-- Restrict the same source chart and reuse the entire native construction.
The chart inverse is unchanged, including the pointwise patch representative. -/
theorem nativeBoundarySourceControlTarget_holds : nativeBoundarySourceControlTarget := by
  intro X M _ _ _ S g b hbtarget Um Us hUm hUs hKm hKs F d hzero hpre hclean
    Jb hJb hIJb hmoving P hP hPaxis
  let bP := b.restrOpen P hP
  have hbPtarget (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      (t : Plane) ∈ bP.target := ⟨hbtarget t ht,hPaxis t ht⟩
  have hmovingP (t u : ℝ) (ht : t ∈ Jb)
      (hp : ((t : Plane),(u : Plane)) ∈ Um) (hc : (⟨t,u⟩ : Plane) ∈ bP.target) :
      F ⟨((t : Plane),(u : Plane)),Or.inl hp⟩ = g (bP.symm (⟨t,u⟩ : Plane)) :=
    hmoving t u ht hp hc.1
  obtain ⟨D,hd,hpatch,hrange,hmove⟩ := nativeBoundaryDataAssemblyTarget_holds
    S g bP hbPtarget Um Us hUm hUs hKm hKs F d hzero hpre hclean
      Jb hJb hIJb hmovingP
  exact ⟨D,hd,hpatch,fun x hx => (hrange hx).1,fun x hx => (hrange hx).2,hmove⟩

end Poincare4D.ActualNativeBoundarySourceControl

#print axioms Poincare4D.ActualNativeBoundarySourceControl.nativeBoundarySourceControlTarget_holds
