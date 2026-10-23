import NativeBoundarySourceControlMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
namespace Poincare4D.ActualNativeBoundarySourceControl
open WhitneyBoundaryRealization WhitneyBoundaryConsumer CleanArcRealization
open CoreReembedding CoreReembedding.BoundaryWhitneyMove
open CoreReembedding.FiniteWhitneyCancellation

/-- Full literal consumer of the frozen target. -/
theorem actual_native_boundary_source_control :
  ∀ {X M : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace M]
    (S : Set M) (g : C(X,M)) (b : OpenPartialHomeomorph X Plane)
    (_hbtarget : ∀ t ∈ Icc (-1 : ℝ) 1, (t : Plane) ∈ b.target)
    (Um Us : Set FourSpace) (_hUm : IsOpen Um) (_hUs : IsOpen Us)
    (_hKm : movingZero ⊆ Um) (_hKs : stationaryZero ⊆ Us)
    (F : C(↥(Um ∪ Us),M)) (d : C(Plane,M))
    (_hzero : ∀ z : Plane, ∀ hz : (z,0) ∈ Um ∪ Us, F ⟨(z,0),hz⟩ = d z)
    (_hpre : ∀ p : ↥(Um ∪ Us), F p ∈ S ↔ p.val ∈ stationaryModel)
    (_hclean : ∀ z : Plane, ‖z‖ < 1 → 0 < z.im → d z ∉ S)
    (Jb : Set ℝ) (_hJb : IsOpen Jb) (_hIJb : Icc (-1 : ℝ) 1 ⊆ Jb)
    (_hmoving : ∀ t u : ℝ, t ∈ Jb → ∀ hp : ((t : Plane),(u : Plane)) ∈ Um,
      (⟨t,u⟩ : Plane) ∈ b.target →
      F ⟨((t : Plane),(u : Plane)),Or.inl hp⟩ = g (b.symm (⟨t,u⟩ : Plane)))
    (P : Set X) (_hP : IsOpen P)
    (_hPaxis : ∀ t ∈ Icc (-1 : ℝ) 1, b.symm (t : Plane) ∈ P),
    ∃ D : BoundaryData S g,
      (∀ z : Base D.η, D.disk z = d z.val) ∧
      (∀ y, D.patch y = b.symm (⟨y.val 0,y.val 2⟩ : Plane)) ∧
      range D.patch ⊆ b.source ∧
      range D.patch ⊆ P ∧
      ∃ C : Set X, IsCompact C ∧ C ⊆ range D.patch ∧ ∃ G : C(ℝ × X,M),
        (∀ t x, t ≤ 0 → G (t,x) = g x) ∧
        (∀ t x, x ∉ C → G (t,x) = g x) ∧
        (∀ t x, 1 ≤ t → G (t,x) = G (1,x)) ∧
        ∀ x, G (1,x) ∈ S ↔ x ∉ range D.patch ∧ g x ∈ S :=
  nativeBoundarySourceControlTarget_holds

end Poincare4D.ActualNativeBoundarySourceControl

#print axioms Poincare4D.ActualNativeBoundarySourceControl.actual_native_boundary_source_control
