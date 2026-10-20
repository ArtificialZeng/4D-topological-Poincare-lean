import RetainedTubePieces

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff
namespace Poincare4D.ActualHalfhandleEndpointConnections
open ManifoldArcRealization RegularEmbeddedArcTube ActualRetainedTubePieces RegularArcSubtube

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [T2Space M]

/-- Every point of the SAME original closed parent core is either retained or
belongs to the core of one of its COMPLETE removed-excursion pieces. The
actual affine clock is inverted; no replacement curve or covering input is used. -/
theorem parent_core_covered {f : M → ℝ} {a : ℝ} {S V D : Set M} {p q : M}
    {T : RegularArcTube D p q} (C : RetainedTubePieces f a S V T)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    T.center t ∈ S ∪ ⋃ i : Fin C.count, (C.piece i).center '' Icc (0 : ℝ) 1 := by
  by_cases hS : T.center t ∈ S
  · exact Or.inl hS
  · right
    have ho : t ∈ ⋃ i : Fin C.count, Ioo (C.left i) (C.right i) := by
      rw [← C.exact_outside]
      exact ⟨ht, hS⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp ho
    have him : t ∈ excursionClock (C.left i) (C.right i) '' Ioo (0 : ℝ) 1 := by
      rw [excursionClock_image_Ioo (C.bounds i).2.1]
      exact hi
    obtain ⟨u, hu, heu⟩ := him
    apply mem_iUnion.mpr
    refine ⟨i, u, ⟨hu.1.le, hu.2.le⟩, ?_⟩
    change T.center (affineTime (C.left i) (C.right i) u) = T.center t
    exact congrArg T.center heu

end Poincare4D.ActualHalfhandleEndpointConnections
