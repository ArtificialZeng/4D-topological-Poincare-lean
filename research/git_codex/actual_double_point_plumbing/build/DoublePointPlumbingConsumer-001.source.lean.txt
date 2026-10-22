import DoublePointPlumbing

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualDoublePointPlumbing
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs

/-- The full original raw statement, expanded literally from the frozen target. -/
theorem exact_original_raw_consumer :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f g : ℂ → X) (_hf : ContMDiff IPlane JFour ∞ f)
    (_hg : ContMDiff IPlane JFour ∞ g) (x y : ℂ) (q : X)
    (hx : f x = q) (hy : g y = q) (_hint : JFour.IsInteriorPoint q)
    (_htrans : Surjective (nativeDifference f g x y q hx hy)),
    Nonempty (LocalPlumbing f g x y q) :=
  actualDoublePointPlumbingTarget_holds

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Literal selected self-pair of the SAME original actual immersion. This local
result does not exclude other source sheets or assert a global handle identification. -/
theorem plumbing_of_actual_self_pair (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (hint : ∀ z∈S, JFour.IsInteriorPoint (d z))
    (ht : NativeSelfTransverse d S) (p : Ambient) (hp : p∈selfPairs d S) :
    Nonempty (LocalPlumbing d d p.1 p.2 (d p.1)) := by
  obtain ⟨C⟩ := normal_form_of_actual_self_pair d hd S hint ht p hp
  exact localPlumbing_from_normalForm hd hd C

end Poincare4D.ActualDoublePointPlumbing
