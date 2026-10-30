import OriginalBoundaryNonlinearConsumer

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteSourceFootNormalization
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame
open ActualPlumbingCutPresentation

/-- Whole closed Euclidean disks, with a consistent reversing exterior mark.
No successful motion, corridors, homeomorphism or parameter matching is assumed. -/
def finitePlanarClosedDiskTarget : Prop :=
  ∀ (ι : Type) [Fintype ι] (c t : ι → ℂ) (R Q a b : ℝ),
    0<R → 0<Q → 0<a → 0<b →
    (∀ i,closedBall (c i) a ⊆ ball (0:ℂ) R) →
    (∀ i,closedBall (t i) b ⊆ ball (0:ℂ) Q) →
    Pairwise (fun i j => Disjoint (closedBall (c i) a) (closedBall (c j) a)) →
    Pairwise (fun i j => Disjoint (closedBall (t i) b) (closedBall (t j) b)) →
    ∃ h : ℂ ≃ₜ ℂ,
      (∀ z, z∉ball (0:ℂ) R → h z=(Q/R) • star z) ∧
      ∀ i u, ‖u‖≤a → h (c i+u)=t i+(b/a) • star u

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual SAME G/CutRadius/labels: full closed-foot affine formula and literal
outside restriction. Conjugating boundary is consistent with conjugating feet. -/
structure ActualSourceFootNormalization (cap : ℂ → X)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (a : ℝ) (ha : CutRadius G a) (n : ℕ) (κ : P.representatives ≃ Fin n) where
  h : disk ≃ₜ closedBall (0:ℂ) (FiniteKinkPorts.outerRadius n)
  exterior : ∀ z : Circle, (h ⟨(z:ℂ),sphere_subset_closedBall z.property⟩).val=
    (FiniteKinkPorts.outerRadius n) • star (z:ℂ)
  closed_foot : ∀ (i : P.representatives) (side : Bool) (u : ℂ) (hu : ‖u‖≤a),
    (h ⟨center (i,side)+u,interior_subset (source_interior_radius G ha (i,side)
      (by simpa [dist_eq_norm] using hu))⟩).val=
    FiniteKinkPorts.center (κ i,side)+(GlobalSelfPlumbing.portRadius/a) • star u
  outside : OutsideBase G a ≃ₜ FiniteKinkPorts.Base n
  outside_eq : ∀ z, (outside z).val=(h z.val).val

def actualSourceFootNormalizationTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (P : IsolatedDoublePointPacket cap disk)
    (G : CompatiblePlumbingData cap disk P) (a : ℝ) (ha : CutRadius G a)
    (n : ℕ) (κ : P.representatives ≃ Fin n),
      Nonempty (ActualSourceFootNormalization cap P G a ha n κ)

end Poincare4D.ActualOriginalFiniteSourceFootNormalization
#print axioms Poincare4D.ActualOriginalFiniteSourceFootNormalization.finitePlanarClosedDiskTarget
#print axioms Poincare4D.ActualOriginalFiniteSourceFootNormalization.actualSourceFootNormalizationTarget
