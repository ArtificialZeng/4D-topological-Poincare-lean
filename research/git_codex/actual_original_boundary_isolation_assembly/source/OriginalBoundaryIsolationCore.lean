import OriginalBoundaryIsolationTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalBoundaryIsolationAssembly
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalSameCapBoundaryFrame
open ActualOriginalBoundarySelfCleaning ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation

/-- Preserve the old left fact AND make its proof available while mapping
the right tail. Ordinary And.imp_right does not retain that proof in context. -/
theorem andMapKeepingLeft {P Q R : Prop} (f : P → Q → R) : P ∧ Q → P ∧ R :=
  fun h => ⟨h.1,f h.1 h.2⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Exact standard helper. The actual cut r is inferred from the expected
refinement target; its old r<R proof supplies the SAME opposing-source subset. -/
theorem refinementAtCut (hRefine : markedBoundaryRefinementTarget)
    (cap g : ℂ → X) (R : ℝ)
    (hcap : ContinuousOn cap disk) (hg : Continuous g)
    (a : ℝ) (ha : 0<a) (hclean : BoundarySelfClean cap)
    (havoid : ∀ z : ℂ, |‖z‖-1|<a → ∀ y : closedBall (0:ℂ) R, cap z≠g (y:ℂ))
    {r : ℝ} (hr : r<R)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ)
    (S : MarkedBoundarySolidTorus cap c β a) :
    Nonempty (MarkedBoundaryRefinement cap g (closedBall (0:ℂ) r) c β a S) := by
  have hsub : closedBall (0:ℂ) r ⊆ closedBall (0:ℂ) R :=
    closedBall_subset_closedBall hr.le
  have hcircle : Disjoint (cap '' sphere (0:ℂ) 1) (g '' closedBall (0:ℂ) r) := by
    apply Set.disjoint_left.mpr
    rintro q ⟨z,hz,rfl⟩ ⟨y,hy,heq⟩
    have hn : ‖z‖=1 := by simpa only [mem_sphere,dist_zero_right] using hz
    have hnear : |‖z‖-1|<a := by simpa only [hn,sub_self,abs_zero] using ha
    exact (havoid z hnear ⟨y,hsub hy⟩) heq.symm
  exact hRefine X cap g (closedBall (0:ℂ) r) hcap hg.continuousOn
    (isCompact_closedBall (0:ℂ) r) hclean hcircle c β a S

end Poincare4D.ActualOriginalBoundaryIsolationAssembly
#print axioms Poincare4D.ActualOriginalBoundaryIsolationAssembly.andMapKeepingLeft
#print axioms Poincare4D.ActualOriginalBoundaryIsolationAssembly.refinementAtCut
