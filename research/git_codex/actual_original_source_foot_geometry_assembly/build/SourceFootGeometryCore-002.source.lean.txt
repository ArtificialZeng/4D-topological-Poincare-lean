import ActualFiniteSourceFootTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteSourceFootNormalization
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualPlumbingCutPresentation

/-- WHOLE target closed port disks lie strictly inside the literal outer disk,
including the empty-label case without any n-positive hypothesis. -/
theorem targetClosedFoot_inside (n : ℕ) (l : FiniteKinkPorts.Label n) :
    closedBall (FiniteKinkPorts.center l) GlobalSelfPlumbing.portRadius ⊆
      ball (0:ℂ) (FiniteKinkPorts.outerRadius n) := by
  intro z hz
  have hd := mem_closedBall.mp hz
  have ht := dist_triangle z (FiniteKinkPorts.center l) 0
  rw [dist_zero_right,dist_zero_right] at ht
  have hc := FiniteKinkPorts.norm_center_le l
  rw [mem_ball,dist_zero_right]
  norm_num [GlobalSelfPlumbing.portRadius,FiniteKinkPorts.outerRadius] at hd ⊢
  linarith

/-- Actual separated finite port centers imply disjoint WHOLE closed disks. -/
theorem targetClosedFeet_disjoint (n : ℕ) :
    Pairwise (fun l k : FiniteKinkPorts.Label n =>
      Disjoint (closedBall (FiniteKinkPorts.center l) GlobalSelfPlumbing.portRadius)
        (closedBall (FiniteKinkPorts.center k) GlobalSelfPlumbing.portRadius)) := by
  intro l k hlk
  apply Set.disjoint_left.mpr
  intro z hz hk
  have hl : dist (FiniteKinkPorts.center l) z ≤ GlobalSelfPlumbing.portRadius := by
    simpa only [dist_comm] using mem_closedBall.mp hz
  have hr := mem_closedBall.mp hk
  have ht := dist_triangle (FiniteKinkPorts.center l) z (FiniteKinkPorts.center k)
  have hs := FiniteKinkPorts.center_separation l k hlk
  norm_num [GlobalSelfPlumbing.portRadius] at hl hr
  linarith

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {P : IsolatedDoublePointPacket cap disk}

/-- The actual G source-interiority field supplies strict inclusion of every
labelled WHOLE source closed foot, not just its center or boundary. -/
theorem actualClosedFoot_inside (G : CompatiblePlumbingData cap disk P)
    {a : ℝ} (ha : CutRadius G a) (l : Label P) :
    closedBall (center l) a ⊆ ball (0:ℂ) 1 := by
  intro z hz
  have hi := source_interior_radius G ha l (mem_closedBall.mp hz)
  simpa only [disk,interior_closedBall'] using hi

theorem actualClosedFeet_disjoint (G : CompatiblePlumbingData cap disk P)
    {a : ℝ} (ha : CutRadius G a) :
    Pairwise (fun l k : Label P => Disjoint (closedBall (center l) a) (closedBall (center k) a)) := by
  intro l k hlk
  apply Set.disjoint_left.mpr
  intro z hz hk
  exact Set.disjoint_left.mp (actual_source_disjoint G hlk)
    ((closedBall_subset_closedBall ha.lt_delta.le) hz)
    ((closedBall_subset_closedBall ha.lt_delta.le) hk)

end Poincare4D.ActualOriginalFiniteSourceFootNormalization
#print axioms Poincare4D.ActualOriginalFiniteSourceFootNormalization.targetClosedFoot_inside
#print axioms Poincare4D.ActualOriginalFiniteSourceFootNormalization.targetClosedFeet_disjoint
#print axioms Poincare4D.ActualOriginalFiniteSourceFootNormalization.actualClosedFoot_inside
#print axioms Poincare4D.ActualOriginalFiniteSourceFootNormalization.actualClosedFeet_disjoint
