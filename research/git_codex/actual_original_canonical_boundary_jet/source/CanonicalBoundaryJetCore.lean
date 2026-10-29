import CanonicalBoundaryJetTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalCanonicalBoundaryJet
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom

/-- Differentiate the actual equal full vertical lines, on genuine physical rooms. -/
theorem canonicalBoundaryJetTarget_holds : canonicalBoundaryJetTarget := by
  intro X _ _ _ _ cap P G G' c β M hsource hfront u
  obtain ⟨R⟩ := markedComparisonRoomTarget_holds X cap P G c β M hsource
  obtain ⟨R'⟩ := markedComparisonRoomTarget_holds X cap P G' c β M hsource
  have hR : ((u:ℂ),0)∈R.room := R.whole_circle_room u (mem_ball_self R.collarRadius_pos)
  have hR' : ((u:ℂ),0)∈R'.room := R'.whole_circle_room u (mem_ball_self R'.collarRadius_pos)
  have hd := (R.room_smooth.contDiffAt (R.room_open.mem_nhds hR)).differentiableAt (by simp)
  have hd' := (R'.room_smooth.contDiffAt (R'.room_open.mem_nhds hR')).differentiableAt (by simp)
  have hLine : HasFDerivAt (fun w : ℂ => ((u:ℂ),w))
      (ContinuousLinearMap.inr ℝ ℂ ℂ) 0 := by
    convert! (hasFDerivAt_const (u:ℂ) (0:ℂ)).prodMk (hasFDerivAt_id (0:ℂ)) using 1
  have hu : (u:ℂ)∈frontier disk := by
    simp [disk,frontier_closedBall]
  have heq : (fun w : ℂ => c.symm.toPartialEquiv (G'.H ((u:ℂ),w))) =
      (fun w : ℂ => c.symm.toPartialEquiv (G.H ((u:ℂ),w))) := by
    funext w
    exact congrArg c.symm.toPartialEquiv (hfront (u:ℂ) hu w)
  have hOld := (hd.hasFDerivAt.comp (0:ℂ) hLine).fderiv
  have hNew := (hd'.hasFDerivAt.comp (0:ℂ) hLine).fderiv
  exact hNew.symm.trans ((congrArg (fun F : ℂ → ℂ × ℂ => fderiv ℝ F 0) heq).trans hOld)

/-- The entire old-map vertical derivative yields the SAME produced normal block. -/
theorem canonicalBoundaryOperatorTarget_holds : canonicalBoundaryOperatorTarget := by
  intro X _ _ _ _ cap P G G' c β M hsource hfront D u w
  have h := congrArg (fun A : ℂ →L[ℝ] ℂ × ℂ => (A w).2)
    (canonicalBoundaryJetTarget_holds X cap P G G' c β M hsource hfront u)
  exact (D.actual_operator u w).trans h

end Poincare4D.ActualOriginalCanonicalBoundaryJet
#print axioms Poincare4D.ActualOriginalCanonicalBoundaryJet.canonicalBoundaryJetTarget_holds
#print axioms Poincare4D.ActualOriginalCanonicalBoundaryJet.canonicalBoundaryOperatorTarget_holds
