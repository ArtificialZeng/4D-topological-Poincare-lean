import SourceImageRealizationTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSourceGraph
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalJointResidual ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalOpenWindows ActualOriginalTubeWindows ActualOriginalOpenNeighborhood ActualOriginalPatchGluing

lemma sourceAt_eval {Y : Type} (f h : ℂ → Y) (S C : Set ℂ) (t : Bool) (z : ℂ)
    (hz : z∈(if t then S else C)) :
    sourceEval f h (sourceAt S C t z hz)=(if t then f z else h z) := by
  cases t <;> rfl

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}

omit [T2Space X] in
/-- Genuine continuity of the ORIGINAL d on its WHOLE source, supplied by
SAME H's smoothness and actual zero identity. No new original success input. -/
lemma family_zero_continuousOn {d : ℂ → X} (F : FullDiskNormalFamily d S) : ContinuousOn d S := by
  have hComp : ContinuousOn (fun z : ℂ => F.H (z,(0:ℂ))) F.base :=
    F.smooth_on.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hz => ⟨hz,mem_ball_self F.radius_pos⟩)
  have hd : ContinuousOn d F.base := hComp.congr (fun z hz => (F.zero z hz).symm)
  exact hd.mono F.source_contains

lemma original_source_foot_mem (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i) :
    ∀ i (z : ℂ),z∈ball (branchBundle D i (B i)).center (branchBundle D i (B i)).P.plumbing.radius →
      z∈(if branchIsCap i then S else C) := by
  rintro ⟨(p|q|q),b⟩ z hz <;> cases b
  · exact interior_subset (J.cap_feet_interior (Sum.inl p) (ball_subset_closedBall hz))
  · exact interior_subset (J.opposing_feet_interior (Sum.inl p) (ball_subset_closedBall hz))
  · exact interior_subset (J.cap_feet_interior (Sum.inr q) (Or.inl (ball_subset_closedBall hz)))
  · exact interior_subset (J.cap_feet_interior (Sum.inr q) (Or.inr (ball_subset_closedBall hz)))
  · exact interior_subset (J.opposing_feet_interior (Sum.inr q) (Or.inl (ball_subset_closedBall hz)))
  · exact interior_subset (J.opposing_feet_interior (Sum.inr q) (Or.inr (ball_subset_closedBall hz)))

lemma sourceAt_branch_eval (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (i : BranchIndex cap g S C) (z : ℂ) (hz : z∈(if branchIsCap i then S else C)) :
    sourceEval cap g (sourceAt S C (branchIsCap i) z hz)=(branchBundle D i (B i)).d z := by
  rcases i with ⟨(p|q|q),b⟩ <;> cases b <;> rfl

end Poincare4D.ActualOriginalSourceGraph
#print axioms Poincare4D.ActualOriginalSourceGraph.family_zero_continuousOn
