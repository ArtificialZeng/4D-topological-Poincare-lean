import ResidualInjectivityCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalJointResidual
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion
open ActualOriginalFiniteMixedPlumbing ActualOriginalFiniteSelfPlumbing
open ActualOriginalJointPlumbing
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem cap_open_feet {cap g : ℂ → X} {S C : Set ℂ} (J : JointFinitePlumbing cap g S C) :
    IsOpen (capOpenFeet J) ∧ capOpenFeet J⊆interior S := by
  constructor
  · apply isOpen_iUnion
    rintro (p|q)
    · exact isOpen_ball
    · exact isOpen_ball.union isOpen_ball
  · intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    apply J.cap_feet_interior i
    rcases i with p|q
    · exact ball_subset_closedBall hi
    · exact (union_subset_union ball_subset_closedBall ball_subset_closedBall) hi

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem opposing_open_feet {cap g : ℂ → X} {S C : Set ℂ} (J : JointFinitePlumbing cap g S C) :
    IsOpen (opposingOpenFeet J) ∧ opposingOpenFeet J⊆interior C := by
  constructor
  · apply isOpen_iUnion
    rintro (p|q)
    · exact isOpen_ball
    · exact isOpen_ball.union isOpen_ball
  · intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    apply J.opposing_feet_interior i
    rcases i with p|q
    · exact ball_subset_closedBall hi
    · exact (union_subset_union ball_subset_closedBall ball_subset_closedBall) hi

/-- True compact source deletion and SAME-map closed embeddings. Source boundary
is retained because every actual removed open foot lies in the source interior. -/
theorem residualEmbeddedTarget_holds : residualEmbeddedTarget := by
  intro X _ _ _ _ cap g hcap hg S C hS hC J
  obtain ⟨hInjCap,hInjG,hDisj⟩ := residualInjectiveDisjointTarget_holds X cap g S C J
  have hc := cap_open_feet J
  have ho := opposing_open_feet J
  have hCR : IsCompact (capResidual J) := hS.diff hc.1
  have hOR : IsCompact (opposingResidual J) := hC.diff ho.1
  have : CompactSpace (capResidual J) := isCompact_iff_compactSpace.mp hCR
  have : CompactSpace (opposingResidual J) := isCompact_iff_compactSpace.mp hOR
  have hEmbCap : IsClosedEmbedding (fun z : capResidual J => cap z.val) :=
    (hcap.continuous.comp continuous_subtype_val).isClosedEmbedding (by
      intro x y heq
      exact Subtype.ext (hInjCap x.property y.property heq))
  have hEmbG : IsClosedEmbedding (fun z : opposingResidual J => g z.val) :=
    (hg.continuous.comp continuous_subtype_val).isClosedEmbedding (by
      intro x y heq
      exact Subtype.ext (hInjG x.property y.property heq))
  refine ⟨hCR,hOR,hEmbCap,hEmbG,hDisj,?_,?_⟩
  · intro z hz
    exact ⟨hz.1,fun hFoot => hz.2 (hc.2 hFoot)⟩
  · intro z hz
    exact ⟨hz.1,fun hFoot => hz.2 (ho.2 hFoot)⟩

end Poincare4D.ActualOriginalJointResidual
#print axioms Poincare4D.ActualOriginalJointResidual.residualEmbeddedTarget_holds
