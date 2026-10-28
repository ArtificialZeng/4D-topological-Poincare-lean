import JointResidualTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalJointResidual
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion
open ActualOriginalFiniteMixedPlumbing ActualOriginalFiniteSelfPlumbing
open ActualOriginalCutOpposingSelfPlumbing ActualOriginalJointPlumbing
open ActualImmersionSelfPairs

/-- Actual complete double-image preimages, not merely local immersion rank,
show that deleting BOTH marked source centers removes every self incidence. -/
theorem atlas_residual_injective {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] {f : ℂ → X} {S : Set ℂ} {M : Set X}
    (A : FiniteSelfAvoidingAtlas f S M) (U : Set ℂ)
    (hPoints : ∀ q, A.leftPoint q∈U ∧ A.rightPoint q∈U) : InjOn f (S\U) := by
  intro x hx y hy heq
  by_contra hne
  have hq : f x∈doublePointImages f S :=
    ⟨x,⟨(x,y),⟨hx.1,hy.1,hne,heq⟩,rfl⟩,rfl⟩
  let q : SelfCenters f S := ⟨f x,hq⟩
  apply hx.2
  rcases A.all_preimages q x hx.1 rfl with hl|hr
  · rw [hl]
    exact (hPoints q).1
  · rw [hr]
    exact (hPoints q).2

/-- ALL original self/mixed incidences have actual labels and positive-radius
open feet. The SAME residual maps are injective and their images disjoint. -/
theorem residualInjectiveDisjointTarget_holds : residualInjectiveDisjointTarget := by
  intro X _ _ _ _ cap g S C J
  have hCap : InjOn cap (capResidual J) := atlas_residual_injective J.capSelf (capOpenFeet J) (by
    intro q
    constructor
    · exact mem_iUnion.mpr ⟨Sum.inr q,Or.inl (mem_ball_self
        (J.capSelf.localData q).localData.plumbing.radius_pos)⟩
    · exact mem_iUnion.mpr ⟨Sum.inr q,Or.inr (mem_ball_self
        (J.capSelf.localData q).localData.plumbing.radius_pos)⟩)
  have hG : InjOn g (opposingResidual J) :=
    atlas_residual_injective J.opposingSelf (opposingOpenFeet J) (by
      intro q
      constructor
      · exact mem_iUnion.mpr ⟨Sum.inr q,Or.inl (mem_ball_self
          (J.opposingSelf.localData q).localData.plumbing.radius_pos)⟩
      · exact mem_iUnion.mpr ⟨Sum.inr q,Or.inr (mem_ball_self
          (J.opposingSelf.localData q).localData.plumbing.radius_pos)⟩)
  refine ⟨hCap,hG,Set.disjoint_left.mpr ?_⟩
  rintro z ⟨x,hx,rfl⟩ ⟨y,hy,heq⟩
  let p : MixedPairs cap g S C := ⟨(x,y),hx.1,hy.1,heq.symm⟩
  exact hx.2 (mem_iUnion.mpr ⟨Sum.inl p,mem_ball_self (J.mixed.localData p).plumbing.radius_pos⟩)

end Poincare4D.ActualOriginalJointResidual
#print axioms Poincare4D.ActualOriginalJointResidual.residualInjectiveDisjointTarget_holds
