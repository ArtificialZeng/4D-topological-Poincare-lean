import RetainedFamilyTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualTwistInsertionDispatch
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open NormalTubeParallelTransversality WholeWhitneyCollar
open CleanSphereArcs ActualWhitneyCircle SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries SignedWhitneyFillings

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual selected extension at the interior midpoint, using whole-sheet
avoidance retained by the sphere-arc producer. -/
theorem smooth_pair_midpoint_not_in_other
    (c : SmoothCleanArcPair JFour X) (f g : C(CleanSphereArcs.SphereTwo,X))
    (x y : X) (hc : SphereSheetArcConclusion f g x y c.pair)
    {s : ℝ} (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q) (b : NormalBall s)
    (hg : ∀ u, g u=normalSlice Q S b (cellBoundary3Sphere.symm u)) :
    c.leftExtension (1/2) ∉ range (normalSlice Q S b) := by
  let t : unitInterval := ⟨1/2, by norm_num⟩
  have ht0 : t≠0 := by
    intro h
    have := congrArg (fun q : unitInterval => (q : ℝ)) h
    norm_num [t] at this
  have ht1 : t≠1 := by
    intro h
    have := congrArg (fun q : unitInterval => (q : ℝ)) h
    norm_num [t] at this
  rcases hc with ⟨_,_,_,_,hleft,_,havoid,_⟩
  rintro ⟨q,hq⟩
  apply havoid t ht0 ht1
  refine ⟨hleft t, cellBoundary3Sphere q, ?_⟩
  rw [hg, cellBoundary3Sphere.symm_apply_apply]
  exact hq.trans (c.left_agrees t).symm

 theorem retainedSphereMidpointTarget_holds : retainedSphereMidpointTarget := by
  intro X _ _ _ _ r s O T Q S a b A f g x y hA hg
  exact smooth_pair_midpoint_not_in_other A.arcs f g x y hA Q S b hg

 theorem retainedSignedMidpointTarget_holds : retainedSignedMidpointTarget := by
  intro X _ _ _ _ r s O T Q S a b A f g mate sign P D hG p hleft _hright hg
  rw [hleft]
  exact smooth_pair_midpoint_not_in_other (P p).smooth f g p.val.val (mate p.val).val
    (hG p).1 Q S b hg

end Poincare4D.ActualTwistInsertionDispatch
