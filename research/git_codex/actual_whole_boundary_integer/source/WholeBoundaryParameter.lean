import WholeBoundaryIntegerTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualWholeBoundaryInteger
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge
open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle

/-- The given original comparison hits every physical frontier point,
including the two vertices. No replacement source parameterization is chosen. -/
theorem circleFrontier_surjective (e : Lens ≃ₜ ClosedDisk)
    (he : BoundaryComparison e) : Surjective (circleFrontier e he) := by
  intro p
  have hp := (CollarFillingInsertion.lens_frontier_iff
    ⟨p.val,frontier_mem_lens p⟩).mp p.property
  rcases hp with hlo | hup
  · obtain ⟨u,hu,_,_⟩ := he.1 (frontierTime p)
    refine ⟨u,?_⟩
    apply Subtype.ext
    change (e.symm ⟨u.val,sphere_subset_closedBall u.property⟩).val=p.val
    rw [←hu,e.symm_apply_apply]
    apply Prod.ext
    · rfl
    · exact hlo.symm
  · obtain ⟨u,hu,_,_⟩ := he.2 (frontierTime p)
    refine ⟨u,?_⟩
    apply Subtype.ext
    change (e.symm ⟨u.val,sphere_subset_closedBall u.property⟩).val=p.val
    rw [←hu,e.symm_apply_apply]
    apply Prod.ext
    · rfl
    · exact hup.symm

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
variable {W : OpenWholeCollar O T Q S a b E}
  {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}

/-- Exact equivalence for the same normal-section extension: equality on
the entire physical frontier is neither weakened nor replaced by loop homotopy. -/
theorem whole_frontier_extension_iff (B : ProtectedGenericDisk W.collar F N)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (theta : WholeBoundarySection B) :
    HasWholeFrontierExtension B theta ↔
      HasNonzeroExtension (prescribedActualBoundarySection B e he theta) := by
  constructor
  · rintro ⟨tau,hc,hn,hb⟩
    exact ⟨tau,hc,hn,fun u => hb (circleFrontier e he u)⟩
  · rintro ⟨tau,hc,hn,hb⟩
    refine ⟨tau,hc,hn,?_⟩
    intro p
    obtain ⟨u,rfl⟩ := circleFrontier_surjective e he p
    exact hb u

end Poincare4D.ActualWholeBoundaryInteger
#print axioms Poincare4D.ActualWholeBoundaryInteger.circleFrontier_surjective
#print axioms Poincare4D.ActualWholeBoundaryInteger.whole_frontier_extension_iff
