import WholeMatchedCollar

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMatchedWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- The frozen raw original-network filling target. The collar is ACTUALLY
produced here; C4's already-proved continuous insertion is then invoked. -/
theorem actualMatchedFillingTarget_holds : actualMatchedFillingTarget O T Q S a b := by
  intro Idx Jdx f g e d L R hf hg hfactual hgactual i j A hL hR D hD
  obtain ⟨C⟩ := actualMatchedCollarTarget_holds O T Q S a b L R hf hg hfactual hgactual i j A hL hR
  obtain ⟨E,hE,F,hFL,hFR,N,hNo,hfront,hsub,hagree⟩ :=
    CollarFillingInsertion.wholeCollarInsertionTarget_holds X r s O T Q S a b A C D hD
  exact ⟨C,E,hE,F,hFL,hFR,N,hNo,hfront,hsub,hagree⟩

end Poincare4D.ActualMatchedWhitneyCollar
