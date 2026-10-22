import SameRichCore

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval Classical
namespace Poincare4D.SameRichCollarGenericDisk
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge ActualImmersionSelfPairs
open ActualFiniteTripleExclusion OriginalRawGenericWhitneyFilling
open NormalTubeParallelTransversality ActualWhitneyCircle ActualOpenEdgeWhitney
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}

/-- The rich E/W is chosen ONCE from original A, then THIS W.collar is
inserted into original D. The fixed-C core never rechooses the collar. -/
theorem sameRichCollarGenericDiskTarget_holds : sameRichCollarGenericDiskTarget := by
  intro X _ _ _ _ r s O T Q S a b A D hD
  obtain ⟨γL,γR,E,W,hL,hR,hcont,hgeom⟩ :=
    ActualOpenEdgeWhitney.originalOpenEdgeGeometryTarget_holds O T Q S a b A
  obtain ⟨e,he,F,hFL,hFR,N,hNo,hNf,hNC,hagree⟩ :=
    CollarFillingInsertion.wholeCollarInsertionTarget_holds X r s O T Q S a b A W.collar D hD
  exact ⟨γL,γR,E,W,⟨hL,hR,hcont,hgeom⟩,e,he,F,hFL,hFR,N,hNo,hNf,hNC,hagree,
    fixed_collar_generic_core A W.collar F N hNo hNf hNC hagree⟩

end Poincare4D.SameRichCollarGenericDisk
