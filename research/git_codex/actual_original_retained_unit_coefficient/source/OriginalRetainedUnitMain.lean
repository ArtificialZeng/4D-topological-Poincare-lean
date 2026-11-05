import OriginalRetainedUnitCore
import OriginalRetainedUnitLiteral

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalRetainedUnitCoefficient
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualFixedSheetTransverseStep (SphereModel NativeMixedSurjectiveOn)
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalC3TransverseAssembly ActualThirdCoreTrack
open ActualOriginalImmersionCapPair ActualPhaseLiftCompression
open ActualTruncatedThirdCoreIncidence (betaPt)
open ActualIncomingJointCollar ActualRoundedCompressionProfiles
open ActualOriginalUnitPlaneNative ActualNativeSpherePlaneCoefficientUnit
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualCompressionCapSign (positiveFrame)


theorem actual_original_retained_unit_mixed : originalRetainedUnitMixedTarget :=
  originalRetainedUnitMixedTarget_holds

theorem actual_original_retained_unit_coefficient : originalRetainedUnitCoefficientTarget :=
  originalRetainedUnitCoefficientTarget_holds

theorem actual_original_retained_unit_mixed_literal :
∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
  letI := lChartedSpace (ieFamily T (T.children 1 w).1);
  letI := lIsManifold (ieFamily T (T.children 1 w).1);
  ∀ (F g : ℂ → ieSet T (T.children 1 w).1)
    (_hWitness : OriginalImmersionWitness T hT w F g)
    (_hUnit : OriginalUnitPlaneData T hT w g),
    ∀ (S : CellBoundary 3 → ieSet T (T.children 1 w).1)
      (θ : ℝ → ℝ) (a : ℝ) (p : CellBoundary 3)
      (_hS : MDifferentiableAt SphereModel JFour S p)
      (_hRank : Injective (mfderiv SphereModel JFour S p))
      (_hMid : ∀ q : CellBoundary 3, |CompressionSphere.sh q|≤a →
        S q=ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
          ((CompressionSphere.cylDir q:ℂ),
            (betaPt (T.sign 1 (T.children 1 w).1 (T.children 1 w).2):ℂ)*
              phase (θ (CompressionSphere.sh q))))
      (_hp : |CompressionSphere.sh p|<a)
      (_hHit : S p=g (originalDiskGluing T w (originalHit T w):ℂ)),
      NativeMixedSurjectiveOn g S {((originalDiskGluing T w (originalHit T w):ℂ),p)} :=
  originalRetainedUnitMixed_contract_iff.mp actual_original_retained_unit_mixed

theorem actual_original_retained_unit_coefficient_literal :
∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
  letI := lChartedSpace (ieFamily T (T.children 1 w).1);
  letI := lIsManifold (ieFamily T (T.children 1 w).1);
  ∀ (F g : ℂ → ieSet T (T.children 1 w).1)
    (_hWitness : OriginalImmersionWitness T hT w F g)
    (_hUnit : OriginalUnitPlaneData T hT w g),
    ∀ oX : DifferentialGeometry.ManifoldOrientation JFour (ieSet T (T.children 1 w).1) 4,
    ∀ (S : CellBoundary 3 → ieSet T (T.children 1 w).1)
      (θ : ℝ → ℝ) (a : ℝ) (p : CellBoundary 3)
      (_hS : MDifferentiableAt SphereModel JFour S p)
      (_hRank : Injective (mfderiv SphereModel JFour S p))
      (_hMid : ∀ q : CellBoundary 3, |CompressionSphere.sh q|≤a →
        S q=ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
          ((CompressionSphere.cylDir q:ℂ),
            (betaPt (T.sign 1 (T.children 1 w).1 (T.children 1 w).2):ℂ)*
              phase (θ (CompressionSphere.sh q))))
      (_hp : |CompressionSphere.sh p|<a)
      (_hHit : S p=g (originalDiskGluing T w (originalHit T w):ℂ)),
      ∀ u v : E2, positiveFrame p u v →
        orientedSpherePlaneCoefficient oX S g p
          (originalDiskGluing T w (originalHit T w):ℂ) _hHit u v=1 ∨
        orientedSpherePlaneCoefficient oX S g p
          (originalDiskGluing T w (originalHit T w):ℂ) _hHit u v=-1 :=
  originalRetainedUnitCoefficient_contract_iff.mp actual_original_retained_unit_coefficient

end Poincare4D.ActualOriginalRetainedUnitCoefficient
#print axioms Poincare4D.ActualOriginalRetainedUnitCoefficient.actual_original_retained_unit_mixed
#print axioms Poincare4D.ActualOriginalRetainedUnitCoefficient.actual_original_retained_unit_coefficient
#print axioms Poincare4D.ActualOriginalRetainedUnitCoefficient.actual_original_retained_unit_mixed_literal
#print axioms Poincare4D.ActualOriginalRetainedUnitCoefficient.actual_original_retained_unit_coefficient_literal
