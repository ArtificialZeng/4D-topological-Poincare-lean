import RetainedMain
import RetainedPhase

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRoundedRetainedTorus
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
theorem original_retained_torus_literal_raw_consumer :
  ∀ (T:LevelTree) (hT:CoreCassonTarget.NoTerminalVertices T) (v:Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j:Fin (T.kinkCount 1 v)) (β:Circle) (δ:ℝ),0<δ → δ<Real.pi →
      ∃ (d:ℂ→ieSet T v) (ε a b:ℝ) (θ ell:ℝ→ℝ),
        0<ε ∧ 0<a ∧ a<b ∧ b<1/2 ∧ ContDiff ℝ ∞ θ ∧
        (∀ h,|h|<b → 0<deriv θ h) ∧
        (∀ h,|h|<b → IsLocalDiffeomorphAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ θ h) ∧
        ContMDiff sphereModel JFour ∞ (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) ∧
        (∀ p:CellBoundary 3,Injective (mfderiv sphereModel JFour
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p)) ∧
        (∀ (u:Circle) (t:ℝ),2*δ<t → t<2*Real.pi-2*δ →
          ∃! p:CellBoundary 3,|CompressionSphere.sh p|<a ∧
            CompressionSphere.cylDir p=u ∧ θ (CompressionSphere.sh p)=t ∧
            roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p=
              (ieMarkedChart T v hT j).toPartialEquiv ((u:ℂ),(β:ℂ)*phase t)) := by
  exact originalRetainedTorusTarget_holds


theorem original_parametrized_patch_literal_raw_consumer :
  ∀ (T:LevelTree) (hT:CoreCassonTarget.NoTerminalVertices T) (v:Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j:Fin (T.kinkCount 1 v)) (β:Circle) (δ:ℝ),0<δ → δ<Real.pi →
      ∃ (d:ℂ→ieSet T v) (ε a b:ℝ) (θ ell:ℝ→ℝ),
        0<ε ∧ 0<a ∧ a<b ∧ b<1/2 ∧
        ContMDiff sphereModel JFour ∞ (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) ∧
        (∀ p:CellBoundary 3,Injective (mfderiv sphereModel JFour
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p)) ∧
        (∀ h,|h|<b → IsLocalDiffeomorphAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ θ h) ∧
        (∀ (hlt:a<1),
          ContMDiff (circleModel.prod 𝓘(ℝ,ℝ)) sphereModel ∞ (cylinderPoint a hlt) ∧
          Topology.IsEmbedding (cylinderPoint a hlt) ∧
          (∀ q,IsLocalDiffeomorphAt (circleModel.prod 𝓘(ℝ,ℝ)) sphereModel ∞ (cylinderPoint a hlt) q) ∧
          (∀ q:Circle × heightWindow a,
            roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell (cylinderPoint a hlt q)=
              (ieMarkedChart T v hT j).toPartialEquiv ((q.1:ℂ),(β:ℂ)*phase (θ q.2.val)))) := by
  exact originalParametrizedPatchTarget_holds


theorem native_circle_clock_literal_raw_consumer :
  ∀ (β:Circle) (θ:ℝ→ℝ), ContDiff ℝ ∞ θ →
    ContMDiff 𝓘(ℝ,ℝ) circleModel ∞ (circleClock β θ) ∧
    ∀ h:ℝ, deriv θ h ≠ 0 →
      Function.Injective (mfderiv 𝓘(ℝ,ℝ) circleModel (circleClock β θ) h) ∧
      IsLocalDiffeomorphAt 𝓘(ℝ,ℝ) circleModel ∞ (circleClock β θ) h := by
  exact nativeCircleClockTarget_holds

end Poincare4D.ActualRoundedRetainedTorus
#print axioms Poincare4D.ActualRoundedRetainedTorus.original_retained_torus_literal_raw_consumer
#print axioms Poincare4D.ActualRoundedRetainedTorus.original_parametrized_patch_literal_raw_consumer
#print axioms Poincare4D.ActualRoundedRetainedTorus.native_circle_clock_literal_raw_consumer
