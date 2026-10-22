import RetainedTorusTarget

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

/-- The entire actual OPEN-cylinder germ, in the same original sphere and ieSet.
Its exact function equation is suitable for native chain-rule consumers. No
transverse-intersection or successful reparametrization is an original input. -/
def originalParametrizedPatchTarget : Prop :=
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
              (ieMarkedChart T v hT j).toPartialEquiv ((q.1:ℂ),(β:ℂ)*phase (θ q.2.val))))
end Poincare4D.ActualRoundedRetainedTorus
