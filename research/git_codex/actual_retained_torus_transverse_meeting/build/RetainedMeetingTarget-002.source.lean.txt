import RetainedMain
import RetainedPhase

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRetainedTorusMeeting
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualRoundedRetainedTorus
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- The SAME original marked torus, with its two actual circle parameters. -/
def originalTorusMap (T:LevelTree) (hT:CoreCassonTarget.NoTerminalVertices T)
    (v:Vertex T 1) (j:Fin (T.kinkCount 1 v)) : Circle × Circle → ieSet T v := by
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  exact fun q=>(ieMarkedChart T v hT j).toPartialEquiv ((q.1:ℂ),(q.2:ℂ))

/-- Transfer a supplied actual original torus/surface transverse meeting to the
SAME rounded sphere. Uniqueness is restricted to the central cylinder; caps are
not asserted to avoid this or any other point. No successful source coordinate
or native derivative isomorphism is an original premise. -/
def originalRetainedTorusMeetingTarget : Prop :=
  ∀ (T:LevelTree) (hT:CoreCassonTarget.NoTerminalVertices T) (v:Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j:Fin (T.kinkCount 1 v)) (β:Circle) (δ:ℝ),0<δ → δ<Real.pi →
      ∃ (d:ℂ→ieSet T v) (ε a b:ℝ) (θ ell:ℝ→ℝ),
        0<ε ∧ 0<a ∧ a<b ∧ b<1/2 ∧
        ContMDiff sphereModel JFour ∞ (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) ∧
        (∀ p:CellBoundary 3,Injective (mfderiv sphereModel JFour
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p)) ∧
        (∀ (u:Circle) (t:ℝ),2*δ<t → t<2*Real.pi-2*δ →
          ∃ p:CellBoundary 3,|CompressionSphere.sh p|<a ∧
            CompressionSphere.cylDir p=u ∧ θ (CompressionSphere.sh p)=t ∧
            roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p=
              originalTorusMap T hT v j (u,β*Circle.exp t) ∧
            (∀ q:CellBoundary 3,|CompressionSphere.sh q|<a →
              CompressionSphere.cylDir q=u → θ (CompressionSphere.sh q)=t → q=p) ∧
            (∀ (Y:Type) [TopologicalSpace Y] [ChartedSpace E2 Y]
              (f:Y→ieSet T v) (s:Y), ContMDiff sphereModel JFour ∞ f →
              originalTorusMap T hT v j (u,β*Circle.exp t)=f s →
              IsCompl (LinearMap.range (mfderiv (circleModel.prod circleModel) JFour
                (originalTorusMap T hT v j) (u,β*Circle.exp t)).toLinearMap)
                (LinearMap.range (mfderiv sphereModel JFour f s).toLinearMap) →
              roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p=f s ∧
              IsCompl (LinearMap.range (mfderiv sphereModel JFour
                (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p).toLinearMap)
                (LinearMap.range (mfderiv sphereModel JFour f s).toLinearMap)))
end Poincare4D.ActualRetainedTorusMeeting
