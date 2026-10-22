import OriginalProductBox
import OriginalSourceSide
import NativeSphereConsumer
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTwistRoom
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney SameRichCollarGenericDisk
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}

/-- Genuine proved components on ONE box. This deliberately does not assert NativeRoom. -/
theorem original_marked_components (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X)) (N : Set Plane)
    (B : ProtectedGenericDisk W.collar F N) :
    ∃ (R : SphereRoom γL) (d : ℝ), 0<d ∧ d≤R.delta ∧
      (∀ q∈box d, (q 0,q 1)∈R.chart.source ∧
        normalPoint a E.edges.F.P.normal q∈Metric.ball (0:E2) r) ∧
      (∀ t σ, |t-1/2|<d → |σ|<d →
        lowerRibbonSource (σ,t)∈interior B.K ∧
        lowerRibbonSource (σ,t)∈lowerRibbonSource '' edgeMiddleOpen E.edges.width E.edges.F.width ∧
        ∃ z : NormalBall r, z.val=a.val+σ • E.edges.F.P.normal t ∧
          B.beta (planeCoordinates.symm (lowerRibbonSource (σ,t)))=(T (z,γL t)).val) ∧
      (∀ t σ, |t-1/2|<d → 0≤σ → σ<d → lowerRibbonSource (σ,t)∈lens) ∧
      (∀ t σ, |t-1/2|<d → 0<σ → σ<d → lowerRibbonSource (σ,t)∈interior lens) ∧
      ∀ t, ∃ L : Plane ≃L[ℝ] E2, ∀ z : Plane, L z=z.1 • E.edges.F.P.normal t+
        z.2 • normalQuarterTurn (E.edges.F.P.normal t) := by
  obtain ⟨R,dp,hp,hprod⟩ := original_normal_product_box A γL γR E
  obtain ⟨db,hb,hbase⟩ := original_middle_baseline A E W F N B
  obtain ⟨ds,hs,hside,hint⟩ := actual_original_source_side
  let d := min dp (min db (min ds R.delta))
  have hd : 0<d := lt_min hp (lt_min hb (lt_min hs R.positive))
  have hdp : d≤dp := min_le_left _ _
  have hdb : d≤db := (min_le_right _ _).trans (min_le_left _ _)
  have hds : d≤ds := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdR : d≤R.delta := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨R,d,hd,hdR,?_,?_,?_,?_,?_⟩
  · intro q hq
    exact hprod q ⟨hq.1.trans_le hdp,hq.2.1.trans_le hdp,hq.2.2.1.trans_le hdp,hq.2.2.2.trans_le hdp⟩
  · intro t σ ht hσ
    exact hbase t σ (ht.trans_le hdb) (hσ.trans_le hdb)
  · intro t σ ht hσ hσ1
    exact hside t σ (ht.trans_le hds) hσ (hσ1.trans_le hds)
  · intro t σ ht hσ hσ1
    exact hint t σ (ht.trans_le hds) hσ (hσ1.trans_le hds)
  · intro t
    exact ⟨normalFrame (E.edges.F.P.normal t) (E.edges.F.P.normal_ne_zero t),
      normalFrame_apply _ _⟩
end Poincare4D.ActualNativeTwistRoom
