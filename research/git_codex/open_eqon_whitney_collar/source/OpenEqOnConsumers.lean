import OpenEqOnRestrictions
import OpenEqOnEdgeConsumer

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.OpenEqOnWhitneyCollar
open ActualMatchedWhitneyCollar
open SmoothSignedWhitneyBoundaries
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality ActualMorseSphereNormalFraming
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]

variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

theorem exact_raw_open_whole_consumer
    {Idx Jdx : Type} {f g : C(CleanSphereArcs.SphereTwo,X)}
    {e : Idx⊕Idx→X} {d : Jdx⊕Jdx→X}
    (L : LiftedSheetNetwork (J:=𝓡∂ 4) Idx f e)
    (R : LiftedSheetNetwork (J:=𝓡∂ 4) Jdx g d)
    (hf : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ f)
    (hg : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ g)
    (hfactual : ∀ u : CleanSphereArcs.SphereTwo,f u=normalSlice O T a (cellBoundary3Sphere.symm u))
    (hgactual : ∀ u : CleanSphereArcs.SphereTwo,g u=normalSlice Q S b (cellBoundary3Sphere.symm u))
    (i : Idx) (j : Jdx) (A : TubeArcData O T Q S a b)
    (hL : A.arcs.leftExtension=L.network.extension i)
    (hR : A.arcs.rightExtension=R.network.extension j) :
    ∃ (E : OpenTwoMatchedEdges O T Q S a b A
      (cellBoundary3Sphere.symm ∘ L.source i) (cellBoundary3Sphere.symm ∘ R.source j))
      (W : OpenWholeCollar O T Q S a b E),
      (∀ z∈lowerRibbonSource '' edgeZeroOpen E.edges.width E.edges.F.width,
        mfderiv planeModel (𝓡∂ 4) W.collar.map z=
        mfderiv planeModel (𝓡∂ 4) ((joinExtension E.edges.F.zeroLower (A.arcs.leftExtension 0)) ∘ lowerRibbonSource.symm) z) ∧
      (∀ z∈lowerRibbonSource '' edgeMiddleOpen E.edges.width E.edges.F.width,
        mfderiv planeModel (𝓡∂ 4) W.collar.map z=
        mfderiv planeModel (𝓡∂ 4) ((extendOpen (normalRibbonStrip E.edges.F.P.width) (fun z=>(E.edges.F.P.map z).val) (A.arcs.leftExtension 0)) ∘ lowerRibbonSource.symm) z) ∧
      (∀ z∈lowerRibbonSource '' edgeOneOpen E.edges.width E.edges.F.width,
        mfderiv planeModel (𝓡∂ 4) W.collar.map z=
        mfderiv planeModel (𝓡∂ 4) ((joinExtension E.edges.F.oneLower (A.arcs.leftExtension 0)) ∘ lowerRibbonSource.symm) z) ∧
      (∀ z∈upperRibbonSource '' edgeZeroOpen E.edges.width E.edges.F.width,
        mfderiv planeModel (𝓡∂ 4) W.collar.map z=
        mfderiv planeModel (𝓡∂ 4) ((joinExtension E.edges.F.zeroUpper (A.arcs.leftExtension 0)) ∘ upperRibbonSource.symm) z) ∧
      (∀ z∈upperRibbonSource '' edgeMiddleOpen E.edges.width E.edges.F.width,
        mfderiv planeModel (𝓡∂ 4) W.collar.map z=
        mfderiv planeModel (𝓡∂ 4) ((extendOpen (normalRibbonStrip E.edges.F.V.width) (fun z=>(E.edges.F.V.map z).val) (A.arcs.leftExtension 0)) ∘ upperRibbonSource.symm) z) ∧
      (∀ z∈upperRibbonSource '' edgeOneOpen E.edges.width E.edges.F.width,
        mfderiv planeModel (𝓡∂ 4) W.collar.map z=
        mfderiv planeModel (𝓡∂ 4) ((joinExtension E.edges.F.oneUpper (A.arcs.leftExtension 0)) ∘ upperRibbonSource.symm) z) := by
  obtain ⟨E,⟨W⟩⟩ := openWholeCollarTarget_holds O T Q S a b L R hf hg hfactual hgactual i j A hL hR
  exact ⟨E,W,(fun _ hz=>W.mfderiv_lower_zero hz),(fun _ hz=>W.mfderiv_lower_middle hz),
    (fun _ hz=>W.mfderiv_lower_one hz),(fun _ hz=>W.mfderiv_upper_zero hz),
    (fun _ hz=>W.mfderiv_upper_middle hz),(fun _ hz=>W.mfderiv_upper_one hz)⟩

/-- Raw old WholeCollar target is still consumed on the SAME A. -/
theorem original_collar_consumer : actualMatchedCollarTarget O T Q S a b := by
  intro Idx Jdx f g e d L R hf hg hfactual hgactual i j A hL hR
  obtain ⟨E,⟨W⟩⟩ := openWholeCollarTarget_holds O T Q S a b L R hf hg hfactual hgactual i j A hL hR
  exact ⟨W.collar⟩

end Poincare4D.OpenEqOnWhitneyCollar
