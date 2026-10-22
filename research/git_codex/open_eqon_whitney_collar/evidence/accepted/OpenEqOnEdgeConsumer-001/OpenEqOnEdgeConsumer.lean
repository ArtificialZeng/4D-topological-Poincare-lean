import OpenEqOnGeometry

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

theorem exact_raw_open_edge_consumer {r : ℝ} {η δ : ℝ} (hη : 0<η) (hsmall : η≤1/12)
    (hδ : 0<δ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
    (a : NormalBall r) (γ : ℝ→CellBoundary 3) {u v : E2}
    (P : IntervalBridgeRibbon O T a γ u v) (hw : η≤P.width) (hδP : δ≤P.width)
    {K₀ K₁ : Plane→X} {params₀ params₁ : Plane→Plane} {f₀ f₁ : ℝ→E2} {ν₀ ν₁ : E2}
    (J₀ : ActualTubeJoin false η O T a γ P hw K₀ params₀ f₀ ν₀)
    (J₁ : ActualTubeJoin true η O T a γ P hw K₁ params₁ f₁ ν₁)
    (d : X)
    (hstrip : ∀ σ t,|σ|<δ → t∈Icc (η/32) (3*η/4) →
      (σ,t)∈regularJoinOpen J₀ d ∧ (σ,1-t)∈regularJoinOpen J₁ d) :
    ∃ E : CompleteEdgeRibbon η δ O T a γ K₀ K₁ params₀ params₁,
      EdgeOpenIdentities E (joinExtension J₀ d)
        (extendOpen (normalRibbonStrip P.width) (fun z=>(P.map z).val) d) (joinExtension J₁ d) ∧
      (∀ z∈edgeZeroOpen δ η,mfderiv planeModel (𝓡∂ 4) E.map z=
        mfderiv planeModel (𝓡∂ 4) (joinExtension J₀ d) z) ∧
      (∀ z∈edgeMiddleOpen δ η,mfderiv planeModel (𝓡∂ 4) E.map z=
        mfderiv planeModel (𝓡∂ 4) (extendOpen (normalRibbonStrip P.width) (fun z=>(P.map z).val) d) z) ∧
      (∀ z∈edgeOneOpen δ η,mfderiv planeModel (𝓡∂ 4) E.map z=
        mfderiv planeModel (𝓡∂ 4) (joinExtension J₁ d) z) := by
  obtain ⟨E,hE⟩ := complete_edge_open_from_actual_joins hη hsmall hδ O T a γ P hw hδP J₀ J₁ d hstrip
  exact ⟨E,hE,(fun _ hz=>hE.mfderiv_zero hz),(fun _ hz=>hE.mfderiv_middle hz),(fun _ hz=>hE.mfderiv_one hz)⟩

end Poincare4D.OpenEqOnWhitneyCollar
