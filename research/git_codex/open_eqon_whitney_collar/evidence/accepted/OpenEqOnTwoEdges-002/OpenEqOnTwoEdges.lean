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

variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

theorem two_open_edges_from_four_joins (A : TubeArcData O T Q S a b)
    {γL γR : ℝ→CellBoundary 3} (F : FourCornerJoins O T Q S a b A γL γR) :
    ∃ E : OpenTwoMatchedEdges O T Q S a b A γL γR, E.edges.F=F := by
  obtain ⟨δ₀,hδ₀,hbound,H⟩ := four_actual_uniform_regular_strips O T Q S a b A F
    (four_actual_join_axes_regular_local O T Q S a b A F)
  let δ := min δ₀ (min F.P.width F.V.width)
  have hδ : 0<δ := lt_min hδ₀ (lt_min F.P.width_pos F.V.width_pos)
  have hδ₀' : δ≤δ₀ := min_le_left _ _
  have hδP : δ≤F.P.width := (min_le_right _ _).trans (min_le_left _ _)
  have hδV : δ≤F.V.width := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨EL,hEL⟩ := complete_edge_open_from_actual_joins F.width_pos F.width_small hδ O T a _ F.P
    F.width_left hδP F.zeroLower F.oneLower (A.arcs.leftExtension 0)
    (fun σ t hσ ht=>⟨(H σ t (hσ.trans_le hδ₀') ht).1,(H σ t (hσ.trans_le hδ₀') ht).2.2.1⟩)
  obtain ⟨EU,hEU⟩ := complete_edge_open_from_actual_joins F.width_pos F.width_small hδ Q S b _ F.V
    F.width_right hδV F.zeroUpper F.oneUpper (A.arcs.leftExtension 0)
    (fun σ t hσ ht=>⟨(H σ t (hσ.trans_le hδ₀') ht).2.1,(H σ t (hσ.trans_le hδ₀') ht).2.2.2⟩)
  exact ⟨⟨⟨F,δ,hδ,hδ₀'.trans hbound,EL,EU⟩,hEL,hEU⟩,rfl⟩


theorem retained_network_two_open_edges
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
    Nonempty (OpenTwoMatchedEdges O T Q S a b A
      (cellBoundary3Sphere.symm ∘ L.source i) (cellBoundary3Sphere.symm ∘ R.source j)) := by
  obtain ⟨F⟩ := retained_network_four_actual_joins O T Q S a b L R hf hg hfactual hgactual i j A hL hR
  obtain ⟨E,_⟩ := two_open_edges_from_four_joins O T Q S a b A F
  exact ⟨E⟩

end Poincare4D.OpenEqOnWhitneyCollar
