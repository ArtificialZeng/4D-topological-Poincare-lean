import CompleteEdgeRibbons

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMatchedWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality PrescribedLocalCornerPatch
open SmoothSignedWhitneyBoundaries
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- BOTH complete trimmed actual edge maps, with one width, rank throughout
the strips, and EXACT nonlinear old corner germs on both endpoint overlaps. -/
structure TwoMatchedEdges (A : TubeArcData O T Q S a b) (γL γR : ℝ→CellBoundary 3) where
  F : FourCornerJoins O T Q S a b A γL γR
  width : ℝ
  width_pos : 0<width
  width_small : width≤F.width/128
  lower : CompleteEdgeRibbon F.width width O T a γL F.C₀.map F.C₁.map
    (lowerJoinParameters false) (lowerJoinParameters true)
  upper : CompleteEdgeRibbon F.width width Q S b γR F.C₀.map F.C₁.map
    (upperJoinParameters false) (upperJoinParameters true)

/-- Complete the two actual edges from the four actual joins, using only
rank forced by their own corner germs and [0,1] middle-ribbon regularity. -/
theorem two_matched_edges_from_four_joins (A : TubeArcData O T Q S a b)
    {γL γR : ℝ→CellBoundary 3} (F : FourCornerJoins O T Q S a b A γL γR) :
    Nonempty (TwoMatchedEdges O T Q S a b A γL γR) := by
  obtain ⟨δ₀,hδ₀,hbound,H⟩ := four_actual_uniform_regular_strips O T Q S a b A F
    (four_actual_join_axes_regular_local O T Q S a b A F)
  let δ := min δ₀ (min F.P.width F.V.width)
  have hδ : 0<δ := lt_min hδ₀ (lt_min F.P.width_pos F.V.width_pos)
  have hδ₀' : δ≤δ₀ := min_le_left _ _
  have hδP : δ≤F.P.width := (min_le_right _ _).trans (min_le_left _ _)
  have hδV : δ≤F.V.width := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨EL⟩ := complete_edge_from_actual_joins F.width_pos F.width_small hδ O T a _ F.P
    F.width_left hδP F.zeroLower F.oneLower (A.arcs.leftExtension 0)
    (fun σ t hσ ht=>⟨(H σ t (hσ.trans_le hδ₀') ht).1,(H σ t (hσ.trans_le hδ₀') ht).2.2.1⟩)
  obtain ⟨EU⟩ := complete_edge_from_actual_joins F.width_pos F.width_small hδ Q S b _ F.V
    F.width_right hδV F.zeroUpper F.oneUpper (A.arcs.leftExtension 0)
    (fun σ t hσ ht=>⟨(H σ t (hσ.trans_le hδ₀') ht).2.1,(H σ t (hσ.trans_le hδ₀') ht).2.2.2⟩)
  exact ⟨⟨F,δ,hδ,hδ₀'.trans hbound,EL,EU⟩⟩


/-- Actual raw consumer: construct all four blends, prove rank and a shared
uniform strip, and perform the full open gluing to the middle ribbons.
No completed edge, rank, overlap or collar certificate is supplied. -/
theorem retained_network_two_complete_matched_edges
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
    Nonempty (TwoMatchedEdges O T Q S a b A
      (cellBoundary3Sphere.symm ∘ L.source i) (cellBoundary3Sphere.symm ∘ R.source j)) := by
  obtain ⟨F⟩ := retained_network_four_actual_joins O T Q S a b L R hf hg hfactual hgactual i j A hL hR
  exact two_matched_edges_from_four_joins O T Q S a b A F

end Poincare4D.ActualMatchedWhitneyCollar
