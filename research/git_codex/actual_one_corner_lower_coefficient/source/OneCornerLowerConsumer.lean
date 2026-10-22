import OneCornerLowerFinal

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOneCornerLowerCoefficient
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open OpenEqOnWhitneyCollar ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- Expanded original raw type: no coefficient/sign/normal success premise. -/
theorem expanded_actual_one_corner_lower_coefficient :
  ∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hsmall : 1-t < E.edges.F.width/8),
    oneCornerLowerClass W t ht hsmall ≠ 0 ∧ canonicalLowerClass W t ht ≠ 0 ∧
    ∃! c : ℝ, c ≠ 0 ∧ canonicalLowerClass W t ht = c • oneCornerLowerClass W t ht hsmall :=
  actualOneCornerLowerCoefficientTarget_holds

/-- The actual inherited positive width gives a nonempty physical time
interval; the near-one comparison is not made vacuous by a chosen cutoff. -/
theorem actual_one_corner_time_window_nonempty
    {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    ∃ t : ℝ, t ∈ Ioo (0:ℝ) 1 ∧ 1-t < E.edges.F.width/8 := by
  have hh : max (0:ℝ) (1-E.edges.F.width/8) < 1 :=
    max_lt_iff.mpr ⟨by norm_num,by linarith [E.edges.F.width_pos]⟩
  obtain ⟨t,hlo,hhi⟩ := exists_between hh
  have h0 := lt_of_le_of_lt (le_max_left (0:ℝ) (1-E.edges.F.width/8)) hlo
  have h1 := lt_of_le_of_lt (le_max_right (0:ℝ) (1-E.edges.F.width/8)) hlo
  exact ⟨t,⟨h0,hhi⟩,by linarith⟩

/-- Original A-only consumer internally reuses the actual open-edge
producer, retaining its same selected lifts and whole disk collar. -/
theorem original_actual_one_corner_lower_coefficient (A : TubeArcData O T Q S a b) :
    ∃ (γL γR : ℝ → CellBoundary 3)
      (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
      (W : OpenWholeCollar O T Q S a b E),
      (∀ t, normalSlice O T a (γL t) = A.arcs.leftExtension t) ∧
      (∀ t, normalSlice Q S b (γR t) = A.arcs.rightExtension t) ∧
      ∀ (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hsmall : 1-t < E.edges.F.width/8),
        oneCornerLowerClass W t ht hsmall ≠ 0 ∧ canonicalLowerClass W t ht ≠ 0 ∧
        ∃! c : ℝ, c ≠ 0 ∧ canonicalLowerClass W t ht = c • oneCornerLowerClass W t ht hsmall := by
  obtain ⟨γL,γR,E,W,hleft,hright,_hupper,_hgeometry⟩ :=
    originalOpenEdgeGeometryTarget_holds O T Q S a b A
  exact ⟨γL,γR,E,W,hleft,hright,
    actualOneCornerLowerCoefficientTarget_holds A γL γR E W⟩

end Poincare4D.ActualOneCornerLowerCoefficient
#print axioms Poincare4D.ActualOneCornerLowerCoefficient.original_actual_one_corner_lower_coefficient
