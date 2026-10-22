import ActualTubeNormalClass

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOpenEdgeWhitney
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedLocalCornerPatch PrescribedCornerNormalFrame
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- The actual prescribed corner column has exactly the same SECOND-tube
normal reading as the chosen original-tube quarter-turn representative.
Thus no unverified normal/tangent-plane identification is used. -/
theorem actual_corner_whitney_normal_reading {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ → X)
    {ε : ℝ} (H : WholeWhitneyCollar.Plane → X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H)
    (z : {z : WholeWhitneyCollar.Plane // z ∈ openSquare ε}) :
    mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (H z.val)
      (actualNormalVector O T Q S a b C A B H hH z 1) =
      Poincare4D.MixedCornerFrame.quarterTurn
        (firstCoordinateVelocity O T Q S a b C A z.val.1) := by
  have hsrc := hH.image_source z.val z.property
  have he : C.chart =ᶠ[𝓝 (H z.val)] pairedNormal O T Q S a b := by
    filter_upwards [C.chart.open_source.mem_nhds hsrc] with y hy
    exact C.coordinate_eq hy
  have hd := he.mfderiv_eq (I:=(𝓡∂ 4)) (I':=𝓘(ℝ,E2×E2))
  have hc := actualNormalVector_chart_coordinates O T Q S a b C A B H hH z 1
  have hcoord : chartNormedDerivative O T Q S a b C (H z.val) hsrc
      (actualNormalVector O T Q S a b C A B H hH z 1) =
      (0,Poincare4D.MixedCornerFrame.quarterTurn
        (firstCoordinateVelocity O T Q S a b C A z.val.1)) :=
    hc.trans (by simp [coordinateNormalVector])
  change (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2×E2) C.chart (H z.val)
      (actualNormalVector O T Q S a b C A B H hH z 1)) = _ at hcoord
  rw [hd,pairedNormal_derivative O T Q S a b
    (C.source_subset hsrc).1 (C.source_subset hsrc).2] at hcoord
  exact congrArg Prod.snd hcoord

/-- Equal actual normal readings give a nonzero straight homotopy of
quotient classes, despite retained native tangent corrections. -/
theorem same_normal_reading_nonzero_blend
    (D : WholeWhitneyCollar.Plane →L[ℝ] VFour) (N : VFour →L[ℝ] E2)
    (ν : E2) (hν : ν ≠ 0)
    (hσ : N (D (1,0)) = ν) (hτ : N (D (0,1)) = 0)
    (v w : VFour) (hv : N v = normalQuarterTurn ν)
    (hw : N w = normalQuarterTurn ν) (s : ℝ) :
    (Submodule.Quotient.mk ((1-s) • v + s • w) : VFour ⧸ D.range) ≠ 0 := by
  apply quarter_turn_class_ne_zero D N ν hν hσ hτ
  simp only [map_add,map_smul,hv,hw]
  rw [←add_smul]
  simp

end Poincare4D.ActualOpenEdgeWhitney
