import MatchedFilling
import RawTubeCurveLift

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualMatchedWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality PrescribedLocalCornerPatch
open CleanSphereArcs WhiskeredWhitney ActualWhitneyCircle
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- Original A ALONE produces the four actual joins. The raw-corner
supplier is reused once; the sphere lifts and middle ribbons are then
constructed from the original tube inverse and closed-interval rank. -/
theorem original_raw_four_actual_joins (A : TubeArcData O T Q S a b) :
    ∃ (γL γR : ℝ→CellBoundary 3),Nonempty (FourCornerJoins O T Q S a b A γL γR) := by
  obtain ⟨⟨C₀⟩,⟨C₁⟩⟩ := RawIntervalCorner.rawIntervalCornerTarget_holds O T Q S a b A
  obtain ⟨γL,hγL,hγLr,hleft⟩ := original_tube_curve_lift O T a A.arcs.leftExtension
    A.arcs.left_smooth A.left_sheet A.arcs.left_regular
  obtain ⟨γR,hγR,hγRr,hright⟩ := original_tube_curve_lift Q S b A.arcs.rightExtension
    A.arcs.right_smooth A.right_sheet A.arcs.right_regular
  have h₀ := corner_normal_velocities_at_zero O T Q S a b C₀ A.arcs.left_smooth A.arcs.right_smooth
    A.left_sheet A.right_sheet
  have h₁ := corner_normal_velocities_at_zero O T Q S a b C₁
    (A.arcs.left_smooth.comp (contMDiff_const.sub contMDiff_id))
    (A.arcs.right_smooth.comp (contMDiff_const.sub contMDiff_id))
    (fun t=>A.left_sheet (1-t)) (fun t=>A.right_sheet (1-t))
  obtain ⟨P⟩ := exists_interval_bridge_ribbon O T a γL hγL hγLr h₀.1 h₁.1
  obtain ⟨V⟩ := exists_interval_bridge_ribbon Q S b γR hγR hγRr h₀.2 h₁.2
  let η := min (C₀.width/4) (min (C₁.width/4) (min P.width (min V.width (1/12))))
  have hη : 0<η := lt_min (div_pos C₀.width_pos (by norm_num))
    (lt_min (div_pos C₁.width_pos (by norm_num)) (lt_min P.width_pos (lt_min V.width_pos (by norm_num))))
  have h0 : η≤C₀.width/4 := min_le_left _ _
  have h1 : η≤C₁.width/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hP : η≤P.width := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hV : η≤V.width := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hs : η≤1/12 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨⟨J0L⟩,⟨J0U⟩⟩ := actual_two_joins_at_corner O T Q S a b C₀ false hη h0 hs P V hP hV
    rfl rfl (fun t=>(hleft t).symm) (fun t=>(hright t).symm)
  have hrev (t : ℝ) : 1-cornerTime true t=t := by dsimp [cornerTime]; ring
  obtain ⟨⟨J1L⟩,⟨J1U⟩⟩ := actual_two_joins_at_corner O T Q S a b C₁ true hη h1 hs P V hP hV
    rfl rfl (fun t=>by rw [hrev]; exact (hleft t).symm)
      (fun t=>by rw [hrev]; exact (hright t).symm)
  exact ⟨γL,γR,⟨⟨C₀,C₁,P,V,hleft,hright,η,hη,hs,h0,h1,hP,hV,J0L,J0U,J1L,J1U⟩⟩⟩

/-- The unchanged original generic whole-collar Target is proved, with
NO retained network, global arc rank, successful ribbon or collar input. -/
theorem wholeWhitneyCollarTarget_holds : wholeWhitneyCollarTarget O T Q S a b := by
  intro A
  obtain ⟨γL,γR,⟨F⟩⟩ := original_raw_four_actual_joins O T Q S a b A
  obtain ⟨E⟩ := two_matched_edges_from_four_joins O T Q S a b A F
  exact two_edges_whole_collar O T Q S a b E

/-- Expanded original raw consumer on the SAME A, with its actual corner
patch germs, whole edges and one open regular whole-frontier neighborhood. -/
theorem original_raw_whole_collar (A : TubeArcData O T Q S a b) :
    Nonempty (WholeCollar O T Q S a b A) := wholeWhitneyCollarTarget_holds O T Q S a b A

/-- The unchanged original generic whole-filling Target, using C4's actual
insertion theorem after PRODUCING the whole collar from the original A. -/
theorem wholeWhitneyFillingTarget_holds : wholeWhitneyFillingTarget O T Q S a b := by
  intro A D hD
  obtain ⟨C⟩ := wholeWhitneyCollarTarget_holds O T Q S a b A
  obtain ⟨E,hE,F,hFL,hFR,N,hNo,hfront,hsub,hagree⟩ :=
    CollarFillingInsertion.wholeCollarInsertionTarget_holds X r s O T Q S a b A C D hD
  exact ⟨C,E,hE,F,hFL,hFR,N,hNo,hfront,hsub,hagree⟩

/-- Expanded original filling consumer: D is the original continuous disk
with its literal old circle boundary equation. The collar is an OUTPUT. -/
theorem original_raw_whole_filling (A : TubeArcData O T Q S a b) (D : C(ClosedDisk,X))
    (hD : ∀ z : Circle,D ⟨z.val,Metric.sphere_subset_closedBall z.property⟩=circleMap A.arcs.pair z) :
    ∃ (C : WholeCollar O T Q S a b A) (E : Lens≃ₜClosedDisk),
      BoundaryComparison E ∧ ∃ F : C(Lens,X),
        (∀t : unitInterval,F (lensDiam t)=A.arcs.leftExtension t) ∧
        (∀t : unitInterval,F (lensUpper t)=A.arcs.rightExtension t) ∧
        ∃N : Set Plane,IsOpen N ∧ frontier lens⊆N ∧ N⊆C.neighborhood ∧
          ∀z : Lens,z.val∈N → F z=C.map z.val :=
  wholeWhitneyFillingTarget_holds O T Q S a b A D hD

end Poincare4D.ActualMatchedWhitneyCollar
