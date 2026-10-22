import OriginalExitTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeExitData
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge ActualImmersionSelfPairs
open NormalTubeParallelTransversality SameRichCollarGenericDisk ActualLowerWhitneyRepresentative
open ActualRoundLensSource ActualRoundExitGerm ActualRoundMixedTransport ActualNativeStartData
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The proved explicit exit clock has nonzero speed; it preserves the actual
rank of the original source curve at t=1/2. -/
theorem lower_exit_time_rank : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) lowerExitTime 0) := by
  rw [mfderiv_eq_fderiv]
  change Injective (fderiv ℝ lowerExitTime 0)
  rw [lower_exit_time_speed.hasFDerivAt.fderiv]
  intro x y h
  change x * (1/2) = y * (1/2) at h
  linarith

theorem not_le_of_quotient_finrank_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P D : Submodule ℝ V) (hfin : Module.finrank ℝ (P.map D.mkQ) = 1) : ¬ P ≤ D := by
  intro h
  have hz : P.map D.mkQ = ⊥ := by
    apply le_antisymm _ bot_le
    rintro v ⟨w, hw, rfl⟩
    change D.mkQ w = 0
    exact (Submodule.Quotient.mk_eq_zero D).mpr (h hw)
  rw [hz, finrank_bot] at hfin
  exact Nat.zero_ne_one hfin

theorem original_exit_source_value
    (α : ℂ → WholeWhitneyCollar.Plane)
    (hα : EqOn α roundLensFormula (closedBall (0 : ℂ) 1)) :
    roundToOriginal α (-Complex.I) = planeCoordinates.symm (WholeWhitneyCollar.diam (1/2)) := by
  change planeCoordinates.symm (α (-Complex.I)) = _
  rw [hα (sphere_subset_closedBall lower_exit_sphere)]
  have h := round_formula_lower_boundary (u:=0) (by simpa using div_pos Real.pi_pos (by norm_num : (0:ℝ)<4))
  simpa only [CoreReembedding.CleanDiskExitArc.boundaryCurve_zero, lower_exit_time_zero] using congrArg planeCoordinates.symm h

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}

/-- Original curve rank is used only at the actual interior clock value. -/
theorem original_clocked_gamma_rank (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) (γL ∘ lowerExitTime) 0) := by
  have hγ := actual_ribbon_curve_smooth E.edges.F.P
  rw [mfderiv_comp 0 (hγ.mdifferentiableAt (by simp))
    (lower_exit_time_smooth.contMDiff.mdifferentiableAt (by simp)), lower_exit_time_zero]
  exact (same_original_left_gamma_regular A E (1/2) (by norm_num)).comp lower_exit_time_rank

/-- Same beta, same fixed sphere and same lower boundary point: the genuine
quotient rank-one geometry supplies the noncontainment required by ExitData. -/
theorem original_round_exit_noncontainment
    (B : ProtectedGenericDisk W.collar F N) (hG : RichBoundaryGeometry W)
    (α : ℂ → WholeWhitneyCollar.Plane) (hs : ContDiffOn ℝ ∞ α roundCornersᶜ)
    (hα : EqOn α roundLensFormula (closedBall (0 : ℂ) 1))
    (hr : Injective (fderiv ℝ α (-Complex.I))) :
    ¬ (mfderiv 𝓘(ℝ,E2) JFour (normalSlice O T a) (γL (1/2))).range ≤
      (mfderiv IPlane JFour (roundDiskMap B.beta α) (-Complex.I)).range := by
  rw [round_disk_range B.beta B.smooth α hs (-Complex.I) lower_exit_not_corner hr,
    original_exit_source_value α hα]
  exact not_le_of_quotient_finrank_one _ _ ((same_beta_boundary_geometry B hG (1/2) (by norm_num)).2.1)

end Poincare4D.ActualNativeExitData
