import OriginalExitCore
import NativeExitModel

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
open ManifoldArcRealization.FiniteFamilyDiskClearing CoreReembedding.CleanDiskExitArc
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}

/-- Actual ExitData for the original fixed first sphere and original round disk.
All endpoint fields, including a genuine two-dimensional parametrization and its
imaginary-axis transverse vector, are outputs from the original geometry. -/
theorem actual_original_round_exit_data
    (B : ProtectedGenericDisk W.collar F N) (hG : RichBoundaryGeometry W)
    (α : ℂ → WholeWhitneyCollar.Plane) (hs : ContDiffOn ℝ ∞ α roundCornersᶜ)
    (hα : EqOn α roundLensFormula (closedBall (0 : ℂ) 1))
    (hr : Injective (fderiv ℝ α (-Complex.I)))
    (U : Set (CellBoundary 3)) (hU : IsOpen U) (hxU : γL (1/2) ∈ U) :
    ∃ d : ExitData (I := sphereComplexModel) (J := JFour)
      (normalSlice O T a) (roundDiskMap B.beta α) (-Complex.I),
      d.chart.source ⊆ U ∧ d.chart.symm 0 = γL (1/2) ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) JFour d.param 0) := by
  let γ : ℝ → CellBoundary 3 := γL ∘ lowerExitTime
  have hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ :=
    (actual_ribbon_curve_smooth E.edges.F.P).comp lower_exit_time_smooth.contMDiff
  have hγ0 : γ 0 = γL (1/2) := congrArg γL lower_exit_time_zero
  have hboundary : (fun u => normalSlice O T a (γ u)) =ᶠ[𝓝 0]
      (fun u => roundDiskMap B.beta α (boundaryCurve (-Complex.I) u)) := by
    have hg := lower_exit_composition_germ α B.beta A.arcs.leftExtension hα B.left
    filter_upwards [hg] with u hu
    exact (E.edges.F.left_arc (lowerExitTime u)).trans hu
  have hx : normalSlice O T a (γ 0) = roundDiskMap B.beta α (-Complex.I) := by
    simpa only [boundaryCurve_zero] using hboundary.self_of_nhds
  have hu : ∀ y, normalSlice O T a y = roundDiskMap B.beta α (-Complex.I) → y = γ 0 := by
    intro y hy
    exact (normalSlice_closedEmbedding O T a).injective (hy.trans hx.symm)
  have hd : MDifferentiableAt IPlane JFour (roundDiskMap B.beta α) (-Complex.I) :=
    ((round_disk_smooth B.beta B.smooth α hs).contMDiffAt
      (corners_closed.isOpen_compl.mem_nhds lower_exit_not_corner)).mdifferentiableAt (by simp)
  have ht : ¬ (mfderiv 𝓘(ℝ,E2) JFour (normalSlice O T a) (γ 0)).range ≤
      (mfderiv IPlane JFour (roundDiskMap B.beta α) (-Complex.I)).range := by
    rw [hγ0]
    exact original_round_exit_noncontainment B hG α hs hα hr
  obtain ⟨d, hdU, hd0, hdreg⟩ := exists_exit_data_native (normalSlice O T a)
    (normalSlice_smooth O T a) (normalSlice_derivative_injective O T a)
    (roundDiskMap B.beta α) (-Complex.I) hd γ hγ (original_clocked_gamma_rank E)
    hboundary hu ht U hU (hγ0.symm ▸ hxU)
  exact ⟨d, hdU, hd0.trans hγ0, hdreg⟩

theorem originalRoundExitDataTarget_holds :
    originalRoundExitDataTarget (W:=W) (F:=F) (N:=N) := by
  intro B hG α hs hα hr U hU hxU
  exact actual_original_round_exit_data B hG α hs hα hr U hU hxU

end Poincare4D.ActualNativeExitData
