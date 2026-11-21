import I5XCollarAssembly
import DGPAtlasSmoothing

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- A continuous interior filling and a smooth exterior read supply a
global smooth representative of the same marked circle germ. -/
theorem smooth_plane_read_of_interior_filling (f : ℂ → W U) {r : ℝ}
    (hr : 0 < r) (hr₁ : r < 1)
    (hf : ContinuousOn f (closedBall 0 1))
    (hi : MapsTo f (ball 0 1) (interiorStratum U))
    (hs : ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ f {z | r < ‖z‖}) :
    ∃ g : ℂ → W U, ContMDiff 𝓘(ℝ,ℂ) nativeModel ∞ g ∧
      EqOn g f {z | (r + 1) / 2 ≤ ‖z‖} := by
  classical
  let s : ℝ := (r + 1) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hs₁ : s < 1 := by dsimp [s]; linarith
  have hOball : ball (0 : ℂ) s ⊆ ball 0 1 := ball_subset_ball hs₁.le
  have hK : closedBall (0 : ℂ) r ⊆ ball 0 s := closedBall_subset_ball hrs
  obtain ⟨g,hg,⟨F⟩⟩ := DGP.smooth_disk_by_finite_charts f hf
    (isCompact_closedBall (0 : ℂ) r) isOpen_ball hK hOball (hi.mono hOball subset_rfl)
    (by
      intro z hz hzK
      have hgt : r < ‖z‖ := lt_of_not_ge fun h => hzK (mem_closedBall_zero_iff.mpr h)
      have hop : IsOpen {z : ℂ | r < ‖z‖} := isOpen_lt continuous_const continuous_norm
      exact ((hs z hgt).contMDiffAt (hop.mem_nhds hgt)).contMDiffWithinAt)
    univ isOpen_univ (fun _ _ => mem_univ _)
  let g' (z : ℂ) := if ‖z‖ < s then g z else f z
  have hout : EqOn g' f {z | s ≤ ‖z‖} :=
    fun z hz => ite_eq_right (not_lt_of_ge hz)
  have hin : EqOn g' g (ball 0 1) := by
    intro z hz
    by_cases ht : ‖z‖ < s
    · exact ite_eq_left ht
    · exact (ite_eq_right ht).trans (F.fixed_end ⟨ball_subset_closedBall hz,
        fun h => ht (mem_ball_zero_iff.mp h)⟩).symm
  refine ⟨g',fun z => ?_,hout⟩
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact ((hg.mono ball_subset_closedBall z hz).congr hin (hin hz)).contMDiffAt
      (isOpen_ball.mem_nhds hz)
  · have hzs : s < ‖z‖ := hs₁.trans_le (not_lt.mp (fun h => hz (mem_ball_zero_iff.mpr h)))
    have hOpen : IsOpen {z : ℂ | s < ‖z‖} := isOpen_lt continuous_const continuous_norm
    have hsub : {z : ℂ | s < ‖z‖} ⊆ {z : ℂ | r < ‖z‖} := fun _ h => hrs.trans h
    have heq : EqOn g' f {z : ℂ | s < ‖z‖} := by
      intro w h
      exact hout (show s ≤ ‖w‖ from (show s < ‖w‖ from h).le)
    exact (((hs.mono hsub) z hzs).congr heq (heq hzs)).contMDiffAt (hOpen.mem_nhds hzs)

end Poincare4D.H1.Handle.I5X
