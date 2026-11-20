import I5XSeparateDisks
import DifferentialGeometry.Topology.Manifold.TransversePerturbation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Function Topology TopologicalSpace Metric MeasureTheory
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

private def diskCutoff (x : Disk 2) : ℝ := Real.smoothTransition (1 - ‖x‖ ^ 2)

private theorem diskCutoff_smooth : ContDiff ℝ ∞ diskCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

private theorem diskCutoff_ne_zero {x : Disk 2} (hx : x ∈ ball 0 1) : diskCutoff x ≠ 0 := by
  have hn := mem_ball_zero_iff.mp hx
  change Real.smoothTransition (1 - ‖x‖ ^ 2) ≠ 0
  rw [ne_eq, Real.smoothTransition.zero_iff_nonpos]
  nlinarith [norm_nonneg x]

private theorem diskCutoff_jet_zero {x : Disk 2} (hx : x ∈ sphere 0 1) :
    diskCutoff x = 0 ∧ fderiv ℝ diskCutoff x = 0 := by
  have hx₀ : diskCutoff x = 0 := by simp [diskCutoff, mem_sphere_zero_iff_norm.mp hx]
  refine ⟨hx₀, IsLocalMin.fderiv_eq_zero ?_⟩
  exact Filter.Eventually.of_forall (fun y => hx₀ ▸ Real.smoothTransition.nonneg _)

/-- Relative scalar regularization at a regular boundary. The cutoff and its first derivative
vanish on the unit sphere. A scalar change of arbitrarily small size regularizes every
interior zero of the resulting defining function. -/
theorem exists_scalar_regularization_fixed_boundary
    (g : Disk 2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hboundary : ∀ z ∈ sphere 0 1, fderiv ℝ g z ≠ 0) :
    ∃ β : Disk 2 → ℝ, ContDiff ℝ ∞ β ∧
      (∀ z ∈ sphere 0 1, β z = 0 ∧ fderiv ℝ β z = 0) ∧
      ∀ ε > 0, ∃ t : ℝ, ‖t‖ < ε ∧
        ∀ z ∈ closedBall 0 1, g z - t * β z = 0 →
          fderiv ℝ (fun x => g x - t * β x) z ≠ 0 := by
  let β := diskCutoff
  let q (z : Disk 2) := g z / β z
  have hq : ContDiffOn ℝ ∞ q (ball 0 1) :=
    hg.contDiffOn.div diskCutoff_smooth.contDiffOn (fun _ hz => diskCutoff_ne_zero hz)
  let μ : Measure ℝ := Measure.addHaar
  have hnull : μ (q '' {z | z ∈ ball 0 1 ∧ ¬ Surjective (fderiv ℝ q z)}) = 0 :=
    hq.sard isOpen_ball μ
  have hae : ∀ᵐ t ∂μ, ∀ z ∈ ball 0 1, q z = t → Surjective (fderiv ℝ q z) := by
    filter_upwards [(measure_eq_zero_iff_ae_notMem).mp hnull] with t ht z hz he
    by_contra hn
    exact ht ⟨z, ⟨hz, hn⟩, he⟩
  refine ⟨β, diskCutoff_smooth, fun _ hz => diskCutoff_jet_zero hz, ?_⟩
  intro ε hε
  obtain ⟨t, ht, hreg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos μ 0 hε).ne' (ae_restrict_of_ae hae)
  refine ⟨t, mem_ball_zero_iff.mp ht, ?_⟩
  intro z hz hz₀
  by_cases hz' : z ∈ ball (0 : Disk 2) 1
  · have hβ := diskCutoff_ne_zero hz'
    have hzq : q z = t := (div_eq_iff hβ).2 (by linarith [sub_eq_zero.mp hz₀])
    have hqs := hreg z hz' hzq
    have hqdiff := (hq.contDiffAt (isOpen_ball.mem_nhds hz')).differentiableAt (by simp)
    have hβdiff := diskCutoff_smooth.differentiable (by simp) z
    have hEq : (fun x => β x * (q x - t)) =ᶠ[𝓝 z] (fun x => g x - t * β x) := by
      filter_upwards [isOpen_ball.mem_nhds hz'] with x hx
      have hnx : β x ≠ 0 := diskCutoff_ne_zero hx
      change β x * (g x / β x - t) = _
      field_simp [hnx] <;> ring
    have hProd := (hβdiff.hasFDerivAt.mul (hqdiff.hasFDerivAt.sub_const t)).congr_of_eventuallyEq hEq.symm
    rw [hProd.fderiv, hzq, sub_self, zero_smul, add_zero]
    exact smul_ne_zero hβ (fun hzero => by
      obtain ⟨q, hq₁⟩ := hqs 1
      rw [hzero, zero_apply] at hq₁
      exact zero_ne_one hq₁)
  · have hs : z ∈ sphere (0 : Disk 2) 1 := mem_sphere_zero_iff_norm.mpr
      (le_antisymm (mem_closedBall_zero_iff.mp hz) (le_of_not_gt fun hn => hz' (mem_ball_zero_iff.mpr hn)))
    have hβ0 := (diskCutoff_jet_zero hs).2
    have hd := ((hg.differentiable (by simp) z).hasFDerivAt.sub
      ((diskCutoff_smooth.differentiable (by simp) z).hasFDerivAt.const_mul t)).fderiv
    change fderiv ℝ (g - fun x => t * diskCutoff x) z ≠ 0
    rw [hd, hβ0, smul_zero, sub_zero]
    exact hboundary z hs

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem boundary_disk_scalar_regularization {B X : Set (W U)} {N : NeatFrontier U X}
    (D : I5C.BoundaryTransverseDisk X N B) :
    let g : Disk 2 → ℝ := fun z => N.ρ (D.map z) - N.c
    ∃ β : Disk 2 → ℝ, ContDiff ℝ ∞ β ∧
      (∀ z ∈ sphere 0 1, β z = 0 ∧ fderiv ℝ β z = 0) ∧
      ∀ ε > 0, ∃ t : ℝ, ‖t‖ < ε ∧
        ∀ z ∈ closedBall 0 1, g z - t * β z = 0 →
          fderiv ℝ (fun x => g x - t * β x) z ≠ 0 := by
  let f := N.ρ ∘ D.map
  have hf : ContDiff ℝ ∞ f := (N.smooth.comp D.smooth).contDiff
  apply exists_scalar_regularization_fixed_boundary _ (hf.sub contDiff_const)
  intro z hz he
  have h := ((hf.differentiable (by simp) z).hasFDerivAt.sub_const N.c).fderiv
  change fderiv ℝ (fun z => f z - N.c) z = 0 at he
  rw [h] at he
  exact D.transverse_boundary z hz (by rw [he, zero_apply])

end Poincare4D.H1.Handle.I5X
