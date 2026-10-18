import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.ImmersionDiff
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Tactic

/-! A genuinely smooth local real parameter is globalized inside the actual
target of a source chart before composition with its inverse. Single-point
`ContDiffAt ∞` is intentionally not substituted for smoothness on a fixed
neighborhood: its neighborhoods can depend on the finite derivative order. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.WhitneyExit.LocalBoundaryLift

open Set Filter Metric Topology Function
open scoped ContDiff Manifold

/-- Extend the actual real germ to a global smooth parameter whose entire
complex real-axis image stays inside the prescribed open target. -/
theorem exists_global_real_parameter
    (r : ℝ → ℝ) {V : Set ℝ} (hV : IsOpen V) (h0V : (0 : ℝ) ∈ V)
    (hr : ContDiffOn ℝ ∞ r V) (t : ℝ) (hr0 : r 0 = t)
    {T : Set ℂ} (hT : IsOpen T) (ht : (t : ℂ) ∈ T) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ ρ =ᶠ[𝓝 0] r ∧
      ∀ u, (ρ u : ℂ) ∈ T := by
  obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhds_iff.mp (hT.mem_nhds ht)
  have hrat : ContinuousAt r 0 := (hr.contDiffAt (hV.mem_nhds h0V)).continuousAt
  have hnear : {u : ℝ | ‖r u - t‖ < ε} ∈ 𝓝 (0 : ℝ) := by
    have h := (hrat.sub continuousAt_const).norm.preimage_mem_nhds
      (isOpen_Iio.mem_nhds (show ‖r 0 - t‖ < ε by simpa [hr0] using hε))
    exact h
  obtain ⟨δ, hδ, hδO⟩ := Metric.mem_nhds_iff.mp (inter_mem (hV.mem_nhds h0V) hnear)
  let β : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hβO : tsupport β ⊆ V ∩ {u : ℝ | ‖r u - t‖ < ε} := by
    rw [β.tsupport_eq]
    intro u hu
    apply hδO
    exact hu.trans_lt (half_lt_self hδ)
  let ρ : ℝ → ℝ := fun u ↦ t + β u * (r u - t)
  have hρ : ContDiff ℝ ∞ ρ := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u ∈ tsupport β
    · exact contDiffAt_const.add
        (β.contDiff.contDiffAt.mul
          ((hr.contDiffAt (hV.mem_nhds (hβO hu).1)).sub contDiffAt_const))
    · have hconst : ContDiffAt ℝ ∞ (fun _ : ℝ ↦ t) u := contDiffAt_const
      apply hconst.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds hu] with v hv
      simp only [ρ, image_eq_zero_of_notMem_tsupport hv, zero_mul, add_zero]
  have heq : ρ =ᶠ[𝓝 0] r := by
    filter_upwards [β.eventuallyEq_one] with u hu
    simp only [ρ, hu, Pi.one_apply, one_mul, add_sub_cancel]
  have hbound (u : ℝ) : ‖ρ u - t‖ < ε := by
    by_cases hu : u ∈ tsupport β
    · have hnonneg : 0 ≤ β u := β.nonneg
      have hle : β u ≤ 1 := β.le_one
      have he : ρ u - t = β u * (r u - t) := by dsimp [ρ]; ring
      rw [he, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg hnonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) hle).trans_lt (hβO hu).2
    · simpa only [ρ, image_eq_zero_of_notMem_tsupport hu, zero_mul, add_zero,
        sub_self, norm_zero] using hε
  refine ⟨ρ, hρ, heq, ?_⟩
  intro u
  apply hεT
  rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
  exact hbound u

/-- A true smooth local real parameter gives a globally smooth lifted source
curve, regular at its center, with its exact original local marking. -/
theorem exists_local_boundary_lift
    {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    (a : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) N ℂ ∞)
    (t : ℝ) (ht : (t : ℂ) ∈ a.target)
    (r : ℝ → ℝ) {V : Set ℝ} (hV : IsOpen V) (h0V : (0 : ℝ) ∈ V)
    (hr : ContDiffOn ℝ ∞ r V) (hr0 : r 0 = t) (hdr : deriv r 0 ≠ 0) :
    ∃ γ : ℝ → N, ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ γ ∧
      IsDiffImmersionAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ 0 ∧
      γ =ᶠ[𝓝 0] (fun u ↦ a.symm (r u : ℂ)) ∧
      γ 0 = a.symm (t : ℂ) ∧ ∀ u, γ u ∈ a.source := by
  obtain ⟨ρ, hρ, heq, hrange⟩ :=
    exists_global_real_parameter r hV h0V hr t hr0 a.open_target ht
  let q : ℝ → ℂ := fun u ↦ (ρ u : ℂ)
  have hq : ContDiff ℝ ∞ q := Complex.ofRealCLM.contDiff.comp hρ
  let γ : ℝ → N := fun u ↦ a.symm (q u)
  have hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ γ := by
    rw [← contMDiffOn_univ]
    exact a.symm.contMDiffOn.comp hq.contMDiff.contMDiffOn (fun u _ ↦ hrange u)
  have hρder : deriv ρ 0 ≠ 0 := by rw [heq.deriv_eq]; exact hdr
  have hρinj : Injective (fderiv ℝ ρ 0) := by
    intro x y hxy
    simp only [fderiv_eq_deriv_mul] at hxy
    exact (mul_left_cancel₀ hρder) hxy
  have hqder : fderiv ℝ q 0 = Complex.ofRealCLM.comp (fderiv ℝ ρ 0) :=
    (Complex.ofRealCLM.hasFDerivAt.comp 0
      (hρ.differentiable (by simp) 0).hasFDerivAt).fderiv
  have hqinj : Injective (fderiv ℝ q 0) := by
    rw [hqder]
    exact Complex.ofReal_injective.comp hρinj
  have hqimm : IsDiffImmersionAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) q 0 := by
    apply IsDiffImmersionAt.of_injective_of_finiteDimensional
    rw [mfderiv_eq_fderiv]
    exact (NormedSpace.fromTangentSpace (q 0)).symm.injective.comp
      (hqinj.comp (NormedSpace.fromTangentSpace (0 : ℝ)).injective)
  have hγimm : IsDiffImmersionAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ 0 :=
    hqimm.comp_isLocalDiffeomorphAt_right
      (a.symm.isLocalDiffeomorphAt _ _ _ (hrange 0)) (by simp)
  refine ⟨γ, hγ, hγimm, heq.fun_comp (fun v : ℝ ↦ a.symm (v : ℂ)), ?_, ?_⟩
  · change a.symm (ρ 0 : ℂ) = a.symm (t : ℂ)
    rw [heq.self_of_nhds, hr0]
  · intro u
    exact a.map_target (hrange u)

end Poincare4D.WhitneyExit.LocalBoundaryLift
