import LocalHeightGraphShear
import OriginalRegularFootCoordinates
import DifferentialGeometry.Analysis.Calculus.Inverse.LocalInverse
import Mathlib.Analysis.Calculus.Deriv.Inverse

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.RegularLevelArcStraightening
open ActualRegularFootHalfcorner

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- Actual local simultaneous straightening of the original regular level
and the SAME transverse curve. All charts, inverses, graph domains and the
positive parameter interval are internally produced from the actual data. -/
theorem exists_regular_level_arc_straightening
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) ∞ f)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Euclidean4) ∞ γ)
    (t₀ a : ℝ) (ha : f (γ t₀) = a)
    (htrans : deriv (fun t => f (γ t)) t₀ ≠ 0) :
    ∃ C : FootCoordinates M,
      γ t₀ ∈ C.source ∧ C (γ t₀) = (0, 0) ∧
      (∀ y ∈ C.source, (C y).1 = f y - a) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
        γ t ∈ C.source ∧ C (γ t) = (f (γ t) - a, 0) := by
  let h : ℝ → ℝ := fun t => f (γ t)
  have hh : ContDiff ℝ ∞ h := contMDiff_iff_contDiff.mp (hf.comp hγ)
  have hreg : mfderiv 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) f (γ t₀) ≠ 0 := by
    intro hz
    apply htrans
    have hc := mfderiv_comp t₀ (hf.mdifferentiable (by simp) (γ t₀))
      (hγ.mdifferentiable (by simp) t₀)
    rw [hz, ContinuousLinearMap.zero_comp] at hc
    have hv := DFunLike.congr_fun hc ((NormedSpace.fromTangentSpace t₀).symm (1 : ℝ))
    have hv' := congrArg (NormedSpace.fromTangentSpace ((f ∘ γ) t₀)) hv
    simpa [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, Function.comp_def] using hv'
  obtain ⟨χ, hxχ, _, hcoord⟩ :=
    DifferentialGeometry.Manifold.RegularLevel.exists_product_coordinates_of_contMDiffOn
      (I := 𝓘(ℝ, Euclidean4)) (m := 3) (by simp [Euclidean4])
      isOpen_univ hf.contMDiffOn (mem_univ (γ t₀)) hreg
  let U : Set ℝ := γ ⁻¹' χ.source
  have hU : IsOpen U := χ.open_source.preimage hγ.continuous
  have htU : t₀ ∈ U := hxχ
  have hd : HasDerivAt h (deriv h t₀) t₀ :=
    (hh.differentiable (by simp) t₀).hasDerivAt
  obtain ⟨ψ, htψ, hψU, hψ, hψinv, hψeq⟩ :=
    DifferentialGeometry.Analysis.exists_localInverse_of_hasFDerivAt_equiv
      hh.contDiffOn hU htU (hd.hasFDerivAt_equiv htrans)
  have hψf (t : ℝ) : ψ t = f (γ t) := hψeq t
  let g : ℝ → TransverseSpace := fun u => (χ (γ (ψ.symm u))).2
  have hg : ContDiffOn ℝ ∞ g ψ.target := by
    have hγinv := hγ.comp_contMDiffOn hψinv.contMDiffOn
    have hχinv := χ.contMDiffOn.comp hγinv (fun u hu => hψU (ψ.map_target hu))
    exact contMDiffOn_iff_contDiffOn.mp (contMDiff_snd.comp_contMDiffOn hχinv)
  let A := localHeightGraphShear ψ.target ψ.open_target g hg
  let C : FootCoordinates M := (χ.trans A).trans (translateHeight a).toPartialDiffeomorph
  have hcurve_source (t : ℝ) (ht : t ∈ ψ.source) : γ t ∈ C.source := by
    refine ⟨⟨hψU ht, ?_⟩, mem_univ _⟩
    change (χ (γ t)).1 ∈ ψ.target ∧ (χ (γ t)).2 ∈ univ
    rw [hcoord (γ t) (hψU ht), ← hψf t]
    exact ⟨ψ.map_source ht, mem_univ _⟩
  have hcurve_readout (t : ℝ) (ht : t ∈ ψ.source) :
      C (γ t) = (f (γ t) - a, 0) := by
    have hheight := hcoord (γ t) (hψU ht)
    have hgval : g (χ (γ t)).1 = (χ (γ t)).2 := by
      dsimp only [g]
      rw [hheight, ← hψf t, ψ.left_inv ht]
    change ((χ (γ t)).1 - a, (χ (γ t)).2 - g (χ (γ t)).1) = _
    rw [hgval, hheight, sub_self]
  refine ⟨C, hcurve_source t₀ htψ, ?_, ?_, ?_⟩
  · rw [hcurve_readout t₀ htψ, ha, sub_self]
  · intro y hy
    change (χ y).1 - a = f y - a
    rw [hcoord y hy.1.1]
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (ψ.open_source.mem_nhds htψ)
    refine ⟨ε, hε, ?_⟩
    intro t ht
    have htψ' : t ∈ ψ.source := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    exact ⟨hcurve_source t htψ', hcurve_readout t htψ'⟩

end Poincare4D.RegularLevelArcStraightening
