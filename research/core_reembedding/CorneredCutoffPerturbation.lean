import DoubleCutoffPerturbation
import RelativeSmoothGerm

/-! Compactly supported perturbations of maps with a protected nonsmooth set.
The background is only smooth on an open set containing the actual supports.
A smooth extension is constructed near those supports; the existing uniform
two-cutoff estimate is then transferred back by equality of germs. In particular,
no differentiability or injective derivative at a protected corner is assumed.
This supplies perturbation control, not a construction of Whitney boundary data. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CoreReembedding.CorneredCutoffPerturbation
open Set Filter Metric Topology
open WhitneyGeneralPosition DoubleCutoffPerturbation
open scoped ContDiff

theorem exists_small_relative_doublePerturbation
    (δ : ℂ → Ambient) (ρ₀ ρ₁ : ℂ → ℝ)
    (hδcont : Continuous δ) {O S : Set ℂ} (hO : IsOpen O)
    (hδ : ContDiffOn ℝ ∞ δ O)
    (hρ₀ : ContDiff ℝ ∞ ρ₀) (hρ₁ : ContDiff ℝ ∞ ρ₁)
    (hc₀ : HasCompactSupport ρ₀) (hc₁ : HasCompactSupport ρ₁)
    (hs₀ : tsupport ρ₀ ⊆ S ∩ O) (hs₁ : tsupport ρ₁ ⊆ S ∩ O)
    (hbound₀ : ∀ z, 0 ≤ ρ₀ z ∧ ρ₀ z ≤ 1)
    (hbound₁ : ∀ z, 0 ≤ ρ₁ z ∧ ρ₁ z ≤ 1)
    (himm : ∀ z ∈ S ∩ O, Function.Injective (fderiv ℝ δ z))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ v : Ambient × Ambient, ‖v‖ < η →
      Continuous (doublePerturb δ ρ₀ ρ₁ v.1 v.2) ∧
      ContDiffOn ℝ ∞ (doublePerturb δ ρ₀ ρ₁ v.1 v.2) O ∧
      (∀ z ∈ S ∩ O,
        Function.Injective (fderiv ℝ (doublePerturb δ ρ₀ ρ₁ v.1 v.2) z)) ∧
      (∀ z, ‖doublePerturb δ ρ₀ ρ₁ v.1 v.2 z - δ z‖ < ε) ∧
      (∀ z, ‖fderiv ℝ (doublePerturb δ ρ₀ ρ₁ v.1 v.2) z - fderiv ℝ δ z‖ < ε) ∧
      ∀ z ∉ tsupport ρ₀ ∪ tsupport ρ₁,
        doublePerturb δ ρ₀ ρ₁ v.1 v.2 =ᶠ[𝓝 z] δ := by
  let C : Set ℂ := tsupport ρ₀ ∪ tsupport ρ₁
  have hC : IsCompact C := hc₀.union hc₁
  have hCSO : C ⊆ S ∩ O := union_subset hs₀ hs₁
  obtain ⟨β,hβ,_,hβO,_,hβone⟩ :=
    RelativeWhitneyFilling.exists_interior_cutoff hC hO
      (fun _ hz => (hCSO hz).2)
  let d : ℂ → Ambient := fun z => β z • δ z
  have hd : ContDiff ℝ ∞ d := hβ.smul_of_tsupport_subset hO hδ hβO
  have hdeq (z : ℂ) (hz : z ∈ C) : d =ᶠ[𝓝 z] δ := by
    filter_upwards [hβone z hz] with w hw
    change β w • δ w = δ w
    rw [hw,one_smul]
  have hdimm : ∀ z ∈ C, Function.Injective (fderiv ℝ d z) := by
    intro z hz
    rw [(hdeq z hz).fderiv_eq]
    exact himm z (hCSO hz)
  obtain ⟨η,hη,hsmall⟩ := exists_small_immersed_doublePerturbation
    d ρ₀ ρ₁ hd hρ₀ hρ₁ hc₀ hc₁ hbound₀ hbound₁
    subset_union_left subset_union_right hdimm hε
  refine ⟨η,hη,?_⟩
  intro v hv
  obtain ⟨_,hgimm,hg₀,hg₁,_⟩ := hsmall v hv
  have hgeq (z : ℂ) (hz : z ∈ C) :
      doublePerturb d ρ₀ ρ₁ v.1 v.2 =ᶠ[𝓝 z] doublePerturb δ ρ₀ ρ₁ v.1 v.2 := by
    filter_upwards [hdeq z hz] with w hw
    simp only [doublePerturb,hw]
  have hfixed {z : ℂ} (hz : z ∉ C) :
      doublePerturb δ ρ₀ ρ₁ v.1 v.2 =ᶠ[𝓝 z] δ :=
    doublePerturb_eventuallyEq δ ρ₀ ρ₁ v.1 v.2 hz
  refine ⟨(hδcont.sub (hρ₀.continuous.smul continuous_const)).sub
    (hρ₁.continuous.smul continuous_const),
    (hδ.sub (hρ₀.contDiffOn.smul contDiffOn_const)).sub
      (hρ₁.contDiffOn.smul contDiffOn_const),?_,?_,?_,fun z hz => hfixed hz⟩
  · intro z hz
    by_cases hzC : z ∈ C
    · rw [← (hgeq z hzC).fderiv_eq]
      exact hgimm z hzC
    · rw [(hfixed hzC).fderiv_eq]
      exact himm z hz
  · intro z
    by_cases hzC : z ∈ C
    · simpa only [(hgeq z hzC).self_of_nhds,(hdeq z hzC).self_of_nhds] using hg₀ z
    · rw [(hfixed hzC).self_of_nhds,sub_self,norm_zero]
      exact hε
  · intro z
    by_cases hzC : z ∈ C
    · simpa only [(hgeq z hzC).fderiv_eq,(hdeq z hzC).fderiv_eq] using hg₁ z
    · rw [(hfixed hzC).fderiv_eq,sub_self,norm_zero]
      exact hε

end Poincare4D.CoreReembedding.CorneredCutoffPerturbation
