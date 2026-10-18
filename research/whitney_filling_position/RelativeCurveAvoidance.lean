import DoubleCutoffPerturbation
import CountableImageAvoidance

/-! Relative avoidance of entire differentiable curves by a two-dimensional
filling in real dimension four. The bad translations are actual images of
three-dimensional maps. The conclusion retains first derivative control and
every germ outside a compact subset of the permitted source region. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CoreReembedding.RelativeCurveAvoidance
open Set Filter Metric Topology
open WhitneyGeneralPosition DoubleCutoffPerturbation
open scoped ContDiff

theorem exists_relative_avoiding_curves {ι : Type*} [Countable ι]
    (δ : ℂ → Ambient) (hδ : ContDiff ℝ ∞ δ)
    {W K S : Set ℂ} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hWS : W ⊆ S) (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z))
    (γ : ι → ℝ → Ambient) (hγ : ∀ i, Differentiable ℝ (γ i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
      (∀ z, ‖g z - δ z‖ < ε) ∧
      (∀ z, ‖fderiv ℝ g z - fderiv ℝ δ z‖ < ε) ∧
      (∀ z ∈ K, ∀ i t, g z ≠ γ i t) ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ W ∧ ∀ z ∉ C, g =ᶠ[𝓝 z] δ := by
  obtain ⟨ρ, hρ, hc, hs, hbound, hone⟩ :=
    RelativeWhitneyFilling.exists_interior_cutoff hK hW hKW
  have hzero : HasCompactSupport (fun _ : ℂ => (0 : ℝ)) := HasCompactSupport.zero
  have hzeroS : tsupport (fun _ : ℂ => (0 : ℝ)) ⊆ S := by simp
  obtain ⟨η, hη, hsmall⟩ := exists_small_immersed_doublePerturbation δ ρ (fun _ => 0)
    hδ hρ contDiff_const hc hzero hbound (by intro z; simp)
    (hs.trans hWS) hzeroS himm hε
  let bad : ι → (ℂ × ℝ) → Ambient := fun i p => δ p.1 - γ i p.2
  have hbad (i : ι) : Differentiable ℝ (bad i) :=
    ((hδ.differentiable (by simp)).comp differentiable_fst).sub
      ((hγ i).comp differentiable_snd)
  have hdim : Module.finrank ℝ (ℂ × ℝ) < Module.finrank ℝ Ambient := by
    norm_num [Ambient, Module.finrank_prod, Complex.finrank_real_complex]
  obtain ⟨v, hv, havoid⟩ := exists_norm_sub_lt_forall_ne_of_finrank_lt hbad hdim 0 hη
  have hvnorm : ‖v‖ < η := by simpa only [sub_zero] using hv
  have hvpair : ‖(v, (0 : Ambient))‖ < η := by simpa using hvnorm
  obtain ⟨hg, hgimm, hgsmall, hgD, hgfixed⟩ := hsmall (v, 0) hvpair
  let g := doublePerturb δ ρ (fun _ => 0) v 0
  refine ⟨g, hg, hgimm, hgsmall, hgD, ?_, tsupport ρ, hc, hs, ?_⟩
  · intro z hz i t heq
    apply havoid i (z,t)
    change δ z - γ i t = v
    have he : g z = δ z - v := by
      simp only [g, doublePerturb, (hone z hz).self_of_nhds,
        one_smul, zero_smul, sub_zero]
    rw [← heq, he]
    abel
  · intro z hz
    apply hgfixed z
    simpa using hz

end Poincare4D.CoreReembedding.RelativeCurveAvoidance
