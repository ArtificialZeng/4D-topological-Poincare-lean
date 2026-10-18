import ContinuousWhitneyFilling

/-! Install a prescribed smooth boundary germ from boundary value agreement.
The initial filling is merely continuous. The compactly supported cutoff is
chosen from its actual large-error set, rather than supplied as an input.
The second theorem consumes relative smoothing and immersion replacement.
Its homotopy preserves the original boundary values, not the old arbitrary
boundary germs. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.WhitneyFillingPosition.BoundaryGermInstallation

open Set Filter Metric Topology
open Poincare4D.CoreReembedding
open scoped ContDiff

/-- Agreement only on `S \ U` suffices to install the prescribed smooth germ
outside a constructed compact subset of `U`, with arbitrary error on `S`. -/
theorem exists_boundary_germ_installation
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (δ σ : ℂ → F) (hδ : Continuous δ) (hσ : ContDiff ℝ ∞ σ)
    {S U : Set ℂ} (hS : IsCompact S) (hU : IsOpen U)
    (hboundary : EqOn δ σ (S \ U)) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℂ → F, Continuous d ∧ (∀ z ∈ S, ‖d z - δ z‖ < ε) ∧
      ∃ N : Set ℂ, IsCompact N ∧ N ⊆ U ∧ ContDiffOn ℝ ∞ d Nᶜ ∧
        (∀ z ∉ N, d =ᶠ[𝓝 z] σ) ∧ EqOn d δ (S \ U) := by
  let K : Set ℂ := S ∩ {z | ε ≤ ‖σ z - δ z‖}
  have hK : IsCompact K := hS.inter_right
    (isClosed_le continuous_const (hσ.continuous.sub hδ).norm)
  have hKU : K ⊆ U := by
    intro z hz
    by_contra hzU
    have he := hboundary ⟨hz.1, hzU⟩
    have hbad : ε ≤ 0 := by simpa [he] using hz.2
    exact hε.not_ge hbad
  obtain ⟨ρ, hρ, hc, hsU, hbound, hone⟩ :=
    RelativeWhitneyFilling.exists_interior_cutoff hK hU hKU
  let d : ℂ → F := fun z ↦ σ z + ρ z • (δ z - σ z)
  have hfixed (z : ℂ) (hz : z ∉ tsupport ρ) : d =ᶠ[𝓝 z] σ := by
    filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hz] with w hw
    simp only [d, image_eq_zero_of_notMem_tsupport hw, zero_smul, add_zero]
  refine ⟨d, hσ.continuous.add (hρ.continuous.smul (hδ.sub hσ.continuous)),
    ?_, tsupport ρ, hc, hsU, ?_, hfixed, ?_⟩
  · intro z hz
    by_cases hbad : z ∈ K
    · have hr := (hone z hbad).self_of_nhds
      have he : d z = δ z := by simp only [d, hr, one_smul]; abel
      simpa only [he, sub_self, norm_zero] using hε
    · have hsmall : ‖σ z - δ z‖ < ε :=
        lt_of_not_ge (fun h ↦ hbad ⟨hz, h⟩)
      have he : d z - δ z = (1 - ρ z) • (σ z - δ z) := by
        dsimp [d]
        module
      rw [he, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (hbound z).2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hbound z).1])).trans_lt hsmall
  · intro z hz
    exact (hσ.contDiffAt.congr_of_eventuallyEq (hfixed z hz)).contDiffWithinAt
  · intro z hz
    exact ((hfixed z (fun hn ↦ hz.2 (hsU hn))).self_of_nhds).trans (hboundary hz).symm

/-- Construct a globally smooth immersed filling from an arbitrary continuous
one and a prescribed smooth germ that is regular only on the protected part.
An actual open neighborhood with that germ and a boundary-relative continuous
homotopy are outputs, not hypotheses. -/
theorem exists_immersed_filling_with_boundary_germ
    (δ σ : ℂ → WhitneyGeneralPosition.Ambient)
    (hδ : Continuous δ) (hσ : ContDiff ℝ ∞ σ)
    {S U : Set ℂ} (hS : IsCompact S) (hU : IsOpen U)
    (hboundary : EqOn δ σ (S \ U))
    (hσimm : ∀ z ∈ S \ U, Function.Injective (fderiv ℝ σ z))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → WhitneyGeneralPosition.Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
      (∀ z ∈ S, ‖g z - δ z‖ < ε) ∧
      ∃ J : Set ℂ, IsOpen J ∧ S \ U ⊆ J ∧ EqOn g σ J ∧
      ∃ H : C(ℝ × ℂ, WhitneyGeneralPosition.Ambient),
        (∀ t z, t ≤ 0 → H (t,z) = δ z) ∧
        (∀ t z, 1 ≤ t → H (t,z) = g z) ∧
        (∀ t z, z ∈ S \ U → H (t,z) = δ z) ∧
        ∀ t z, z ∈ S → ‖H (t,z) - δ z‖ < ε := by
  obtain ⟨d, hd, hdsmall, N, hN, hNU, hdN, hfixed, _⟩ :=
    exists_boundary_germ_installation δ σ hδ hσ hS hU hboundary (half_pos hε)
  obtain ⟨d', hd', hd'small, C₀, hC₀, hC₀U, hd'fixed⟩ :=
    ContinuousWhitneyFilling.exists_smooth_relative_filling d hd hN hU hNU hdN
      (half_pos (half_pos hε))
  have hd'imm (z : ℂ) (hz : z ∈ S) (hzU : z ∉ U) :
      Function.Injective (fderiv ℝ d' z) := by
    rw [(hd'fixed z (fun hc ↦ hzU (hC₀U hc))).fderiv_eq,
      (hfixed z (fun hn ↦ hzU (hNU hn))).fderiv_eq]
    exact hσimm z ⟨hz, hzU⟩
  obtain ⟨g, hg, hgimm, hgsmall, C₁, hC₁, hC₁U, hgfixed⟩ :=
    RelativeWhitneyFilling.exists_immersed_filling d' hd' hS hU hd'imm
      (half_pos (half_pos hε))
  let J : Set ℂ := (N ∪ C₀ ∪ C₁)ᶜ
  have hJU : S \ U ⊆ J := by
    intro z hz hn
    rcases hn with (hn | hn) | hn
    · exact hz.2 (hNU hn)
    · exact hz.2 (hC₀U hn)
    · exact hz.2 (hC₁U hn)
  have hgσ : EqOn g σ J := by
    intro z hz
    have hn : z ∉ N := fun h ↦ hz (Or.inl (Or.inl h))
    have hc₀ : z ∉ C₀ := fun h ↦ hz (Or.inl (Or.inr h))
    have hc₁ : z ∉ C₁ := fun h ↦ hz (Or.inr h)
    exact ((hgfixed z hc₁).trans ((hd'fixed z hc₀).trans (hfixed z hn))).self_of_nhds
  have hsmall (z : ℂ) (hz : z ∈ S) : ‖g z - δ z‖ < ε := by
    calc
      ‖g z - δ z‖ ≤ ‖g z - d' z‖ + ‖d' z - δ z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖g z - d' z‖ + (‖d' z - d z‖ + ‖d z - δ z‖) :=
        add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      _ < ε / 2 / 2 + (ε / 2 / 2 + ε / 2) :=
        add_lt_add (hgsmall z) (add_lt_add (hd'small z) (hdsmall z hz))
      _ = ε := by ring
  let H : C(ℝ × ℂ, WhitneyGeneralPosition.Ambient) :=
    ⟨fun p ↦ RelativeWhitneyFilling.fillingHomotopy δ g p.1 p.2,
      (hδ.comp continuous_snd).add
        ((Real.smoothTransition.continuous.comp continuous_fst).smul
          ((hg.continuous.comp continuous_snd).sub (hδ.comp continuous_snd)))⟩
  refine ⟨g, hg, hgimm, hsmall, J,
    (hN.isClosed.union hC₀.isClosed |>.union hC₁.isClosed).isOpen_compl,
    hJU, hgσ, H, ?_, ?_, ?_, ?_⟩
  · intro t z ht
    simp only [H, ContinuousMap.coe_mk, RelativeWhitneyFilling.fillingHomotopy,
      Real.smoothTransition.zero_of_nonpos ht, zero_smul, add_zero]
  · intro t z ht
    simp only [H, ContinuousMap.coe_mk, RelativeWhitneyFilling.fillingHomotopy,
      Real.smoothTransition.one_of_one_le ht, one_smul, add_sub_cancel]
  · intro t z hz
    have he : g z = δ z := (hgσ (hJU hz)).trans (hboundary hz).symm
    simp only [H, ContinuousMap.coe_mk, RelativeWhitneyFilling.fillingHomotopy,
      he, sub_self, smul_zero, add_zero]
  · intro t z hz
    change ‖δ z + Real.smoothTransition t • (g z - δ z) - δ z‖ < ε
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)).trans_lt
      (hsmall z hz)

end Poincare4D.WhitneyFillingPosition.BoundaryGermInstallation
