import BoundaryGermInstallation
import CompactSimultaneousPosition
import CompactOrdinaryPosition
import HalfDiskSourceGeometry
import HalfDiskClearingInputs

/-! One actual half-disk filling is constructed from continuous boundary-value
input. Boundary germs, immersion, finite self-exceptions and ordinary external
intersections on the designated compact core are outputs. The same map is then
parameterized for the finite-clearing interface. Whole-interior hit capture and
the selected ordinary boundary exit are separate obligations. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.WhitneyFillingPosition
open Set Filter Metric Topology Function
open CoreReembedding CoreReembedding.WhitneyGeneralPosition
open WhitneyBoundaryConsumer WhitneyBoundaryConsumer.HalfDiskParameter
open WhitneyBoundaryRealization
open scoped ContDiff

theorem exists_halfDisk_ordinary_filling {ι : Type*} [Finite ι]
    (δ σ : ℂ → Ambient) (f : ι → ℂ → Ambient)
    (hδ : Continuous δ) (hσ : ContDiff ℝ ∞ σ)
    (hboundary : EqOn δ σ halfBoundary)
    (hσimm : ∀ z ∈ halfBoundary, Injective (fderiv ℝ σ z))
    (hσinj : InjOn σ halfBoundary)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hproper : ∀ i, IsProperMap (f i))
    (hfimm : ∀ i u, Injective (fderiv ℝ (f i) u))
    (hfself : ∀ i (p : ℂ × ℂ), p.1 ≠ p.2 → f i p.1 = f i p.2 →
      Injective (fderiv ℝ (difference (f i) (f i)) p))
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ openHalfDisk)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ closedHalfDisk, Injective (fderiv ℝ g z)) ∧
      (∀ z ∈ closedHalfDisk, ‖g z - δ z‖ < ε) ∧
      (∃ J : Set ℂ, IsOpen J ∧ halfBoundary ⊆ J ∧ EqOn g σ J) ∧
      ∃ E : Set ℂ, E.Finite ∧ E ⊆ closedHalfDisk ∧
        (∀ z ∈ closedHalfDisk \ E, ∀ w ∈ closedHalfDisk, g w = g z → w = z) ∧
        (∀ i z, z ∈ K → ∀ u, g z = f i u → z ∉ E) ∧
        (∀ i, {p : Ambient | p.1 ∈ K ∧ g p.1 = f i p.2}.Finite) ∧
        (∀ i p, p.1 ∈ K → g p.1 = f i p.2 →
          Bijective (fderiv ℝ (difference g (f i)) p)) ∧
        (∀ i z, z ∈ K → ∀ u, g z = f i u → ∀ v, f i v = f i u → v = u) ∧
        (exceptionalParameters E).Finite ∧
        ContinuousOn (g ∘ phi) (closedBall (0 : ℂ) 1) ∧
        ContDiffOn ℝ ∞ (g ∘ phi) (exceptionalParameters E)ᶜ ∧
        (∀ z : ℂ, ‖z‖ ≤ 1 → z ∉ exceptionalParameters E →
          Injective (fderiv ℝ (g ∘ phi) z)) ∧
        (∀ z : ℂ, ‖z‖ ≤ 1 → z ∉ exceptionalParameters E →
          ∀ w : ℂ, ‖w‖ ≤ 1 → (g ∘ phi) w = (g ∘ phi) z → w = z) ∧
        (g ∘ phi) '' ball (0 : ℂ) 1 = g '' openHalfDisk ∧
        (g ∘ phi) '' sphere (0 : ℂ) 1 = g '' halfBoundary := by
  have hb : EqOn δ σ (closedHalfDisk \ openHalfDisk) :=
    closedHalfDisk_diff_openHalfDisk.symm ▸ hboundary
  obtain ⟨d,hd,hdimm,hdsmall,J,hJ,hΓJ,hdσ,_⟩ :=
    BoundaryGermInstallation.exists_immersed_filling_with_boundary_germ
      δ σ hδ hσ isCompact_closedHalfDisk isOpen_openHalfDisk hb
      (by simpa only [closedHalfDisk_diff_openHalfDisk] using hσimm)
      (half_pos hε)
  have hdprotected : ∀ p : Ambient, p.1 ∈ closedHalfDisk → p.2 ∈ closedHalfDisk →
      p.1 ≠ p.2 → p.1 ∉ openHalfDisk → p.2 ∉ openHalfDisk → d p.1=d p.2 →
      Bijective (fderiv ℝ (difference d d) p) := by
    intro p hp₁ hp₂ hne hn₁ hn₂ he
    have h₁ : p.1 ∈ halfBoundary := closedHalfDisk_diff_openHalfDisk ▸ ⟨hp₁,hn₁⟩
    have h₂ : p.2 ∈ halfBoundary := closedHalfDisk_diff_openHalfDisk ▸ ⟨hp₂,hn₂⟩
    exact False.elim (hne (hσinj h₁ h₂
      ((hdσ (hΓJ ⟨hp₁,hn₁⟩)).symm.trans (he.trans (hdσ (hΓJ ⟨hp₂,hn₂⟩))))))
  obtain ⟨d₁,hd₁,hd₁imm,hd₁small,hd₁self,_,_,hd₁trans,C₁,hC₁,hC₁U,hd₁fixed⟩ :=
    CompactSimultaneousPosition.exists_relative_simultaneous_filling d f hd hf hproper
      isCompact_closedHalfDisk isOpen_openHalfDisk openHalfDisk_subset_closedHalfDisk
      (fun z hz _ => hdimm z hz) hdprotected hK hKU (half_pos (half_pos hε))
  have hd₁σ (z : ℂ) (hz : z ∈ halfBoundary) : d₁ z = σ z := by
    have hz' : z ∈ closedHalfDisk \ openHalfDisk := closedHalfDisk_diff_openHalfDisk.symm ▸ hz
    exact (hd₁fixed z (fun hc => hz'.2 (hC₁U hc))).self_of_nhds.trans
      (hdσ (hΓJ hz'))
  let γ : Bool → ℝ → Ambient := fun b => if b then σ ∘ UpperArc.circle else fun t => σ (t : ℂ)
  have hγ (b : Bool) : Differentiable ℝ (γ b) := by
    cases b
    · exact (hσ.comp Complex.ofRealCLM.contDiff).differentiable (by simp)
    · exact (hσ.comp UpperArc.contDiff_circle).differentiable (by simp)
  have hcover : ∀ i w, w ∈ closedHalfDisk → w ∉ openHalfDisk → ∀ u,
      d₁ w = f i u → ∃ b t, d₁ w = γ b t := by
    intro _ w hw hn _ _
    have hb : w ∈ halfBoundary := closedHalfDisk_diff_openHalfDisk ▸ ⟨hw,hn⟩
    rw [hd₁σ w hb]
    rcases halfBoundary_subset_two_curve_ranges hb with ⟨t,ht⟩ | ⟨t,ht⟩
    · exact ⟨false,t,congrArg σ ht.symm⟩
    · exact ⟨true,t,congrArg σ ht.symm⟩
  obtain ⟨g,hg,hgimm,hgsmall,_,_,⟨E,hE,hES,hunique,hhit⟩,hfinite,htrans,hordinary,
      C₂,hC₂,hC₂U,hgfixed⟩ :=
    CompactOrdinaryPosition.exists_relative_two_sided_ordinary_position_of_protected_curves
      d₁ f hd₁ hf hproper hfimm hfself isCompact_closedHalfDisk
      isOpen_openHalfDisk openHalfDisk_subset_closedHalfDisk hK hKU hd₁imm hd₁self hd₁trans
      γ hγ hcover (half_pos (half_pos hε))
  have hparam := parameterized_filling_data (⟨g,hg.continuous⟩ : C(ℂ,Ambient))
    hg.contDiffOn E hE (fun z hz _ => hgimm z hz)
    (fun z hz hne w hw he => hunique z ⟨hz,hne⟩ w hw he)
  refine ⟨g,hg,hgimm,?_,?_,E,hE,hES,hunique,hhit,hfinite,htrans,hordinary,hparam⟩
  · intro z hz
    calc
      ‖g z-δ z‖ ≤ ‖g z-d₁ z‖+‖d₁ z-δ z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖g z-d₁ z‖+(‖d₁ z-d z‖+‖d z-δ z‖) :=
        add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      _ < ε/2/2+(ε/2/2+ε/2) := add_lt_add (hgsmall z) (add_lt_add (hd₁small z) (hdsmall z hz))
      _ = ε := by ring
  · refine ⟨J \ (C₁ ∪ C₂),hJ.inter (hC₁.isClosed.union hC₂.isClosed).isOpen_compl,?_,?_⟩
    · intro z hz
      have hz' : z ∈ closedHalfDisk \ openHalfDisk := closedHalfDisk_diff_openHalfDisk.symm ▸ hz
      exact ⟨hΓJ hz',fun hc => hc.elim (fun hc => hz'.2 (hC₁U hc)) (fun hc => hz'.2 (hC₂U hc))⟩
    · intro z hz
      exact ((hgfixed z (fun hc => hz.2 (Or.inr hc))).trans
        (hd₁fixed z (fun hc => hz.2 (Or.inl hc)))).self_of_nhds.trans (hdσ hz.1)

end Poincare4D.WhitneyFillingPosition
