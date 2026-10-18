import RelativeWhitneyFilling
import Mathlib.Geometry.Manifold.SmoothApprox

/-! Relative smooth/immersed general position for a continuous local filling.
Only the protected collar must initially be smooth and immersed. The compact
interior may initially be merely continuous. The conclusion is an actual
smooth immersed map, finite transverse coincidences on the designated compact
core, and a small continuous homotopy preserving every protected germ.

The input is still an actual Euclidean-chart filling, not a proof that an
arbitrary Whitney loop in an arbitrary ambient manifold admits this input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.CoreReembedding.ContinuousWhitneyFilling
open Set Filter Metric Topology
open WhitneyGeneralPosition RelativeWhitneyFilling
open scoped ContDiff

theorem exists_smooth_relative_filling (δ : ℂ → Ambient) (hδ : Continuous δ)
    {N U : Set ℂ} (hN : IsCompact N) (hU : IsOpen U) (hNU : N ⊆ U)
    (hsmooth : ContDiffOn ℝ ∞ δ Nᶜ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℂ → Ambient, ContDiff ℝ ∞ d ∧ (∀ z, ‖d z - δ z‖ < ε) ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ U ∧ ∀ z ∉ C, d =ᶠ[𝓝 z] δ := by
  obtain ⟨r,hr,hrU⟩ := hN.exists_cthickening_subset_open hU hNU
  have hn : Nᶜ ∈ 𝓝ˢ (thickening r N)ᶜ := by
    apply mem_nhdsSet_iff_forall.mpr
    intro z hz
    exact hN.isClosed.isOpen_compl.mem_nhds
      (fun hzN => hz (self_subset_thickening hr N hzN))
  obtain ⟨d,hd,hsmall,heq,_⟩ := Continuous.exists_contDiff_approx_and_eqOn
    (⊤ : ℕ∞) hδ (continuous_const : Continuous (fun _ : ℂ => ε))
    (fun _ => hε) isOpen_thickening.isClosed_compl hn hsmooth
  refine ⟨d,hd,?_,cthickening r N,hN.cthickening,hrU,?_⟩
  · intro z
    simpa only [dist_eq_norm] using hsmall z
  · intro z hz
    filter_upwards [(isClosed_cthickening : IsClosed (cthickening r N)).isOpen_compl.mem_nhds hz]
      with y hy
    exact heq (fun hyT => hy (thickening_subset_cthickening r N hyT))

/-- A continuous filling with a prescribed smooth immersed collar is replaced
by an actually smooth immersed filling in simultaneous finite-patch general
position. Initial interior smoothness and initial interior immersion have
both been removed from the hypotheses. -/
theorem exists_relative_patch_filling {ι : Type*} [Finite ι]
    (δ : ℂ → Ambient) (f : ι → ℂ → Ambient)
    (hδ : Continuous δ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    {S U N K : Set ℂ} (hS : IsCompact S) (hU : IsOpen U) (hUS : U ⊆ S)
    (hN : IsCompact N) (hNU : N ⊆ U) (hsmooth : ContDiffOn ℝ ∞ δ Nᶜ)
    (himm : ∀ z ∈ S, z ∉ U → Function.Injective (fderiv ℝ δ z))
    (hK : IsCompact K) (hKU : K ⊆ U)
    (L : ι → Set ℂ) (hL : ∀ i, IsCompact (L i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
      (∀ z, ‖g z - δ z‖ < ε) ∧
      (∀ i, {p : Ambient | p.1 ∈ K ∧ p.2 ∈ L i ∧ g p.1 = f i p.2}.Finite) ∧
      (∀ i p, p.1 ∈ K → g p.1 = f i p.2 →
        Function.Bijective (fderiv ℝ (difference g (f i)) p)) ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ U ∧ ∀ z ∉ C, g =ᶠ[𝓝 z] δ := by
  obtain ⟨d,hd,hdsmall,C₀,hC₀,hC₀U,hdfixed⟩ :=
    exists_smooth_relative_filling δ hδ hN hU hNU hsmooth (half_pos hε)
  have hdimm : ∀ z ∈ S, z ∉ U → Function.Injective (fderiv ℝ d z) := by
    intro z hz hn
    rw [(hdfixed z (fun h => hn (hC₀U h))).fderiv_eq]
    exact himm z hz hn
  obtain ⟨g,hg,hgimm,hgsmall,hfinite,htransverse,C₁,hC₁,hC₁U,hgfixed⟩ :=
    RelativeWhitneyFilling.exists_relative_patch_filling d f hd hf hS hU hUS hdimm
      hK hKU L hL (half_pos hε)
  refine ⟨g,hg,hgimm,?_,hfinite,htransverse,C₀ ∪ C₁,hC₀.union hC₁,
    union_subset hC₀U hC₁U,?_⟩
  · intro z
    calc
      ‖g z - δ z‖ ≤ ‖g z - d z‖ + ‖d z - δ z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε/2 + ε/2 := add_lt_add (hgsmall z) (hdsmall z)
      _ = ε := by ring
  · intro z hz
    exact (hgfixed z (fun h => hz (Or.inr h))).trans (hdfixed z (fun h => hz (Or.inl h)))

/-- The same final map is connected to the initial continuous filling by a
small continuous homotopy. No unjustified regularity at time zero is claimed. -/
theorem exists_relative_patch_filling_homotopy {ι : Type*} [Finite ι]
    (δ : ℂ → Ambient) (f : ι → ℂ → Ambient)
    (hδ : Continuous δ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    {S U N K : Set ℂ} (hS : IsCompact S) (hU : IsOpen U) (hUS : U ⊆ S)
    (hN : IsCompact N) (hNU : N ⊆ U) (hsmooth : ContDiffOn ℝ ∞ δ Nᶜ)
    (himm : ∀ z ∈ S, z ∉ U → Function.Injective (fderiv ℝ δ z))
    (hK : IsCompact K) (hKU : K ⊆ U)
    (L : ι → Set ℂ) (hL : ∀ i, IsCompact (L i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
      Continuous (fun p : ℝ × ℂ => fillingHomotopy δ g p.1 p.2) ∧
      (∀ t ≤ 0, ∀ z, fillingHomotopy δ g t z = δ z) ∧
      (∀ t ≥ 1, ∀ z, fillingHomotopy δ g t z = g z) ∧
      (∀ t z, ‖fillingHomotopy δ g t z - δ z‖ < ε) ∧
      (∀ i, {p : Ambient | p.1 ∈ K ∧ p.2 ∈ L i ∧ g p.1 = f i p.2}.Finite) ∧
      (∀ i p, p.1 ∈ K → g p.1 = f i p.2 →
        Function.Bijective (fderiv ℝ (difference g (f i)) p)) ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ U ∧
        ∀ t z, z ∉ C → fillingHomotopy δ g t =ᶠ[𝓝 z] δ := by
  obtain ⟨g,hg,hgimm,hsmall,hfinite,htransverse,C,hC,hCU,hfixed⟩ :=
    exists_relative_patch_filling δ f hδ hf hS hU hUS hN hNU hsmooth himm hK hKU L hL hε
  refine ⟨g,hg,hgimm,?_,?_,?_,?_,hfinite,htransverse,C,hC,hCU,?_⟩
  · exact (hδ.comp continuous_snd).add
      ((Real.smoothTransition.continuous.comp continuous_fst).smul
        ((hg.continuous.comp continuous_snd).sub (hδ.comp continuous_snd)))
  · intro t ht z
    simp only [fillingHomotopy,Real.smoothTransition.zero_of_nonpos ht,zero_smul,add_zero]
  · intro t ht z
    simp only [fillingHomotopy,Real.smoothTransition.one_of_one_le ht,one_smul,add_sub_cancel]
  · intro t z
    rw [fillingHomotopy,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)).trans_lt
      (hsmall z)
  · intro t z hz
    filter_upwards [hfixed z hz] with y hy
    simp only [fillingHomotopy,hy,sub_self,smul_zero,add_zero]

end Poincare4D.CoreReembedding.ContinuousWhitneyFilling
