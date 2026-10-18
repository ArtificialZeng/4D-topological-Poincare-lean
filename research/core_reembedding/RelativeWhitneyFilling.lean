import RelativeWhitneyImmersion
import WhitneyFinitePatchPosition

/-! Construct a compactly supported, arbitrarily small, boundary-germ-fixed
immersed replacement of an initial smooth filling. The initial filling is
required to be immersed only at the protected points of the compact working
set. The cutoff and its support are constructed, not supplied as geometric
input. This is a local ambient-chart input to the Whitney-disk construction;
it does not assert the existence of a filling of an arbitrary Whitney loop. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.CoreReembedding.RelativeWhitneyFilling
open Set Filter Metric Topology
open WhitneyGeneralPosition RelativeWhitneyImmersion
open scoped ContDiff

theorem exists_interior_cutoff {K U : Set ℂ} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ ρ : ℂ → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      tsupport ρ ⊆ U ∧ (∀ z, 0 ≤ ρ z ∧ ρ z ≤ 1) ∧
      ∀ z ∈ K, ρ =ᶠ[𝓝 z] (fun _ => 1) := by
  obtain ⟨r,hr,hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨ρ,hρ,hbound,hsupp,hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' hr (half_lt_self hr) K)
  have hts : tsupport ρ ⊆ cthickening r K := by
    rw [tsupport,hsupp]
    exact closure_thickening_subset_cthickening r K
  refine ⟨ρ,hρ,?_,hts.trans hrU,fun z => hbound ⟨z,rfl⟩,?_⟩
  · exact (hK.cthickening).of_isClosed_subset (isClosed_tsupport ρ) hts
  · intro z hz
    filter_upwards [(isOpen_thickening : IsOpen (thickening (r/2) K)).mem_nhds
      (self_subset_thickening (half_pos hr) K hz)] with y hy
    exact (hone y).mp (thickening_subset_cthickening (r/2) K hy)

theorem norm_cutoffAffine_sub_le (δ : ℂ → Ambient) (ρ : ℂ → ℝ)
    (v w : Ambient) (z : ℂ) (hρ : 0 ≤ ρ z ∧ ρ z ≤ 1) :
    ‖cutoffAffine δ ρ v w z - δ z‖ ≤ ‖z‖ * (‖v‖ + ‖w‖) := by
  rw [cutoffAffine,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg hρ.1]
  calc
    ρ z * ‖z.re • v + z.im • w‖ ≤ ‖z.re • v + z.im • w‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hρ.2
    _ ≤ ‖z.re • v‖ + ‖z.im • w‖ := norm_add_le _ _
    _ = |z.re| * ‖v‖ + |z.im| * ‖w‖ := by simp only [norm_smul,Real.norm_eq_abs]
    _ ≤ ‖z‖ * ‖v‖ + ‖z‖ * ‖w‖ := add_le_add
      (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (norm_nonneg _))
    _ = ‖z‖ * (‖v‖ + ‖w‖) := by ring

/-- Every critical point on the compact working set is removed by a small
perturbation supported in the prescribed open region. The actual boundary
germ outside that region is preserved. -/
theorem exists_immersed_filling (δ : ℂ → Ambient) (hδ : ContDiff ℝ ∞ δ)
    {S U : Set ℂ} (hS : IsCompact S) (hU : IsOpen U)
    (himm : ∀ z ∈ S, z ∉ U → Function.Injective (fderiv ℝ δ z))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
      (∀ z, ‖g z - δ z‖ < ε) ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ U ∧
        ∀ z ∉ C, g =ᶠ[𝓝 z] δ := by
  let K : Set ℂ := S ∩ {z | ¬ Function.Injective (fderiv ℝ δ z)}
  have hD : ContDiff ℝ ∞ (fderiv ℝ δ) := hδ.fderiv_right (by simp)
  have hK : IsCompact K := hS.inter_right
    (ContinuousLinearMap.isOpen_injective.preimage hD.continuous).isClosed_compl
  have hKU : K ⊆ U := by
    intro z hz
    by_contra hn
    exact hz.2 (himm z hz.1 hn)
  obtain ⟨ρ,hρ,hsupp,hsuppU,hbound,hplateau⟩ := exists_interior_cutoff hK hU hKU
  obtain ⟨R,hR,hRbound⟩ := hsupp.isBounded.exists_pos_norm_le
  let η : ℝ := ε / (2*(R+1))
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨v,w,hv,hw,hgdiff,hgimm,hfixed⟩ :=
    exists_relative_immersion δ ρ hδ hρ hsupp hS.isClosed
      (fun z hz hnot => by
        by_contra hn
        exact hnot ⟨hz,hn⟩) hplateau hη
  refine ⟨cutoffAffine δ ρ v w,hgdiff,hgimm,?_,tsupport ρ,hsupp,hsuppU,hfixed⟩
  intro z
  by_cases hz : z ∈ tsupport ρ
  · calc
      ‖cutoffAffine δ ρ v w z - δ z‖ ≤ ‖z‖ * (‖v‖+‖w‖) :=
        norm_cutoffAffine_sub_le δ ρ v w z (hbound z)
      _ ≤ R * (‖v‖+‖w‖) := mul_le_mul_of_nonneg_right
        (hRbound z hz) (add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ < R * (η+η) := mul_lt_mul_of_pos_left (add_lt_add hv hw) hR
      _ < ε := by dsimp [η]; field_simp; nlinarith
  · rw [(hfixed z hz).self_of_nhds,sub_self,norm_zero]
    exact hε

/-- The immersed replacement is actually consumed by the finite-patch
general-position theorem. No initial immersion in the permitted interior,
finite intersection set, or transverse final derivative is assumed. -/
theorem exists_relative_patch_filling {ι : Type*} [Finite ι]
    (δ : ℂ → Ambient) (f : ι → ℂ → Ambient)
    (hδ : ContDiff ℝ ∞ δ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    {S U K : Set ℂ} (hS : IsCompact S) (hU : IsOpen U) (hUS : U ⊆ S)
    (himm : ∀ z ∈ S, z ∉ U → Function.Injective (fderiv ℝ δ z))
    (hK : IsCompact K) (hKU : K ⊆ U)
    (L : ι → Set ℂ) (hL : ∀ i, IsCompact (L i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
      (∀ z, ‖g z - δ z‖ < ε) ∧
      (∀ i, {p : Ambient | p.1 ∈ K ∧ p.2 ∈ L i ∧ g p.1 = f i p.2}.Finite) ∧
      (∀ i p, p.1 ∈ K → g p.1 = f i p.2 →
        Function.Bijective (fderiv ℝ (difference g (f i)) p)) ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ U ∧
        ∀ z ∉ C, g =ᶠ[𝓝 z] δ := by
  obtain ⟨g₀,hg₀,himm₀,hsmall₀,C₀,hC₀,hC₀U,hfixed₀⟩ :=
    exists_immersed_filling δ hδ hS hU himm (half_pos hε)
  obtain ⟨ρ,hρ,hsupp,hsuppU,hbound,hplateau⟩ := exists_interior_cutoff hK hU hKU
  obtain ⟨v,hv,hH,hHimm,hstart,hend,hstationary,hfinite,htransverse⟩ :=
    WhitneyFinitePatchPosition.exists_relative_regular_patch_position g₀ f ρ hg₀ hf hρ
      hsupp (hsuppU.trans hUS) himm₀ hK L hL hplateau (half_pos hε)
  let g : ℂ → Ambient := perturb g₀ ρ v
  have he : homotopy g₀ ρ v 1 = g := funext (hend 1 (by norm_num))
  have hg : ContDiff ℝ ∞ g := hg₀.sub (hρ.smul contDiff_const)
  refine ⟨g,hg,?_,?_,?_,?_,C₀ ∪ tsupport ρ,hC₀.union hsupp,
    union_subset hC₀U hsuppU,?_⟩
  · simpa only [he] using hHimm 1
  · intro z
    have hstep : ‖g z - g₀ z‖ ≤ ‖v‖ := by
      change ‖(g₀ z - ρ z • v) - g₀ z‖ ≤ ‖v‖
      rw [sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (hbound z).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hbound z).2
    calc
      ‖g z - δ z‖ ≤ ‖g z - g₀ z‖ + ‖g₀ z - δ z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε/2 + ε/2 := add_lt_add (hstep.trans_lt hv) (hsmall₀ z)
      _ = ε := by ring
  · simpa only [he] using hfinite
  · simpa only [he] using htransverse
  · intro z hz
    have hz₀ : z ∉ C₀ := fun h => hz (Or.inl h)
    have hzρ : z ∉ tsupport ρ := fun h => hz (Or.inr h)
    filter_upwards [hfixed₀ z hz₀,
      (isClosed_tsupport ρ).isOpen_compl.mem_nhds hzρ] with y hy hyρ
    simp only [g,perturb,hy,image_eq_zero_of_notMem_tsupport hyρ,zero_smul,sub_zero]

def fillingHomotopy (δ g : ℂ → Ambient) (t : ℝ) (z : ℂ) : Ambient :=
  δ z + Real.smoothTransition t • (g z - δ z)

/-- The constructed disk is joined to the initial filling by a genuine
jointly smooth, arbitrarily small homotopy, stationary near every protected
source point. This is not claimed to be a regular homotopy: the initial
filling may have critical points. -/
theorem exists_relative_patch_filling_homotopy {ι : Type*} [Finite ι]
    (δ : ℂ → Ambient) (f : ι → ℂ → Ambient)
    (hδ : ContDiff ℝ ∞ δ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    {S U K : Set ℂ} (hS : IsCompact S) (hU : IsOpen U) (hUS : U ⊆ S)
    (himm : ∀ z ∈ S, z ∉ U → Function.Injective (fderiv ℝ δ z))
    (hK : IsCompact K) (hKU : K ⊆ U)
    (L : ι → Set ℂ) (hL : ∀ i, IsCompact (L i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => fillingHomotopy δ g p.1 p.2) ∧
      (∀ t ≤ 0, ∀ z, fillingHomotopy δ g t z = δ z) ∧
      (∀ t ≥ 1, ∀ z, fillingHomotopy δ g t z = g z) ∧
      (∀ t z, ‖fillingHomotopy δ g t z - δ z‖ < ε) ∧
      (∀ i, {p : Ambient | p.1 ∈ K ∧ p.2 ∈ L i ∧ g p.1 = f i p.2}.Finite) ∧
      (∀ i p, p.1 ∈ K → g p.1 = f i p.2 →
        Function.Bijective (fderiv ℝ (difference g (f i)) p)) ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ U ∧
        ∀ t z, z ∉ C → fillingHomotopy δ g t =ᶠ[𝓝 z] δ := by
  obtain ⟨g,hg,hgimm,hsmall,hfinite,htransverse,C,hC,hCU,hfixed⟩ :=
    exists_relative_patch_filling δ f hδ hf hS hU hUS himm hK hKU L hL hε
  refine ⟨g,hg,hgimm,?_,?_,?_,?_,hfinite,htransverse,C,hC,hCU,?_⟩
  · exact (hδ.comp contDiff_snd).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
        ((hg.comp contDiff_snd).sub (hδ.comp contDiff_snd)))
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

end Poincare4D.CoreReembedding.RelativeWhitneyFilling
