import CompactWhitneySelfPosition
import SimultaneousWhitneyPosition

/-! The same finite-patch, self-position and proper-source capture construction
on an arbitrary compact source. This operates on the globally smooth filling
before the cornered half-disk parameter map is composed with it. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Poincare4D.CoreReembedding.CompactSimultaneousPosition
open Set Filter Metric Topology
open WhitneyGeneralPosition
open scoped ContDiff

/-- Keep already arranged external transversality while constructing actual
finite self-position on the entire compact source. -/
theorem exists_relative_simultaneous_position {ι : Type*} [Finite ι]
    (δ : ℂ → Ambient) (f : ι → ℂ → Ambient)
    (hδ : ContDiff ℝ ∞ δ) (hf : ∀ i, ContDiff ℝ ∞ (f i)) 
    {S U : Set ℂ} (hS : IsCompact S) (hU : IsOpen U) (hUS : U ⊆ S)
    (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z))
    (hprotected : ∀ p : Ambient, p.1 ∈ S →
      p.2 ∈ S → p.1 ≠ p.2 → p.1 ∉ U → p.2 ∉ U →
      δ p.1 = δ p.2 → Function.Bijective (fderiv ℝ (difference δ δ) p))
    {K : Set ℂ} (hK : IsCompact K) (L : ι → Set ℂ) (hL : ∀ i, IsCompact (L i))
    (htrans : ∀ i p, p.1 ∈ K → p.2 ∈ L i → δ p.1 = f i p.2 →
      Function.Bijective (fderiv ℝ (difference δ (f i)) p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
      (∀ z, ‖g z - δ z‖ < ε) ∧
      (∀ z, ‖fderiv ℝ g z - fderiv ℝ δ z‖ < ε) ∧
      (∀ p : Ambient, p.1 ∈ S →
        p.2 ∈ S → p.1 ≠ p.2 → g p.1 = g p.2 →
        Function.Bijective (fderiv ℝ (difference g g) p)) ∧
      (∃ E : Set ℂ, E.Finite ∧ E ⊆ S ∧
        ∀ z ∈ S \ E, ∀ w ∈ S,
          g w = g z → w = z) ∧
      (∀ i, {p : Ambient | p.1 ∈ K ∧ p.2 ∈ L i ∧ g p.1 = f i p.2}.Finite) ∧
      (∀ i p, p.1 ∈ K → p.2 ∈ L i → g p.1 = f i p.2 →
        Function.Bijective (fderiv ℝ (difference g (f i)) p)) ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ U ∧ ∀ z ∉ C, g =ᶠ[𝓝 z] δ := by
  obtain ⟨η, hη, hstable⟩ := SimultaneousWhitneyPosition.exists_uniform_patch_stability δ f hδ hf hK L hL htrans
  obtain ⟨g, hg, himm, hsmall, hD, hself, hE, C, hC, hCU, hfixed⟩ :=
    CompactWhitneySelfPosition.exists_relative_finite_self_position
      δ hδ hS hU hUS himm hprotected (lt_min hε hη)
  have htransg := hstable g hg
    (fun z => (hsmall z).trans_le (min_le_right _ _))
    (fun z => (hD z).trans_le (min_le_right _ _))
  refine ⟨g, hg, himm, fun z => (hsmall z).trans_le (min_le_left _ _),
    fun z => (hD z).trans_le (min_le_left _ _), hself, hE, ?_, htransg,
    C, hC, hCU, hfixed⟩
  intro i
  have hdiff : ContDiff ℝ 1 (difference g (f i)) :=
    ((hg.comp contDiff_fst).sub ((hf i).comp contDiff_snd)).of_le (by simp)
  have hfinite := (hK.prod (hL i)).finite_fiber_of_contDiffAt
    hdiff.continuous.continuousOn (0 : Ambient)
    (fun p hp he => ⟨hdiff.contDiffAt,
      (htransg i p hp.1 hp.2 (sub_eq_zero.mp he)).1⟩)
  exact hfinite.subset (fun p hp => ⟨⟨hp.1, hp.2.1⟩, sub_eq_zero.mpr hp.2.2⟩)

/-- Construct immersion, finite self-position and finite transverse external
intersections from a smooth filling immersed only on the protected part.
Properness captures all external source parameters in the final conclusion. -/
theorem exists_relative_simultaneous_filling {ι : Type*} [Finite ι]
    (δ : ℂ → Ambient) (f : ι → ℂ → Ambient)
    (hδ : ContDiff ℝ ∞ δ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hproper : ∀ i, IsProperMap (f i)) 
    {S U K : Set ℂ} (hS : IsCompact S) (hU : IsOpen U) (hUS : U ⊆ S)
    (himm : ∀ z ∈ S, z ∉ U →
      Function.Injective (fderiv ℝ δ z))
    (hprotected : ∀ p : Ambient, p.1 ∈ S →
      p.2 ∈ S → p.1 ≠ p.2 → p.1 ∉ U → p.2 ∉ U →
      δ p.1 = δ p.2 → Function.Bijective (fderiv ℝ (difference δ δ) p))
    (hK : IsCompact K) (hKU : K ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
      (∀ z, ‖g z - δ z‖ < ε) ∧
      (∀ p : Ambient, p.1 ∈ S →
        p.2 ∈ S → p.1 ≠ p.2 → g p.1 = g p.2 →
        Function.Bijective (fderiv ℝ (difference g g) p)) ∧
      (∃ E : Set ℂ, E.Finite ∧ E ⊆ S ∧
        ∀ z ∈ S \ E, ∀ w ∈ S,
          g w = g z → w = z) ∧
      (∀ i, {p : Ambient | p.1 ∈ K ∧ g p.1 = f i p.2}.Finite) ∧
      (∀ i p, p.1 ∈ K → g p.1 = f i p.2 →
        Function.Bijective (fderiv ℝ (difference g (f i)) p)) ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ U ∧ ∀ z ∉ C, g =ᶠ[𝓝 z] δ := by
  obtain ⟨d, hd, hdimm, hdsmall, _, hdtrans, C₀, hC₀, hC₀U, hdfixed⟩ :=
    RelativeWhitneyFilling.exists_relative_patch_filling δ f hδ hf
      hS hU hUS himm hK hKU
      (fun _ => ∅) (fun _ => isCompact_empty) (half_pos hε)
  have hdprotected : ∀ p : Ambient, p.1 ∈ S →
      p.2 ∈ S → p.1 ≠ p.2 → p.1 ∉ U → p.2 ∉ U →
      d p.1 = d p.2 → Function.Bijective (fderiv ℝ (difference d d) p) := by
    intro p hp₁ hp₂ hne hn₁ hn₂ he
    have he₁ := hdfixed p.1 (fun h => hn₁ (hC₀U h))
    have he₂ := hdfixed p.2 (fun h => hn₂ (hC₀U h))
    have hgerm : difference d d =ᶠ[𝓝 p] difference δ δ := by
      filter_upwards [he₁.comp_tendsto continuous_fst.continuousAt,
        he₂.comp_tendsto continuous_snd.continuousAt] with q hq₁ hq₂
      change d q.1 = δ q.1 at hq₁
      change d q.2 = δ q.2 at hq₂
      change d q.1 - d q.2 = δ q.1 - δ q.2
      rw [hq₁, hq₂]
    rw [hgerm.fderiv_eq]
    exact hprotected p hp₁ hp₂ hne hn₁ hn₂
      (he₁.self_of_nhds.symm.trans (he.trans he₂.self_of_nhds))
  let L : ι → Set ℂ := fun i => (f i) ⁻¹' cthickening 1 (d '' K)
  have hL (i : ι) : IsCompact (L i) :=
    (hproper i).isCompact_preimage (hK.image hd.continuous).cthickening
  obtain ⟨g, hg, hgimm, hgsmall, _, hgself, hE, hgfinite, hgtrans, C₁, hC₁, hC₁U, hgfixed⟩ :=
    exists_relative_simultaneous_position d f hd hf hS hU hUS hdimm hdprotected hK L hL
      (fun i p hp _ he => hdtrans i p hp he) (lt_min (half_pos hε) zero_lt_one)
  have hcapture (i : ι) (p : Ambient) (hp : p.1 ∈ K) (he : g p.1 = f i p.2) :
      p.2 ∈ L i := by
    change f i p.2 ∈ cthickening 1 (d '' K)
    rw [← he]
    apply mem_cthickening_of_dist_le (g p.1) (d p.1) 1 (d '' K) ⟨p.1, hp, rfl⟩
    simpa only [dist_eq_norm] using
      ((hgsmall p.1).trans_le (min_le_right (ε / 2) 1)).le
  refine ⟨g, hg, hgimm, ?_, hgself, hE, ?_, ?_,
    C₀ ∪ C₁, hC₀.union hC₁, union_subset hC₀U hC₁U, ?_⟩
  · intro z
    calc
      ‖g z - δ z‖ ≤ ‖g z - d z‖ + ‖d z - δ z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add
        ((hgsmall z).trans_le (min_le_left _ _)) (hdsmall z)
      _ = ε := by ring
  · intro i
    exact (hgfinite i).subset (fun p hp => ⟨hp.1, hcapture i p hp.1 hp.2, hp.2⟩)
  · intro i p hp he
    exact hgtrans i p hp (hcapture i p hp he) he
  · intro z hz
    exact (hgfixed z (fun h => hz (Or.inr h))).trans
      (hdfixed z (fun h => hz (Or.inl h)))

end Poincare4D.CoreReembedding.CompactSimultaneousPosition
