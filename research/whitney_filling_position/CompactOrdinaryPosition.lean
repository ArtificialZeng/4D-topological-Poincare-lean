import CompactWhitneySelfPosition
import MixedTriplePosition
import SelfCoincidenceStability
import FinitePointAvoidance
import ProperSelfIntersections
import RelativeCurveAvoidance

/-! Finite two-sided ordinary position on an arbitrary compact disk-shaped
source set. Quantitative self-separation uses a genuine ambient regular
buffer and global C¹ control, rather than assuming convexity or silently
controlling only derivatives at the original compact source points. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Poincare4D.CoreReembedding.CompactOrdinaryPosition
open Set Filter Metric Topology
open WhitneyGeneralPosition
open scoped ContDiff

theorem exists_relative_disk_ordinary_position {ι : Type*} [Finite ι]
    (δ : ℂ → Ambient) (f : ι → ℂ → Ambient)
    (hδ : ContDiff ℝ ∞ δ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hproper : ∀ i, IsProperMap (f i)) {S : Set ℂ} (hS : IsCompact S)
    {W K : Set ℂ} (hW : IsOpen W) (hWS : W ⊆ S)
    (hK : IsCompact K) (hKW : K ⊆ W)
    (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z))
    (hself : ∀ p : Ambient, p.1 ∈ S →
      p.2 ∈ S → p.1 ≠ p.2 → δ p.1 = δ p.2 →
      Function.Bijective (fderiv ℝ (difference δ δ) p))
    (htrans : ∀ i p, p.1 ∈ K → δ p.1 = f i p.2 →
      Function.Bijective (fderiv ℝ (difference δ (f i)) p))
    (hprotected : ∀ i z, z ∈ K → ∀ w ∈ S,
      z ≠ w → w ∉ W → ∀ u, ¬(δ z = f i u ∧ δ w = f i u))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
      (∀ z, ‖g z - δ z‖ < ε) ∧
      (∀ z, ‖fderiv ℝ g z - fderiv ℝ δ z‖ < ε) ∧
      (∀ p : Ambient, p.1 ∈ S →
        p.2 ∈ S → p.1 ≠ p.2 → g p.1 = g p.2 →
        Function.Bijective (fderiv ℝ (difference g g) p)) ∧
      (∃ E : Set ℂ, E.Finite ∧ E ⊆ S ∧
        (∀ z ∈ S \ E, ∀ w ∈ S,
          g w = g z → w = z) ∧
        ∀ i z, z ∈ K → ∀ u, g z = f i u → z ∉ E) ∧
      (∀ i, {p : Ambient | p.1 ∈ K ∧ g p.1 = f i p.2}.Finite) ∧
      (∀ i p, p.1 ∈ K → g p.1 = f i p.2 →
        Function.Bijective (fderiv ℝ (difference g (f i)) p)) ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ W ∧ ∀ z ∉ C, g =ᶠ[𝓝 z] δ := by
  obtain ⟨η₀, hη₀, r, hr, hseparation⟩ :=
    CompactWhitneySelfPosition.exists_uniform_self_separation δ (hδ.of_le (by simp)) hS himm
  let Q : Set Ambient := (S ×ˢ S) ∩ {p | r ≤ dist p.1 p.2}
  have hQ : IsCompact Q := (hS.prod hS).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have hne (p : Ambient) (hp : r ≤ dist p.1 p.2) : p.1 ≠ p.2 := by
    intro he
    rw [he, dist_self] at hp
    exact hr.not_ge hp
  obtain ⟨η₁, hη₁, hselfstable⟩ :=
    hQ.exists_pos_forall_injective_fderiv_self_coincidence_of_norm_sub_lt
      (hδ.of_le (by simp)) (fun p hp he =>
        (hself p hp.1.1 hp.1.2 (hne p hp.2) he).1)
  let L : ι → Set ℂ := fun i => (f i) ⁻¹' cthickening 1 (δ '' K)
  have hL (i : ι) : IsCompact (L i) :=
    (hproper i).isCompact_preimage (hK.image hδ.continuous).cthickening
  obtain ⟨η₂, hη₂, hpatchstable⟩ :=
    SimultaneousWhitneyPosition.exists_uniform_patch_stability δ f hδ hf hK L hL
      (fun i p hp _ he => htrans i p hp he)
  let T : Set Ambient := (K ×ˢ S) ∩ {p | r ≤ dist p.1 p.2}
  have hT : IsCompact T := (hK.prod hS).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  let b := min ε (min η₀ (min η₁ (min η₂ 1)))
  have hb : 0 < b := lt_min hε (lt_min hη₀ (lt_min hη₁ (lt_min hη₂ zero_lt_one)))
  have hbε : b ≤ ε := min_le_left _ _
  have hb₀ : b ≤ η₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hb₁ : b ≤ η₁ := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hb₂ : b ≤ η₂ := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hbunit : b ≤ 1 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨g, hg, hgimm, hgsmall, hgD, hgavoid, C, hC, hCW, hgfixed⟩ :=
    MixedTriplePosition.exists_relative_avoidance_on_compact_pairs
      δ f hδ hf hW hWS himm L hL hT (fun p hp => hne p hp.2)
      (fun i p hp u _ hn => hprotected i p.1 hp.1.1 p.2 hp.1.2 (hne p hp.2)
        (hn.resolve_left (fun hn₁ => hn₁ (hKW hp.1.1))) u) hb
  have hsep := (hseparation g (hg.of_le (by simp))
    (fun z => (hgD z).trans_le hb₀)).2
  have hgself : ∀ p : Ambient, p.1 ∈ S → p.2 ∈ S → p.1 ≠ p.2 →
      g p.1 = g p.2 → Function.Bijective (fderiv ℝ (difference g g) p) := by
    intro p hp₁ hp₂ hpne he
    have hi := hselfstable g
      (fun q _ => ⟨hg.differentiable (by simp) q.1, hg.differentiable (by simp) q.2⟩)
      (fun q _ => ⟨(hgsmall q.1).trans_le hb₁, (hgsmall q.2).trans_le hb₁⟩)
      (fun q _ => ⟨(hgD q.1).trans_le hb₁, (hgD q.2).trans_le hb₁⟩)
      p ⟨⟨hp₁, hp₂⟩, hsep p.1 hp₁ p.2 hp₂ hpne he⟩ he
    exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  have hcapture (i : ι) (z u : ℂ) (hz : z ∈ K) (he : g z = f i u) : u ∈ L i := by
    change f i u ∈ cthickening 1 (δ '' K)
    rw [← he]
    apply mem_cthickening_of_dist_le (g z) (δ z) 1 (δ '' K) ⟨z, hz, rfl⟩
    simpa only [dist_eq_norm] using ((hgsmall z).trans_le hbunit).le
  have hgtrans : ∀ i p, p.1 ∈ K → g p.1 = f i p.2 →
      Function.Bijective (fderiv ℝ (difference g (f i)) p) := by
    intro i p hp he
    exact hpatchstable g hg (fun z => (hgsmall z).trans_le hb₂)
      (fun z => (hgD z).trans_le hb₂) i p hp (hcapture i p.1 p.2 hp he) he
  let P : Set Ambient := {p | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2}
  have hP : P.Finite := hS.finite_selfPairs_of_injective_fderiv_difference
    (hg.of_le (by simp)) hgimm (fun p hp₁ hp₂ hne he => (hgself p hp₁ hp₂ hne he).1)
  refine ⟨g, hg, hgimm, fun z => (hgsmall z).trans_le hbε,
    fun z => (hgD z).trans_le hbε, hgself, ?_, ?_, hgtrans, C, hC, hCW, hgfixed⟩
  · refine ⟨Prod.fst '' P, hP.image Prod.fst, ?_, ?_, ?_⟩
    · rintro z ⟨p, hp, rfl⟩
      exact hp.1
    · intro z hz w hw he
      by_contra hne
      exact hz.2 ⟨(z, w), ⟨hz.1, hw, Ne.symm hne, he.symm⟩, rfl⟩
    · intro i z hz u he hbad
      obtain ⟨p, hp, hpz⟩ := hbad
      have hpk : p.1 ∈ K := hpz ▸ hz
      have hpe : g p.1 = f i u := hpz ▸ he
      exact hgavoid i p ⟨⟨hpk, hp.2.1⟩,
        hsep p.1 hp.1 p.2 hp.2.1 hp.2.2.1 hp.2.2.2⟩ u
        (hcapture i p.1 u hpk hpe) ⟨hpe, hp.2.2.2.symm.trans hpe⟩
  · intro i
    have hdiff : ContDiff ℝ 1 (difference g (f i)) :=
      ((hg.comp contDiff_fst).sub ((hf i).comp contDiff_snd)).of_le (by simp)
    have hfinite := (hK.prod (hL i)).finite_fiber_of_contDiffAt
      hdiff.continuous.continuousOn (0 : Ambient)
      (fun p hp he => ⟨hdiff.contDiffAt,
        (hgtrans i p hp.1 (sub_eq_zero.mp he)).1⟩)
    exact hfinite.subset (fun p hp =>
      ⟨⟨hp.1, hcapture i p.1 p.2 hp.1 hp.2⟩, sub_eq_zero.mpr hp.2⟩)


theorem exists_small_preserving_disk_ordinary_position {ι : Type*} [Finite ι]
    (δ : ℂ → Ambient) (f : ι → ℂ → Ambient)
    (hδ : ContDiff ℝ ∞ δ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hproper : ∀ i, IsProperMap (f i)) {S : Set ℂ} (hS : IsCompact S)
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ S)
    (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z))
    (hself : ∀ p : Ambient, p.1 ∈ S →
      p.2 ∈ S → p.1 ≠ p.2 → δ p.1 = δ p.2 →
      Function.Bijective (fderiv ℝ (difference δ δ) p))
    (htrans : ∀ i p, p.1 ∈ K → δ p.1 = f i p.2 →
      Function.Bijective (fderiv ℝ (difference δ (f i)) p))
    (hordinary : ∀ i z, z ∈ K → ∀ u, δ z = f i u →
      ∀ w ∈ S, δ w = δ z → w = z) :
    ∃ η > 0, ∀ g : ℂ → Ambient, ContDiff ℝ ∞ g →
      (∀ z, ‖g z - δ z‖ < η) →
      (∀ z, ‖fderiv ℝ g z - fderiv ℝ δ z‖ < η) →
      (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
      (∀ p : Ambient, p.1 ∈ S →
        p.2 ∈ S → p.1 ≠ p.2 → g p.1 = g p.2 →
        Function.Bijective (fderiv ℝ (difference g g) p)) ∧
      (∀ i p, p.1 ∈ K → g p.1 = f i p.2 →
        Function.Bijective (fderiv ℝ (difference g (f i)) p)) ∧
      ∀ i z, z ∈ K → ∀ u, g z = f i u →
        ∀ w ∈ S, g w = g z → w = z := by
  obtain ⟨η₀, hη₀, r, hr, hseparation⟩ :=
    CompactWhitneySelfPosition.exists_uniform_self_separation δ (hδ.of_le (by simp)) hS himm
  let Q : Set Ambient := (S ×ˢ S) ∩ {p | r ≤ dist p.1 p.2}
  have hQ : IsCompact Q := (hS.prod hS).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have hne (p : Ambient) (hp : r ≤ dist p.1 p.2) : p.1 ≠ p.2 := by
    intro he
    rw [he, dist_self] at hp
    exact hr.not_ge hp
  obtain ⟨η₁, hη₁, hselfstable⟩ :=
    hQ.exists_pos_forall_injective_fderiv_self_coincidence_of_norm_sub_lt
      (hδ.of_le (by simp)) (fun p hp he =>
        (hself p hp.1.1 hp.1.2 (hne p hp.2) he).1)
  let L : ι → Set ℂ := fun i => (f i) ⁻¹' cthickening 1 (δ '' K)
  have hL (i : ι) : IsCompact (L i) :=
    (hproper i).isCompact_preimage (hK.image hδ.continuous).cthickening
  obtain ⟨η₂, hη₂, hpatchstable⟩ :=
    SimultaneousWhitneyPosition.exists_uniform_patch_stability δ f hδ hf hK L hL
      (fun i p hp _ he => htrans i p hp he)
  let T : Set Ambient := (K ×ˢ S) ∩ {p | r ≤ dist p.1 p.2}
  have hT : IsCompact T := (hK.prod hS).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have havoid : MixedTriplePosition.AvoidOn δ f T L := by
    intro i p hp u _ he
    exact hne p hp.2 (hordinary i p.1 hp.1.1 u he.1 p.2 hp.1.2
      (he.2.trans he.1.symm)).symm
  obtain ⟨η₃, hη₃, havoidstable⟩ :=
    MixedTriplePosition.exists_small_preserving_avoidance δ f hδ.continuous
      (fun i => (hf i).continuous) hT L hL havoid
  let b := min η₀ (min η₁ (min η₂ (min η₃ 1)))
  have hb : 0 < b := lt_min hη₀ (lt_min hη₁ (lt_min hη₂ (lt_min hη₃ zero_lt_one)))
  have hb₀ : b ≤ η₀ := min_le_left _ _
  have hb₁ : b ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hb₂ : b ≤ η₂ := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hb₃ : b ≤ η₃ := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hbunit : b ≤ 1 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨b, hb, ?_⟩
  intro g hg hgsmall hgD
  obtain ⟨hgimm, hsep⟩ := hseparation g (hg.of_le (by simp))
    (fun z => (hgD z).trans_le hb₀)
  have hcapture (i : ι) (z u : ℂ) (hz : z ∈ K) (he : g z = f i u) : u ∈ L i := by
    change f i u ∈ cthickening 1 (δ '' K)
    rw [← he]
    apply mem_cthickening_of_dist_le (g z) (δ z) 1 (δ '' K) ⟨z, hz, rfl⟩
    simpa only [dist_eq_norm] using ((hgsmall z).trans_le hbunit).le
  refine ⟨hgimm, ?_, ?_, ?_⟩
  · intro p hp₁ hp₂ hpne he
    have hi := hselfstable g
      (fun q _ => ⟨hg.differentiable (by simp) q.1, hg.differentiable (by simp) q.2⟩)
      (fun q _ => ⟨(hgsmall q.1).trans_le hb₁, (hgsmall q.2).trans_le hb₁⟩)
      (fun q _ => ⟨(hgD q.1).trans_le hb₁, (hgD q.2).trans_le hb₁⟩)
      p ⟨⟨hp₁, hp₂⟩, hsep p.1 hp₁ p.2 hp₂ hpne he⟩ he
    exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  · intro i p hp he
    exact hpatchstable g hg (fun z => (hgsmall z).trans_le hb₂)
      (fun z => (hgD z).trans_le hb₂) i p hp (hcapture i p.1 p.2 hp he) he
  · intro i z hz u he w hw hwe
    by_contra hne
    exact havoidstable g (fun z => (hgsmall z).trans_le hb₃) i (z, w)
      ⟨⟨hz, hw⟩, hsep z (hKS hz) w hw (Ne.symm hne) hwe.symm⟩ u
      (hcapture i z u hz he) ⟨he, hwe.trans he⟩

/-- Construct one relative disk whose external intersections on a compact
core are ordinary on both source sides. The external surfaces are themselves
proper self-transverse immersions. Their finitely many multiple values in a
uniform compact target region are actually avoided by the final perturbation.
The initial protected disk-branch condition remains explicit. -/
theorem exists_relative_two_sided_ordinary_position {ι : Type*} [Finite ι]
    (δ : ℂ → Ambient) (f : ι → ℂ → Ambient)
    (hδ : ContDiff ℝ ∞ δ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hproper : ∀ i, IsProperMap (f i))
    (hfimm : ∀ i u, Function.Injective (fderiv ℝ (f i) u))
    (hfself : ∀ i (p : ℂ × ℂ), p.1 ≠ p.2 → f i p.1 = f i p.2 →
      Function.Injective (fderiv ℝ (difference (f i) (f i)) p)) {S : Set ℂ} (hS : IsCompact S)
    {W K : Set ℂ} (hW : IsOpen W) (hWS : W ⊆ S)
    (hK : IsCompact K) (hKW : K ⊆ W)
    (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z))
    (hself : ∀ p : Ambient, p.1 ∈ S →
      p.2 ∈ S → p.1 ≠ p.2 → δ p.1 = δ p.2 →
      Function.Bijective (fderiv ℝ (difference δ δ) p))
    (htrans : ∀ i p, p.1 ∈ K → δ p.1 = f i p.2 →
      Function.Bijective (fderiv ℝ (difference δ (f i)) p))
    (hprotected : ∀ i z, z ∈ K → ∀ w ∈ S,
      z ≠ w → w ∉ W → ∀ u, ¬(δ z = f i u ∧ δ w = f i u))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
      (∀ z, ‖g z - δ z‖ < ε) ∧
      (∀ z, ‖fderiv ℝ g z - fderiv ℝ δ z‖ < ε) ∧
      (∀ p : Ambient, p.1 ∈ S →
        p.2 ∈ S → p.1 ≠ p.2 → g p.1 = g p.2 →
        Function.Bijective (fderiv ℝ (difference g g) p)) ∧
      (∃ E : Set ℂ, E.Finite ∧ E ⊆ S ∧
        (∀ z ∈ S \ E, ∀ w ∈ S,
          g w = g z → w = z) ∧
        ∀ i z, z ∈ K → ∀ u, g z = f i u → z ∉ E) ∧
      (∀ i, {p : Ambient | p.1 ∈ K ∧ g p.1 = f i p.2}.Finite) ∧
      (∀ i p, p.1 ∈ K → g p.1 = f i p.2 →
        Function.Bijective (fderiv ℝ (difference g (f i)) p)) ∧
      (∀ i z, z ∈ K → ∀ u, g z = f i u → ∀ v, f i v = f i u → v = u) ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ W ∧ ∀ z ∉ C, g =ᶠ[𝓝 z] δ := by
  obtain ⟨d, hd, hdimm, hdsmall, hdD, hdself, ⟨E₀, hE₀, hE₀S, hdunique,
      hdhit⟩, _, hdtrans, C₀, hC₀, hC₀W, hdfixed⟩ :=
    exists_relative_disk_ordinary_position δ f hδ hf hproper hS
      hW hWS hK hKW himm hself htrans hprotected (half_pos hε)
  have hdordinary : ∀ i z, z ∈ K → ∀ u, d z = f i u →
      ∀ w ∈ S, d w = d z → w = z := by
    intro i z hz u he
    exact hdunique z ⟨hWS (hKW hz), hdhit i z hz u he⟩
  obtain ⟨η, hη, hstable⟩ := exists_small_preserving_disk_ordinary_position
    d f hd hf hproper hS hK (hKW.trans hWS) hdimm hdself hdtrans hdordinary
  let A : Set Ambient := cthickening 1 (d '' K)
  have hA : IsCompact A := (hK.image hd.continuous).cthickening
  let B : ι → Set Ambient := fun i =>
    {y | y ∈ A ∧ ∃ u v, u ≠ v ∧ f i u = y ∧ f i v = y}
  have hB (i : ι) : (B i).Finite ∧
      ∀ u, f i u ∈ A \ B i → ∀ v, f i v = f i u → v = u :=
    (hproper i).finite_doubleValues_of_injective_fderiv_difference
      ((hf i).of_le (by simp)) (hfimm i) (hfself i) hA
  have hBfinite : (⋃ i, B i).Finite := Set.finite_iUnion (fun i => (hB i).1)
  obtain ⟨g, hg, _, hgsmall, hgD, hgavoid, C₁, hC₁, hC₁W, hgfixed⟩ :=
    FinitePointAvoidance.exists_relative_avoiding_countable_set d hd hW hK hKW hWS hdimm
      (⋃ i, B i) hBfinite.countable (lt_min (half_pos hε) (lt_min hη zero_lt_one))
  have hsmallη (z : ℂ) : ‖g z - d z‖ < η :=
    (hgsmall z).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hDη (z : ℂ) : ‖fderiv ℝ g z - fderiv ℝ d z‖ < η :=
    (hgD z).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hgimm, hgself, hgtrans, hgordinary⟩ := hstable g hg hsmallη hDη
  have hcapture (i : ι) (z u : ℂ) (hz : z ∈ K) (he : g z = f i u) : f i u ∈ A := by
    rw [← he]
    apply mem_cthickening_of_dist_le (g z) (d z) 1 (d '' K) ⟨z, hz, rfl⟩
    simpa only [dist_eq_norm] using ((hgsmall z).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))).le
  let P : Set Ambient := {p | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2}
  have hP : P.Finite := hS.finite_selfPairs_of_injective_fderiv_difference
    (hg.of_le (by simp)) hgimm (fun p hp₁ hp₂ hne he => (hgself p hp₁ hp₂ hne he).1)
  refine ⟨g, hg, hgimm, ?_, ?_, hgself, ?_, ?_, hgtrans, ?_,
    C₀ ∪ C₁, hC₀.union hC₁, union_subset hC₀W hC₁W, ?_⟩
  · intro z
    calc
      ‖g z - δ z‖ ≤ ‖g z - d z‖ + ‖d z - δ z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add
        ((hgsmall z).trans_le (min_le_left _ _)) (hdsmall z)
      _ = ε := by ring
  · intro z
    calc
      ‖fderiv ℝ g z - fderiv ℝ δ z‖ ≤
          ‖fderiv ℝ g z - fderiv ℝ d z‖ + ‖fderiv ℝ d z - fderiv ℝ δ z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add
        ((hgD z).trans_le (min_le_left _ _)) (hdD z)
      _ = ε := by ring
  · refine ⟨Prod.fst '' P, hP.image Prod.fst, ?_, ?_, ?_⟩
    · rintro z ⟨p, hp, rfl⟩
      exact hp.1
    · intro z hz w hw he
      by_contra hne
      exact hz.2 ⟨(z, w), ⟨hz.1, hw, Ne.symm hne, he.symm⟩, rfl⟩
    · intro i z hz u he hbad
      obtain ⟨p, hp, hpz⟩ := hbad
      have hpk : p.1 ∈ K := hpz ▸ hz
      have hpe : g p.1 = f i u := hpz ▸ he
      exact hp.2.2.1 (hgordinary i p.1 hpk u hpe p.2 hp.2.1 hp.2.2.2.symm).symm
  · intro i
    have hdiff : ContDiff ℝ 1 (difference g (f i)) :=
      ((hg.comp contDiff_fst).sub ((hf i).comp contDiff_snd)).of_le (by simp)
    have hL : IsCompact ((f i) ⁻¹' A) := (hproper i).isCompact_preimage hA
    have hfinite := (hK.prod hL).finite_fiber_of_contDiffAt
      hdiff.continuous.continuousOn (0 : Ambient)
      (fun p hp he => ⟨hdiff.contDiffAt,
        (hgtrans i p hp.1 (sub_eq_zero.mp he)).1⟩)
    exact hfinite.subset (fun p hp =>
      ⟨⟨hp.1, hcapture i p.1 p.2 hp.1 hp.2⟩, sub_eq_zero.mpr hp.2⟩)
  · intro i z hz u he
    apply (hB i).2 u
    refine ⟨hcapture i z u hz he, ?_⟩
    intro hu
    apply hgavoid z hz
    rw [he]
    exact mem_iUnion.mpr ⟨i, hu⟩
  · intro z hz
    exact (hgfixed z (fun h => hz (Or.inr h))).trans
      (hdfixed z (fun h => hz (Or.inl h)))


/-- The pre-ordinary stability step does not assume initial disk-side
ordinarity. This threshold is consumed by the actual curve-avoidance move. -/
private theorem exists_small_preserving_transverse_position {ι : Type*} [Finite ι]
    (δ : ℂ → Ambient) (f : ι → ℂ → Ambient)
    (hδ : ContDiff ℝ ∞ δ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hproper : ∀ i, IsProperMap (f i)) {S : Set ℂ} (hS : IsCompact S)
    {K : Set ℂ} (hK : IsCompact K)
    (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z))
    (hself : ∀ p : Ambient, p.1 ∈ S → p.2 ∈ S → p.1 ≠ p.2 → δ p.1 = δ p.2 →
      Function.Bijective (fderiv ℝ (difference δ δ) p))
    (htrans : ∀ i p, p.1 ∈ K → δ p.1 = f i p.2 →
      Function.Bijective (fderiv ℝ (difference δ (f i)) p)) :
    ∃ η > 0, ∀ g : ℂ → Ambient, ContDiff ℝ ∞ g →
      (∀ z, ‖g z - δ z‖ < η) →
      (∀ z, ‖fderiv ℝ g z - fderiv ℝ δ z‖ < η) →
      (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
      (∀ p : Ambient, p.1 ∈ S → p.2 ∈ S → p.1 ≠ p.2 → g p.1 = g p.2 →
        Function.Bijective (fderiv ℝ (difference g g) p)) ∧
      (∀ i p, p.1 ∈ K → g p.1 = f i p.2 →
        Function.Bijective (fderiv ℝ (difference g (f i)) p)) := by
  obtain ⟨η₀,hη₀,r,hr,hsepstable⟩ :=
    CompactWhitneySelfPosition.exists_uniform_self_separation δ (hδ.of_le (by simp)) hS himm
  let Q : Set Ambient := (S ×ˢ S) ∩ {p | r ≤ dist p.1 p.2}
  have hQ : IsCompact Q := (hS.prod hS).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have hne (p : Ambient) (hp : r ≤ dist p.1 p.2) : p.1 ≠ p.2 := by
    intro he
    rw [he,dist_self] at hp
    exact hr.not_ge hp
  obtain ⟨η₁,hη₁,hselfstable⟩ :=
    hQ.exists_pos_forall_injective_fderiv_self_coincidence_of_norm_sub_lt
      (hδ.of_le (by simp)) (fun p hp he => (hself p hp.1.1 hp.1.2 (hne p hp.2) he).1)
  let L : ι → Set ℂ := fun i => (f i) ⁻¹' cthickening 1 (δ '' K)
  have hL (i : ι) : IsCompact (L i) :=
    (hproper i).isCompact_preimage (hK.image hδ.continuous).cthickening
  obtain ⟨η₂,hη₂,hpatchstable⟩ :=
    SimultaneousWhitneyPosition.exists_uniform_patch_stability δ f hδ hf hK L hL
      (fun i p hp _ he => htrans i p hp he)
  let b := min η₀ (min η₁ (min η₂ 1))
  have hb : 0 < b := lt_min hη₀ (lt_min hη₁ (lt_min hη₂ zero_lt_one))
  have hb₀ : b ≤ η₀ := min_le_left _ _
  have hb₁ : b ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hb₂ : b ≤ η₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbunit : b ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨b,hb,?_⟩
  intro g hg hgsmall hgD
  obtain ⟨hgimm,hsep⟩ := hsepstable g (hg.of_le (by simp))
    (fun z => (hgD z).trans_le hb₀)
  refine ⟨hgimm,?_,?_⟩
  · intro p hp₁ hp₂ hpne he
    have hi := hselfstable g
      (fun q _ => ⟨hg.differentiable (by simp) q.1,hg.differentiable (by simp) q.2⟩)
      (fun q _ => ⟨(hgsmall q.1).trans_le hb₁,(hgsmall q.2).trans_le hb₁⟩)
      (fun q _ => ⟨(hgD q.1).trans_le hb₁,(hgD q.2).trans_le hb₁⟩)
      p ⟨⟨hp₁,hp₂⟩,hsep p.1 hp₁ p.2 hp₂ hpne he⟩ he
    exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  · intro i p hp he
    have hcapture : p.2 ∈ L i := by
      change f i p.2 ∈ cthickening 1 (δ '' K)
      rw [← he]
      apply mem_cthickening_of_dist_le (g p.1) (δ p.1) 1 (δ '' K) ⟨p.1,hp,rfl⟩
      simpa only [dist_eq_norm] using ((hgsmall p.1).trans_le hbunit).le
    exact hpatchstable g hg (fun z => (hgsmall z).trans_le hb₂)
      (fun z => (hgD z).trans_le hb₂) i p hp hcapture he

/-- The initially unproved mixed protected-triple condition is discharged by
an actual curve-avoidance perturbation, then consumed by the ordinary-position
construction. No boundary value has to have a unique fibre in the whole disk. -/
theorem exists_relative_two_sided_ordinary_position_of_protected_curves {ι κ : Type*} [Finite ι] [Countable κ]
    (δ : ℂ → Ambient) (f : ι → ℂ → Ambient)
    (hδ : ContDiff ℝ ∞ δ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hproper : ∀ i, IsProperMap (f i))
    (hfimm : ∀ i u, Function.Injective (fderiv ℝ (f i) u))
    (hfself : ∀ i (p : ℂ × ℂ), p.1 ≠ p.2 → f i p.1 = f i p.2 →
      Function.Injective (fderiv ℝ (difference (f i) (f i)) p)) {S : Set ℂ} (hS : IsCompact S)
    {W K : Set ℂ} (hW : IsOpen W) (hWS : W ⊆ S)
    (hK : IsCompact K) (hKW : K ⊆ W)
    (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z))
    (hself : ∀ p : Ambient, p.1 ∈ S →
      p.2 ∈ S → p.1 ≠ p.2 → δ p.1 = δ p.2 →
      Function.Bijective (fderiv ℝ (difference δ δ) p))
    (htrans : ∀ i p, p.1 ∈ K → δ p.1 = f i p.2 →
      Function.Bijective (fderiv ℝ (difference δ (f i)) p))
    (γ : κ → ℝ → Ambient) (hγ : ∀ j, Differentiable ℝ (γ j))
    (hprotectedCurve : ∀ i w, w ∈ S → w ∉ W → ∀ u,
      δ w = f i u → ∃ j t, δ w = γ j t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
      (∀ z, ‖g z - δ z‖ < ε) ∧
      (∀ z, ‖fderiv ℝ g z - fderiv ℝ δ z‖ < ε) ∧
      (∀ p : Ambient, p.1 ∈ S →
        p.2 ∈ S → p.1 ≠ p.2 → g p.1 = g p.2 →
        Function.Bijective (fderiv ℝ (difference g g) p)) ∧
      (∃ E : Set ℂ, E.Finite ∧ E ⊆ S ∧
        (∀ z ∈ S \ E, ∀ w ∈ S,
          g w = g z → w = z) ∧
        ∀ i z, z ∈ K → ∀ u, g z = f i u → z ∉ E) ∧
      (∀ i, {p : Ambient | p.1 ∈ K ∧ g p.1 = f i p.2}.Finite) ∧
      (∀ i p, p.1 ∈ K → g p.1 = f i p.2 →
        Function.Bijective (fderiv ℝ (difference g (f i)) p)) ∧
      (∀ i z, z ∈ K → ∀ u, g z = f i u → ∀ v, f i v = f i u → v = u) ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ W ∧ ∀ z ∉ C, g =ᶠ[𝓝 z] δ := by
  obtain ⟨η,hη,hstable⟩ := exists_small_preserving_transverse_position
    δ f hδ hf hproper hS hK himm hself htrans
  obtain ⟨d,hd,hdimm,hdsmall,hdD,hdavoid,C₀,hC₀,hC₀W,hdfixed⟩ :=
    RelativeCurveAvoidance.exists_relative_avoiding_curves δ hδ hW hK hKW hWS himm γ hγ
      (lt_min (half_pos hε) hη)
  obtain ⟨_,hdself,hdtrans⟩ := hstable d hd
    (fun z => (hdsmall z).trans_le (min_le_right _ _))
    (fun z => (hdD z).trans_le (min_le_right _ _))
  have hdprotected : ∀ i z, z ∈ K → ∀ w ∈ S,
      z ≠ w → w ∉ W → ∀ u, ¬(d z = f i u ∧ d w = f i u) := by
    intro i z hz w hw _ hnW u he
    have hwfixed : d w=δ w :=
      (hdfixed w (fun hc => hnW (hC₀W hc))).self_of_nhds
    obtain ⟨j,t,hvalue⟩ := hprotectedCurve i w hw hnW u (hwfixed.symm.trans he.2)
    exact hdavoid z hz j t (he.1.trans (he.2.symm.trans (hwfixed.trans hvalue)))
  obtain ⟨g,hg,hgimm,hgsmall,hgD,hgself,hE,hfinite,hgtrans,hgordinary,
      C₁,hC₁,hC₁W,hgfixed⟩ :=
    exists_relative_two_sided_ordinary_position d f hd hf hproper hfimm hfself hS
      hW hWS hK hKW hdimm hdself hdtrans hdprotected (half_pos hε)
  refine ⟨g,hg,hgimm,?_,?_,hgself,hE,hfinite,hgtrans,hgordinary,
    C₀∪C₁,hC₀.union hC₁,union_subset hC₀W hC₁W,?_⟩
  · intro z
    calc ‖g z-δ z‖ ≤ ‖g z-d z‖+‖d z-δ z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
         _ < ε/2+ε/2 := add_lt_add (hgsmall z) ((hdsmall z).trans_le (min_le_left _ _))
         _ = ε := by ring
  · intro z
    calc ‖fderiv ℝ g z-fderiv ℝ δ z‖ ≤
             ‖fderiv ℝ g z-fderiv ℝ d z‖+‖fderiv ℝ d z-fderiv ℝ δ z‖ :=
               norm_sub_le_norm_sub_add_norm_sub _ _ _
         _ < ε/2+ε/2 := add_lt_add (hgD z) ((hdD z).trans_le (min_le_left _ _))
         _ = ε := by ring
  · intro z hz
    exact (hgfixed z (fun h => hz (Or.inr h))).trans
      (hdfixed z (fun h => hz (Or.inl h)))

end Poincare4D.CoreReembedding.CompactOrdinaryPosition
