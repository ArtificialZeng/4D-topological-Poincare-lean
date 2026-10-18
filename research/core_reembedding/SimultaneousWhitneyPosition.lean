import ReusableFiniteWhitneySelfPosition
import ContinuousWhitneyFilling
import CoincidenceStability

/-! A single actual disk simultaneously has finite transverse self-coincidences
and transverse coincidences with a finite collection of compact surface patches.
The external transversality is preserved by a quantitative C¹ bound during the
actual relative self-position construction. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Poincare4D.CoreReembedding.SimultaneousWhitneyPosition
open Set Filter Metric Topology
open WhitneyGeneralPosition
open scoped ContDiff

/-- A common C¹ threshold preserves all the existing transverse coincidences
on finitely many compact products of source sets. -/
theorem exists_uniform_patch_stability {ι : Type*} [Finite ι]
    (δ : ℂ → Ambient) (f : ι → ℂ → Ambient)
    (hδ : ContDiff ℝ ∞ δ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    {K : Set ℂ} (hK : IsCompact K) (L : ι → Set ℂ) (hL : ∀ i, IsCompact (L i))
    (htrans : ∀ i p, p.1 ∈ K → p.2 ∈ L i → δ p.1 = f i p.2 →
      Function.Bijective (fderiv ℝ (difference δ (f i)) p)) :
    ∃ η > 0, ∀ g : ℂ → Ambient, ContDiff ℝ ∞ g →
      (∀ z, ‖g z - δ z‖ < η) →
      (∀ z, ‖fderiv ℝ g z - fderiv ℝ δ z‖ < η) →
      ∀ i p, p.1 ∈ K → p.2 ∈ L i → g p.1 = f i p.2 →
        Function.Bijective (fderiv ℝ (difference g (f i)) p) := by
  classical
  let _ := Fintype.ofFinite ι
  have hone (i : ι) := (hK.prod (hL i))
    |>.exists_pos_forall_injective_fderiv_coincidence_of_norm_sub_lt
      (f := δ) (h := f i) (hδ.of_le (by simp)) ((hf i).of_le (by simp))
      (fun p hp he => (htrans i p hp.1 hp.2 he).1)
  choose η hη hstable using hone
  have hcommon : ∀ s : Finset ι, ∃ a > 0, ∀ i ∈ s, a ≤ η i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨a, ha, hbound⟩ := ih
      refine ⟨min (η i) a, lt_min (hη i) ha, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hbound j hj)
  obtain ⟨a, ha, hbound⟩ := hcommon Finset.univ
  refine ⟨a, ha, ?_⟩
  intro g hg hsmall hD i p hpK hpL he
  have hinj := hstable i g (fun p _ => hg.differentiable (by simp) p.1)
    (fun p _ => (hsmall p.1).trans_le (hbound i (Finset.mem_univ i)))
    (fun p _ => (hD p.1).trans_le (hbound i (Finset.mem_univ i))) p ⟨hpK, hpL⟩ he
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- The same relative perturbation arranges self-position and preserves all
previously arranged external transverse coincidences. Both finite sets in
the conclusion are constructed from the resulting map. -/
theorem exists_relative_simultaneous_position {ι : Type*} [Finite ι]
    (δ : ℂ → Ambient) (f : ι → ℂ → Ambient)
    (hδ : ContDiff ℝ ∞ δ) (hf : ∀ i, ContDiff ℝ ∞ (f i)) (R : ℝ)
    {U : Set ℂ} (hU : IsOpen U) (hUS : U ⊆ closedBall (0 : ℂ) R)
    (himm : ∀ z ∈ closedBall (0 : ℂ) R, Function.Injective (fderiv ℝ δ z))
    (hprotected : ∀ p : Ambient, p.1 ∈ closedBall (0 : ℂ) R →
      p.2 ∈ closedBall (0 : ℂ) R → p.1 ≠ p.2 → p.1 ∉ U → p.2 ∉ U →
      δ p.1 = δ p.2 → Function.Bijective (fderiv ℝ (difference δ δ) p))
    {K : Set ℂ} (hK : IsCompact K) (L : ι → Set ℂ) (hL : ∀ i, IsCompact (L i))
    (htrans : ∀ i p, p.1 ∈ K → p.2 ∈ L i → δ p.1 = f i p.2 →
      Function.Bijective (fderiv ℝ (difference δ (f i)) p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ closedBall (0 : ℂ) R, Function.Injective (fderiv ℝ g z)) ∧
      (∀ z, ‖g z - δ z‖ < ε) ∧
      (∀ z, ‖fderiv ℝ g z - fderiv ℝ δ z‖ < ε) ∧
      (∀ p : Ambient, p.1 ∈ closedBall (0 : ℂ) R →
        p.2 ∈ closedBall (0 : ℂ) R → p.1 ≠ p.2 → g p.1 = g p.2 →
        Function.Bijective (fderiv ℝ (difference g g) p)) ∧
      (∃ E : Set ℂ, E.Finite ∧ E ⊆ closedBall (0 : ℂ) R ∧
        ∀ z ∈ closedBall (0 : ℂ) R \ E, ∀ w ∈ closedBall (0 : ℂ) R,
          g w = g z → w = z) ∧
      (∀ i, {p : Ambient | p.1 ∈ K ∧ p.2 ∈ L i ∧ g p.1 = f i p.2}.Finite) ∧
      (∀ i p, p.1 ∈ K → p.2 ∈ L i → g p.1 = f i p.2 →
        Function.Bijective (fderiv ℝ (difference g (f i)) p)) ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ U ∧ ∀ z ∉ C, g =ᶠ[𝓝 z] δ := by
  obtain ⟨η, hη, hstable⟩ := exists_uniform_patch_stability δ f hδ hf hK L hL htrans
  obtain ⟨g, hg, himm, hsmall, hD, hself, hE, C, hC, hCU, hfixed⟩ :=
    ReusableFiniteWhitneySelfPosition.exists_relative_finite_self_position
      δ hδ R hU hUS himm hprotected (lt_min hε hη)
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

/-- Starting from a continuous filling with a smooth immersed protected
region, construct one smooth immersed disk with finite transverse self-pairs
and finite transverse intersections with every proper external surface on the
chosen compact interior core. Properness captures every possible new external
intersection, so the second source parameter is unrestricted in the conclusion. -/
theorem exists_relative_simultaneous_filling {ι : Type*} [Finite ι]
    (δ : ℂ → Ambient) (f : ι → ℂ → Ambient)
    (hδ : Continuous δ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hproper : ∀ i, IsProperMap (f i)) (R : ℝ)
    {U N K : Set ℂ} (hU : IsOpen U) (hUS : U ⊆ closedBall (0 : ℂ) R)
    (hN : IsCompact N) (hNU : N ⊆ U) (hsmooth : ContDiffOn ℝ ∞ δ Nᶜ)
    (himm : ∀ z ∈ closedBall (0 : ℂ) R, z ∉ U →
      Function.Injective (fderiv ℝ δ z))
    (hprotected : ∀ p : Ambient, p.1 ∈ closedBall (0 : ℂ) R →
      p.2 ∈ closedBall (0 : ℂ) R → p.1 ≠ p.2 → p.1 ∉ U → p.2 ∉ U →
      δ p.1 = δ p.2 → Function.Bijective (fderiv ℝ (difference δ δ) p))
    (hK : IsCompact K) (hKU : K ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ closedBall (0 : ℂ) R, Function.Injective (fderiv ℝ g z)) ∧
      (∀ z, ‖g z - δ z‖ < ε) ∧
      (∀ p : Ambient, p.1 ∈ closedBall (0 : ℂ) R →
        p.2 ∈ closedBall (0 : ℂ) R → p.1 ≠ p.2 → g p.1 = g p.2 →
        Function.Bijective (fderiv ℝ (difference g g) p)) ∧
      (∃ E : Set ℂ, E.Finite ∧ E ⊆ closedBall (0 : ℂ) R ∧
        ∀ z ∈ closedBall (0 : ℂ) R \ E, ∀ w ∈ closedBall (0 : ℂ) R,
          g w = g z → w = z) ∧
      (∀ i, {p : Ambient | p.1 ∈ K ∧ g p.1 = f i p.2}.Finite) ∧
      (∀ i p, p.1 ∈ K → g p.1 = f i p.2 →
        Function.Bijective (fderiv ℝ (difference g (f i)) p)) ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ U ∧ ∀ z ∉ C, g =ᶠ[𝓝 z] δ := by
  obtain ⟨d, hd, hdimm, hdsmall, _, hdtrans, C₀, hC₀, hC₀U, hdfixed⟩ :=
    ContinuousWhitneyFilling.exists_relative_patch_filling δ f hδ hf
      (isCompact_closedBall _ _) hU hUS hN hNU hsmooth himm hK hKU
      (fun _ => ∅) (fun _ => isCompact_empty) (half_pos hε)
  have hdprotected : ∀ p : Ambient, p.1 ∈ closedBall (0 : ℂ) R →
      p.2 ∈ closedBall (0 : ℂ) R → p.1 ≠ p.2 → p.1 ∉ U → p.2 ∉ U →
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
    exists_relative_simultaneous_position d f hd hf R hU hUS hdimm hdprotected hK L hL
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

end Poincare4D.CoreReembedding.SimultaneousWhitneyPosition
