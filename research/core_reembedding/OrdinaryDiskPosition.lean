import MixedTriplePosition
import SelfCoincidenceStability

/-! A disk-side ordinary-position construction: external hits on a compact core
avoid every non-unique disk fibre. All conclusions refer to one actual final
map. The initial protected mixed-triple condition is an explicit hypothesis;
deriving it from a Whitney boundary collar is a separate geometric obligation.
No uniqueness of the external surface's own fibres is asserted here. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Poincare4D.CoreReembedding.OrdinaryDiskPosition
open Set Filter Metric Topology
open WhitneyGeneralPosition
open scoped ContDiff

/-- An arbitrarily small relative C¹ perturbation preserves the disk's
self-transversality and external transversality, and makes every external hit
on `K` have a unique preimage on the whole closed disk. The finite exceptional
set is the projection of the final map's actual distinct self-coincidences. -/
theorem exists_relative_disk_ordinary_position {ι : Type*} [Finite ι]
    (δ : ℂ → Ambient) (f : ι → ℂ → Ambient)
    (hδ : ContDiff ℝ ∞ δ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hproper : ∀ i, IsProperMap (f i)) (R : ℝ)
    {W K : Set ℂ} (hW : IsOpen W) (hWS : W ⊆ closedBall (0 : ℂ) R)
    (hK : IsCompact K) (hKW : K ⊆ W)
    (himm : ∀ z ∈ closedBall (0 : ℂ) R, Function.Injective (fderiv ℝ δ z))
    (hself : ∀ p : Ambient, p.1 ∈ closedBall (0 : ℂ) R →
      p.2 ∈ closedBall (0 : ℂ) R → p.1 ≠ p.2 → δ p.1 = δ p.2 →
      Function.Bijective (fderiv ℝ (difference δ δ) p))
    (htrans : ∀ i p, p.1 ∈ K → δ p.1 = f i p.2 →
      Function.Bijective (fderiv ℝ (difference δ (f i)) p))
    (hprotected : ∀ i z, z ∈ K → ∀ w ∈ closedBall (0 : ℂ) R,
      z ≠ w → w ∉ W → ∀ u, ¬(δ z = f i u ∧ δ w = f i u))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ closedBall (0 : ℂ) R, Function.Injective (fderiv ℝ g z)) ∧
      (∀ z, ‖g z - δ z‖ < ε) ∧
      (∀ z, ‖fderiv ℝ g z - fderiv ℝ δ z‖ < ε) ∧
      (∀ p : Ambient, p.1 ∈ closedBall (0 : ℂ) R →
        p.2 ∈ closedBall (0 : ℂ) R → p.1 ≠ p.2 → g p.1 = g p.2 →
        Function.Bijective (fderiv ℝ (difference g g) p)) ∧
      (∃ E : Set ℂ, E.Finite ∧ E ⊆ closedBall (0 : ℂ) R ∧
        (∀ z ∈ closedBall (0 : ℂ) R \ E, ∀ w ∈ closedBall (0 : ℂ) R,
          g w = g z → w = z) ∧
        ∀ i z, z ∈ K → ∀ u, g z = f i u → z ∉ E) ∧
      (∀ i, {p : Ambient | p.1 ∈ K ∧ g p.1 = f i p.2}.Finite) ∧
      (∀ i p, p.1 ∈ K → g p.1 = f i p.2 →
        Function.Bijective (fderiv ℝ (difference g (f i)) p)) ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ W ∧ ∀ z ∉ C, g =ᶠ[𝓝 z] δ := by
  obtain ⟨η₀, hη₀, r, hr, hseparation⟩ :=
    FoundationApplications.exists_uniform_self_separation δ (hδ.of_le (by simp)) R himm
  let S := closedBall (0 : ℂ) R
  have hS : IsCompact S := isCompact_closedBall _ _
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
    (fun z _ => (hgD z).trans_le hb₀)).2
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

end Poincare4D.CoreReembedding.OrdinaryDiskPosition
