import DoubleCutoffPerturbation
import CountableImageAvoidance
import CompactTripleAvoidance

/-! Actual mixed-triple avoidance for pairs of movable disk branches.
The two evaluations belong to the same perturbed disk. Compact previous
avoidance regions are retained, enabling finite pair-region assembly.
Protected boundary branches are not asserted to be covered by this result. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Poincare4D.CoreReembedding.MixedTriplePosition
open Set Filter Metric Topology
open WhitneyGeneralPosition DoubleCutoffPerturbation
open scoped ContDiff

def AvoidOn {ι : Type*} (δ : ℂ → Ambient) (f : ι → ℂ → Ambient)
    (T : Set Ambient) (L : ι → Set ℂ) : Prop :=
  ∀ i p, p ∈ T → ∀ u ∈ L i, ¬(δ p.1 = f i u ∧ δ p.2 = f i u)

private theorem exists_common_bound {ι : Type*} [Finite ι]
    (η : ι → ℝ) (hη : ∀ i, 0 < η i) : ∃ a > 0, ∀ i, a ≤ η i := by
  classical
  let _ := Fintype.ofFinite ι
  have hfinite : ∀ s : Finset ι, ∃ a > 0, ∀ i ∈ s, a ≤ η i := by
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
  obtain ⟨a, ha, hbound⟩ := hfinite Finset.univ
  exact ⟨a, ha, fun i => hbound i (Finset.mem_univ i)⟩

/-- Two independent arbitrarily small translations prevent two disk values
from simultaneously meeting any of a countable family of external surfaces.
The source dimension is six and the joint translation dimension is eight. -/
theorem exists_small_avoiding_pair_translations {ι : Type*} [Countable ι]
    (δ : ℂ → Ambient) (f : ι → ℂ → Ambient)
    (hδ : Differentiable ℝ δ) (hf : ∀ i, Differentiable ℝ (f i))
    {η : ℝ} (hη : 0 < η) :
    ∃ v : Ambient × Ambient, ‖v‖ < η ∧
      ∀ i (p : Ambient) u, ¬(δ p.1 - v.1 = f i u ∧ δ p.2 - v.2 = f i u) := by
  let D : ι → Ambient × ℂ → Ambient × Ambient :=
    fun i p => (δ p.1.1 - f i p.2, δ p.1.2 - f i p.2)
  have hD (i : ι) : Differentiable ℝ (D i) :=
    ((hδ.comp (differentiable_fst.comp differentiable_fst)).sub
      ((hf i).comp differentiable_snd)).prodMk
      ((hδ.comp (differentiable_snd.comp differentiable_fst)).sub
        ((hf i).comp differentiable_snd))
  have hdim : Module.finrank ℝ (Ambient × ℂ) < Module.finrank ℝ (Ambient × Ambient) := by
    norm_num [Ambient, Module.finrank_prod, Complex.finrank_real_complex]
  obtain ⟨v, hv, havoid⟩ := exists_norm_sub_lt_forall_ne_of_finrank_lt hD hdim 0 hη
  refine ⟨v, by simpa only [sub_zero] using hv, ?_⟩
  intro i p u he
  apply havoid i (p, u)
  apply Prod.ext
  · change δ p.1 - f i u = v.1
    rw [← he.1]
    abel
  · change δ p.2 - f i u = v.2
    rw [← he.2]
    abel

/-- The two genuine cutoffs distinguish any distinct pair of movable points
on an actual open neighborhood of that pair. -/
theorem exists_double_separating_cutoffs {W : Set ℂ} (hW : IsOpen W)
    (p : Ambient) (hfirst : p.1 ∈ W) (hsecond : p.2 ∈ W) (hne : p.1 ≠ p.2) :
    ∃ ρ₀ ρ₁ : ℂ → ℝ,
      ContDiff ℝ ∞ ρ₀ ∧ ContDiff ℝ ∞ ρ₁ ∧
      HasCompactSupport ρ₀ ∧ HasCompactSupport ρ₁ ∧
      tsupport ρ₀ ⊆ W ∧ tsupport ρ₁ ⊆ W ∧
      (∀ z, 0 ≤ ρ₀ z ∧ ρ₀ z ≤ 1) ∧ (∀ z, 0 ≤ ρ₁ z ∧ ρ₁ z ≤ 1) ∧
      ∃ U : Set Ambient, IsOpen U ∧ p ∈ U ∧
        ∀ q ∈ U, ρ₀ q.1 = 1 ∧ ρ₁ q.1 = 0 ∧ ρ₀ q.2 = 0 ∧ ρ₁ q.2 = 1 := by
  obtain ⟨ρ₀, hρ₀, hc₀, hs₀, hb₀, U₀, hU₀, hp₀, hl₀, hr₀⟩ :=
    WhitneySelfPosition.exists_separating_pair_cutoff hW p hfirst hne
  obtain ⟨ρ₁, hρ₁, hc₁, hs₁, hb₁, U₁, hU₁, hp₁, hl₁, hr₁⟩ :=
    WhitneySelfPosition.exists_separating_pair_cutoff hW (p.2, p.1) hsecond hne.symm
  refine ⟨ρ₀, ρ₁, hρ₀, hρ₁, hc₀, hc₁, hs₀, hs₁, hb₀, hb₁,
    U₀ ∩ Prod.swap ⁻¹' U₁, hU₀.inter (hU₁.preimage continuous_swap), ⟨hp₀, hp₁⟩, ?_⟩
  intro q hq
  exact ⟨hl₀ q hq.1, hr₁ (q.2, q.1) hq.2, hr₀ q hq.1, hl₁ (q.2, q.1) hq.2⟩

/-- Earlier mixed-triple avoidance on compact pair and external source sets
is stable under one common C0 bound for the entire finite family. -/
theorem exists_small_preserving_avoidance {ι : Type*} [Finite ι]
    (δ : ℂ → Ambient) (f : ι → ℂ → Ambient)
    (hδ : Continuous δ) (hf : ∀ i, Continuous (f i))
    {T : Set Ambient} (hT : IsCompact T) (L : ι → Set ℂ) (hL : ∀ i, IsCompact (L i))
    (havoid : AvoidOn δ f T L) :
    ∃ η > 0, ∀ g : ℂ → Ambient, (∀ z, ‖g z - δ z‖ < η) → AvoidOn g f T L := by
  have hone (i : ι) := (hT.prod (hL i))
    |>.exists_pos_forall_not_coincidence_triple_of_norm_sub_lt hδ (hf i)
      (fun p hp => havoid i p.1 hp.1 p.2 hp.2)
  choose η hη hstable using hone
  obtain ⟨a, ha, hbound⟩ := exists_common_bound η hη
  refine ⟨a, ha, ?_⟩
  intro g hg i p hp u hu
  exact hstable i g (fun p _ => (hg p.1.1).trans_le (hbound i))
    (fun p _ => (hg p.1.2).trans_le (hbound i)) (p, u) ⟨hp, hu⟩

/-- One actual small smooth relative perturbation excludes new mixed triples
on a separated pair region while retaining every old compact avoidance region. -/
theorem exists_avoiding_perturbation_on_pair_region {ι : Type*} [Finite ι]
    (δ : ℂ → Ambient) (f : ι → ℂ → Ambient) (ρ₀ ρ₁ : ℂ → ℝ)
    (hδ : ContDiff ℝ ∞ δ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hρ₀ : ContDiff ℝ ∞ ρ₀) (hρ₁ : ContDiff ℝ ∞ ρ₁)
    (hc₀ : HasCompactSupport ρ₀) (hc₁ : HasCompactSupport ρ₁)
    (hb₀ : ∀ z, 0 ≤ ρ₀ z ∧ ρ₀ z ≤ 1) (hb₁ : ∀ z, 0 ≤ ρ₁ z ∧ ρ₁ z ≤ 1)
    {S : Set ℂ} (hs₀ : tsupport ρ₀ ⊆ S) (hs₁ : tsupport ρ₁ ⊆ S)
    (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z))
    {T U : Set Ambient} (hT : IsCompact T)
    (L : ι → Set ℂ) (hL : ∀ i, IsCompact (L i)) (havoid : AvoidOn δ f T L)
    (hplateau : ∀ p ∈ U, ρ₀ p.1 = 1 ∧ ρ₁ p.1 = 0 ∧ ρ₀ p.2 = 0 ∧ ρ₁ p.2 = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
      (∀ z, ‖g z - δ z‖ < ε) ∧
      (∀ z, ‖fderiv ℝ g z - fderiv ℝ δ z‖ < ε) ∧
      (∀ z ∉ tsupport ρ₀ ∪ tsupport ρ₁, g =ᶠ[𝓝 z] δ) ∧
      AvoidOn g f T L ∧ AvoidOn g f U L := by
  obtain ⟨κ, hκ, hstable⟩ := exists_small_preserving_avoidance δ f hδ.continuous
    (fun i => (hf i).continuous) hT L hL havoid
  obtain ⟨η, hη, hsmall⟩ := exists_small_immersed_doublePerturbation δ ρ₀ ρ₁
    hδ hρ₀ hρ₁ hc₀ hc₁ hb₀ hb₁ hs₀ hs₁ himm (lt_min hε hκ)
  obtain ⟨v, hv, hnew⟩ := exists_small_avoiding_pair_translations δ f
    (hδ.differentiable (by simp)) (fun i => (hf i).differentiable (by simp)) hη
  obtain ⟨hg, hgimm, hgsmall, hgD, hgfixed⟩ := hsmall v hv
  refine ⟨doublePerturb δ ρ₀ ρ₁ v.1 v.2, hg, hgimm,
    fun z => (hgsmall z).trans_le (min_le_left _ _),
    fun z => (hgD z).trans_le (min_le_left _ _), hgfixed,
    hstable _ (fun z => (hgsmall z).trans_le (min_le_right _ _)), ?_⟩
  intro i p hp u _ he
  obtain ⟨h00, h10, h01, h11⟩ := hplateau p hp
  apply hnew i p u
  simpa only [doublePerturb, h00, h10, h01, h11, one_smul, zero_smul, sub_zero] using he

/-- Finite source-pair induction, keeping all previously achieved avoidance
on compact regions and summing genuine value and derivative error bounds. -/
theorem exists_avoidance_on_finite_regions {ι κ : Type*} [Finite ι] (s : Finset κ)
    (δ : ℂ → Ambient) (f : ι → ℂ → Ambient)
    (hδ : ContDiff ℝ ∞ δ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    {S W : Set ℂ} (hWS : W ⊆ S)
    (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z))
    (L : ι → Set ℂ) (hL : ∀ i, IsCompact (L i))
    {B : Set Ambient} (hB : IsCompact B) (hbase : AvoidOn δ f B L)
    (ρ₀ ρ₁ : κ → ℂ → ℝ) (A U : κ → Set Ambient)
    (hρ₀ : ∀ j, ContDiff ℝ ∞ (ρ₀ j)) (hρ₁ : ∀ j, ContDiff ℝ ∞ (ρ₁ j))
    (hc₀ : ∀ j, HasCompactSupport (ρ₀ j)) (hc₁ : ∀ j, HasCompactSupport (ρ₁ j))
    (hs₀ : ∀ j, tsupport (ρ₀ j) ⊆ W) (hs₁ : ∀ j, tsupport (ρ₁ j) ⊆ W)
    (hb₀ : ∀ j z, 0 ≤ ρ₀ j z ∧ ρ₀ j z ≤ 1)
    (hb₁ : ∀ j z, 0 ≤ ρ₁ j z ∧ ρ₁ j z ≤ 1)
    (hA : ∀ j, IsCompact (A j)) (hAU : ∀ j, A j ⊆ U j)
    (hplateau : ∀ j p, p ∈ U j →
      ρ₀ j p.1 = 1 ∧ ρ₁ j p.1 = 0 ∧ ρ₀ j p.2 = 0 ∧ ρ₁ j p.2 = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
      (∀ z, ‖g z - δ z‖ < ε) ∧
      (∀ z, ‖fderiv ℝ g z - fderiv ℝ δ z‖ < ε) ∧
      AvoidOn g f B L ∧ (∀ j ∈ s, AvoidOn g f (A j) L) ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ W ∧ ∀ z ∉ C, g =ᶠ[𝓝 z] δ := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty =>
    refine ⟨δ, hδ, himm, ?_, ?_, hbase, by simp, ∅, isCompact_empty, empty_subset _, ?_⟩
    · intro z; simpa using hε
    · intro z; simpa using hε
    · intro z _; exact Filter.EventuallyEq.rfl
  | @insert j s hj ih =>
    obtain ⟨d, hd, hdimm, hdsmall, hdD, hdbase, hdavoid, C₀, hC₀, hC₀W, hdfixed⟩ :=
      ih (half_pos hε)
    have hT : IsCompact (B ∪ ⋃ k ∈ s, A k) :=
      hB.union (s.finite_toSet.isCompact_biUnion (fun k _ => hA k))
    have havoid : AvoidOn d f (B ∪ ⋃ k ∈ s, A k) L := by
      intro i p hp u hu
      rcases hp with hp | hp
      · exact hdbase i p hp u hu
      · obtain ⟨k, hk, hp⟩ := mem_iUnion₂.mp hp
        exact hdavoid k hk i p hp u hu
    obtain ⟨g, hg, hgimm, hgsmall, hgD, hgfixed, hgold, hgnew⟩ :=
      exists_avoiding_perturbation_on_pair_region d f (ρ₀ j) (ρ₁ j) hd hf
        (hρ₀ j) (hρ₁ j) (hc₀ j) (hc₁ j) (hb₀ j) (hb₁ j)
        ((hs₀ j).trans hWS) ((hs₁ j).trans hWS) hdimm hT L hL havoid
        (hplateau j) (half_pos hε)
    refine ⟨g, hg, hgimm, ?_, ?_, fun i p hp => hgold i p (Or.inl hp), ?_,
      C₀ ∪ (tsupport (ρ₀ j) ∪ tsupport (ρ₁ j)), hC₀.union ((hc₀ j).union (hc₁ j)),
      union_subset hC₀W (union_subset (hs₀ j) (hs₁ j)), ?_⟩
    · intro z
      have h := (norm_sub_le_norm_sub_add_norm_sub (g z) (d z) (δ z)).trans_lt
        (add_lt_add (hgsmall z) (hdsmall z))
      simpa using h
    · intro z
      have h := (norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ g z) (fderiv ℝ d z)
        (fderiv ℝ δ z)).trans_lt (add_lt_add (hgD z) (hdD z))
      simpa using h
    · intro k hk i p hp
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hgnew i p (hAU k hp)
      · exact hgold i p (Or.inr (mem_iUnion₂.mpr ⟨k, hk, hp⟩))
    · intro z hz
      exact (hgfixed z (fun h => hz (Or.inr h))).trans
        (hdfixed z (fun h => hz (Or.inl h)))

/-- On an arbitrary compact set of distinct pairs with both sources movable,
all mixed triples with the given compact external patches can be removed.
All cutoffs, the finite cover, and the final perturbation are constructed. -/
theorem exists_avoidance_on_movable_pairs {ι : Type*} [Finite ι]
    (δ : ℂ → Ambient) (f : ι → ℂ → Ambient)
    (hδ : ContDiff ℝ ∞ δ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    {S W : Set ℂ} (hW : IsOpen W) (hWS : W ⊆ S)
    (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z))
    (L : ι → Set ℂ) (hL : ∀ i, IsCompact (L i))
    {B T : Set Ambient} (hB : IsCompact B) (hbase : AvoidOn δ f B L)
    (hT : IsCompact T) (hfirst : ∀ p ∈ T, p.1 ∈ W) (hsecond : ∀ p ∈ T, p.2 ∈ W)
    (hne : ∀ p ∈ T, p.1 ≠ p.2) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
      (∀ z, ‖g z - δ z‖ < ε) ∧
      (∀ z, ‖fderiv ℝ g z - fderiv ℝ δ z‖ < ε) ∧
      AvoidOn g f B L ∧ AvoidOn g f T L ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ W ∧ ∀ z ∉ C, g =ᶠ[𝓝 z] δ := by
  classical
  choose ρ₀ ρ₁ hρ₀ hρ₁ hc₀ hc₁ hs₀ hs₁ hb₀ hb₁ U hU hpU hplateau using
    fun p : T => exists_double_separating_cutoffs hW p
      (hfirst p p.property) (hsecond p p.property) (hne p p.property)
  choose r hr hball using fun p : T => Metric.isOpen_iff.mp (hU p) p (hpU p)
  let A : T → Set Ambient := fun p => T ∩ closedBall (p : Ambient) (r p / 2)
  have hA (p : T) : IsCompact (A p) := hT.inter_right isClosed_closedBall
  have hAU (p : T) : A p ⊆ U p := by
    intro q hq
    exact hball p ((mem_closedBall.mp hq.2).trans_lt (half_lt_self (hr p)))
  have hcover : T ⊆ ⋃ p : T, ball (p : Ambient) (r p / 2) := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, mem_ball_self (half_pos (hr ⟨p, hp⟩))⟩
  obtain ⟨s, hscover⟩ := hT.elim_finite_subcover
    (fun p : T => ball (p : Ambient) (r p / 2)) (fun _ => isOpen_ball) hcover
  obtain ⟨g, hg, hgimm, hgsmall, hgD, hgbase, hgavoid, C, hC, hCW, hgfixed⟩ :=
    exists_avoidance_on_finite_regions s δ f hδ hf hWS himm L hL hB hbase
      ρ₀ ρ₁ A U hρ₀ hρ₁ hc₀ hc₁ hs₀ hs₁ hb₀ hb₁ hA hAU hplateau hε
  refine ⟨g, hg, hgimm, hgsmall, hgD, hgbase, ?_, C, hC, hCW, hgfixed⟩
  intro i p hp u hu
  obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.mp (hscover hp)
  exact hgavoid j hj i p ⟨hp, ball_subset_closedBall hpj⟩ u hu

/-- Relative mixed-triple avoidance on a compact distinct-pair set. Pairs
with at least one protected source must initially avoid the external patches.
This is an explicit initial geometric hypothesis, not a conclusion supplied
for the unknown final map. Its verification at Whitney boundary collars is
a separate geometric obligation. -/
theorem exists_relative_avoidance_on_compact_pairs {ι : Type*} [Finite ι]
    (δ : ℂ → Ambient) (f : ι → ℂ → Ambient)
    (hδ : ContDiff ℝ ∞ δ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    {S W : Set ℂ} (hW : IsOpen W) (hWS : W ⊆ S)
    (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z))
    (L : ι → Set ℂ) (hL : ∀ i, IsCompact (L i))
    {T : Set Ambient} (hT : IsCompact T) (hne : ∀ p ∈ T, p.1 ≠ p.2)
    (hprotected : ∀ i p, p ∈ T → ∀ u ∈ L i, (p.1 ∉ W ∨ p.2 ∉ W) →
      ¬(δ p.1 = f i u ∧ δ p.2 = f i u))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
      (∀ z, ‖g z - δ z‖ < ε) ∧
      (∀ z, ‖fderiv ℝ g z - fderiv ℝ δ z‖ < ε) ∧
      AvoidOn g f T L ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ W ∧ ∀ z ∉ C, g =ᶠ[𝓝 z] δ := by
  let Q : ι → Set (Ambient × ℂ) := fun i =>
    (T ×ˢ L i) ∩ {p | δ p.1.1 = f i p.2 ∧ δ p.1.2 = f i p.2}
  have hQ (i : ι) : IsCompact (Q i) :=
    (hT.prod (hL i)).inter_right
      ((isClosed_eq (hδ.continuous.comp (continuous_fst.comp continuous_fst))
        ((hf i).continuous.comp continuous_snd)).inter
        (isClosed_eq (hδ.continuous.comp (continuous_snd.comp continuous_fst))
          ((hf i).continuous.comp continuous_snd)))
  let Bad : Set Ambient := ⋃ i, Prod.fst '' Q i
  have hBad : IsCompact Bad := isCompact_iUnion (fun i => (hQ i).image continuous_fst)
  have hBadW : Bad ⊆ W ×ˢ W := by
    intro p hp
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.mp hp
    constructor
    · by_contra hn
      exact hprotected i q.1 hq.1.1 q.2 hq.1.2 (Or.inl hn) hq.2
    · by_contra hn
      exact hprotected i q.1 hq.1.1 q.2 hq.1.2 (Or.inr hn) hq.2
  obtain ⟨r, hr, hinside⟩ := hBad.exists_cthickening_subset_open (hW.prod hW) hBadW
  let A := T ∩ cthickening r Bad
  let B := T \ thickening r Bad
  have hA : IsCompact A := hT.inter_right isClosed_cthickening
  have hB : IsCompact B := hT.inter_right isOpen_thickening.isClosed_compl
  have hbase : AvoidOn δ f B L := by
    intro i p hp u hu he
    apply hp.2
    apply self_subset_thickening hr Bad
    exact mem_iUnion.mpr ⟨i, ⟨(p, u), ⟨⟨hp.1, hu⟩, he⟩, rfl⟩⟩
  obtain ⟨g, hg, hgimm, hgsmall, hgD, hgbase, hgnew, C, hC, hCW, hgfixed⟩ :=
    exists_avoidance_on_movable_pairs δ f hδ hf hW hWS himm L hL hB hbase hA
      (fun p hp => (hinside hp.2).1) (fun p hp => (hinside hp.2).2)
      (fun p hp => hne p hp.1) hε
  refine ⟨g, hg, hgimm, hgsmall, hgD, ?_, C, hC, hCW, hgfixed⟩
  intro i p hp u hu
  by_cases hnear : p ∈ thickening r Bad
  · exact hgnew i p ⟨hp, thickening_subset_cthickening r Bad hnear⟩ u hu
  · exact hgbase i p ⟨hp, hnear⟩ u hu

end Poincare4D.CoreReembedding.MixedTriplePosition
