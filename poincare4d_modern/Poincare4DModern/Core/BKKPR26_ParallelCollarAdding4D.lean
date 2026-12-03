import Poincare4DModern.Decomposition.ParallelBingWhitehead
import Poincare4DModern.Core.BKKPR28_SliceDiscDesignBuilder4D

/-!
# Parallel Bing–Whitehead collar adding

The stage data carry the actual parallel-before-Bing and signed Whitehead traces.
The boundary shrinking, carved-ball repositioning, and collar-adding relation are
constructed from those traces. The Chapter 28 design geometry is supplied on the
resulting squeezed skyscraper.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop hiding Euc
open Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

private lemma extendSolidTorusMap_apply (ι : SolidTorus → UnitSphere 4) (hι_emb : IsEmbedding ι)
    (f : SolidTorus → SolidTorus) (x : SolidTorus) :
    extendSolidTorusMap ι hι_emb f (ι x) = ι (f x) := by
  classical
  unfold extendSolidTorusMap
  have hx : ι x ∈ Set.range ι := ⟨x, rfl⟩
  rw [dite_eq_left hx]
  have hsymm : hι_emb.toHomeomorph.symm ⟨ι x, hx⟩ = x := by
    apply hι_emb.toHomeomorph.injective
    apply Subtype.ext
    rw [Homeomorph.apply_symm_apply]
    rfl
  rw [hsymm]

private lemma extendSolidTorusMap_of_not_range (ι : SolidTorus → UnitSphere 4)
    (hι_emb : IsEmbedding ι) (f : SolidTorus → SolidTorus) {u : UnitSphere 4}
    (hu : u ∉ Set.range ι) :
    extendSolidTorusMap ι hι_emb f u = u := by
  classical
  unfold extendSolidTorusMap
  rw [dite_eq_right hu]

private lemma extendSolidTorusMap_of_not_int (ι : SolidTorus → UnitSphere 4)
    (hι_emb : IsEmbedding ι) {f : SolidTorus → SolidTorus}
    (hf_fix : ∀ x ∈ solidTorusBoundary, f x = x) {u : UnitSphere 4}
    (hu : u ∉ ι '' intSolidTorus) :
    extendSolidTorusMap ι hι_emb f u = u := by
  by_cases hmem : u ∈ Set.range ι
  · rcases hmem with ⟨x, rfl⟩
    have hx_not_int : x ∉ intSolidTorus := fun hx => hu ⟨x, hx, rfl⟩
    have hxB : x ∈ solidTorusBoundary := mem_solidTorusBoundary_iff_not_int.mpr hx_not_int
    rw [extendSolidTorusMap_apply, hf_fix x hxB]
  · exact extendSolidTorusMap_of_not_range ι hι_emb f hmem

private lemma continuous_extendSolidTorusIsotopy (ι : SolidTorus → UnitSphere 4)
    (hι_emb : IsEmbedding ι) (hι_open : IsOpen (ι '' intSolidTorus))
    (F : I → SolidTorus ≃ₜ SolidTorus)
    (hF_cont : Continuous (fun p : I × SolidTorus => F p.1 p.2))
    (hF_fix : ∀ s : I, ∀ x ∈ solidTorusBoundary, F s x = x) :
    Continuous (fun p : I × UnitSphere 4 =>
      extendSolidTorusHomeo ι hι_emb hι_open (F p.1) (hF_fix p.1) p.2) := by
  let S1 : Set (I × UnitSphere 4) := Set.univ ×ˢ Set.range ι
  let S2 : Set (I × UnitSphere 4) := Set.univ ×ˢ (ι '' intSolidTorus)ᶜ
  have hS1 : IsClosed S1 := isClosed_univ.prod (isCompact_range hι_emb.continuous).isClosed
  have hS2 : IsClosed S2 := isClosed_univ.prod hι_open.isClosed_compl
  have hcov : S1 ∪ S2 = Set.univ := by
    ext ⟨s, u⟩
    simp only [S1, S2, mem_union, mem_prod, mem_univ, true_and, mem_compl_iff, iff_true]
    by_cases hu : u ∈ ι '' intSolidTorus
    · exact Or.inl (Set.image_subset_range _ _ hu)
    · exact Or.inr hu
  have hcont1 : ContinuousOn
      (fun p : I × UnitSphere 4 => extendSolidTorusHomeo ι hι_emb hι_open (F p.1) (hF_fix p.1) p.2)
      S1 := by
    rw [continuousOn_iff_continuous_domRestrict]
    let ψ : S1 → I × SolidTorus := fun q =>
      (q.1.1, hι_emb.toHomeomorph.symm ⟨q.1.2, q.2.2⟩)
    have hψ_cont : Continuous ψ :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        (hι_emb.toHomeomorph.symm.continuous.comp
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
    have hEq : S1.domRestrict
        (fun p : I × UnitSphere 4 =>
          extendSolidTorusHomeo ι hι_emb hι_open (F p.1) (hF_fix p.1) p.2) =
        fun q => ι (F (ψ q).1 (ψ q).2) := by
      funext q
      have hq : ι (hι_emb.toHomeomorph.symm ⟨q.1.2, q.2.2⟩) = q.1.2 :=
        congrArg Subtype.val (hι_emb.toHomeomorph.apply_symm_apply ⟨q.1.2, q.2.2⟩)
      change extendSolidTorusMap ι hι_emb (F q.1.1) q.1.2 = ι (F q.1.1 (ψ q).2)
      rw [← hq, extendSolidTorusMap_apply]
    rw [hEq]
    exact hι_emb.continuous.comp (hF_cont.comp hψ_cont)
  have hcont2 : ContinuousOn
      (fun p : I × UnitSphere 4 => extendSolidTorusHomeo ι hι_emb hι_open (F p.1) (hF_fix p.1) p.2)
      S2 :=
    continuous_snd.continuousOn.congr fun p hp =>
      extendSolidTorusMap_of_not_int ι hι_emb (hF_fix p.1) hp.2
  rw [← continuousOn_univ, ← hcov]
  exact hcont1.union_of_isClosed hcont2 hS1 hS2

/-- Tapered boundary shrinking isotopy sequence on `S³ = UnitSphere 4` lifted from a
Bing–Whitehead defining sequence `spec` embedded along `ι : SolidTorus ↪ UnitSphere 4`
(BKKPR Scholium 8.13 / Lemma 25.2 / Lemma 25.1). -/
structure TaperedParallelBWBoundaryIsotopy (spec : ParallelRamifiedBWSpec) (ι : SolidTorus → UnitSphere 4) where
  H : ℕ → I → (UnitSphere 4 ≃ₜ UnitSphere 4)
  hH_cont : ∀ k, Continuous (fun p : I × UnitSphere 4 => H k p.1 p.2)
  hH0 : ∀ k, H k 0 = Homeomorph.refl (UnitSphere 4)
  G_inf : UnitSphere 4 → UnitSphere 4
  hconv : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ s : I, ∀ u : UnitSphere 4,
    dist (H k s (Poincare4DModern.Core.partialComp H k u)) (G_inf u) < ε
  hfib_bw : ∀ u₁ u₂ : UnitSphere 4,
    G_inf u₁ = G_inf u₂ ↔
      u₁ = u₂ ∨ ∃ x₁ x₂ : SolidTorus,
        ι x₁ = u₁ ∧ ι x₂ = u₂ ∧ spec.definingSequence.decomp.rel x₁ x₂

/-- **Bing–Whitehead Vertical Boundary Lift (BKKPR Scholium 8.13 → Lemma 25.2)**:
For ANY ramified mixed Bing–Whitehead defining sequence `spec` with divergent Bing-block schedule
`spec.sched = bwSchedule b_sched`, `¬ Summable (fun i => (b_sched i : ℝ) / 2^i)`, and ANY
embedding `ι : SolidTorus ↪ UnitSphere 4` with `ι '' intSolidTorus` open in `UnitSphere 4`,
extending the Scholium 8.13 isotopies by the identity outside `ι(SolidTorus)` produces a complete
`TaperedParallelBWBoundaryIsotopy spec ι` with uniform track convergence! -/
def taperedParallelBWBoundaryIsotopy_of_not_summable
    (spec : ParallelRamifiedBWSpec) {b_sched : ℕ → ℕ}
    (hsched : spec.sched = bwSchedule b_sched)
    (hdiv : ¬ Summable (fun i : ℕ => (b_sched i : ℝ) / (2 : ℝ) ^ i))
    (ι : SolidTorus → UnitSphere 4)
    (hι_emb : IsEmbedding ι)
    (hι_open : IsOpen (ι '' intSolidTorus)) :
    TaperedParallelBWBoundaryIsotopy spec ι := by
  classical
  have hsch := spec.parallelRamifiedBW_scholium_8_13 hsched hdiv
  let h : ℕ → SolidTorus ≃ₜ SolidTorus := hsch.choose
  let G_ST : C(SolidTorus, SolidTorus) := hsch.choose_spec.choose
  let e_ST : spec.definingSequence.decomp.QuotSpace ≃ₜ SolidTorus :=
    hsch.choose_spec.choose_spec.choose
  have hspec := hsch.choose_spec.choose_spec.choose_spec
  have hisot : ∀ n : ℕ,
      IsotopicToIdPreserving
        ((spec.definingSequence.stage (1 + n)).image (fun T => seqComp h n '' T)) (h n) :=
    hspec.1
  have htend : Filter.Tendsto
      (fun n : ℕ => (⟨seqComp h n, (seqComp h n).continuous⟩ : C(SolidTorus, SolidTorus)))
      Filter.atTop (nhds G_ST) := hspec.2.1
  have hfixB : ∀ x ∈ solidTorusBoundary, G_ST x = x := hspec.2.2.2.2.1
  have hfib_ST : ∀ x y : SolidTorus, G_ST x = G_ST y ↔ spec.definingSequence.decomp.rel x y :=
    hspec.2.2.2.2.2.1
  have hfac : ∀ x : SolidTorus, e_ST (spec.definingSequence.decomp.proj x) = G_ST x :=
    hspec.2.2.2.2.2.2.1
  let DS := spec.definingSequence
  let H_ST : ℕ → I → SolidTorus ≃ₜ SolidTorus := fun n => (hisot n).choose
  have hHST_cont : ∀ n, Continuous (fun p : I × SolidTorus => H_ST n p.1 p.2) :=
    fun n => (hisot n).choose_spec.1
  have hHST_0 : ∀ n, H_ST n 0 = Homeomorph.refl SolidTorus :=
    fun n => (hisot n).choose_spec.2.1
  have hHST_1 : ∀ n, H_ST n 1 = h n :=
    fun n => (hisot n).choose_spec.2.2.1
  have hHST_pres : ∀ n s,
      PreservesCollection ((DS.stage (1 + n)).image (fun T => seqComp h n '' T)) (H_ST n s) :=
    fun n s => (hisot n).choose_spec.2.2.2 s
  have hseq_pres1 : ∀ n : ℕ, PreservesCollection (DS.stage 1) (seqComp h n) := by
    intro n
    induction n with
    | zero => exact PreservesCollection.refl (DS.stage 1)
    | succ n ih =>
      have himg : (DS.stage 1).image (fun T => seqComp h n '' T) = DS.stage 1 := by
        ext S
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨T, hT, rfl⟩
          rwa [ih.image_eq (DS.pairwiseDisjoint 1) hT]
        · intro hS
          exact ⟨S, hS, ih.image_eq (DS.pairwiseDisjoint 1) hS⟩
      have hhn : PreservesCollection ((DS.stage 1).image (fun T => seqComp h n '' T)) (h n) :=
        (hHST_1 n ▸ hHST_pres n 1).mono_stage DS (Nat.le_add_right 1 n) (seqComp h n)
      rw [himg] at hhn
      exact ih.trans hhn
  have hHST_pres1 : ∀ n s, PreservesCollection (DS.stage 1) (H_ST n s) := by
    intro n s
    have himg : (DS.stage 1).image (fun T => seqComp h n '' T) = DS.stage 1 := by
      ext S
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨T, hT, rfl⟩
        rwa [(hseq_pres1 n).image_eq (DS.pairwiseDisjoint 1) hT]
      · intro hS
        exact ⟨S, hS, (hseq_pres1 n).image_eq (DS.pairwiseDisjoint 1) hS⟩
    have h1 := (hHST_pres n s).mono_stage DS (Nat.le_add_right 1 n) (seqComp h n)
    rwa [himg] at h1
  have hHST_fixB : ∀ n s, ∀ x ∈ solidTorusBoundary, H_ST n s x = x := by
    intro n s x hxB
    apply (hHST_pres1 n s).1 x
    intro T hT hxT
    exact spec.boundary_subset_compl_stageUnion_one hxB ((DS.mem_stageUnion_iff).mpr ⟨T, hT, hxT⟩)
  let H : ℕ → I → (UnitSphere 4 ≃ₜ UnitSphere 4) := fun n s =>
    extendSolidTorusHomeo ι hι_emb hι_open (H_ST n s) (hHST_fixB n s)
  let G_inf : UnitSphere 4 → UnitSphere 4 := extendSolidTorusMap ι hι_emb G_ST
  have hH_apply : ∀ n s x, H n s (ι x) = ι (H_ST n s x) :=
    fun n s x => extendSolidTorusMap_apply ι hι_emb (H_ST n s) x
  have hH_out : ∀ n s u, u ∉ Set.range ι → H n s u = u :=
    fun n s _ hu => extendSolidTorusMap_of_not_range ι hι_emb (H_ST n s) hu
  have hP_apply : ∀ k x, Poincare4DModern.Core.partialComp H k (ι x) = ι (seqComp h k x) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      change H k 1 (Poincare4DModern.Core.partialComp H k (ι x)) = ι (h k (seqComp h k x))
      rw [ih x, hH_apply k 1 (seqComp h k x), hHST_1 k]
  have hP_out : ∀ k u, u ∉ Set.range ι → Poincare4DModern.Core.partialComp H k u = u := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro u hu
      change H k 1 (Poincare4DModern.Core.partialComp H k u) = u
      rw [ih u hu, hH_out k 1 u hu]
  have hconv : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ s : I, ∀ u : UnitSphere 4,
      dist (H k s (Poincare4DModern.Core.partialComp H k u)) (G_inf u) < ε := by
    intro ε hε
    have hι_uc : UniformContinuous ι := CompactSpace.uniformContinuous_of_continuous hι_emb.continuous
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp hι_uc ε hε
    let mQ : MetricSpace DS.decomp.QuotSpace :=
      MetricSpace.induced e_ST e_ST.injective inferInstance
    have hmQ : mQ.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace DS.decomp.QuotSpace) :=
      e_ST.isInducing.eq_induced.symm
    obtain ⟨N₁, hN₁⟩ := DS.exists_stage_diam_proj_lt mQ hmQ (by positivity : 0 < δ / 3)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htend (δ / 3) (by positivity : 0 < δ / 3)
    refine ⟨max N₁ N₂, fun k hk s u => ?_⟩
    by_cases hu : u ∈ Set.range ι
    · rcases hu with ⟨x, rfl⟩
      rw [hP_apply k x, hH_apply k s (seqComp h k x)]
      change dist (ι (H_ST k s (seqComp h k x))) (extendSolidTorusMap ι hι_emb G_ST (ι x)) < ε
      rw [extendSolidTorusMap_apply]
      apply hδ_uc
      have hseq_close : ∀ z : SolidTorus, dist (seqComp h k z) (G_ST z) < δ / 3 := by
        intro z
        have hk2 : N₂ ≤ k := le_trans (le_max_right N₁ N₂) hk
        have hd := hN₂ k hk2
        exact lt_of_le_of_lt
          (ContinuousMap.dist_apply_le_dist
            (f := (⟨seqComp h k, (seqComp h k).continuous⟩ : C(SolidTorus, SolidTorus)))
            (g := G_ST) z) hd
      by_cases hx : x ∈ DS.stageUnion (1 + k)
      · rcases (DS.mem_stageUnion_iff).mp hx with ⟨T, hT, hxT⟩
        have hmem_img : seqComp h k x ∈ seqComp h k '' T := ⟨x, hxT, rfl⟩
        have hpres_mem : H_ST k s (seqComp h k x) ∈ seqComp h k '' T :=
          (hHST_pres k s).2 (seqComp h k '' T) (Finset.mem_image_of_mem _ hT) _ hmem_img
        rcases hpres_mem with ⟨y, hyT, hyEq⟩
        rw [← hyEq]
        have hN₁le : N₁ ≤ 1 + k := by
          have := le_trans (le_max_left N₁ N₂) hk
          omega
        obtain ⟨T₀, hT₀, hTT₀⟩ := DS.exists_ancestor hN₁le hT
        have hdistG : dist (G_ST y) (G_ST x) < δ / 3 := by
          let mQ' : MetricSpace DS.decomp.QuotSpace := mQ.replaceTopology hmQ.symm
          have hbd : @Bornology.IsBounded DS.decomp.QuotSpace mQ.toPseudoMetricSpace.toBornology
              (DS.decomp.proj '' T₀) := by
            let _ : MetricSpace DS.decomp.QuotSpace := mQ'
            have : CompactSpace DS.decomp.QuotSpace := DS.decomp.compactSpace_quotSpace
            exact Metric.isBounded_of_compactSpace
          have hle : @dist DS.decomp.QuotSpace mQ.toDist (DS.decomp.proj y) (DS.decomp.proj x) ≤
              @Metric.diam DS.decomp.QuotSpace mQ.toPseudoMetricSpace (DS.decomp.proj '' T₀) := by
            let _ : MetricSpace DS.decomp.QuotSpace := mQ
            exact Metric.dist_le_diam_of_mem hbd ⟨y, hTT₀ hyT, rfl⟩ ⟨x, hTT₀ hxT, rfl⟩
          have hdeq : dist (G_ST y) (G_ST x) =
              @dist DS.decomp.QuotSpace mQ.toDist (DS.decomp.proj y) (DS.decomp.proj x) := by
            rw [← hfac y, ← hfac x]
            rfl
          rw [hdeq]
          exact lt_of_le_of_lt hle (hN₁ T₀ hT₀)
        calc
          dist (seqComp h k y) (G_ST x)
            ≤ dist (seqComp h k y) (G_ST y) + dist (G_ST y) (G_ST x) := dist_triangle _ _ _
          _ < δ / 3 + δ / 3 := add_lt_add (hseq_close y) hdistG
          _ < δ := by linarith
      · have hnot_mem : ∀ S ∈ (DS.stage (1 + k)).image (fun T => seqComp h k '' T),
            seqComp h k x ∉ S := by
          intro S hS hmemS
          rcases Finset.mem_image.mp hS with ⟨T, hT, rfl⟩
          rcases hmemS with ⟨y, hyT, hyEq⟩
          have hyx : y = x := (seqComp h k).injective hyEq
          exact hx ((DS.mem_stageUnion_iff).mpr ⟨T, hT, hyx ▸ hyT⟩)
        rw [(hHST_pres k s).1 (seqComp h k x) hnot_mem]
        exact lt_trans (hseq_close x) (by linarith)
    · rw [hP_out k u hu, hH_out k s u hu]
      change dist u (extendSolidTorusMap ι hι_emb G_ST u) < ε
      rw [extendSolidTorusMap_of_not_range ι hι_emb G_ST hu, dist_self]
      exact hε
  refine
    { H := H
      hH_cont := fun k => continuous_extendSolidTorusIsotopy ι hι_emb hι_open (H_ST k)
        (hHST_cont k) (hHST_fixB k)
      hH0 := fun k => by
        ext u
        by_cases hu : u ∈ Set.range ι
        · rcases hu with ⟨x, rfl⟩
          rw [hH_apply k 0 x, hHST_0 k]
          rfl
        · rw [hH_out k 0 u hu]
          rfl
      G_inf := G_inf
      hconv := hconv
      hfib_bw := fun u₁ u₂ => by
        by_cases h1 : u₁ ∈ Set.range ι <;> by_cases h2 : u₂ ∈ Set.range ι
        · rcases h1 with ⟨x₁, rfl⟩
          rcases h2 with ⟨x₂, rfl⟩
          change extendSolidTorusMap ι hι_emb G_ST (ι x₁) =
            extendSolidTorusMap ι hι_emb G_ST (ι x₂) ↔ _
          rw [extendSolidTorusMap_apply, extendSolidTorusMap_apply, hι_emb.injective.eq_iff, hfib_ST]
          constructor
          · intro hrel
            exact Or.inr ⟨x₁, x₂, rfl, rfl, hrel⟩
          · rintro (hEq | ⟨a₁, a₂, ha₁, ha₂, hrel⟩)
            · rw [hι_emb.injective hEq]
              exact DS.decomp.rel_refl _
            · rw [← hι_emb.injective ha₁, ← hι_emb.injective ha₂]
              exact hrel
        · rcases h1 with ⟨x₁, rfl⟩
          change extendSolidTorusMap ι hι_emb G_ST (ι x₁) =
            extendSolidTorusMap ι hι_emb G_ST u₂ ↔ _
          rw [extendSolidTorusMap_apply, extendSolidTorusMap_of_not_range ι hι_emb G_ST h2]
          constructor
          · intro hEq
            exact (h2 ⟨G_ST x₁, hEq⟩).elim
          · rintro (rfl | ⟨_, a₂, _, ha₂, _⟩)
            · exact (h2 ⟨x₁, rfl⟩).elim
            · exact (h2 ⟨a₂, ha₂⟩).elim
        · rcases h2 with ⟨x₂, rfl⟩
          change extendSolidTorusMap ι hι_emb G_ST u₁ =
            extendSolidTorusMap ι hι_emb G_ST (ι x₂) ↔ _
          rw [extendSolidTorusMap_of_not_range ι hι_emb G_ST h1, extendSolidTorusMap_apply]
          constructor
          · intro hEq
            exact (h1 ⟨G_ST x₂, hEq.symm⟩).elim
          · rintro (rfl | ⟨a₁, _, ha₁, _, _⟩)
            · exact (h1 ⟨x₂, rfl⟩).elim
            · exact (h1 ⟨a₁, ha₁⟩).elim
        · change extendSolidTorusMap ι hι_emb G_ST u₁ =
            extendSolidTorusMap ι hι_emb G_ST u₂ ↔ _
          rw [extendSolidTorusMap_of_not_range ι hι_emb G_ST h1,
            extendSolidTorusMap_of_not_range ι hι_emb G_ST h2]
          constructor
          · intro hEq; exact Or.inl hEq
          · rintro (hEq | ⟨a₁, _, ha₁, _, _⟩)
            · exact hEq
            · exact (h1 ⟨a₁, ha₁⟩).elim }

private lemma parallelDrop_mem_paths (spec : ParallelRamifiedBWSpec)
    {i j : ℕ} (hij : i < j) {q : List ℕ} (hq : q ∈ spec.paths j) :
    q.drop (j - i) ∈ spec.paths i :=
  spec.drop_mem_paths (m := i) (j := j - i) (by rwa [Nat.add_sub_of_le hij.le])

/-- The smooth and carved stages with path-indexed boundary traces. -/
structure SliceDiscTowerStages4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} (b : FramedDiskBoundary M K_obs) (N : Set M)
    {n : ℕ} (T₀ : OneStoreyCappedTower M (Set.range b.map) n)
    (hT₀_sub : T₀.carrier ⊆ N)
    (hDisjK : Disjoint T₀.carrier K_obs)
    (paths : ℕ → List (List ℕ)) (emb : List ℕ → SolidTorusEmb)
    (drop_mem : ∀ {i j : ℕ}, i < j → ∀ {q : List ℕ}, q ∈ paths j →
      q.drop (j - i) ∈ paths i) where
  Stage : ℕ → Type
  depth : ∀ {k : ℕ}, Stage k → ℕ
  /-- Genuine non-contractible Ch. 13.2 carved 4D 1-handlebody for stage `s`. -/
  carved : ∀ {k : ℕ} (s : Stage k),
    SliceDiscCarvedHandle4D {p : List ℕ // p ∈ (paths (depth s)).toFinset}
  /-- Exact boundary trace on `∂₊ H = D² × S¹` matching the Bing–Whitehead solid torus of `spec`. -/
  carved_verticalTrace_range_eq : ∀ {k : ℕ} (s : Stage k)
      (p : {p : List ℕ // p ∈ (paths (depth s)).toFinset}),
    Set.range ((carved s).ballEmb_verticalTrace_emb p).toFun = Set.range (emb p.1).toFun
  body : ∀ {k : ℕ}, Stage k → Set M
  body_compact : ∀ {k : ℕ} (s : Stage k), IsCompact (body s)
  body_subset : ∀ {k : ℕ} (s : Stage k), body s ⊆ T₀.carrier
  bdy_subset : ∀ {k : ℕ} (s : Stage k), Set.range b.map ⊆ body s
  openInt : ∀ {k : ℕ}, Stage k → Set M
  openInt_open : ∀ {k : ℕ} (s : Stage k), IsOpen (openInt s)
  openInt_subset : ∀ {k : ℕ} (s : Stage k), openInt s ⊆ body s
  /-- Genuine non-contractible BKKPR Thm. 13.2 homeomorphism `body s ≃ₜ (carved s).carvedBody`. -/
  stageHomeo : ∀ {k : ℕ} (s : Stage k),
    (body s : Set M) ≃ₜ ((carved s).carvedBody : Set StandardHandleH)
  stageHomeo_openInt : ∀ {k : ℕ} (s : Stage k) (x : body s),
    x.1 ∈ openInt s ↔ (stageHomeo s x).1 ∈ (carved s).carvedInt
  capChart : ∀ {k : ℕ} (s : Stage k) (p : List ℕ), p ∈ paths (depth s) → SmoothChart4D M (∅ : Set M)
  capChart_scale : ∀ {k : ℕ} (s : Stage k) (p : List ℕ) (hp : p ∈ paths (depth s)),
    (capChart s p hp).scale ≤ (capChart s p hp).radius
  capChart_sub_int : ∀ {k : ℕ} (s : Stage k) (p : List ℕ) (hp : p ∈ paths (depth s)),
    (capChart s p hp).imgBall ⊆ T₀.intSet
  capChart_disj : ∀ {k : ℕ} (s : Stage k) {p₁ p₂ : List ℕ}
    (hp₁ : p₁ ∈ paths (depth s)) (hp₂ : p₂ ∈ paths (depth s)),
    p₁ ≠ p₂ → Disjoint (capChart s p₁ hp₁).imgBall (capChart s p₂ hp₂).imgBall
  cap : ∀ {k : ℕ} (s : Stage k) (p : List ℕ), p ∈ paths (depth s) → Set M
  cap_compact : ∀ {k : ℕ} (s : Stage k) (p : List ℕ) (hp : p ∈ paths (depth s)),
    IsCompact (cap s p hp)
  cap_sub_ball : ∀ {k : ℕ} (s : Stage k) (p : List ℕ) (hp : p ∈ paths (depth s)),
    cap s p hp ⊆ (capChart s p hp).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1
  cap_openCore : ∀ {k : ℕ} (s : Stage k) (p : List ℕ) (hp : p ∈ paths (depth s)),
    ∃ U : Set M, IsOpen U ∧ U.Nonempty ∧ U ⊆ cap s p hp \ body s
  initStage : Stage 0
  initDepth_pos : 1 ≤ depth initStage
  initHomeo_attaching : ∀ p : attachingRegion,
    (stageHomeo initStage ⟨b.map p, bdy_subset initStage ⟨p, rfl⟩⟩).1 = p.1
  initChart_disj_bdy : ∀ (p : List ℕ) (hp : p ∈ paths (depth initStage)),
    Disjoint (Set.range b.map) (capChart initStage p hp).imgBall
  nextStage : ∀ {k : ℕ}, Stage k → Stage (k + 1)
  nextDepth_gt : ∀ {k : ℕ} (s : Stage k), depth s < depth (nextStage s)
  /-- Proper 4-ball nesting (automatically satisfied by `SliceDiscCarvedHandle4D.compose`). -/
  nextCarved_nested : ∀ {k : ℕ} (s : Stage k) (q : List ℕ) (hq : q ∈ paths (depth (nextStage s))),
    Set.range ((carved (nextStage s)).ballEmb ⟨q, List.mem_toFinset.mpr hq⟩) ⊆
      (carved s).openCarve
        ⟨q.drop (depth (nextStage s) - depth s),
          List.mem_toFinset.mpr (drop_mem (nextDepth_gt s) hq)⟩
  nextBody_mono : ∀ {k : ℕ} (s : Stage k), body s ⊆ body (nextStage s)
  nextBody_subset : ∀ {k : ℕ} (s : Stage k),
    body (nextStage s) ⊆ body s ∪ ⋃ (p : List ℕ) (hp : p ∈ paths (depth s)), cap s p hp
  nextOpenInt_mono : ∀ {k : ℕ} (s : Stage k), openInt s ⊆ openInt (nextStage s)
  nextCap_hit : ∀ {k : ℕ} (s : Stage k) (p : List ℕ) (hp : p ∈ paths (depth s)),
    ((cap s p hp \ body s) ∩ body (nextStage s)).Nonempty
  nextHomeo_compat : ∀ {k : ℕ} (s : Stage k) (x : body s),
    (stageHomeo (nextStage s) ⟨x.1, nextBody_mono s x.2⟩).1 = (stageHomeo s x).1
  nextChart_nested : ∀ {k : ℕ} (s : Stage k) (q : List ℕ) (hq : q ∈ paths (depth (nextStage s))),
    (capChart (nextStage s) q hq).imgBall ⊆
      cap s (q.drop (depth (nextStage s) - depth s))
        (drop_mem (nextDepth_gt s) hq) ∧
    Disjoint (body s) (capChart (nextStage s) q hq).imgBall
  /-- Open-carve localization (automatically satisfied by `extendSliceDiscHomeo_along_caps`
  with child bodies contained in parent caps). -/
  nextHomeo_mem_prevCap : ∀ {k : ℕ} (s : Stage k) (x : body (nextStage s))
    (p : List ℕ) (hp : p ∈ paths (depth s)),
    (stageHomeo (nextStage s) x).1 ∈ (carved s).openCarve ⟨p, List.mem_toFinset.mpr hp⟩ →
    x.1 ∈ cap s p hp

/-- Ch. 17–18 tower step whose boundary traces are prescribed by a parallel or signed
Bing–Whitehead defining sequence. -/
abbrev ParallelSliceDiscTowerStep4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} (b : FramedDiskBoundary M K_obs) (N : Set M)
    {n : ℕ} (T₀ : OneStoreyCappedTower M (Set.range b.map) n)
    (hT₀_sub : T₀.carrier ⊆ N) (hDisjK : Disjoint T₀.carrier K_obs)
    (spec : ParallelRamifiedBWSpec) (_hsched : spec.sched = bwSchedule skyscraperStageHeight) :=
  SliceDiscTowerStages4D b N T₀ hT₀_sub hDisjK spec.paths spec.emb (parallelDrop_mem_paths spec)

section TowerStep

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
  {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
  {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}

/-- The legacy stages realize exactly the same paths and embeddings in the parallel spec. -/
def SliceDiscTowerStep4D.toParallel
    {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec.toParallelSpec hsched := by
  change SliceDiscTowerStages4D b N T₀ hT₀_sub hDisjK _ _ _
  exact Eq.mp (show
      SliceDiscTowerStages4D b N T₀ hT₀_sub hDisjK spec.paths spec.emb
        (fun {i j} hij {q} hq =>
          (collarTube_subset_openCollarTube_of_lt spec (k₁ := i) (k₂ := j) (q := q) hij hq).1) =
      ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec.toParallelSpec hsched from by
    unfold ParallelSliceDiscTowerStep4D
    congr 1
    · funext i
      exact (spec.toParallelSpec_paths i).symm
    · funext p
      exact (spec.toParallelSpec_emb p).symm)
    { Stage := S.Stage
      depth := S.depth
      carved := S.carved
      carved_verticalTrace_range_eq := S.carved_verticalTrace_range_eq
      body := S.body
      body_compact := S.body_compact
      body_subset := S.body_subset
      bdy_subset := S.bdy_subset
      openInt := S.openInt
      openInt_open := S.openInt_open
      openInt_subset := S.openInt_subset
      stageHomeo := S.stageHomeo
      stageHomeo_openInt := S.stageHomeo_openInt
      capChart := S.capChart
      capChart_scale := S.capChart_scale
      capChart_sub_int := S.capChart_sub_int
      capChart_disj := S.capChart_disj
      cap := S.cap
      cap_compact := S.cap_compact
      cap_sub_ball := S.cap_sub_ball
      cap_openCore := S.cap_openCore
      initStage := S.initStage
      initDepth_pos := S.initDepth_pos
      initHomeo_attaching := S.initHomeo_attaching
      initChart_disj_bdy := S.initChart_disj_bdy
      nextStage := S.nextStage
      nextDepth_gt := S.nextDepth_gt
      nextCarved_nested := S.nextCarved_nested
      nextBody_mono := S.nextBody_mono
      nextBody_subset := S.nextBody_subset
      nextOpenInt_mono := S.nextOpenInt_mono
      nextCap_hit := S.nextCap_hit
      nextHomeo_compat := S.nextHomeo_compat
      nextChart_nested := S.nextChart_nested
      nextHomeo_mem_prevCap := S.nextHomeo_mem_prevCap }

end TowerStep

namespace ParallelSliceDiscTowerStep4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
  {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
  {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
  {spec : ParallelRamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}

/-- Pure `Nat.rec` sequence of non-contractible smooth tower stages generated by `S`. -/
def stageSeq (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) : (k : ℕ) → S.Stage k
  | 0 => S.initStage
  | k + 1 => S.nextStage (stageSeq S k)

abbrev depthSeq (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) : ℕ :=
  S.depth (S.stageSeq k)

abbrev carvedSeq (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) :
    SliceDiscCarvedHandle4D {p : List ℕ // p ∈ (spec.paths (S.depthSeq k)).toFinset} :=
  S.carved (S.stageSeq k)

lemma depthSeq_pos (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    1 ≤ S.depthSeq 0 :=
  S.initDepth_pos

lemma depthSeq_strictMono (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    StrictMono S.depthSeq :=
  strictMono_nat_of_lt_succ fun k => S.nextDepth_gt (S.stageSeq k)

lemma sliceDrop_mem_of_lt (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {k₁ k₂ : ℕ} (hlt : k₁ < k₂) {q : List ℕ} (hq : q ∈ spec.paths (S.depthSeq k₂)) :
    q.drop (S.depthSeq k₂ - S.depthSeq k₁) ∈ spec.paths (S.depthSeq k₁) :=
  parallelDrop_mem_paths spec (S.depthSeq_strictMono hlt) hq

lemma cap_disjoint (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {k : ℕ} (s : S.Stage k) {p₁ p₂ : List ℕ}
    (hp₁ : p₁ ∈ spec.paths (S.depth s)) (hp₂ : p₂ ∈ spec.paths (S.depth s)) (hne : p₁ ≠ p₂) :
    Disjoint (S.cap s p₁ hp₁) (S.cap s p₂ hp₂) :=
  (S.capChart_disj s hp₁ hp₂ hne).mono
    ((S.cap_sub_ball s p₁ hp₁).trans
      ((S.capChart s p₁ hp₁).scaledEmbed_ball_one_subset_imgBall (S.capChart_scale s p₁ hp₁)))
    ((S.cap_sub_ball s p₂ hp₂).trans
      ((S.capChart s p₂ hp₂).scaledEmbed_ball_one_subset_imgBall (S.capChart_scale s p₂ hp₂)))

def pathCount (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) : ℕ :=
  (spec.paths (S.depthSeq k)).toFinset.card

def pathEquiv (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) :
    {p : List ℕ // p ∈ (spec.paths (S.depthSeq k)).toFinset} ≃ Fin (S.pathCount k) :=
  (spec.paths (S.depthSeq k)).toFinset.equivFin

def pathOfIdx (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ)
    (j : Fin (S.pathCount k)) : List ℕ :=
  ((S.pathEquiv k).symm j).1

lemma pathOfIdx_mem (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ)
    (j : Fin (S.pathCount k)) :
    S.pathOfIdx k j ∈ spec.paths (S.depthSeq k) :=
  List.mem_toFinset.mp ((S.pathEquiv k).symm j).2

def idxOfPath (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ)
    (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k)) : Fin (S.pathCount k) :=
  S.pathEquiv k ⟨p, List.mem_toFinset.mpr hp⟩

lemma pathOfIdx_idxOfPath (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (k : ℕ) (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k)) :
    S.pathOfIdx k (S.idxOfPath k p hp) = p :=
  congrArg Subtype.val ((S.pathEquiv k).symm_apply_apply ⟨p, List.mem_toFinset.mpr hp⟩)

lemma pathOfIdx_inj (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) :
    Function.Injective (S.pathOfIdx k) := fun _ _ hEq =>
  (S.pathEquiv k).symm.injective (Subtype.ext hEq)

lemma carvedSeq_ballRange_subset_openCarve_of_lt
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {k₁ k₂ : ℕ} (hlt : k₁ < k₂) (q : List ℕ) (hq : q ∈ spec.paths (S.depthSeq k₂)) :
    Set.range ((S.carvedSeq k₂).ballEmb ⟨q, List.mem_toFinset.mpr hq⟩) ⊆
      (S.carvedSeq k₁).openCarve
        ⟨q.drop (S.depthSeq k₂ - S.depthSeq k₁),
          List.mem_toFinset.mpr (S.sliceDrop_mem_of_lt hlt hq)⟩ := by
  induction k₂, hlt using Nat.le_induction generalizing q with
  | base =>
    exact S.nextCarved_nested (S.stageSeq k₁) q hq
  | succ m hm ih =>
    have hstep := S.nextCarved_nested (S.stageSeq m) q hq
    let q' := q.drop (S.depthSeq (m + 1) - S.depthSeq m)
    have hq' : q' ∈ spec.paths (S.depthSeq m) := S.sliceDrop_mem_of_lt (Nat.lt_succ_self m) hq
    have h1 := hstep.trans ((S.carvedSeq m).openCarve_subset_ballRange ⟨q', List.mem_toFinset.mpr hq'⟩)
    have h2 := h1.trans (ih q' hq')
    have hdrop_eq : q'.drop (S.depthSeq m - S.depthSeq k₁) = q.drop (S.depthSeq (m + 1) - S.depthSeq k₁) := by
      dsimp only [q']
      rw [List.drop_drop]
      congr 1
      have hle1 : S.depthSeq k₁ ≤ S.depthSeq m := (S.depthSeq_strictMono hm).le
      have hle2 : S.depthSeq m ≤ S.depthSeq (m + 1) := (S.depthSeq_strictMono (Nat.lt_succ_self m)).le
      omega
    have hEq : (⟨q'.drop (S.depthSeq m - S.depthSeq k₁),
        List.mem_toFinset.mpr (S.sliceDrop_mem_of_lt hm hq')⟩ :
        {p : List ℕ // p ∈ (spec.paths (S.depthSeq k₁)).toFinset}) =
      ⟨q.drop (S.depthSeq (m + 1) - S.depthSeq k₁),
        List.mem_toFinset.mpr (S.sliceDrop_mem_of_lt (Nat.lt_succ_of_lt hm) hq)⟩ :=
      Subtype.ext hdrop_eq
    rwa [hEq] at h2

lemma carvedBody_subset_compl_next_ballRange
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) :
    (S.carvedSeq k).carvedBody ⊆ (⋃ p, Set.range ((S.carvedSeq (k + 1)).ballEmb p))ᶜ := by
  intro q hq hmem
  apply hq
  rcases mem_iUnion.mp hmem with ⟨p, hp⟩
  exact mem_iUnion.mpr ⟨_, S.nextCarved_nested (S.stageSeq k) p.1 (List.mem_toFinset.mp p.2) hp⟩

lemma carvedBody_mono_step (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) :
    (S.carvedSeq k).carvedBody ⊆ (S.carvedSeq (k + 1)).carvedBody := by
  intro q hq hmem
  exact S.carvedBody_subset_compl_next_ballRange k hq (by
    rcases mem_iUnion.mp hmem with ⟨p, hp⟩
    exact mem_iUnion.mpr ⟨p, (S.carvedSeq (k + 1)).openCarve_subset_ballRange p hp⟩)

lemma carvedBody_mono (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    (S.carvedSeq k₁).carvedBody ⊆ (S.carvedSeq k₂).carvedBody := by
  induction k₂, hle using Nat.le_induction with
  | base => exact Subset.rfl
  | succ m _ ih => exact ih.trans (S.carvedBody_mono_step m)

/-! ### 3.2 Pure `Nat.rec` Metric `< 1 / 2^k` Cap Squeezing for `ParallelSliceDiscTowerStep4D` -/

private lemma finiteCappedTower_ext' {M : Type*} [MetricSpace M] {bdy carrier₀ : Set M} {k : ℕ}
    {T₁ T₂ : FiniteCappedTower M bdy carrier₀ k}
    (hsh : T₁.stageHeight = T₂.stageHeight)
    (hbody : T₁.body = T₂.body)
    (hopen : T₁.openInt = T₂.openInt)
    (hcaps : T₁.caps = T₂.caps) : T₁ = T₂ := by
  cases T₁; cases T₂; simp only at hsh hbody hopen hcaps
  subst hsh; subst hbody; subst hopen; subst hcaps; rfl

private structure SliceRecState
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) where
  T : FiniteCappedTower M (Set.range b.map) T₀.carrier (k + 1)
  hT : HasOpenCapCores T₀ T
  H : M ≃ₜ M
  hH_body : T.body = H '' S.body (S.stageSeq k)
  hH_open : T.openInt = H '' S.openInt (S.stageSeq k)
  hH_caps : T.caps = Finset.univ.image
    (fun j : Fin (S.pathCount k) => H '' S.cap (S.stageSeq k) (S.pathOfIdx k j) (S.pathOfIdx_mem k j))
  hH_fix_compl_int : ∀ x ∉ T₀.intSet, H x = x
  hH_fix_bdy : ∀ x ∈ Set.range b.map, H x = x

private structure SliceRecTransition
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ)
    (prev : SliceRecState S k) where
  raw : RawCapReplacementData T₀ prev.T
  next : SliceRecState S (k + 1)
  hs : M ≃ₜ M
  hs_eq : hs = (exists_simultaneous_cap_squeezing_homeo (W := T₀.intSet)
    raw.charts raw.charts_scale
    (fun j => fun y hy => ⟨raw.charts_sub_int j hy, Set.notMem_empty y⟩)
    raw.charts_disj raw.caps raw.caps_compact raw.caps_sub_ball
    (show (0 : ℝ) < 1 / (2 : ℝ) ^ (k + 1) by positivity)).choose
  next_stageHeight : next.T.stageHeight = fun i =>
    if hi : i.1 < k + 1 then prev.T.stageHeight ⟨i.1, hi⟩ else skyscraperStageHeight (k + 1)
  next_body_eq : next.T.body = hs '' raw.body
  next_open_eq : next.T.openInt = hs '' raw.openInt
  next_caps_eq : next.T.caps = Finset.univ.image (fun j => hs '' raw.caps j)
  H_agree_prev : ∀ x ∈ S.body (S.stageSeq k), next.H x = prev.H x
  cap_nested : ∀ (q : List ℕ) (hq : q ∈ spec.paths (S.depthSeq (k + 1))),
    next.H '' S.cap (S.stageSeq (k + 1)) q hq ⊆
      prev.H '' S.cap (S.stageSeq k) (q.drop (S.depthSeq (k + 1) - S.depthSeq k))
        (S.sliceDrop_mem_of_lt (Nat.lt_succ_self k) hq)
  next_H_pres_prevCap : ∀ (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k)) {x : M},
    x ∈ S.cap (S.stageSeq k) p hp → next.H x ∈ prev.H '' S.cap (S.stageSeq k) p hp

private def mkSliceRecStateZero
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    SliceRecState S 0 := by
  classical
  let charts0 : Fin (S.pathCount 0) → SmoothChart4D M (∅ : Set M) :=
    fun j => S.capChart (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  let caps0 : Fin (S.pathCount 0) → Set M :=
    fun j => S.cap (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  have hcharts0_scale : ∀ j, (charts0 j).scale ≤ (charts0 j).radius :=
    fun j => S.capChart_scale (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  have hcharts0_sub : ∀ j, (charts0 j).imgBall ⊆ T₀.intSet \ (∅ : Set M) :=
    fun j y hy => ⟨S.capChart_sub_int (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j) hy,
      Set.notMem_empty y⟩
  have hcharts0_disj : Pairwise (fun i j => Disjoint (charts0 i).imgBall (charts0 j).imgBall) :=
    fun i j hij => S.capChart_disj (S.stageSeq 0) (S.pathOfIdx_mem 0 i) (S.pathOfIdx_mem 0 j)
      (fun h => hij (S.pathOfIdx_inj 0 h))
  have hcaps0_cpt : ∀ j, IsCompact (caps0 j) :=
    fun j => S.cap_compact (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  have hcaps0_sub : ∀ j, caps0 j ⊆ (charts0 j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1 :=
    fun j => S.cap_sub_ball (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  have hex := exists_simultaneous_cap_squeezing_homeo (W := T₀.intSet)
    charts0 hcharts0_scale hcharts0_sub hcharts0_disj caps0 hcaps0_cpt hcaps0_sub
    (show (0 : ℝ) < 1 / (2 : ℝ) ^ 0 by positivity)
  let hs₀ : M ≃ₜ M := hex.choose
  have hhs₀_out := hex.choose_spec.1
  have hhs₀_outW := hex.choose_spec.2.1
  have hhs₀_maps := hex.choose_spec.2.2.2.1
  have hhs₀_disj := hex.choose_spec.2.2.2.2.2
  have hhs₀_fix_compl : ∀ x ∉ T₀.intSet, hs₀ x = x := fun x hx =>
    hhs₀_outW x (fun h => hx h.1)
  have hhs₀_fix_bdy : ∀ x ∈ Set.range b.map, hs₀ x = x := fun x hx => by
    apply hhs₀_out x
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨j, hxj⟩
    exact Set.disjoint_left.mp (S.initChart_disj_bdy (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)) hx
      ((charts0 j).scaledEmbed_ball_one_subset_imgBall (hcharts0_scale j) hxj)
  have hhs₀_body_sub : hs₀ '' S.body (S.stageSeq 0) ⊆ T₀.carrier := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxU : x ∈ T₀.intSet \ (∅ : Set M)
    · have hmaps : hs₀ x ∈ T₀.intSet \ (∅ : Set M) := by
        by_contra hnot
        have : x = hs₀.symm (hs₀ x) := (hs₀.symm_apply_apply x).symm
        have hfix : hs₀ (hs₀ x) = hs₀ x := hhs₀_outW (hs₀ x) hnot
        have hEq : hs₀ x = x := hs₀.injective hfix
        rw [hEq] at hnot
        exact hnot hxU
      exact T₀.intSet_subset hmaps.1
    · rw [hhs₀_outW x hxU]
      exact S.body_subset (S.stageSeq 0) hx
  let T0 : FiniteCappedTower M (Set.range b.map) T₀.carrier 1 :=
    { stageHeight := fun _ => skyscraperStageHeight 0
      stageHeight_ge_four := fun _ => skyscraperStageHeight_ge_four 0
      body := hs₀ '' S.body (S.stageSeq 0)
      isCompact_body := (S.body_compact (S.stageSeq 0)).image hs₀.continuous
      body_subset := hhs₀_body_sub
      bdy_subset := fun x hx => ⟨x, S.bdy_subset (S.stageSeq 0) hx, hhs₀_fix_bdy x hx⟩
      openInt := hs₀ '' S.openInt (S.stageSeq 0)
      isOpen_openInt := hs₀.isOpenMap _ (S.openInt_open (S.stageSeq 0))
      openInt_subset := Set.image_mono (S.openInt_subset (S.stageSeq 0))
      caps := Finset.univ.image (fun j => hs₀ '' caps0 j)
      caps_compact := fun C hC => by
        rcases Finset.mem_image.mp hC with ⟨j, -, rfl⟩
        exact (hcaps0_cpt j).image hs₀.continuous
      caps_subset := fun C hC => by
        rcases Finset.mem_image.mp hC with ⟨j, -, rfl⟩
        exact ((hhs₀_maps j).trans
          ((charts0 j).scaledEmbed_ball_one_subset_imgBall (hcharts0_scale j))).trans
          ((S.capChart_sub_int (S.stageSeq 0) _ _).trans T₀.intSet_subset)
      caps_disjoint := fun C₁ hC₁ C₂ hC₂ hne => by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₁) with ⟨j₁, -, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₂) with ⟨j₂, -, rfl⟩
        exact hhs₀_disj (fun hEq => hne (by rw [hEq])) }
  have hT0 : HasOpenCapCores T₀ T0 := fun C hC => by
    rcases Finset.mem_image.mp hC with ⟨j, -, rfl⟩
    obtain ⟨U, hU_open, hU_ne, hU_sub⟩ :=
      S.cap_openCore (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
    refine ⟨hs₀ '' U, hs₀.isOpenMap _ hU_open, hU_ne.image hs₀, ?_⟩
    rintro _ ⟨x, hxU, rfl⟩
    have hx := hU_sub hxU
    refine ⟨⟨⟨x, hx.1, rfl⟩, ?_⟩, ?_⟩
    · rintro ⟨y, hyB, hyx⟩
      exact hx.2 (hs₀.injective hyx ▸ hyB)
    · exact S.capChart_sub_int (S.stageSeq 0) _ _
        ((charts0 j).scaledEmbed_ball_one_subset_imgBall (hcharts0_scale j) (hhs₀_maps j ⟨x, hx.1, rfl⟩))
  exact
    { T := T0, hT := hT0, H := hs₀, hH_body := rfl, hH_open := rfl, hH_caps := rfl,
      hH_fix_compl_int := hhs₀_fix_compl, hH_fix_bdy := hhs₀_fix_bdy }

private def mkSliceRecTransition
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ)
    (prev : SliceRecState S k) :
    SliceRecTransition S k prev := by
  classical
  let s_k := S.stageSeq k
  let s_next := S.stageSeq (k + 1)
  let m := S.pathCount (k + 1)
  let ch_raw : Fin m → SmoothChart4D M (∅ : Set M) :=
    fun j => S.capChart s_next (S.pathOfIdx (k + 1) j) (S.pathOfIdx_mem (k + 1) j)
  let A_raw : Fin m → Set M :=
    fun j => S.cap s_next (S.pathOfIdx (k + 1) j) (S.pathOfIdx_mem (k + 1) j)
  let p_par : Fin m → List ℕ :=
    fun j => (S.pathOfIdx (k + 1) j).drop (S.depthSeq (k + 1) - S.depthSeq k)
  have hp_par : ∀ j : Fin m, p_par j ∈ spec.paths (S.depthSeq k) := fun j =>
    S.sliceDrop_mem_of_lt (Nat.lt_succ_self k) (S.pathOfIdx_mem (k + 1) j)
  have hch_raw_scale : ∀ j, (ch_raw j).scale ≤ (ch_raw j).radius :=
    fun j => S.capChart_scale s_next _ _
  have hch_raw_disj : Pairwise (fun i j => Disjoint (ch_raw i).imgBall (ch_raw j).imgBall) :=
    fun i j hij => S.capChart_disj s_next (S.pathOfIdx_mem (k + 1) i) (S.pathOfIdx_mem (k + 1) j)
      (fun h => hij (S.pathOfIdx_inj (k + 1) h))
  have hch_raw_nested : ∀ j, (ch_raw j).imgBall ⊆ S.cap s_k (p_par j) (hp_par j) ∧
      Disjoint (S.body s_k) (ch_raw j).imgBall :=
    fun j => S.nextChart_nested s_k (S.pathOfIdx (k + 1) j) (S.pathOfIdx_mem (k + 1) j)
  have hH_maps_int : ∀ x ∈ T₀.intSet, prev.H x ∈ T₀.intSet := fun x hx => by
    by_contra hnot
    have hEq : prev.H x = x := prev.H.injective (prev.hH_fix_compl_int (prev.H x) hnot)
    rw [hEq] at hnot
    exact hnot hx
  let W : Fin m → Set M :=
    fun j => prev.H '' ((ch_raw j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1)
  have hW_open : ∀ j, IsOpen (W j) := fun j => by
    have hopen_ball : IsOpen ((ch_raw j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1) := by
      rw [← (ch_raw j).toEmbeddedClosedBall_openCore (hch_raw_scale j)]
      exact ((ch_raw j).toEmbeddedClosedBall (hch_raw_scale j)).isOpen_interior
    exact prev.H.isOpenMap _ hopen_ball
  have hW_mem0 : ∀ j, prev.H ((ch_raw j).scaledEmbed 0) ∈ W j :=
    fun j => ⟨(ch_raw j).scaledEmbed 0, ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩, rfl⟩
  have hW_sub_int : ∀ j, W j ⊆ T₀.intSet := fun j => by
    rintro _ ⟨x, hx, rfl⟩
    exact hH_maps_int x (S.capChart_sub_int s_next _ _
      ((ch_raw j).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale j) hx))
  have hW_sub_prevCap : ∀ j, W j ⊆ prev.H '' S.cap s_k (p_par j) (hp_par j) := fun j =>
    Set.image_mono (((ch_raw j).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale j)).trans
      (hch_raw_nested j).1)
  have hW_disj_prevBody : ∀ j, Disjoint prev.T.body (W j) := fun j => by
    rw [prev.hH_body]
    exact Set.disjoint_image_of_injective prev.H.injective
      ((hch_raw_nested j).2.mono_right ((ch_raw j).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale j)))
  have hW_pw : Pairwise (fun i j => Disjoint (W i) (W j)) := fun i j hij =>
    Set.disjoint_image_of_injective prev.H.injective
      ((hch_raw_disj hij).mono
        ((ch_raw i).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale i))
        ((ch_raw j).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale j)))
  have hchM_ex : ∀ j : Fin m,
      ∃ ch : SmoothChart4D M (∅ : Set M),
        ch.scaledEmbed 0 = prev.H ((ch_raw j).scaledEmbed 0) ∧
        ch.scale ≤ ch.radius ∧ ch.imgBall ⊆ W j := fun j => by
    obtain ⟨ch, h0, h10, hsub, _, _, _, _, _⟩ :=
      exists_smoothChart4D_at isClosed_empty (hW_open j) (hW_mem0 j) (Set.notMem_empty _) zero_lt_one
    exact ⟨ch, h0, by linarith [ch.scale_pos], hsub.trans Set.sdiff_subset⟩
  choose ch_M hchM_0 hchM_scale hchM_subW using hchM_ex
  let U_tgt : Fin m → Set M :=
    fun j => prev.H ⁻¹' ((ch_M j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1)
  have hU_tgt_open : ∀ j, IsOpen (U_tgt j) := fun j => by
    have hopen : IsOpen ((ch_M j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1) := by
      rw [← (ch_M j).toEmbeddedClosedBall_openCore (hchM_scale j)]
      exact ((ch_M j).toEmbeddedClosedBall (hchM_scale j)).isOpen_interior
    exact hopen.preimage prev.H.continuous
  have hU_tgt_0 : ∀ j, (ch_raw j).scaledEmbed 0 ∈ U_tgt j := fun j => by
    change prev.H ((ch_raw j).scaledEmbed 0) ∈
      (ch_M j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1
    rw [← hchM_0 j]
    exact ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩
  have hexΦ :=
    exists_simultaneous_chart_contraction_into_open ch_raw hch_raw_scale hch_raw_disj
      A_raw (fun j => S.cap_compact s_next _ _) (fun j => S.cap_sub_ball s_next _ _)
      U_tgt hU_tgt_open hU_tgt_0
  let φ : M ≃ₜ M := hexΦ.choose
  have hφ_out := hexΦ.choose_spec.1
  have hφ_pres := hexΦ.choose_spec.2.1
  have hφ_maps := hexΦ.choose_spec.2.2
  have hφ_fix_prevBody : ∀ x ∈ S.body s_k, φ x = x := fun x hx => by
    apply hφ_out x
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨j, hxj⟩
    exact Set.disjoint_left.mp (hch_raw_nested j).2 hx
      ((ch_raw j).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale j) hxj)
  have hφ_fix_compl_int : ∀ x ∉ T₀.intSet, φ x = x := fun x hx => by
    apply hφ_out x
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨j, hxj⟩
    exact hx (S.capChart_sub_int s_next _ _
      ((ch_raw j).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale j) hxj))
  have hφ_pres_prevCap : ∀ (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k)) {x : M},
      x ∈ S.cap s_k p hp → φ x ∈ S.cap s_k p hp := fun p hp x hx => by
    by_cases hxU : x ∈ ⋃ j : Fin m, (ch_raw j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1
    · rcases Set.mem_iUnion.mp hxU with ⟨j, hxj⟩
      have hx_par : x ∈ S.cap s_k (p_par j) (hp_par j) :=
        (hch_raw_nested j).1 ((ch_raw j).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale j) hxj)
      have hp_eq : p_par j = p := by
        by_contra hne
        exact Set.disjoint_left.mp (S.cap_disjoint s_k (hp_par j) hp hne) hx_par hx
      have hφx := (hch_raw_nested j).1
        ((ch_raw j).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale j) (hφ_pres j x hxj))
      have hcap_eq : S.cap s_k (p_par j) (hp_par j) = S.cap s_k p hp := by congr 1
      exact hcap_eq ▸ hφx
    · rw [hφ_out x hxU]; exact hx
  let G : M ≃ₜ M := φ.trans prev.H
  have hG_eq_prevBody : ∀ x ∈ S.body s_k, G x = prev.H x := fun x hx => by
    change prev.H (φ x) = prev.H x; rw [hφ_fix_prevBody x hx]
  have hprevCap_mem : ∀ (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k)),
      prev.H '' S.cap s_k p hp ∈ prev.T.caps := fun p hp => by
    rw [prev.hH_caps]
    refine Finset.mem_image.mpr ⟨S.idxOfPath k p hp, Finset.mem_univ _, ?_⟩
    congr 2; exact S.pathOfIdx_idxOfPath k p hp
  let raw : RawCapReplacementData T₀ prev.T :=
    { body := G '' S.body s_next
      body_compact := (S.body_compact s_next).image G.continuous
      body_mono := by
        rw [prev.hH_body]
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, S.nextBody_mono s_k hx, hG_eq_prevBody x hx⟩
      body_subset := by
        rintro _ ⟨x, hx, rfl⟩
        rcases S.nextBody_subset s_k hx with hxB | hxC
        · left; rw [prev.hH_body, hG_eq_prevBody x hxB]; exact ⟨x, hxB, rfl⟩
        · right
          rcases Set.mem_iUnion₂.mp hxC with ⟨p, hp, hxp⟩
          exact Set.mem_iUnion₂.mpr ⟨prev.H '' S.cap s_k p hp, hprevCap_mem p hp,
            ⟨φ x, hφ_pres_prevCap p hp hxp, rfl⟩⟩
      openInt := G '' S.openInt s_next
      openInt_open := G.isOpenMap _ (S.openInt_open s_next)
      openInt_mono := by
        rw [prev.hH_open]
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, S.nextOpenInt_mono s_k hx, hG_eq_prevBody x (S.openInt_subset s_k hx)⟩
      openInt_subset := Set.image_mono (S.openInt_subset s_next)
      capHit := fun C hC => by
        rw [prev.hH_caps] at hC
        rcases Finset.mem_image.mp hC with ⟨j, -, rfl⟩
        let p := S.pathOfIdx k j
        let hp := S.pathOfIdx_mem k j
        obtain ⟨x, ⟨hxp, hxnotB⟩, hxNext⟩ := S.nextCap_hit s_k p hp
        refine ⟨G x, ⟨⟨φ x, hφ_pres_prevCap p hp hxp, rfl⟩, ?_⟩, ⟨x, hxNext, rfl⟩⟩
        rw [prev.hH_body]
        rintro ⟨x', hx'B, hEq⟩
        have hφ_eq : φ x = x' := prev.H.injective hEq.symm
        have hx_eq : x = x' := φ.injective (hφ_eq.trans (hφ_fix_prevBody x' hx'B).symm)
        exact hxnotB (hx_eq ▸ hx'B)
      capCount := m
      charts := ch_M
      charts_scale := hchM_scale
      charts_sub_int := fun j => (hchM_subW j).trans (hW_sub_int j)
      charts_disj := fun i j hij => (hW_pw hij).mono (hchM_subW i) (hchM_subW j)
      charts_nested := fun j =>
        ⟨prev.H '' S.cap s_k (p_par j) (hp_par j), hprevCap_mem (p_par j) (hp_par j),
          (hchM_subW j).trans (hW_sub_prevCap j),
          (hW_disj_prevBody j).mono_right (hchM_subW j)⟩
      caps := fun j => G '' A_raw j
      caps_compact := fun j => (S.cap_compact s_next _ _).image G.continuous
      caps_sub_ball := fun j => by
        rintro _ ⟨x, hxA, rfl⟩
        exact hφ_maps j ⟨x, hxA, rfl⟩
      caps_core := fun j => by
        obtain ⟨V, hV_open, hV_ne, hV_sub⟩ :=
          S.cap_openCore s_next (S.pathOfIdx (k + 1) j) (S.pathOfIdx_mem (k + 1) j)
        refine ⟨G '' V, G.isOpenMap _ hV_open, hV_ne.image G, ?_⟩
        rintro _ ⟨x, hxV, rfl⟩
        have hx := hV_sub hxV
        refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
        rintro ⟨y, hyB, hyx⟩
        exact hx.2 (G.injective hyx ▸ hyB) }
  have hex := exists_simultaneous_cap_squeezing_homeo (W := T₀.intSet)
    raw.charts raw.charts_scale
    (fun j => fun y hy => ⟨raw.charts_sub_int j hy, Set.notMem_empty y⟩)
    raw.charts_disj raw.caps raw.caps_compact raw.caps_sub_ball
    (show (0 : ℝ) < 1 / (2 : ℝ) ^ (k + 1) by positivity)
  let hs : M ≃ₜ M := hex.choose
  have hhs_out := hex.choose_spec.1
  have hhs_outW := hex.choose_spec.2.1
  have hhs_pres_open := hex.choose_spec.2.2.1
  have hhs_maps := hex.choose_spec.2.2.2.1
  have hhs_disj := hex.choose_spec.2.2.2.2.2
  have hhs_fix_prevBody : ∀ y ∈ prev.T.body, hs y = y := fun y hy => by
    apply hhs_out y
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨j, hyj⟩
    obtain ⟨_, _, _, hdisjB⟩ := raw.charts_nested j
    exact Set.disjoint_left.mp hdisjB hy
      ((raw.charts j).scaledEmbed_ball_one_subset_imgBall (raw.charts_scale j) hyj)
  have hhs_pres_prevCap : ∀ C ∈ prev.T.caps, ∀ y ∈ C, hs y ∈ C := fun C hC y hyC => by
    by_cases hyU : y ∈ ⋃ j : Fin raw.capCount,
        (raw.charts j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1
    · rcases Set.mem_iUnion.mp hyU with ⟨j, hyj⟩
      obtain ⟨C₁, hC₁, hsubC₁, _⟩ := raw.charts_nested j
      have hyC₁ : y ∈ C₁ := hsubC₁
        ((raw.charts j).scaledEmbed_ball_one_subset_imgBall (raw.charts_scale j) hyj)
      have hEq : C₁ = C := by
        by_contra hne
        exact Set.disjoint_left.mp (prev.T.caps_disjoint hC₁ hC hne) hyC₁ hyC
      subst hEq
      exact hsubC₁
        ((raw.charts j).scaledEmbed_ball_one_subset_imgBall (raw.charts_scale j) (hhs_pres_open j y hyj))
    · rw [hhs_out y hyU]; exact hyC
  have hhs_body_sub : hs '' raw.body ⊆ prev.T.body ∪ ⋃ C ∈ prev.T.caps, C := by
    rintro _ ⟨y, hy, rfl⟩
    rcases raw.body_subset hy with hyB | hyC
    · rw [hhs_fix_prevBody y hyB]; exact Or.inl hyB
    · rcases Set.mem_iUnion₂.mp hyC with ⟨C, hC, hyC'⟩
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨C, hC, hhs_pres_prevCap C hC y hyC'⟩)
  have hhs_body_mono : prev.T.body ⊆ hs '' raw.body :=
    fun y hy => ⟨y, raw.body_mono hy, hhs_fix_prevBody y hy⟩
  let T_next : FiniteCappedTower M (Set.range b.map) T₀.carrier (k + 2) :=
    { stageHeight := fun i =>
        if hi : i.1 < k + 1 then prev.T.stageHeight ⟨i.1, hi⟩ else skyscraperStageHeight (k + 1)
      stageHeight_ge_four := fun i => by
        by_cases hi : i.1 < k + 1
        · simp only [dite_eq_left hi]; exact prev.T.stageHeight_ge_four ⟨i.1, hi⟩
        · simp only [dite_eq_right hi]; exact skyscraperStageHeight_ge_four (k + 1)
      body := hs '' raw.body
      isCompact_body := raw.body_compact.image hs.continuous
      body_subset := hhs_body_sub.trans (union_subset prev.T.body_subset (iUnion₂_subset prev.T.caps_subset))
      bdy_subset := prev.T.bdy_subset.trans hhs_body_mono
      openInt := hs '' raw.openInt
      isOpen_openInt := hs.isOpenMap _ raw.openInt_open
      openInt_subset := Set.image_mono raw.openInt_subset
      caps := Finset.univ.image (fun j => hs '' raw.caps j)
      caps_compact := fun C hC => by
        rcases Finset.mem_image.mp hC with ⟨j, -, rfl⟩
        exact (raw.caps_compact j).image hs.continuous
      caps_subset := fun C hC => by
        rcases Finset.mem_image.mp hC with ⟨j, -, rfl⟩
        exact ((hhs_maps j).trans
          ((raw.charts j).scaledEmbed_ball_one_subset_imgBall (raw.charts_scale j))).trans
          ((raw.charts_sub_int j).trans T₀.intSet_subset)
      caps_disjoint := fun C₁ hC₁ C₂ hC₂ hne => by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₁) with ⟨j₁, -, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₂) with ⟨j₂, -, rfl⟩
        exact hhs_disj (fun hEq => hne (by rw [hEq])) }
  have hT_next : HasOpenCapCores T₀ T_next := fun C hC => by
    rcases Finset.mem_image.mp hC with ⟨j, -, rfl⟩
    obtain ⟨V, hV_open, hV_ne, hV_sub⟩ := raw.caps_core j
    refine ⟨hs '' V, hs.isOpenMap _ hV_open, hV_ne.image hs, ?_⟩
    rintro _ ⟨y, hyV, rfl⟩
    have hy := hV_sub hyV
    refine ⟨⟨⟨y, hy.1, rfl⟩, ?_⟩, ?_⟩
    · rintro ⟨z, hzB, hzy⟩
      exact hy.2 (hs.injective hzy ▸ hzB)
    · exact raw.charts_sub_int j
        ((raw.charts j).scaledEmbed_ball_one_subset_imgBall (raw.charts_scale j)
          (hhs_maps j ⟨y, hy.1, rfl⟩))
  let H_next : M ≃ₜ M := G.trans hs
  have hH_next_body : T_next.body = H_next '' S.body s_next := by
    change hs '' (G '' S.body s_next) = _; rw [← Set.image_comp]; rfl
  have hH_next_open : T_next.openInt = H_next '' S.openInt s_next := by
    change hs '' (G '' S.openInt s_next) = _; rw [← Set.image_comp]; rfl
  have hH_next_caps : T_next.caps = Finset.univ.image (fun j : Fin m => H_next '' A_raw j) := by
    change Finset.univ.image (fun j => hs '' (G '' A_raw j)) = _
    congr 1; funext j; rw [← Set.image_comp]; rfl
  have hH_next_fix_compl : ∀ x ∉ T₀.intSet, H_next x = x := fun x hx => by
    change hs (prev.H (φ x)) = x
    rw [hφ_fix_compl_int x hx, prev.hH_fix_compl_int x hx, hhs_outW x (fun h => hx h.1)]
  have hH_agree_prev : ∀ x ∈ S.body s_k, H_next x = prev.H x := fun x hx => by
    change hs (G x) = prev.H x
    rw [hG_eq_prevBody x hx]
    exact hhs_fix_prevBody (prev.H x) (prev.hH_body.symm ▸ ⟨x, hx, rfl⟩)
  have hH_next_fix_bdy : ∀ x ∈ Set.range b.map, H_next x = x := fun x hx =>
    (hH_agree_prev x (S.bdy_subset s_k hx)).trans (prev.hH_fix_bdy x hx)
  let nextState : SliceRecState S (k + 1) :=
    { T := T_next, hT := hT_next, H := H_next,
      hH_body := hH_next_body, hH_open := hH_next_open, hH_caps := hH_next_caps,
      hH_fix_compl_int := hH_next_fix_compl, hH_fix_bdy := hH_next_fix_bdy }
  refine
    { raw := raw, next := nextState, hs := hs, hs_eq := rfl,
      next_stageHeight := rfl, next_body_eq := rfl, next_open_eq := rfl, next_caps_eq := rfl,
      H_agree_prev := hH_agree_prev, cap_nested := fun q hq => ?_,
      next_H_pres_prevCap := fun p hp x hx => ?_ }
  · let j : Fin m := S.idxOfPath (k + 1) q hq
    have hj_path : S.pathOfIdx (k + 1) j = q := S.pathOfIdx_idxOfPath (k + 1) q hq
    have hcap_eq : S.cap s_next q hq = A_raw j := by dsimp only [A_raw]; congr 1; exact hj_path.symm
    have hpar_eq : p_par j = q.drop (S.depthSeq (k + 1) - S.depthSeq k) := by
      dsimp only [p_par]; rw [hj_path]
    rw [hcap_eq]
    have h1 : H_next '' A_raw j = hs '' raw.caps j := Set.image_comp hs G (A_raw j)
    rw [h1]
    have hsub := ((hhs_maps j).trans
      ((raw.charts j).scaledEmbed_ball_one_subset_imgBall (raw.charts_scale j))).trans
      ((hchM_subW j).trans (hW_sub_prevCap j))
    have hpar_cap_eq : prev.H '' S.cap s_k (p_par j) (hp_par j) =
        prev.H '' S.cap s_k (q.drop (S.depthSeq (k + 1) - S.depthSeq k))
          (S.sliceDrop_mem_of_lt (Nat.lt_succ_self k) hq) := by congr 2
    exact hpar_cap_eq ▸ hsub
  · change hs (prev.H (φ x)) ∈ prev.H '' S.cap s_k p hp
    exact hhs_pres_prevCap (prev.H '' S.cap s_k p hp) (hprevCap_mem p hp)
      (prev.H (φ x)) ⟨φ x, hφ_pres_prevCap p hp hx, rfl⟩

private def sliceRecState
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    (k : ℕ) → SliceRecState S k
  | 0 => mkSliceRecStateZero S
  | k + 1 => (mkSliceRecTransition S k (sliceRecState S k)).next

open Classical in
private def rawCapStepOfSliceDisc
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    ∀ {k : ℕ} (T : FiniteCappedTower M (Set.range b.map) T₀.carrier k),
      HasOpenCapCores T₀ T → RawCapReplacementData T₀ T
  | 0, T, hT => offPathSmoothCapReplacement T₀ T hT
  | k + 1, T, hT =>
    if h : T = (sliceRecState S k).T then
      h ▸ (mkSliceRecTransition S k (sliceRecState S k)).raw
    else
      offPathSmoothCapReplacement T₀ T hT

/-- **Literal `SmoothCapReplacementStep T₀` constructed unconditionally from `ParallelSliceDiscTowerStep4D`**:
Runs pure `Nat.rec` `< 1 / 2^k` simultaneous cap squeezing on-path and `offPathSmoothCapReplacement`
off-path. -/
def smoothCapReplacementStep_of_sliceDiscStep
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    SmoothCapReplacementStep T₀ where
  initBody := fun _ _ => S.body (S.stageSeq 0)
  initBody_compact := fun _ _ => S.body_compact (S.stageSeq 0)
  initBody_subset := fun _ _ => S.body_subset (S.stageSeq 0)
  initBody_bdy := fun _ _ => S.bdy_subset (S.stageSeq 0)
  initOpenInt := fun _ _ => S.openInt (S.stageSeq 0)
  initOpenInt_open := fun _ _ => S.openInt_open (S.stageSeq 0)
  initOpenInt_subset := fun _ _ => S.openInt_subset (S.stageSeq 0)
  initCapCount := fun _ _ => S.pathCount 0
  initCharts := fun _ _ j => S.capChart (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  initCharts_scale := fun _ _ j => S.capChart_scale (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  initCharts_sub_int := fun _ _ j => S.capChart_sub_int (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  initCharts_disj_bdy := fun _ _ j => S.initChart_disj_bdy (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  initCharts_disj := fun _ _ i j hij =>
    S.capChart_disj (S.stageSeq 0) (S.pathOfIdx_mem 0 i) (S.pathOfIdx_mem 0 j)
      (fun h => hij (S.pathOfIdx_inj 0 h))
  initCaps := fun _ _ j => S.cap (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  initCaps_compact := fun _ _ j => S.cap_compact (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  initCaps_sub_ball := fun _ _ j => S.cap_sub_ball (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  initCaps_core := fun _ _ j => S.cap_openCore (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  nextBody := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).body
  nextBody_compact := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).body_compact
  nextBody_mono := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).body_mono
  nextBody_subset := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).body_subset
  nextOpenInt := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).openInt
  nextOpenInt_open := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).openInt_open
  nextOpenInt_mono := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).openInt_mono
  nextOpenInt_subset := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).openInt_subset
  nextCapHit := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).capHit
  nextCapCount := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).capCount
  nextCharts := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).charts
  nextCharts_scale := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).charts_scale
  nextCharts_sub_int := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).charts_sub_int
  nextCharts_disj := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).charts_disj
  nextCharts_nested := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).charts_nested
  nextCaps := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).caps
  nextCaps_compact := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).caps_compact
  nextCaps_sub_ball := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).caps_sub_ball
  nextCaps_core := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).caps_core

abbrev permit (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    TowerBuildingPermit T₀ :=
  towerBuildingPermit_of_squeezed_step T₀ (smoothCapReplacementStep_of_sliceDiscStep S)

abbrev embedSky (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    EmbeddedSkyscraper b :=
  squeezedSkyscraperOfPermit b T₀ hDisjK S.permit

def openTowerSub (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    Set S.embedSky.carrier :=
  S.embedSky.embed ⁻¹' squeezedTowerUnion S.permit

private lemma squeezedTowerSeq_eq_sliceRecState
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    ∀ k : ℕ, squeezedTowerSeq S.permit k = (sliceRecState S k).T := by
  let step := smoothCapReplacementStep_of_sliceDiscStep S
  intro k
  induction k with
  | zero => exact finiteCappedTower_ext' rfl rfl rfl rfl
  | succ m ih =>
    let T_m := squeezedTowerSeq S.permit m
    let hT_m : HasOpenCapCores T₀ T_m := squeezedTowerSeq_valid S.permit m
    let tr := mkSliceRecTransition S m (sliceRecState S m)
    have hstep_eq : ∀ (T : FiniteCappedTower M (Set.range b.map) T₀.carrier (m + 1))
        (hT : HasOpenCapCores T₀ T) (hEq : T = (sliceRecState S m).T),
        S.permit.buildNext T hT (skyscraperStageHeight (m + 1)) (skyscraperStageHeight_ge_four (m + 1))
          (1 / (2 : ℝ) ^ (m + 1)) (by positivity) = tr.next.T := by
      intro T hT hEq
      subst hEq
      let Tm := (sliceRecState S m).T
      have hraw : rawCapStepOfSliceDisc S Tm hT = tr.raw := by
        dsimp only [rawCapStepOfSliceDisc, Tm, tr]; exact dite_eq_left rfl
      have hhs_eq : nextSqueezingHomeo step Tm hT (skyscraperStageHeight (m + 1))
          (skyscraperStageHeight_ge_four (m + 1)) (1 / (2 : ℝ) ^ (m + 1)) (by positivity) = tr.hs := by
        unfold nextSqueezingHomeo
        rw [tr.hs_eq]
        have hgeneral : ∀ (R₁ R₂ : RawCapReplacementData T₀ Tm), R₁ = R₂ →
            (exists_simultaneous_cap_squeezing_homeo (W := T₀.intSet)
              R₁.charts R₁.charts_scale
              (fun j => fun y hy => ⟨R₁.charts_sub_int j hy, Set.notMem_empty y⟩)
              R₁.charts_disj R₁.caps R₁.caps_compact R₁.caps_sub_ball
              (show (0 : ℝ) < 1 / (2 : ℝ) ^ (m + 1) by positivity)).choose =
            (exists_simultaneous_cap_squeezing_homeo (W := T₀.intSet)
              R₂.charts R₂.charts_scale
              (fun j => fun y hy => ⟨R₂.charts_sub_int j hy, Set.notMem_empty y⟩)
              R₂.charts_disj R₂.caps R₂.caps_compact R₂.caps_sub_ball
              (show (0 : ℝ) < 1 / (2 : ℝ) ^ (m + 1) by positivity)).choose := by
          intro R₁ R₂ hR; subst hR; rfl
        exact hgeneral _ _ hraw
      apply finiteCappedTower_ext'
      · exact tr.next_stageHeight.symm
      · rw [towerBuildingPermit_buildNext_body_eq, tr.next_body_eq, hhs_eq]
        change tr.hs '' (rawCapStepOfSliceDisc S Tm hT).body = tr.hs '' tr.raw.body
        rw [hraw]
      · rw [towerBuildingPermit_buildNext_openInt_eq, tr.next_open_eq, hhs_eq]
        change tr.hs '' (rawCapStepOfSliceDisc S Tm hT).openInt = tr.hs '' tr.raw.openInt
        rw [hraw]
      · rw [tr.next_caps_eq]
        change Finset.univ.image (fun j => nextSqueezingHomeo step Tm hT
          (skyscraperStageHeight (m + 1)) (skyscraperStageHeight_ge_four (m + 1))
          (1 / (2 : ℝ) ^ (m + 1)) (by positivity) ''
          (rawCapStepOfSliceDisc S Tm hT).caps j) = Finset.univ.image (fun j => tr.hs '' tr.raw.caps j)
        rw [hhs_eq]
        have hgeneral : ∀ (R₁ R₂ : RawCapReplacementData T₀ Tm), R₁ = R₂ →
            Finset.univ.image (fun j => tr.hs '' R₁.caps j) =
            Finset.univ.image (fun j => tr.hs '' R₂.caps j) := by
          intro R₁ R₂ hR; subst hR; rfl
        exact hgeneral _ _ hraw
    exact hstep_eq T_m hT_m ih

lemma squeezedBody_eq (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) :
    (squeezedTowerSeq S.permit k).body = (sliceRecState S k).H '' S.body (S.stageSeq k) := by
  rw [squeezedTowerSeq_eq_sliceRecState S k, (sliceRecState S k).hH_body]

lemma squeezedOpenInt_eq (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) :
    (squeezedTowerSeq S.permit k).openInt = (sliceRecState S k).H '' S.openInt (S.stageSeq k) := by
  rw [squeezedTowerSeq_eq_sliceRecState S k, (sliceRecState S k).hH_open]

/-- Stage-`k` squeezed non-contractible Kirby homeomorphism
`(squeezedTowerSeq S.permit k).body ≃ₜ (S.carvedSeq k).carvedBody`. -/
def squeezedStageHomeo (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) :
    ((squeezedTowerSeq S.permit k).body : Set M) ≃ₜ
      ((S.carvedSeq k).carvedBody : Set StandardHandleH) :=
  (Homeomorph.setCongr (S.squeezedBody_eq k)).trans
    (((sliceRecState S k).H.image (S.body (S.stageSeq k))).symm.trans
      (S.stageHomeo (S.stageSeq k)))

def capOfPath (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (k : ℕ) (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k)) : Set M :=
  (sliceRecState S k).H '' S.cap (S.stageSeq k) p hp

lemma capOfPath_mem (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (k : ℕ) (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k)) :
    S.capOfPath k p hp ∈ (squeezedTowerSeq S.permit k).caps := by
  rw [squeezedTowerSeq_eq_sliceRecState S k, (sliceRecState S k).hH_caps]
  refine Finset.mem_image.mpr ⟨S.idxOfPath k p hp, Finset.mem_univ _, ?_⟩
  dsimp only [capOfPath]; congr 2; exact S.pathOfIdx_idxOfPath k p hp

lemma capOfPath_inj (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (k : ℕ) {p₁ p₂ : List ℕ} (hp₁ : p₁ ∈ spec.paths (S.depthSeq k))
    (hp₂ : p₂ ∈ spec.paths (S.depthSeq k)) (hne : p₁ ≠ p₂) :
    S.capOfPath k p₁ hp₁ ≠ S.capOfPath k p₂ hp₂ := fun hEq => by
  obtain ⟨U, _, ⟨u, hu⟩, hU_sub⟩ := S.cap_openCore (S.stageSeq k) p₁ hp₁
  have hdisj : Disjoint (S.capOfPath k p₁ hp₁) (S.capOfPath k p₂ hp₂) :=
    Set.disjoint_image_of_injective (sliceRecState S k).H.injective
      (S.cap_disjoint (S.stageSeq k) hp₁ hp₂ hne)
  have hmem : (sliceRecState S k).H u ∈ S.capOfPath k p₁ hp₁ := ⟨u, (hU_sub hu).1, rfl⟩
  exact Set.disjoint_left.mp hdisj hmem (hEq ▸ hmem)

lemma capOfPath_nested_step (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (k : ℕ) (q : List ℕ) (hq : q ∈ spec.paths (S.depthSeq (k + 1))) :
    S.capOfPath (k + 1) q hq ⊆
      S.capOfPath k (q.drop (S.depthSeq (k + 1) - S.depthSeq k))
        (S.sliceDrop_mem_of_lt (Nat.lt_succ_self k) hq) :=
  (mkSliceRecTransition S k (sliceRecState S k)).cap_nested q hq

lemma capOfPath_nested_of_lt (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {k₁ k₂ : ℕ} (hlt : k₁ < k₂) (q : List ℕ) (hq : q ∈ spec.paths (S.depthSeq k₂)) :
    S.capOfPath k₂ q hq ⊆
      S.capOfPath k₁ (q.drop (S.depthSeq k₂ - S.depthSeq k₁)) (S.sliceDrop_mem_of_lt hlt hq) := by
  induction k₂, hlt using Nat.le_induction generalizing q with
  | base => exact S.capOfPath_nested_step k₁ q hq
  | succ m hm ih =>
    have hstep := S.capOfPath_nested_step m q hq
    let q' := q.drop (S.depthSeq (m + 1) - S.depthSeq m)
    have hq' : q' ∈ spec.paths (S.depthSeq m) := S.sliceDrop_mem_of_lt (Nat.lt_succ_self m) hq
    have htrans := hstep.trans (ih q' hq')
    have hdrop_eq : q'.drop (S.depthSeq m - S.depthSeq k₁) = q.drop (S.depthSeq (m + 1) - S.depthSeq k₁) := by
      dsimp only [q']; rw [List.drop_drop]; congr 1
      have h1 : S.depthSeq k₁ ≤ S.depthSeq m := (S.depthSeq_strictMono hm).le
      have h2 : S.depthSeq m ≤ S.depthSeq (m + 1) := (S.depthSeq_strictMono (Nat.lt_succ_self m)).le
      omega
    have hcap_eq : S.capOfPath k₁ (q'.drop (S.depthSeq m - S.depthSeq k₁)) (S.sliceDrop_mem_of_lt hm hq') =
        S.capOfPath k₁ (q.drop (S.depthSeq (m + 1) - S.depthSeq k₁))
          (S.sliceDrop_mem_of_lt (Nat.lt_succ_of_lt hm) hq) := by congr 1
    exact hcap_eq ▸ htrans

lemma squeezedStageHomeo_compat (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (k : ℕ) (x : (squeezedTowerSeq S.permit k).body) :
    (S.squeezedStageHomeo (k + 1) ⟨x.1, squeezedTowerSeq_body_mono S.permit (Nat.le_succ k) x.2⟩).1 =
      (S.squeezedStageHomeo k x).1 := by
  let z : S.body (S.stageSeq k) :=
    ((sliceRecState S k).H.image (S.body (S.stageSeq k))).symm ⟨x.1, S.squeezedBody_eq k ▸ x.2⟩
  have hz_eq : (sliceRecState S k).H z.1 = x.1 :=
    congrArg Subtype.val (((sliceRecState S k).H.image _).apply_symm_apply ⟨x.1, S.squeezedBody_eq k ▸ x.2⟩)
  have hz_next : ((sliceRecState S (k + 1)).H.image (S.body (S.stageSeq (k + 1)))).symm
      ⟨x.1, S.squeezedBody_eq (k + 1) ▸ squeezedTowerSeq_body_mono S.permit (Nat.le_succ k) x.2⟩ =
      ⟨z.1, S.nextBody_mono (S.stageSeq k) z.2⟩ := by
    apply ((sliceRecState S (k + 1)).H.image _).injective
    rw [((sliceRecState S (k + 1)).H.image _).apply_symm_apply]
    apply Subtype.ext
    change x.1 = (sliceRecState S (k + 1)).H z.1
    have hagree : (sliceRecState S (k + 1)).H z.1 = (sliceRecState S k).H z.1 :=
      (mkSliceRecTransition S k (sliceRecState S k)).H_agree_prev z.1 z.2
    rw [hagree, hz_eq]
  have hsc1 : (Homeomorph.setCongr (S.squeezedBody_eq (k + 1)))
      ⟨x.1, squeezedTowerSeq_body_mono S.permit (Nat.le_succ k) x.2⟩ =
      ⟨x.1, S.squeezedBody_eq (k + 1) ▸ squeezedTowerSeq_body_mono S.permit (Nat.le_succ k) x.2⟩ :=
    Subtype.ext rfl
  have hsc0 : (Homeomorph.setCongr (S.squeezedBody_eq k)) x = ⟨x.1, S.squeezedBody_eq k ▸ x.2⟩ :=
    Subtype.ext rfl
  simp only [squeezedStageHomeo, Homeomorph.trans_apply, hsc1, hsc0, hz_next]
  exact S.nextHomeo_compat (S.stageSeq k) z

lemma squeezedStageHomeo_compat_le (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (x : (squeezedTowerSeq S.permit k₁).body) :
    (S.squeezedStageHomeo k₂ ⟨x.1, squeezedTowerSeq_body_mono S.permit hle x.2⟩).1 =
      (S.squeezedStageHomeo k₁ x).1 := by
  induction k₂, hle using Nat.le_induction with
  | base => rfl
  | succ m hm ih => exact (S.squeezedStageHomeo_compat m ⟨x.1, squeezedTowerSeq_body_mono S.permit hm x.2⟩).trans ih

lemma squeezedStageHomeo_compat_any (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {k₁ k₂ : ℕ} {x : M}
    (hx₁ : x ∈ (squeezedTowerSeq S.permit k₁).body)
    (hx₂ : x ∈ (squeezedTowerSeq S.permit k₂).body) :
    (S.squeezedStageHomeo k₁ ⟨x, hx₁⟩).1 = (S.squeezedStageHomeo k₂ ⟨x, hx₂⟩).1 := by
  rcases le_total k₁ k₂ with hle | hle
  · exact (S.squeezedStageHomeo_compat_le hle ⟨x, hx₁⟩).symm
  · exact S.squeezedStageHomeo_compat_le hle ⟨x, hx₂⟩

lemma squeezedStageHomeo_symm_compat_any (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {k₁ k₂ : ℕ} {q : StandardHandleH}
    (hq₁ : q ∈ (S.carvedSeq k₁).carvedBody) (hq₂ : q ∈ (S.carvedSeq k₂).carvedBody) :
    ((S.squeezedStageHomeo k₁).symm ⟨q, hq₁⟩).1 = ((S.squeezedStageHomeo k₂).symm ⟨q, hq₂⟩).1 := by
  wlog hle : k₁ ≤ k₂ generalizing k₁ k₂ hq₁ hq₂
  · exact (this hq₂ hq₁ (le_of_not_ge hle)).symm
  let x₁ := (S.squeezedStageHomeo k₁).symm ⟨q, hq₁⟩
  have hx₁_k₂ : x₁.1 ∈ (squeezedTowerSeq S.permit k₂).body :=
    squeezedTowerSeq_body_mono S.permit hle x₁.2
  have hImg : (S.squeezedStageHomeo k₂ ⟨x₁.1, hx₁_k₂⟩).1 = q := by
    rw [S.squeezedStageHomeo_compat_le hle x₁]
    exact congrArg Subtype.val ((S.squeezedStageHomeo k₁).apply_symm_apply ⟨q, hq₁⟩)
  have hSub : S.squeezedStageHomeo k₂ ⟨x₁.1, hx₁_k₂⟩ = ⟨q, hq₂⟩ := Subtype.ext hImg
  have := congrArg (fun z => ((S.squeezedStageHomeo k₂).symm z).1) hSub
  simpa using this

lemma squeezedStageHomeo_attaching (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (p : attachingRegion) :
    (S.squeezedStageHomeo 0 ⟨b.map p, (squeezedTowerSeq S.permit 0).bdy_subset ⟨p, rfl⟩⟩).1 = p.1 := by
  have hz0 : ((sliceRecState S 0).H.image (S.body (S.stageSeq 0))).symm
      ⟨b.map p, S.squeezedBody_eq 0 ▸ (squeezedTowerSeq S.permit 0).bdy_subset ⟨p, rfl⟩⟩ =
      ⟨b.map p, S.bdy_subset (S.stageSeq 0) ⟨p, rfl⟩⟩ := by
    apply ((sliceRecState S 0).H.image _).injective
    rw [((sliceRecState S 0).H.image _).apply_symm_apply]
    apply Subtype.ext
    exact ((sliceRecState S 0).hH_fix_bdy (b.map p) ⟨p, rfl⟩).symm
  have hsc : (Homeomorph.setCongr (S.squeezedBody_eq 0))
      ⟨b.map p, (squeezedTowerSeq S.permit 0).bdy_subset ⟨p, rfl⟩⟩ =
      ⟨b.map p, S.squeezedBody_eq 0 ▸ (squeezedTowerSeq S.permit 0).bdy_subset ⟨p, rfl⟩⟩ :=
    Subtype.ext rfl
  simp only [squeezedStageHomeo, Homeomorph.trans_apply, hsc, hz0]
  exact S.initHomeo_attaching p

lemma squeezedStageHomeo_openInt (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (k : ℕ) (x : (squeezedTowerSeq S.permit k).body) :
    x.1 ∈ (squeezedTowerSeq S.permit k).openInt ↔
      (S.squeezedStageHomeo k x).1 ∈ (S.carvedSeq k).carvedInt := by
  let z : S.body (S.stageSeq k) :=
    ((sliceRecState S k).H.image (S.body (S.stageSeq k))).symm ⟨x.1, S.squeezedBody_eq k ▸ x.2⟩
  have hz_eq : (sliceRecState S k).H z.1 = x.1 :=
    congrArg Subtype.val (((sliceRecState S k).H.image _).apply_symm_apply ⟨x.1, S.squeezedBody_eq k ▸ x.2⟩)
  have hsc : (Homeomorph.setCongr (S.squeezedBody_eq k)) x = ⟨x.1, S.squeezedBody_eq k ▸ x.2⟩ :=
    Subtype.ext rfl
  simp only [squeezedStageHomeo, Homeomorph.trans_apply, hsc]
  have hiff : x.1 ∈ (squeezedTowerSeq S.permit k).openInt ↔ z.1 ∈ S.openInt (S.stageSeq k) := by
    rw [S.squeezedOpenInt_eq k]
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact ((sliceRecState S k).H.injective (hyx.trans hz_eq.symm)) ▸ hy
    · intro hz; exact ⟨z.1, hz, hz_eq⟩
  exact hiff.trans (S.stageHomeo_openInt (S.stageSeq k) z)

lemma squeezedStageHomeo_mem_cap_oneStep (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (k : ℕ) (x : (squeezedTowerSeq S.permit (k + 1)).body)
    (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k))
    (hmem : (S.squeezedStageHomeo (k + 1) x).1 ∈ (S.carvedSeq k).openCarve ⟨p, List.mem_toFinset.mpr hp⟩) :
    x.1 ∈ S.capOfPath k p hp := by
  have hsc : (Homeomorph.setCongr (S.squeezedBody_eq (k + 1))) x = ⟨x.1, S.squeezedBody_eq (k + 1) ▸ x.2⟩ :=
    Subtype.ext rfl
  simp only [squeezedStageHomeo, Homeomorph.trans_apply, hsc] at hmem
  let z : S.body (S.stageSeq (k + 1)) :=
    ((sliceRecState S (k + 1)).H.image (S.body (S.stageSeq (k + 1)))).symm
      ⟨x.1, S.squeezedBody_eq (k + 1) ▸ x.2⟩
  have hz_eq : (sliceRecState S (k + 1)).H z.1 = x.1 :=
    congrArg Subtype.val
      (((sliceRecState S (k + 1)).H.image _).apply_symm_apply ⟨x.1, S.squeezedBody_eq (k + 1) ▸ x.2⟩)
  have hz_cap : z.1 ∈ S.cap (S.stageSeq k) p hp := S.nextHomeo_mem_prevCap (S.stageSeq k) z p hp hmem
  rw [← hz_eq]
  exact (mkSliceRecTransition S k (sliceRecState S k)).next_H_pres_prevCap p hp hz_cap

/-- All-stage cap localization: for ANY `k m : ℕ` and any `x ∈ body m`, if `eStage m x` enters
`(S.carvedSeq k).openCarve p`, then `x.1 ∈ S.capOfPath k p hp`! -/
lemma squeezedStageHomeo_mem_cap (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (k m : ℕ) (x : (squeezedTowerSeq S.permit m).body)
    (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k))
    (hmem : (S.squeezedStageHomeo m x).1 ∈ (S.carvedSeq k).openCarve ⟨p, List.mem_toFinset.mpr hp⟩) :
    x.1 ∈ S.capOfPath k p hp := by
  by_cases hle : m ≤ k
  · have hqB : (S.squeezedStageHomeo m x).1 ∈ (S.carvedSeq k).carvedBody :=
      S.carvedBody_mono hle (S.squeezedStageHomeo m x).2
    exact (hqB (mem_iUnion.mpr ⟨⟨p, List.mem_toFinset.mpr hp⟩, hmem⟩)).elim
  · have hlt : k < m := Nat.lt_of_not_ge hle
    clear hle
    induction m, hlt using Nat.le_induction with
    | base => exact S.squeezedStageHomeo_mem_cap_oneStep k x p hp hmem
    | succ r hr ih =>
      by_cases hx_prev : x.1 ∈ (squeezedTowerSeq S.permit r).body
      · have hprev_eq := S.squeezedStageHomeo_compat r ⟨x.1, hx_prev⟩
        exact ih ⟨x.1, hx_prev⟩ (hprev_eq ▸ hmem)
      · have hq_notB : (S.squeezedStageHomeo (r + 1) x).1 ∉ (S.carvedSeq r).carvedBody := by
          intro hqB
          let y := (S.squeezedStageHomeo r).symm ⟨(S.squeezedStageHomeo (r + 1) x).1, hqB⟩
          have hy_eq : (S.squeezedStageHomeo (r + 1)
              ⟨y.1, squeezedTowerSeq_body_mono S.permit (Nat.le_succ r) y.2⟩).1 =
              (S.squeezedStageHomeo (r + 1) x).1 := by
            rw [S.squeezedStageHomeo_compat r y]
            exact congrArg Subtype.val ((S.squeezedStageHomeo r).apply_symm_apply _)
          have hxy : y.1 = x.1 :=
            congrArg (Subtype.val : (squeezedTowerSeq S.permit (r + 1)).body → M)
              ((S.squeezedStageHomeo (r + 1)).injective (Subtype.ext hy_eq))
          exact hx_prev (hxy ▸ y.2)
        have hq_open : (S.squeezedStageHomeo (r + 1) x).1 ∈ ⋃ q', (S.carvedSeq r).openCarve q' := by
          unfold SliceDiscCarvedHandle4D.carvedBody at hq_notB; exact not_not.mp hq_notB
        rcases mem_iUnion.mp hq_open with ⟨⟨q', hq'⟩, hq'mem⟩
        have hq'_paths : q' ∈ spec.paths (S.depthSeq r) := List.mem_toFinset.mp hq'
        have hx_cap_r : x.1 ∈ S.capOfPath r q' hq'_paths :=
          S.squeezedStageHomeo_mem_cap_oneStep r x q' hq'_paths hq'mem
        have hq_in_drop : (S.squeezedStageHomeo (r + 1) x).1 ∈
            (S.carvedSeq k).openCarve
              ⟨q'.drop (S.depthSeq r - S.depthSeq k),
                List.mem_toFinset.mpr (S.sliceDrop_mem_of_lt hr hq'_paths)⟩ :=
          S.carvedSeq_ballRange_subset_openCarve_of_lt hr q' hq'_paths
            ((S.carvedSeq r).openCarve_subset_ballRange ⟨q', hq'⟩ hq'mem)
        have hdrop_eq : q'.drop (S.depthSeq r - S.depthSeq k) = p := by
          by_contra hne
          have hne_sub : (⟨q'.drop (S.depthSeq r - S.depthSeq k),
              List.mem_toFinset.mpr (S.sliceDrop_mem_of_lt hr hq'_paths)⟩ :
              {p : List ℕ // p ∈ (spec.paths (S.depthSeq k)).toFinset}) ≠
            ⟨p, List.mem_toFinset.mpr hp⟩ := fun h => hne (congrArg Subtype.val h)
          exact Set.disjoint_left.mp ((S.carvedSeq k).openCarve_pairwiseDisjoint hne_sub) hq_in_drop hmem
        have hx_drop := S.capOfPath_nested_of_lt hr q' hq'_paths hx_cap_r
        have hcap_eq : S.capOfPath k (q'.drop (S.depthSeq r - S.depthSeq k)) (S.sliceDrop_mem_of_lt hr hq'_paths) =
            S.capOfPath k p hp := by congr 1
        exact hcap_eq ▸ hx_drop

/-! ### 3.3 Slice-Disc Limit Set, USC Decomposition, Open-Skyscraper Homeomorphism,
Prop. 26.7 Quotient Homeomorphism, & `KirbyCollarAddingData` `(H4)` -/

/-- The closed compact slice-disc limit set `Λ = ⋂ k, ⋃ p, range ((carvedSeq k).ballEmb p) ⊆ D² × D²`. -/
def sliceLimitSet (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    Set StandardHandleH :=
  ⋂ k : ℕ, ⋃ p, Set.range ((S.carvedSeq k).ballEmb p)

/-- The open slice-disc complement `Λᶜ ⊆ D² × D²`. -/
def sliceOpenTower (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    Set StandardHandleH :=
  (S.sliceLimitSet)ᶜ

lemma sliceOpenTower_eq_iUnion_compl_ballRange
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    S.sliceOpenTower = ⋃ k : ℕ, (⋃ p, Set.range ((S.carvedSeq k).ballEmb p))ᶜ := by
  ext q
  simp only [sliceOpenTower, sliceLimitSet, mem_compl_iff, mem_iInter, not_forall, mem_iUnion]

lemma sliceOpenTower_eq_iUnion_carvedBody
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    S.sliceOpenTower = ⋃ k : ℕ, (S.carvedSeq k).carvedBody := by
  rw [S.sliceOpenTower_eq_iUnion_compl_ballRange]
  apply Subset.antisymm
  · refine iUnion_subset fun k => Subset.trans ?_ (subset_iUnion (fun j => (S.carvedSeq j).carvedBody) k)
    intro q hq hmem
    apply hq
    rcases mem_iUnion.mp hmem with ⟨p, hp⟩
    exact mem_iUnion.mpr ⟨p, (S.carvedSeq k).openCarve_subset_ballRange p hp⟩
  · exact iUnion_subset fun k =>
      (S.carvedBody_subset_compl_next_ballRange k).trans
        (subset_iUnion (fun j => (⋃ p, Set.range ((S.carvedSeq j).ballEmb p))ᶜ) (k + 1))

lemma isOpen_sliceOpenTower (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    IsOpen S.sliceOpenTower := by
  rw [S.sliceOpenTower_eq_iUnion_compl_ballRange]
  exact isOpen_iUnion fun k =>
    (isClosed_iUnion_of_finite (S.carvedSeq k).isClosed_ballRange).isOpen_compl

lemma carvedBody_subset_sliceOpenTower (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (k : ℕ) : (S.carvedSeq k).carvedBody ⊆ S.sliceOpenTower := by
  rw [S.sliceOpenTower_eq_iUnion_carvedBody]
  exact subset_iUnion (fun j => (S.carvedSeq j).carvedBody) k

lemma exists_unique_slicePath_of_mem_limitSet
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {q : StandardHandleH} (hq : q ∈ S.sliceLimitSet) (k : ℕ) :
    ∃! p : {p : List ℕ // p ∈ (spec.paths (S.depthSeq k)).toFinset},
      q ∈ (S.carvedSeq k).openCarve p := by
  have hmem : q ∈ ⋃ r, Set.range ((S.carvedSeq (k + 1)).ballEmb r) := mem_iInter.mp hq (k + 1)
  rcases mem_iUnion.mp hmem with ⟨r, hr⟩
  have hopen := S.nextCarved_nested (S.stageSeq k) r.1 (List.mem_toFinset.mp r.2) hr
  refine ⟨_, hopen, fun p' hp' => ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp ((S.carvedSeq k).openCarve_pairwiseDisjoint hne) hp' hopen

/-- Unique stage-`k` path of a slice-disc limit point `q ∈ S.sliceLimitSet`. -/
def sliceLimitPath (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {q : StandardHandleH} (hq : q ∈ S.sliceLimitSet) (k : ℕ) :
    {p : List ℕ // p ∈ (spec.paths (S.depthSeq k)).toFinset} :=
  (S.exists_unique_slicePath_of_mem_limitSet hq k).choose

lemma sliceLimitPath_mem_openCarve (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {q : StandardHandleH} (hq : q ∈ S.sliceLimitSet) (k : ℕ) :
    q ∈ (S.carvedSeq k).openCarve (S.sliceLimitPath hq k) :=
  (S.exists_unique_slicePath_of_mem_limitSet hq k).choose_spec.1

lemma sliceLimitPath_unique (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {q : StandardHandleH} (hq : q ∈ S.sliceLimitSet) (k : ℕ)
    (p : {p : List ℕ // p ∈ (spec.paths (S.depthSeq k)).toFinset})
    (hopen : q ∈ (S.carvedSeq k).openCarve p) :
    p = S.sliceLimitPath hq k :=
  (S.exists_unique_slicePath_of_mem_limitSet hq k).choose_spec.2 p hopen

lemma sliceLimitPath_drop_succ (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {q : StandardHandleH} (hq : q ∈ S.sliceLimitSet) (k : ℕ) :
    (S.sliceLimitPath hq (k + 1)).1.drop (S.depthSeq (k + 1) - S.depthSeq k) =
      (S.sliceLimitPath hq k).1 := by
  have h1 : q ∈ Set.range ((S.carvedSeq (k + 1)).ballEmb (S.sliceLimitPath hq (k + 1))) :=
    (S.carvedSeq (k + 1)).openCarve_subset_ballRange _ (S.sliceLimitPath_mem_openCarve hq (k + 1))
  have h2 := S.nextCarved_nested (S.stageSeq k) (S.sliceLimitPath hq (k + 1)).1
    (List.mem_toFinset.mp (S.sliceLimitPath hq (k + 1)).2) h1
  exact congrArg Subtype.val (S.sliceLimitPath_unique hq k _ h2)

/-- The compact limit continuum `C_ω = ⋂ k, Set.range ((carvedSeq k).ballEmb (sliceLimitPath hq k))`. -/
def sliceLimitComponent (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {q : StandardHandleH} (hq : q ∈ S.sliceLimitSet) : Set StandardHandleH :=
  ⋂ k : ℕ, Set.range ((S.carvedSeq k).ballEmb (S.sliceLimitPath hq k))

lemma mem_sliceLimitComponent_self (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {q : StandardHandleH} (hq : q ∈ S.sliceLimitSet) :
    q ∈ S.sliceLimitComponent hq :=
  mem_iInter.mpr fun k =>
    (S.carvedSeq k).openCarve_subset_ballRange _ (S.sliceLimitPath_mem_openCarve hq k)

lemma sliceLimitComponent_subset_limitSet (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {q : StandardHandleH} (hq : q ∈ S.sliceLimitSet) :
    S.sliceLimitComponent hq ⊆ S.sliceLimitSet := fun _ hr =>
  mem_iInter.mpr fun k => mem_iUnion.mpr ⟨S.sliceLimitPath hq k, mem_iInter.mp hr k⟩

lemma sliceLimitPath_eq_of_mem_component (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {q r : StandardHandleH} (hq : q ∈ S.sliceLimitSet) (hr : r ∈ S.sliceLimitComponent hq) (k : ℕ) :
    S.sliceLimitPath (S.sliceLimitComponent_subset_limitSet hq hr) k = S.sliceLimitPath hq k := by
  have hr_succ : r ∈ Set.range ((S.carvedSeq (k + 1)).ballEmb (S.sliceLimitPath hq (k + 1))) :=
    mem_iInter.mp hr (k + 1)
  have hr_open : r ∈ (S.carvedSeq k).openCarve
      ⟨(S.sliceLimitPath hq (k + 1)).1.drop (S.depthSeq (k + 1) - S.depthSeq k),
        List.mem_toFinset.mpr (S.sliceDrop_mem_of_lt (Nat.lt_succ_self k)
          (List.mem_toFinset.mp (S.sliceLimitPath hq (k + 1)).2))⟩ :=
    S.nextCarved_nested (S.stageSeq k) (S.sliceLimitPath hq (k + 1)).1
      (List.mem_toFinset.mp (S.sliceLimitPath hq (k + 1)).2) hr_succ
  have hsub : (⟨(S.sliceLimitPath hq (k + 1)).1.drop (S.depthSeq (k + 1) - S.depthSeq k),
      List.mem_toFinset.mpr (S.sliceDrop_mem_of_lt (Nat.lt_succ_self k)
        (List.mem_toFinset.mp (S.sliceLimitPath hq (k + 1)).2))⟩ :
      {p : List ℕ // p ∈ (spec.paths (S.depthSeq k)).toFinset}) = S.sliceLimitPath hq k :=
    Subtype.ext (S.sliceLimitPath_drop_succ hq k)
  rw [hsub] at hr_open
  exact (S.sliceLimitPath_unique (S.sliceLimitComponent_subset_limitSet hq hr) k _ hr_open).symm

lemma sliceLimitComponent_eq_of_mem (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {q₁ q₂ r : StandardHandleH} (hq₁ : q₁ ∈ S.sliceLimitSet) (hq₂ : q₂ ∈ S.sliceLimitSet)
    (hr₁ : r ∈ S.sliceLimitComponent hq₁) (hr₂ : r ∈ S.sliceLimitComponent hq₂) :
    S.sliceLimitComponent hq₁ = S.sliceLimitComponent hq₂ := by
  have hpath : ∀ k : ℕ, S.sliceLimitPath hq₁ k = S.sliceLimitPath hq₂ k := fun k =>
    (S.sliceLimitPath_eq_of_mem_component hq₁ hr₁ k).symm.trans
      (S.sliceLimitPath_eq_of_mem_component hq₂ hr₂ k)
  unfold sliceLimitComponent
  congr 1; funext k; rw [hpath k]

lemma isClosed_sliceLimitComponent (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {q : StandardHandleH} (hq : q ∈ S.sliceLimitSet) :
    IsClosed (S.sliceLimitComponent hq) :=
  isClosed_iInter fun k => (S.carvedSeq k).isClosed_ballRange _

private lemma solidTorusToHandle_injective : Function.Injective solidTorusToHandle := by
  intro u₁ u₂ h
  apply Prod.ext
  · exact congrArg (fun p : StandardHandleH => p.1) h
  · exact Subtype.ext (congrArg (fun p : StandardHandleH => (p.2 : Decomposition.Euc 2)) h)

private lemma mem_ballRange_inter_handleBoundary_iff
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (k : ℕ) (p : {p : List ℕ // p ∈ (spec.paths (S.depthSeq k)).toFinset})
    {q : StandardHandleH} (hqB : q ∈ HandleBoundary) :
    q ∈ Set.range ((S.carvedSeq k).ballEmb p) ↔
      ∃ x : SolidTorus, solidTorusToHandle x = q ∧ x ∈ Set.range (spec.emb p.1).toFun := by
  constructor
  · intro hqR
    have hinter : q ∈ Set.range ((S.carvedSeq k).ballEmb p) ∩ HandleBoundary := ⟨hqR, hqB⟩
    rw [(S.carvedSeq k).ballEmb_inter_handleBoundary p] at hinter
    rcases hinter with ⟨r, hrV, rfl⟩
    let v : SolidTorus := (r.1, ⟨r.2.1, mem_sphere_zero_iff_norm.mpr hrV⟩)
    have hrv : solidTorusToHandle v = r := Prod.ext rfl (Subtype.ext rfl)
    rw [← hrv, (S.carvedSeq k).ballEmb_verticalTrace_eq p v]
    refine ⟨((S.carvedSeq k).ballEmb_verticalTrace_emb p).toFun v, rfl, ?_⟩
    rw [← S.carved_verticalTrace_range_eq (S.stageSeq k) p]
    exact ⟨v, rfl⟩
  · rintro ⟨x, rfl, hx⟩
    rw [← S.carved_verticalTrace_range_eq (S.stageSeq k) p] at hx
    rcases hx with ⟨v, rfl⟩
    exact ⟨solidTorusToHandle v, (S.carvedSeq k).ballEmb_verticalTrace_eq p v⟩

/-- **Key Boundary Intersection Lemma**: Even though `sliceLimitComponent hq` extends deep into
`handleInterior`, EVERY limit component meets `verticalBoundaryH ⊆ HandleBoundary` in a nonempty
Bing–Whitehead limit point `solidTorusToHandle u`! -/
lemma sliceLimitComponent_inter_verticalBoundary_nonempty
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {q : StandardHandleH} (hq : q ∈ S.sliceLimitSet) :
    ∃ u : SolidTorus,
      solidTorusToHandle u ∈ S.sliceLimitComponent hq ∧
      ∀ k : ℕ, u ∈ Set.range (spec.emb (S.sliceLimitPath hq k).1).toFun := by
  let K : ℕ → Set SolidTorus := fun k => Set.range (spec.emb (S.sliceLimitPath hq k).1).toFun
  have hK_cpt : ∀ k, IsCompact (K k) := fun k => isCompact_range (spec.emb _).continuous_toFun
  have hK_ne : ∀ k, (K k).Nonempty := fun k =>
    ⟨(spec.emb (S.sliceLimitPath hq k).1).toFun
      (⟨0, mem_closedBall_self zero_le_one⟩,
        ⟨mkEuc2 1 0, by
          rw [UnitSphere, mem_sphere_zero_iff_norm]
          have hsq : ‖mkEuc2 1 0‖ ^ 2 = 1 := by rw [euc2_norm_sq]; simp
          nlinarith [norm_nonneg (mkEuc2 1 0)]⟩),
      ⟨_, rfl⟩⟩
  have hK_anti : ∀ k, K (k + 1) ⊆ K k := fun k u hu => by
    have huB : solidTorusToHandle u ∈ HandleBoundary := by
      rw [handleBoundary_eq_union]; exact Or.inr (mem_sphere_zero_iff_norm.mp u.2.2)
    have huR1 : solidTorusToHandle u ∈ Set.range ((S.carvedSeq (k + 1)).ballEmb (S.sliceLimitPath hq (k + 1))) :=
      (S.mem_ballRange_inter_handleBoundary_iff (k + 1) (S.sliceLimitPath hq (k + 1)) huB).mpr ⟨u, rfl, hu⟩
    have huOpen : solidTorusToHandle u ∈ (S.carvedSeq k).openCarve
        ⟨(S.sliceLimitPath hq (k + 1)).1.drop (S.depthSeq (k + 1) - S.depthSeq k),
          List.mem_toFinset.mpr (S.sliceDrop_mem_of_lt (Nat.lt_succ_self k)
            (List.mem_toFinset.mp (S.sliceLimitPath hq (k + 1)).2))⟩ :=
      S.nextCarved_nested (S.stageSeq k) (S.sliceLimitPath hq (k + 1)).1
        (List.mem_toFinset.mp (S.sliceLimitPath hq (k + 1)).2) huR1
    have hsub : (⟨(S.sliceLimitPath hq (k + 1)).1.drop (S.depthSeq (k + 1) - S.depthSeq k),
        List.mem_toFinset.mpr (S.sliceDrop_mem_of_lt (Nat.lt_succ_self k)
          (List.mem_toFinset.mp (S.sliceLimitPath hq (k + 1)).2))⟩ :
        {p : List ℕ // p ∈ (spec.paths (S.depthSeq k)).toFinset}) = S.sliceLimitPath hq k :=
      Subtype.ext (S.sliceLimitPath_drop_succ hq k)
    rw [hsub] at huOpen
    have huR0 := (S.carvedSeq k).openCarve_subset_ballRange _ huOpen
    rcases (S.mem_ballRange_inter_handleBoundary_iff k (S.sliceLimitPath hq k) huB).mp huR0 with ⟨x, hxu, hx⟩
    exact (solidTorusToHandle_injective hxu) ▸ hx
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hK_anti hK_ne (hK_cpt 0) (fun k => (hK_cpt k).isClosed)
  have huB : solidTorusToHandle u ∈ HandleBoundary := by
    rw [handleBoundary_eq_union]; exact Or.inr (mem_sphere_zero_iff_norm.mp u.2.2)
  refine ⟨u, mem_iInter.mpr fun k => ?_, fun k => mem_iInter.mp hu k⟩
  exact (S.mem_ballRange_inter_handleBoundary_iff k (S.sliceLimitPath hq k) huB).mpr
    ⟨u, rfl, mem_iInter.mp hu k⟩

/-- **The Slice-Disc Limit Decomposition `D_Λ : Decomposition Ball4`**:
Non-degenerate elements are `handleToBall4 '' S.sliceLimitComponent hq` (`q ∈ S.sliceLimitSet`). -/
def sliceLimitDecomp (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    Decomposition Ball4 where
  elements := {Δ : Set Ball4 | ∃ (q : StandardHandleH) (hq : q ∈ S.sliceLimitSet),
    Δ = handleToBall4 '' S.sliceLimitComponent hq}
  pairwiseDisjoint := by
    rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩ hne
    rw [Function.onFun, id, id, Set.disjoint_left]
    rintro _ ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, hEq⟩
    have hr_eq : r₁ = r₂ := handleToBall4.injective hEq.symm
    subst hr_eq
    exact hne (congrArg (Set.image handleToBall4) (S.sliceLimitComponent_eq_of_mem hq₁ hq₂ hr₁ hr₂))

lemma sliceLimitDecomp_rel_handleToBall4_iff
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (q₁ q₂ : StandardHandleH) :
    S.sliceLimitDecomp.rel (handleToBall4 q₁) (handleToBall4 q₂) ↔
      q₁ = q₂ ∨ ∃ (h₁ : q₁ ∈ S.sliceLimitSet) (h₂ : q₂ ∈ S.sliceLimitSet),
        ∀ k : ℕ, S.sliceLimitPath h₁ k = S.sliceLimitPath h₂ k := by
  constructor
  · rintro (hEq | ⟨_, ⟨q₀, hq₀, rfl⟩, ⟨r₁, hr₁, h1⟩, ⟨r₂, hr₂, h2⟩⟩)
    · exact Or.inl (handleToBall4.injective hEq)
    · have h1' : r₁ = q₁ := handleToBall4.injective h1
      have h2' : r₂ = q₂ := handleToBall4.injective h2
      subst h1'; subst h2'
      refine Or.inr ⟨S.sliceLimitComponent_subset_limitSet hq₀ hr₁,
        S.sliceLimitComponent_subset_limitSet hq₀ hr₂, fun k => ?_⟩
      exact (S.sliceLimitPath_eq_of_mem_component hq₀ hr₁ k).trans
        (S.sliceLimitPath_eq_of_mem_component hq₀ hr₂ k).symm
  · rintro (rfl | ⟨h₁, h₂, hpath⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨handleToBall4 '' S.sliceLimitComponent h₁, ⟨q₁, h₁, rfl⟩,
        ⟨q₁, S.mem_sliceLimitComponent_self h₁, rfl⟩, ⟨q₂, ?_, rfl⟩⟩
      exact mem_iInter.mpr fun k => by
        rw [hpath k]
        exact (S.carvedSeq k).openCarve_subset_ballRange _ (S.sliceLimitPath_mem_openCarve h₂ k)

lemma body_subset_open_compl_next_caps
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) :
    S.embedSky.embed ⁻¹' (squeezedTowerSeq S.permit k).body ⊆
      S.embedSky.embed ⁻¹' (⋃ C ∈ (squeezedTowerSeq S.permit (k + 1)).caps, C)ᶜ ∧
    S.embedSky.embed ⁻¹' (⋃ C ∈ (squeezedTowerSeq S.permit (k + 1)).caps, C)ᶜ ⊆
      S.embedSky.embed ⁻¹' (squeezedTowerSeq S.permit (k + 1)).body := by
  have hspec := squeezedSkyscraperOfPermit_spec b T₀ hDisjK S.permit
  constructor
  · intro x hx hmem
    rcases mem_iUnion₂.mp hmem with ⟨C, hC, hxC⟩
    exact Set.disjoint_left.mp
      (S.permit.buildNext_caps_disjoint_prev_body (squeezedTowerSeq S.permit k)
        (squeezedTowerSeq_valid S.permit k) (skyscraperStageHeight (k + 1))
        (skyscraperStageHeight_ge_four (k + 1)) (1 / (2 : ℝ) ^ (k + 1)) (by positivity) C hC) hx hxC
  · intro x hx
    have hx_cl : S.embedSky.embed x ∈ closure (squeezedTowerUnion S.permit) := by
      rw [← hspec.1]; exact ⟨x, rfl⟩
    have hcov := squeezedTowerUnion_subset_body_union_caps S.permit (k + 1)
    have hclosed : IsClosed ((squeezedTowerSeq S.permit (k + 1)).body ∪
        ⋃ C ∈ (squeezedTowerSeq S.permit (k + 1)).caps, C) :=
      (squeezedTowerSeq S.permit (k + 1)).isCompact_body.isClosed.union
        ((squeezedTowerSeq S.permit (k + 1)).caps.finite_toSet.isClosed_biUnion fun C hC =>
          ((squeezedTowerSeq S.permit (k + 1)).caps_compact C hC).isClosed)
    rcases closure_minimal hcov hclosed hx_cl with hB | hC
    · exact hB
    · exact False.elim (hx hC)

lemma dense_openTowerSub (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    Dense S.openTowerSub := by
  have hspec := squeezedSkyscraperOfPermit_spec b T₀ hDisjK S.permit
  rw [dense_iff_closure_eq]
  ext x; simp only [mem_univ, iff_true]
  rw [S.embedSky.isEmbedding.isInducing.closure_eq_preimage_closure_image, mem_preimage]
  have himg : S.embedSky.embed '' S.openTowerSub = squeezedTowerUnion S.permit := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hy
      have hy_range : y ∈ Set.range S.embedSky.embed := by rw [hspec.1]; exact subset_closure hy
      rcases hy_range with ⟨z, rfl⟩; exact ⟨z, hy, rfl⟩
  rw [himg, ← hspec.1]; exact ⟨x, rfl⟩

/-- **Unconditional Open-Skyscraper Homeomorphism for `ParallelSliceDiscTowerStep4D`**:
`S.openTowerSub ≃ₜ S.sliceOpenTower` (`Λᶜ ⊆ D² × D²`)! -/
def openSkyscraperHomeo_of_sliceDiscStep
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    S.openTowerSub ≃ₜ S.sliceOpenTower := by
  classical
  have hspec := squeezedSkyscraperOfPermit_spec b T₀ hDisjK S.permit
  let toFun : S.openTowerSub → S.sliceOpenTower := fun x =>
    let k := (mem_iUnion.mp x.2).choose
    have hxk : S.embedSky.embed x.1 ∈ (squeezedTowerSeq S.permit k).body :=
      (mem_iUnion.mp x.2).choose_spec
    ⟨(S.squeezedStageHomeo k ⟨S.embedSky.embed x.1, hxk⟩).1,
      S.carvedBody_subset_sliceOpenTower k (S.squeezedStageHomeo k ⟨S.embedSky.embed x.1, hxk⟩).2⟩
  have hto_eq : ∀ (x : S.openTowerSub) (k : ℕ)
      (hxk : S.embedSky.embed x.1 ∈ (squeezedTowerSeq S.permit k).body),
      (toFun x).1 = (S.squeezedStageHomeo k ⟨S.embedSky.embed x.1, hxk⟩).1 := fun x k hxk =>
    S.squeezedStageHomeo_compat_any (mem_iUnion.mp x.2).choose_spec hxk
  have hcov_open := S.sliceOpenTower_eq_iUnion_carvedBody
  let invFun : S.sliceOpenTower → S.openTowerSub := fun q =>
    have hq_ex : ∃ k : ℕ, q.1 ∈ (S.carvedSeq k).carvedBody := mem_iUnion.mp (hcov_open ▸ q.2)
    let k := hq_ex.choose
    let y := (S.squeezedStageHomeo k).symm ⟨q.1, hq_ex.choose_spec⟩
    have hy_range : y.1 ∈ Set.range S.embedSky.embed := by
      rw [hspec.1]; exact subset_closure (mem_iUnion.mpr ⟨k, y.2⟩)
    let x := S.embedSky.isEmbedding.toHomeomorph.symm ⟨y.1, hy_range⟩
    have hx_emb : S.embedSky.embed x = y.1 :=
      congrArg Subtype.val (S.embedSky.isEmbedding.toHomeomorph.apply_symm_apply ⟨y.1, hy_range⟩)
    ⟨x, by change S.embedSky.embed x ∈ squeezedTowerUnion S.permit; rw [hx_emb]; exact mem_iUnion.mpr ⟨k, y.2⟩⟩
  have hinv_emb : ∀ (q : S.sliceOpenTower) (k : ℕ) (hqk : q.1 ∈ (S.carvedSeq k).carvedBody),
      S.embedSky.embed (invFun q).1 = ((S.squeezedStageHomeo k).symm ⟨q.1, hqk⟩).1 := fun q k hqk => by
    have hq_ex : ∃ m : ℕ, q.1 ∈ (S.carvedSeq m).carvedBody := mem_iUnion.mp (hcov_open ▸ q.2)
    have h1 : S.embedSky.embed (invFun q).1 =
        ((S.squeezedStageHomeo hq_ex.choose).symm ⟨q.1, hq_ex.choose_spec⟩).1 :=
      congrArg Subtype.val (S.embedSky.isEmbedding.toHomeomorph.apply_symm_apply _)
    exact h1.trans (S.squeezedStageHomeo_symm_compat_any hq_ex.choose_spec hqk)
  have hleft : Function.LeftInverse invFun toFun := fun x => by
    rcases mem_iUnion.mp x.2 with ⟨k, hxk⟩
    apply Subtype.ext; apply S.embedSky.isEmbedding.injective
    have hqk : (toFun x).1 ∈ (S.carvedSeq k).carvedBody := by
      rw [hto_eq x k hxk]; exact (S.squeezedStageHomeo k ⟨S.embedSky.embed x.1, hxk⟩).2
    rw [hinv_emb (toFun x) k hqk]
    have hSub : (⟨(toFun x).1, hqk⟩ : (S.carvedSeq k).carvedBody) =
        S.squeezedStageHomeo k ⟨S.embedSky.embed x.1, hxk⟩ := Subtype.ext (hto_eq x k hxk)
    rw [hSub, Homeomorph.symm_apply_apply]
  have hright : Function.RightInverse invFun toFun := fun q => by
    have hq_u : q.1 ∈ ⋃ k : ℕ, (S.carvedSeq k).carvedBody := by rw [← hcov_open]; exact q.2
    rcases mem_iUnion.mp hq_u with ⟨k, hqk⟩
    apply Subtype.ext
    have hxk : S.embedSky.embed (invFun q).1 ∈ (squeezedTowerSeq S.permit k).body := by
      rw [hinv_emb q k hqk]; exact ((S.squeezedStageHomeo k).symm ⟨q.1, hqk⟩).2
    rw [hto_eq (invFun q) k hxk]
    have hSub : (⟨S.embedSky.embed (invFun q).1, hxk⟩ : (squeezedTowerSeq S.permit k).body) =
        (S.squeezedStageHomeo k).symm ⟨q.1, hqk⟩ := Subtype.ext (hinv_emb q k hqk)
    rw [hSub, Homeomorph.apply_symm_apply]
  have hcont_to : Continuous toFun := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases mem_iUnion.mp x.2 with ⟨k, hxk⟩
    let W_car : Set S.embedSky.carrier :=
      S.embedSky.embed ⁻¹' (⋃ C ∈ (squeezedTowerSeq S.permit (k + 1)).caps, C)ᶜ
    have hW_car_open : IsOpen W_car := by
      have hcl : IsClosed (⋃ C ∈ (squeezedTowerSeq S.permit (k + 1)).caps, C) :=
        (squeezedTowerSeq S.permit (k + 1)).caps.finite_toSet.isClosed_biUnion fun C hC =>
          ((squeezedTowerSeq S.permit (k + 1)).caps_compact C hC).isClosed
      exact hcl.isOpen_compl.preimage S.embedSky.isEmbedding.continuous
    let W : Set S.openTowerSub := Subtype.val ⁻¹' W_car
    have hW_open : IsOpen W := hW_car_open.preimage continuous_subtype_val
    have hpair := S.body_subset_open_compl_next_caps k
    let g : W → S.sliceOpenTower := fun y =>
      ⟨(S.squeezedStageHomeo (k + 1) ⟨S.embedSky.embed y.1.1, hpair.2 y.2⟩).1,
        S.carvedBody_subset_sliceOpenTower (k + 1)
          (S.squeezedStageHomeo (k + 1) ⟨S.embedSky.embed y.1.1, hpair.2 y.2⟩).2⟩
    have hg_cont : Continuous g := Continuous.subtype_mk
      (continuous_subtype_val.comp ((S.squeezedStageHomeo (k + 1)).continuous.comp
        ((S.embedSky.isEmbedding.continuous.comp
          (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))) _
    have hEq_W : ContinuousOn toFun W := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hfun : W.domRestrict toFun = g := by
        funext y; apply Subtype.ext; exact hto_eq y.1 (k + 1) (hpair.2 y.2)
      rw [hfun]; exact hg_cont
    exact hEq_W.continuousAt (hW_open.mem_nhds (hpair.1 hxk))
  have hcont_inv : Continuous invFun := by
    rw [continuous_iff_continuousAt]
    intro q
    have hq_u : q.1 ∈ ⋃ k : ℕ, (⋃ p, Set.range ((S.carvedSeq k).ballEmb p))ᶜ := by
      rw [← S.sliceOpenTower_eq_iUnion_compl_ballRange]; exact q.2
    rcases mem_iUnion.mp hq_u with ⟨k, hqk⟩
    let W_H : Set StandardHandleH := (⋃ p, Set.range ((S.carvedSeq k).ballEmb p))ᶜ
    have hW_H_open : IsOpen W_H :=
      (isClosed_iUnion_of_finite (S.carvedSeq k).isClosed_ballRange).isOpen_compl
    let W : Set S.sliceOpenTower := Subtype.val ⁻¹' W_H
    have hW_open : IsOpen W := hW_H_open.preimage continuous_subtype_val
    have hW_sub : ∀ r ∈ W, r.1 ∈ (S.carvedSeq k).carvedBody := fun r hr hmem => by
      apply hr
      rcases mem_iUnion.mp hmem with ⟨p, hp⟩
      exact mem_iUnion.mpr ⟨p, (S.carvedSeq k).openCarve_subset_ballRange p hp⟩
    let g : W → S.openTowerSub := fun r =>
      let y := (S.squeezedStageHomeo k).symm ⟨r.1.1, hW_sub r.1 r.2⟩
      have hy_range : y.1 ∈ Set.range S.embedSky.embed := by
        rw [hspec.1]; exact subset_closure (mem_iUnion.mpr ⟨k, y.2⟩)
      ⟨S.embedSky.isEmbedding.toHomeomorph.symm ⟨y.1, hy_range⟩, by
        have hval : S.embedSky.embed (S.embedSky.isEmbedding.toHomeomorph.symm ⟨y.1, hy_range⟩) = y.1 :=
          congrArg Subtype.val (S.embedSky.isEmbedding.toHomeomorph.apply_symm_apply ⟨y.1, hy_range⟩)
        change S.embedSky.embed _ ∈ squeezedTowerUnion S.permit
        rw [hval]; exact mem_iUnion.mpr ⟨k, y.2⟩⟩
    have hg_cont : Continuous g := Continuous.subtype_mk
      (S.embedSky.isEmbedding.toHomeomorph.symm.continuous.comp
        (Continuous.subtype_mk
          (continuous_subtype_val.comp ((S.squeezedStageHomeo k).symm.continuous.comp
            ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))) _)) _
    have hEq_W : ContinuousOn invFun W := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hfun : W.domRestrict invFun = g := by
        funext r; apply Subtype.ext; apply S.embedSky.isEmbedding.injective
        change S.embedSky.embed (invFun r.1).1 = S.embedSky.embed (g r).1
        rw [hinv_emb r.1 k (hW_sub r.1 r.2)]
        dsimp only [g]
        exact (congrArg Subtype.val (S.embedSky.isEmbedding.toHomeomorph.apply_symm_apply
          ⟨((S.squeezedStageHomeo k).symm ⟨r.1.1, hW_sub r.1 r.2⟩).1,
            by rw [hspec.1]; exact subset_closure (mem_iUnion.mpr ⟨k, ((S.squeezedStageHomeo k).symm ⟨r.1.1, hW_sub r.1 r.2⟩).2⟩)⟩)).symm
      rw [hfun]; exact hg_cont
    exact hEq_W.continuousAt (hW_open.mem_nhds hqk)
  exact ⟨⟨toFun, invFun, hleft, hright⟩, hcont_to, hcont_inv⟩

lemma openSkyscraperHomeo_of_sliceDiscStep_apply_eq
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (x : S.openTowerSub) (k : ℕ)
    (hxk : S.embedSky.embed x.1 ∈ (squeezedTowerSeq S.permit k).body) :
    (S.openSkyscraperHomeo_of_sliceDiscStep x).1 =
      (S.squeezedStageHomeo k ⟨S.embedSky.embed x.1, hxk⟩).1 :=
  S.squeezedStageHomeo_compat_any (mem_iUnion.mp x.2).choose_spec hxk

lemma openSkyscraperHomeo_of_sliceDiscStep_symm_embed_eq
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (q : S.sliceOpenTower) (k : ℕ) (hqk : q.1 ∈ (S.carvedSeq k).carvedBody) :
    S.embedSky.embed (S.openSkyscraperHomeo_of_sliceDiscStep.symm q).1 =
      ((S.squeezedStageHomeo k).symm ⟨q.1, hqk⟩).1 := by
  have hx := S.openSkyscraperHomeo_of_sliceDiscStep.apply_symm_apply q
  have hx_open : S.embedSky.embed (S.openSkyscraperHomeo_of_sliceDiscStep.symm q).1 ∈
      (squeezedTowerSeq S.permit k).body := by
    rcases mem_iUnion.mp (S.openSkyscraperHomeo_of_sliceDiscStep.symm q).2 with ⟨m, hm⟩
    have hEq := S.openSkyscraperHomeo_of_sliceDiscStep_apply_eq
      (S.openSkyscraperHomeo_of_sliceDiscStep.symm q) m hm
    rw [hx] at hEq
    have hsym := congrArg (fun z : (S.carvedSeq m).carvedBody => ((S.squeezedStageHomeo m).symm z).1)
      (show S.squeezedStageHomeo m ⟨S.embedSky.embed (S.openSkyscraperHomeo_of_sliceDiscStep.symm q).1, hm⟩ =
        ⟨q.1, hEq ▸ (S.squeezedStageHomeo m _).2⟩ from Subtype.ext hEq.symm)
    simp only [Homeomorph.symm_apply_apply] at hsym
    rw [hsym, S.squeezedStageHomeo_symm_compat_any (hEq ▸ (S.squeezedStageHomeo m _).2) hqk]
    exact ((S.squeezedStageHomeo k).symm ⟨q.1, hqk⟩).2
  have h1 := S.openSkyscraperHomeo_of_sliceDiscStep_apply_eq
    (S.openSkyscraperHomeo_of_sliceDiscStep.symm q) k hx_open
  rw [hx] at h1
  have hSub : S.squeezedStageHomeo k ⟨S.embedSky.embed (S.openSkyscraperHomeo_of_sliceDiscStep.symm q).1, hx_open⟩ =
      ⟨q.1, hqk⟩ := Subtype.ext h1.symm
  simpa using congrArg (fun z => ((S.squeezedStageHomeo k).symm z).1) hSub

/-- **Unconditional Prop. 26.7 Quotient Map `π : StandardHandleH → S.embedSky.carrier`**:
Continuous surjection agreeing with `openSkyscraperHomeo_of_sliceDiscStep.symm` on `S.sliceOpenTower`
and mapping every `q ∈ S.sliceLimitSet` into the nested `< 1 / 2^k` caps `S.capOfPath k (p_k)`! -/
def quotientMap_of_sliceDiscStep
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    { π : StandardHandleH → S.embedSky.carrier //
      Continuous π ∧
      Function.Surjective π ∧
      (∀ (q : StandardHandleH) (hq : q ∈ S.sliceOpenTower),
        π q = (S.openSkyscraperHomeo_of_sliceDiscStep.symm ⟨q, hq⟩).1) ∧
      (∀ (q : StandardHandleH) (hq : q ∈ S.sliceLimitSet) (k : ℕ),
        S.embedSky.embed (π q) ∈
          S.capOfPath k (S.sliceLimitPath hq k).1 (List.mem_toFinset.mp (S.sliceLimitPath hq k).2)) } := by
  classical
  have hspec := squeezedSkyscraperOfPermit_spec b T₀ hDisjK S.permit
  have hrange_closed : IsClosed (Set.range S.embedSky.embed) := by
    rw [hspec.1]; exact isClosed_closure
  have hcap_ne : ∀ (k : ℕ) (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k)),
      (S.capOfPath k p hp ∩ Set.range S.embedSky.embed).Nonempty := fun k p hp => by
    obtain ⟨x, ⟨hxp, -⟩, hxNext⟩ := S.nextCap_hit (S.stageSeq k) p hp
    refine ⟨(sliceRecState S (k + 1)).H x,
      (mkSliceRecTransition S k (sliceRecState S k)).next_H_pres_prevCap p hp hxp, ?_⟩
    rw [hspec.1]
    exact subset_closure (mem_iUnion.mpr ⟨k + 1, S.squeezedBody_eq (k + 1) ▸ ⟨x, hxNext, rfl⟩⟩)
  have hlim_ex : ∀ (q : StandardHandleH) (hq : q ∈ S.sliceLimitSet),
      (⋂ k : ℕ, S.capOfPath k (S.sliceLimitPath hq k).1 (List.mem_toFinset.mp (S.sliceLimitPath hq k).2) ∩
        Set.range S.embedSky.embed).Nonempty := fun q hq => by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun k => S.capOfPath k (S.sliceLimitPath hq k).1 (List.mem_toFinset.mp (S.sliceLimitPath hq k).2) ∩
        Set.range S.embedSky.embed) ?_ ?_ ?_ ?_
    · intro k
      refine Set.inter_subset_inter_left _ ?_
      have hnest := S.capOfPath_nested_step k (S.sliceLimitPath hq (k + 1)).1
        (List.mem_toFinset.mp (S.sliceLimitPath hq (k + 1)).2)
      have hcap_eq : S.capOfPath k
          ((S.sliceLimitPath hq (k + 1)).1.drop (S.depthSeq (k + 1) - S.depthSeq k))
          (S.sliceDrop_mem_of_lt (Nat.lt_succ_self k) (List.mem_toFinset.mp (S.sliceLimitPath hq (k + 1)).2)) =
          S.capOfPath k (S.sliceLimitPath hq k).1 (List.mem_toFinset.mp (S.sliceLimitPath hq k).2) := by
        congr 1; exact S.sliceLimitPath_drop_succ hq k
      exact hcap_eq ▸ hnest
    · intro k; exact hcap_ne k _ _
    · exact ((squeezedTowerSeq S.permit 0).caps_compact _ (S.capOfPath_mem 0 _ _)).inter_right hrange_closed
    · intro k; exact ((squeezedTowerSeq S.permit k).caps_compact _ (S.capOfPath_mem k _ _)).isClosed.inter hrange_closed
  let πLim : ∀ (q : StandardHandleH), q ∈ S.sliceLimitSet → S.embedSky.carrier := fun q hq =>
    S.embedSky.isEmbedding.toHomeomorph.symm ⟨(hlim_ex q hq).choose, (mem_iInter.mp (hlim_ex q hq).choose_spec 0).2⟩
  have hπLim_cap : ∀ (q : StandardHandleH) (hq : q ∈ S.sliceLimitSet) (k : ℕ),
      S.embedSky.embed (πLim q hq) ∈
        S.capOfPath k (S.sliceLimitPath hq k).1 (List.mem_toFinset.mp (S.sliceLimitPath hq k).2) := fun q hq k => by
    have hval : S.embedSky.embed (πLim q hq) = (hlim_ex q hq).choose :=
      congrArg Subtype.val (S.embedSky.isEmbedding.toHomeomorph.apply_symm_apply _)
    rw [hval]; exact (mem_iInter.mp (hlim_ex q hq).choose_spec k).1
  let π : StandardHandleH → S.embedSky.carrier := fun q =>
    if hq : q ∈ S.sliceOpenTower then
      (S.openSkyscraperHomeo_of_sliceDiscStep.symm ⟨q, hq⟩).1
    else
      πLim q (not_not.mp hq)
  have hπ_open : ∀ (q : StandardHandleH) (hq : q ∈ S.sliceOpenTower),
      π q = (S.openSkyscraperHomeo_of_sliceDiscStep.symm ⟨q, hq⟩).1 := fun q hq => dite_eq_left hq
  have hπ_cap : ∀ (q : StandardHandleH) (hq : q ∈ S.sliceLimitSet) (k : ℕ),
      S.embedSky.embed (π q) ∈
        S.capOfPath k (S.sliceLimitPath hq k).1 (List.mem_toFinset.mp (S.sliceLimitPath hq k).2) := fun q hq k => by
    have hnot : q ∉ S.sliceOpenTower := fun h => h hq
    change S.embedSky.embed (if h : q ∈ S.sliceOpenTower then _ else πLim q _) ∈ _
    rw [dite_eq_right hnot]
    exact hπLim_cap q hq k
  have hπ_cont : Continuous π := by
    let mS : MetricSpace S.embedSky.carrier :=
      (embeddedSkyscraperInducedMetric S.embedSky).replaceTopology
        (embeddedSkyscraperInducedMetric_top_eq S.embedSky).symm
    let _ : MetricSpace S.embedSky.carrier := mS
    rw [continuous_iff_continuousAt]
    intro q₀
    by_cases hq₀ : q₀ ∈ S.sliceOpenTower
    · have hcontOn : ContinuousOn π S.sliceOpenTower := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hEq : S.sliceOpenTower.domRestrict π = fun q => (S.openSkyscraperHomeo_of_sliceDiscStep.symm q).1 := by
          funext q; exact hπ_open q.1 q.2
        rw [hEq]
        exact continuous_subtype_val.comp S.openSkyscraperHomeo_of_sliceDiscStep.symm.continuous
      exact hcontOn.continuousAt (S.isOpen_sliceOpenTower.mem_nhds hq₀)
    · have hq₀_lim : q₀ ∈ S.sliceLimitSet := not_not.mp hq₀
      rw [Metric.continuousAt_iff']
      intro ε hε
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
      have hk' : 1 / (2 : ℝ) ^ k < ε := by simpa [one_div, inv_pow] using hk
      let p := S.sliceLimitPath hq₀_lim k
      have hp : p.1 ∈ spec.paths (S.depthSeq k) := List.mem_toFinset.mp p.2
      let W : Set StandardHandleH := (S.carvedSeq k).openCarve p
      have hW_open : IsOpen W := (S.carvedSeq k).isOpen_openCarve p
      have hq₀W : q₀ ∈ W := S.sliceLimitPath_mem_openCarve hq₀_lim k
      refine Filter.mem_of_superset (hW_open.mem_nhds hq₀W) fun q hqW => ?_
      have hq_in_cap : S.embedSky.embed (π q) ∈ S.capOfPath k p.1 hp := by
        by_cases hq_o : q ∈ S.sliceOpenTower
        · rcases mem_iUnion.mp (S.sliceOpenTower_eq_iUnion_carvedBody ▸ hq_o) with ⟨m, hqm⟩
          rw [hπ_open q hq_o, S.openSkyscraperHomeo_of_sliceDiscStep_symm_embed_eq ⟨q, hq_o⟩ m hqm]
          apply S.squeezedStageHomeo_mem_cap k m ((S.squeezedStageHomeo m).symm ⟨q, hqm⟩) p.1 hp
          have hEq : (S.squeezedStageHomeo m ((S.squeezedStageHomeo m).symm ⟨q, hqm⟩)).1 = q :=
            congrArg Subtype.val ((S.squeezedStageHomeo m).apply_symm_apply ⟨q, hqm⟩)
          rw [hEq]; exact hqW
        · have hq_lim : q ∈ S.sliceLimitSet := not_not.mp hq_o
          have hp_eq : p = S.sliceLimitPath hq_lim k := S.sliceLimitPath_unique hq_lim k p hqW
          have hmem := hπ_cap q hq_lim k
          have hcongr : ∀ {a b : {r : List ℕ // r ∈ (spec.paths (S.depthSeq k)).toFinset}}, a = b →
              S.capOfPath k a.1 (List.mem_toFinset.mp a.2) = S.capOfPath k b.1 (List.mem_toFinset.mp b.2) := by
            rintro _ _ rfl; rfl
          rwa [hcongr hp_eq]
      have hq₀_in_cap : S.embedSky.embed (π q₀) ∈ S.capOfPath k p.1 hp := hπ_cap q₀ hq₀_lim k
      have hC_bd : Bornology.IsBounded (S.capOfPath k p.1 hp) :=
        ((squeezedTowerSeq S.permit k).caps_compact _ (S.capOfPath_mem k p.1 hp)).isBounded
      have hdiam : Metric.diam (S.capOfPath k p.1 hp) < 1 / (2 : ℝ) ^ k :=
        squeezedTowerSeq_caps_diam S.permit k _ (S.capOfPath_mem k p.1 hp)
      change dist (S.embedSky.embed (π q)) (S.embedSky.embed (π q₀)) < ε
      exact lt_trans (lt_of_le_of_lt (Metric.dist_le_diam_of_mem hC_bd hq_in_cap hq₀_in_cap) hdiam) hk'
  have hπ_surj : Function.Surjective π := by
    have hclosed : IsClosed (Set.range π) := (isCompact_range hπ_cont).isClosed
    have hsub : S.openTowerSub ⊆ Set.range π := fun x hx =>
      ⟨(S.openSkyscraperHomeo_of_sliceDiscStep ⟨x, hx⟩).1, by
        rw [hπ_open _ (S.openSkyscraperHomeo_of_sliceDiscStep ⟨x, hx⟩).2]
        exact congrArg Subtype.val (S.openSkyscraperHomeo_of_sliceDiscStep.symm_apply_apply ⟨x, hx⟩)⟩
    intro x
    have hcl := closure_minimal hsub hclosed
    rw [S.dense_openTowerSub.closure_eq] at hcl
    exact hcl trivial
  exact ⟨π, hπ_cont, hπ_surj, hπ_open, hπ_cap⟩

/-- **Exact Fiber Relation of `quotientMap_of_sliceDiscStep`**:
`π q₁ = π q₂ ↔ S.sliceLimitDecomp.rel (handleToBall4 q₁) (handleToBall4 q₂)`! -/
theorem quotientRel_of_sliceDiscStep
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (q₁ q₂ : StandardHandleH) :
    S.quotientMap_of_sliceDiscStep.1 q₁ = S.quotientMap_of_sliceDiscStep.1 q₂ ↔
      S.sliceLimitDecomp.rel (handleToBall4 q₁) (handleToBall4 q₂) := by
  set π := S.quotientMap_of_sliceDiscStep.1
  have hπ_open := S.quotientMap_of_sliceDiscStep.2.2.2.1
  have hπ_cap := S.quotientMap_of_sliceDiscStep.2.2.2.2
  have hdisj_open_lim : ∀ (q_o q_l : StandardHandleH),
      q_o ∈ S.sliceOpenTower → q_l ∈ S.sliceLimitSet → π q_o ≠ π q_l := fun q_o q_l hqo hql hEq => by
    have hqo_mem : π q_o ∈ S.openTowerSub := by
      change S.quotientMap_of_sliceDiscStep.1 q_o ∈ S.openTowerSub
      rw [hπ_open q_o hqo]
      exact (S.openSkyscraperHomeo_of_sliceDiscStep.symm ⟨q_o, hqo⟩).2
    rcases mem_iUnion.mp hqo_mem with ⟨k, hqk⟩
    have hql_cap : S.embedSky.embed (π q_l) ∈
        S.capOfPath (k + 1) (S.sliceLimitPath hql (k + 1)).1 (List.mem_toFinset.mp (S.sliceLimitPath hql (k + 1)).2) :=
      hπ_cap q_l hql (k + 1)
    rw [← hEq] at hql_cap
    exact Set.disjoint_left.mp
      (S.permit.buildNext_caps_disjoint_prev_body (squeezedTowerSeq S.permit k)
        (squeezedTowerSeq_valid S.permit k) (skyscraperStageHeight (k + 1))
        (skyscraperStageHeight_ge_four (k + 1)) (1 / (2 : ℝ) ^ (k + 1)) (by positivity) _
        (S.capOfPath_mem (k + 1) _ _)) hqk hql_cap
  rw [S.sliceLimitDecomp_rel_handleToBall4_iff]
  constructor
  · intro hEq
    by_cases h1 : q₁ ∈ S.sliceOpenTower <;> by_cases h2 : q₂ ∈ S.sliceOpenTower
    · left
      change S.quotientMap_of_sliceDiscStep.1 q₁ = S.quotientMap_of_sliceDiscStep.1 q₂ at hEq
      rw [hπ_open q₁ h1, hπ_open q₂ h2] at hEq
      exact congrArg Subtype.val (S.openSkyscraperHomeo_of_sliceDiscStep.symm.injective (Subtype.ext hEq))
    · exact (hdisj_open_lim q₁ q₂ h1 (not_not.mp h2) hEq).elim
    · exact (hdisj_open_lim q₂ q₁ h2 (not_not.mp h1) hEq.symm).elim
    · have h1l : q₁ ∈ S.sliceLimitSet := not_not.mp h1
      have h2l : q₂ ∈ S.sliceLimitSet := not_not.mp h2
      refine Or.inr ⟨h1l, h2l, fun k => ?_⟩
      have hcap1 := hπ_cap q₁ h1l k
      have hcap2 : S.embedSky.embed (π q₁) ∈
          S.capOfPath k (S.sliceLimitPath h2l k).1 (List.mem_toFinset.mp (S.sliceLimitPath h2l k).2) := by
        have hEq' : π q₁ = π q₂ := hEq; rw [hEq']; exact hπ_cap q₂ h2l k
      have hcapEq : S.capOfPath k (S.sliceLimitPath h1l k).1 (List.mem_toFinset.mp (S.sliceLimitPath h1l k).2) =
          S.capOfPath k (S.sliceLimitPath h2l k).1 (List.mem_toFinset.mp (S.sliceLimitPath h2l k).2) := by
        by_contra hne
        exact Set.disjoint_left.mp
          ((squeezedTowerSeq S.permit k).caps_disjoint (S.capOfPath_mem k _ _) (S.capOfPath_mem k _ _) hne)
          hcap1 hcap2
      apply Subtype.ext
      by_contra hne
      exact S.capOfPath_inj k _ _ hne hcapEq
  · rintro (rfl | ⟨h1l, h2l, hpath⟩)
    · rfl
    · apply S.embedSky.isEmbedding.injective
      apply eq_of_forall_dist_le
      intro ε hε
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
      have hk' : 1 / (2 : ℝ) ^ k < ε := by simpa [one_div, inv_pow] using hk
      have hcap1 := hπ_cap q₁ h1l k
      have hcap2 : S.embedSky.embed (π q₂) ∈
          S.capOfPath k (S.sliceLimitPath h1l k).1 (List.mem_toFinset.mp (S.sliceLimitPath h1l k).2) := by
        have hcongr : ∀ {a b : {r : List ℕ // r ∈ (spec.paths (S.depthSeq k)).toFinset}}, a = b →
            S.capOfPath k a.1 (List.mem_toFinset.mp a.2) = S.capOfPath k b.1 (List.mem_toFinset.mp b.2) := by
          rintro _ _ rfl; rfl
        rw [hcongr (hpath k)]
        exact hπ_cap q₂ h2l k
      have hbd := ((squeezedTowerSeq S.permit k).caps_compact _
        (S.capOfPath_mem k (S.sliceLimitPath h1l k).1 (List.mem_toFinset.mp (S.sliceLimitPath h1l k).2))).isBounded
      have hdiam := squeezedTowerSeq_caps_diam S.permit k _
        (S.capOfPath_mem k (S.sliceLimitPath h1l k).1 (List.mem_toFinset.mp (S.sliceLimitPath h1l k).2))
      exact (lt_trans (lt_of_le_of_lt (Metric.dist_le_diam_of_mem hbd hcap1 hcap2) hdiam) hk').le

/-- **Upper Semicontinuity of `sliceLimitDecomp`**:
Proved directly via `Decomposition.isUSC_iff_isClosedMap` from the closed compact-to-Hausdorff
quotient surjection `π ∘ handleToBall4.symm`! -/
theorem sliceLimitDecomp_isUSC
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    S.sliceLimitDecomp.IsUSC := by
  have hElem : ∀ Δ ∈ S.sliceLimitDecomp.elements, IsClosed Δ ∧ IsCompact Δ := by
    rintro _ ⟨q, hq, rfl⟩
    have hK : IsCompact (handleToBall4 '' S.sliceLimitComponent hq) :=
      (S.isClosed_sliceLimitComponent hq).isCompact.image handleToBall4.continuous
    exact ⟨hK.isClosed, hK⟩
  rw [S.sliceLimitDecomp.isUSC_iff_isClosedMap hElem]
  let πBall : Ball4 → S.embedSky.carrier := S.quotientMap_of_sliceDiscStep.1 ∘ handleToBall4.symm
  have hπBall_cont : Continuous πBall :=
    S.quotientMap_of_sliceDiscStep.2.1.comp handleToBall4.symm.continuous
  intro C hC
  rw [S.sliceLimitDecomp.isClosed_iff_preimage]
  have hEq : S.sliceLimitDecomp.proj ⁻¹' (S.sliceLimitDecomp.proj '' C) = πBall ⁻¹' (πBall '' C) := by
    ext x
    simp only [mem_preimage, mem_image]
    constructor
    · rintro ⟨y, hyC, hproj⟩
      refine ⟨y, hyC, ?_⟩
      have hrel := S.sliceLimitDecomp.proj_eq_iff.mp hproj
      rw [← handleToBall4.apply_symm_apply y, ← handleToBall4.apply_symm_apply x] at hrel
      exact (S.quotientRel_of_sliceDiscStep _ _).mpr hrel
    · rintro ⟨y, hyC, hEqπ⟩
      refine ⟨y, hyC, S.sliceLimitDecomp.proj_eq_iff.mpr ?_⟩
      have hrel := (S.quotientRel_of_sliceDiscStep (handleToBall4.symm y) (handleToBall4.symm x)).mp hEqπ
      rwa [handleToBall4.apply_symm_apply, handleToBall4.apply_symm_apply] at hrel
  rw [hEq]
  exact (hπBall_cont.isClosedMap C hC).preimage hπBall_cont

lemma quotientMap_of_sliceDiscStep_attaching
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (p : attachingRegion) :
    S.quotientMap_of_sliceDiscStep.1 p.1 = S.embedSky.attaching p := by
  have hp_cpt : p.1 ∈ (S.carvedSeq 0).carvedBody :=
    (S.carvedSeq 0).attachingBoundaryH_subset_carvedBody (mem_sphere_zero_iff_norm.mp p.2)
  have hp_open : p.1 ∈ S.sliceOpenTower := S.carvedBody_subset_sliceOpenTower 0 hp_cpt
  rw [S.quotientMap_of_sliceDiscStep.2.2.2.1 p.1 hp_open]
  apply S.embedSky.isEmbedding.injective
  rw [S.openSkyscraperHomeo_of_sliceDiscStep_symm_embed_eq ⟨p.1, hp_open⟩ 0 hp_cpt, S.embedSky.agrees_boundary p]
  have hSub : S.squeezedStageHomeo 0 ⟨b.map p, (squeezedTowerSeq S.permit 0).bdy_subset ⟨p, rfl⟩⟩ =
      ⟨p.1, hp_cpt⟩ := Subtype.ext (S.squeezedStageHomeo_attaching p)
  simpa using (congrArg (fun z => ((S.squeezedStageHomeo 0).symm z).1) hSub).symm

lemma quotientMap_of_sliceDiscStep_mem_interiorSet_iff
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (q : StandardHandleH) :
    S.quotientMap_of_sliceDiscStep.1 q ∈ S.embedSky.interiorSet ↔
      q ∈ S.sliceOpenTower ∩ handleInterior := by
  have hspec := squeezedSkyscraperOfPermit_spec b T₀ hDisjK S.permit
  constructor
  · intro hqInt
    have hmem : S.embedSky.embed (S.quotientMap_of_sliceDiscStep.1 q) ∈
        ⋃ k, (squeezedTowerSeq S.permit k).openInt := by
      rw [← hspec.2.2.1]; exact ⟨_, hqInt, rfl⟩
    rcases mem_iUnion.mp hmem with ⟨k, hqk⟩
    have hqk_body := (squeezedTowerSeq S.permit k).openInt_subset hqk
    have hq_open : q ∈ S.sliceOpenTower := by
      by_contra hnot
      have hcap := S.quotientMap_of_sliceDiscStep.2.2.2.2 q (not_not.mp hnot) (k + 1)
      exact Set.disjoint_left.mp
        (S.permit.buildNext_caps_disjoint_prev_body (squeezedTowerSeq S.permit k)
          (squeezedTowerSeq_valid S.permit k) (skyscraperStageHeight (k + 1))
          (skyscraperStageHeight_ge_four (k + 1)) (1 / (2 : ℝ) ^ (k + 1)) (by positivity) _
          (S.capOfPath_mem (k + 1) _ _)) hqk_body hcap
    have hq_eq : (S.squeezedStageHomeo k ⟨S.embedSky.embed (S.quotientMap_of_sliceDiscStep.1 q), hqk_body⟩).1 = q := by
      have h1 := S.openSkyscraperHomeo_of_sliceDiscStep_apply_eq
        ⟨S.quotientMap_of_sliceDiscStep.1 q, mem_iUnion.mpr ⟨k, hqk_body⟩⟩ k hqk_body
      have hsub : (⟨S.quotientMap_of_sliceDiscStep.1 q, mem_iUnion.mpr ⟨k, hqk_body⟩⟩ : S.openTowerSub) =
          S.openSkyscraperHomeo_of_sliceDiscStep.symm ⟨q, hq_open⟩ :=
        Subtype.ext (S.quotientMap_of_sliceDiscStep.2.2.2.1 q hq_open)
      rw [← h1, hsub, S.openSkyscraperHomeo_of_sliceDiscStep.apply_symm_apply]
    have hmem_int := (S.squeezedStageHomeo_openInt k ⟨S.embedSky.embed (S.quotientMap_of_sliceDiscStep.1 q), hqk_body⟩).mp hqk
    rw [hq_eq] at hmem_int
    exact ⟨hq_open, hmem_int.2⟩
  · rintro ⟨hq_open, hqInt⟩
    rcases mem_iUnion.mp (S.sliceOpenTower_eq_iUnion_compl_ballRange ▸ hq_open) with ⟨k, hqk⟩
    have hq_carvedInt : q ∈ (S.carvedSeq k).carvedInt := ⟨hqk, hqInt⟩
    have hq_cpt : q ∈ (S.carvedSeq k).carvedBody := (S.carvedSeq k).carvedInt_subset_carvedBody hq_carvedInt
    let y := (S.squeezedStageHomeo k).symm ⟨q, hq_cpt⟩
    have hy_eq : (S.squeezedStageHomeo k y).1 = q :=
      congrArg Subtype.val ((S.squeezedStageHomeo k).apply_symm_apply ⟨q, hq_cpt⟩)
    have hy_openInt : y.1 ∈ (squeezedTowerSeq S.permit k).openInt :=
      (S.squeezedStageHomeo_openInt k y).mpr (hy_eq.symm ▸ hq_carvedInt)
    have hπ_emb : S.embedSky.embed (S.quotientMap_of_sliceDiscStep.1 q) = y.1 := by
      rw [S.quotientMap_of_sliceDiscStep.2.2.2.1 q hq_open]
      exact S.openSkyscraperHomeo_of_sliceDiscStep_symm_embed_eq ⟨q, hq_open⟩ k hq_cpt
    have hmem_img : S.embedSky.embed (S.quotientMap_of_sliceDiscStep.1 q) ∈ S.embedSky.embed '' S.embedSky.interiorSet := by
      rw [hspec.2.2.1, hπ_emb]; exact mem_iUnion.mpr ⟨k, hy_openInt⟩
    rcases hmem_img with ⟨z, hzInt, hzEq⟩
    exact S.embedSky.isEmbedding.injective hzEq ▸ hzInt

/-- **Unconditional Prop. 26.7 Quotient Homeomorphism for Non-Contractible `ParallelSliceDiscTowerStep4D`**:
Identifies `S.embedSky.carrier ≃ₜ S.sliceLimitDecomp.QuotSpace`, mapping `S.embedSky.interiorSetᶜ`
EXACTLY onto `S.sliceLimitDecomp.proj '' Set.range sphereToBall4` (even when `sliceLimitSet` dips
into `handleInterior`!) and respecting `attachingRegion`! -/
def quotientHomeo_of_sliceDiscStep
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    { q_quot : S.embedSky.carrier ≃ₜ S.sliceLimitDecomp.QuotSpace //
      q_quot '' S.embedSky.interiorSetᶜ = S.sliceLimitDecomp.proj '' Set.range sphereToBall4 ∧
      (∀ p : attachingRegion,
        q_quot (S.embedSky.attaching p) = S.sliceLimitDecomp.proj (handleToBall4 p.1)) ∧
      (∀ q : StandardHandleH,
        q_quot (S.quotientMap_of_sliceDiscStep.1 q) = S.sliceLimitDecomp.proj (handleToBall4 q)) } := by
  let D := S.sliceLimitDecomp
  let π := S.quotientMap_of_sliceDiscStep.1
  let πBall : Ball4 → S.embedSky.carrier := π ∘ handleToBall4.symm
  have hπBall_cont : Continuous πBall :=
    S.quotientMap_of_sliceDiscStep.2.1.comp handleToBall4.symm.continuous
  have hπBall_surj : Function.Surjective πBall :=
    S.quotientMap_of_sliceDiscStep.2.2.1.comp handleToBall4.symm.surjective
  have hπBall_quot : Topology.IsQuotientMap πBall :=
    hπBall_cont.isClosedMap.isQuotientMap hπBall_cont hπBall_surj
  have hker : ∀ x₁ x₂ : Ball4, πBall x₁ = πBall x₂ ↔ D.proj x₁ = D.proj x₂ := fun x₁ x₂ => by
    rw [D.proj_eq_iff]
    change π (handleToBall4.symm x₁) = π (handleToBall4.symm x₂) ↔ D.rel x₁ x₂
    rw [S.quotientRel_of_sliceDiscStep, handleToBall4.apply_symm_apply, handleToBall4.apply_symm_apply]
  obtain ⟨q_quot, hq_quot⟩ := homeomorphOfQuotientMaps hπBall_quot D.proj_isQuotientMap hker
  have hq_handle : ∀ q : StandardHandleH, q_quot (π q) = D.proj (handleToBall4 q) := fun q => by
    simpa [πBall] using hq_quot (handleToBall4 q)
  refine ⟨q_quot, ?_, ?_, hq_handle⟩
  · ext y
    constructor
    · rintro ⟨z, hzNotInt, rfl⟩
      obtain ⟨q, rfl⟩ := S.quotientMap_of_sliceDiscStep.2.2.1 z
      have hq_not : q ∉ S.sliceOpenTower ∩ handleInterior := fun h =>
        hzNotInt ((S.quotientMap_of_sliceDiscStep_mem_interiorSet_iff q).mpr h)
      by_cases hqOpen : q ∈ S.sliceOpenTower
      · have hqBdry : q ∈ HandleBoundary := by
          rw [handleInterior_eq_compl_handleBoundary] at hq_not
          exact not_not.mp fun h => hq_not ⟨hqOpen, h⟩
        rw [hq_handle q]
        exact ⟨handleToBall4 q, ⟨handleBoundaryHomeoUnitSphere4 ⟨q, hqBdry⟩,
          (handleToBall4_on_boundary ⟨q, hqBdry⟩).symm⟩, rfl⟩
      · have hqLim : q ∈ S.sliceLimitSet := not_not.mp hqOpen
        obtain ⟨u, huComp, -⟩ := S.sliceLimitComponent_inter_verticalBoundary_nonempty hqLim
        have hrel : D.rel (handleToBall4 q) (handleToBall4 (solidTorusToHandle u)) :=
          Or.inr ⟨handleToBall4 '' S.sliceLimitComponent hqLim, ⟨q, hqLim, rfl⟩,
            ⟨q, S.mem_sliceLimitComponent_self hqLim, rfl⟩, ⟨solidTorusToHandle u, huComp, rfl⟩⟩
        rw [hq_handle q, D.proj_eq_iff.mpr hrel, handleToBall4_solidTorusToHandle]
        exact ⟨sphereToBall4 (verticalSolidTorusEmb u), ⟨verticalSolidTorusEmb u, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      let q : StandardHandleH := handleToBall4.symm (sphereToBall4 u)
      have hqBdry : q ∈ HandleBoundary :=
        (handleToBall4_mem_ballBdry_iff q).mp (by rw [handleToBall4.apply_symm_apply]; exact u.2)
      have hqNotInt : q ∉ handleInterior := by
        rw [handleInterior_eq_compl_handleBoundary]; exact not_not.mpr hqBdry
      refine ⟨π q, fun h => hqNotInt ((S.quotientMap_of_sliceDiscStep_mem_interiorSet_iff q).mp h).2, ?_⟩
      rw [hq_handle q, handleToBall4.apply_symm_apply]
  · intro p
    rw [← S.quotientMap_of_sliceDiscStep_attaching p, hq_handle p.1]

/-- Along `sphereToBall4`, the slice-disc limit relation is the parallel defining-sequence
relation pushed forward along `verticalSolidTorusEmb`. -/
theorem sliceLimitDecomp_bdry_rel
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (u₁ u₂ : UnitSphere 4) :
    S.sliceLimitDecomp.rel (standardBall4Collar (u₁, 0)) (standardBall4Collar (u₂, 0)) ↔
      u₁ = u₂ ∨ ∃ x₁ x₂ : SolidTorus,
        verticalSolidTorusEmb x₁ = u₁ ∧ verticalSolidTorusEmb x₂ = u₂ ∧
        spec.definingSequence.decomp.rel x₁ x₂ := by
  rw [standardBall4Collar_zero, standardBall4Collar_zero]
  let q₁ : StandardHandleH := handleToBall4.symm (sphereToBall4 u₁)
  let q₂ : StandardHandleH := handleToBall4.symm (sphereToBall4 u₂)
  have hq₁_ball : handleToBall4 q₁ = sphereToBall4 u₁ := handleToBall4.apply_symm_apply _
  have hq₂_ball : handleToBall4 q₂ = sphereToBall4 u₂ := handleToBall4.apply_symm_apply _
  have hq₁B : q₁ ∈ HandleBoundary := (handleToBall4_mem_ballBdry_iff q₁).mp (hq₁_ball ▸ u₁.2)
  have hq₂B : q₂ ∈ HandleBoundary := (handleToBall4_mem_ballBdry_iff q₂).mp (hq₂_ball ▸ u₂.2)
  rw [← hq₁_ball, ← hq₂_ball, S.sliceLimitDecomp_rel_handleToBall4_iff]
  constructor
  · rintro (hEq | ⟨h₁, h₂, hpath⟩)
    · left
      exact isEmbedding_sphereToBall4.injective (hq₁_ball.symm.trans ((congrArg handleToBall4 hEq).trans hq₂_ball))
    · have h1_0 : q₁ ∈ Set.range ((S.carvedSeq 0).ballEmb (S.sliceLimitPath h₁ 0)) :=
        (S.carvedSeq 0).openCarve_subset_ballRange _ (S.sliceLimitPath_mem_openCarve h₁ 0)
      have h2_0 : q₂ ∈ Set.range ((S.carvedSeq 0).ballEmb (S.sliceLimitPath h₂ 0)) :=
        (S.carvedSeq 0).openCarve_subset_ballRange _ (S.sliceLimitPath_mem_openCarve h₂ 0)
      rcases (S.mem_ballRange_inter_handleBoundary_iff 0 _ hq₁B).mp h1_0 with ⟨x₁, hx₁q, -⟩
      rcases (S.mem_ballRange_inter_handleBoundary_iff 0 _ hq₂B).mp h2_0 with ⟨x₂, hx₂q, -⟩
      have hx₁u : verticalSolidTorusEmb x₁ = u₁ := isEmbedding_sphereToBall4.injective
        ((handleToBall4_solidTorusToHandle x₁).symm.trans ((congrArg handleToBall4 hx₁q).trans hq₁_ball))
      have hx₂u : verticalSolidTorusEmb x₂ = u₂ := isEmbedding_sphereToBall4.injective
        ((handleToBall4_solidTorusToHandle x₂).symm.trans ((congrArg handleToBall4 hx₂q).trans hq₂_ball))
      refine Or.inr ⟨x₁, x₂, hx₁u, hx₂u, (spec.definingSequence.rel_iff).mpr (Or.inr fun m => ?_)⟩
      have h1_m : q₁ ∈ Set.range ((S.carvedSeq m).ballEmb (S.sliceLimitPath h₁ m)) :=
        (S.carvedSeq m).openCarve_subset_ballRange _ (S.sliceLimitPath_mem_openCarve h₁ m)
      have h2_m : q₂ ∈ Set.range ((S.carvedSeq m).ballEmb (S.sliceLimitPath h₁ m)) := by
        rw [hpath m]
        exact (S.carvedSeq m).openCarve_subset_ballRange _ (S.sliceLimitPath_mem_openCarve h₂ m)
      rcases (S.mem_ballRange_inter_handleBoundary_iff m _ hq₁B).mp h1_m with ⟨y₁, hy₁q, hy₁R⟩
      rcases (S.mem_ballRange_inter_handleBoundary_iff m _ hq₂B).mp h2_m with ⟨y₂, hy₂q, hy₂R⟩
      have hx₁R : x₁ ∈ Set.range (spec.emb (S.sliceLimitPath h₁ m).1).toFun :=
        (solidTorusToHandle_injective (hx₁q.trans hy₁q.symm)) ▸ hy₁R
      have hx₂R : x₂ ∈ Set.range (spec.emb (S.sliceLimitPath h₁ m).1).toFun :=
        (solidTorusToHandle_injective (hx₂q.trans hy₂q.symm)) ▸ hy₂R
      have hstage : Set.range (spec.emb (S.sliceLimitPath h₁ m).1).toFun ∈
          spec.definingSequence.stage (S.depthSeq m) :=
        Finset.mem_image_of_mem _ (S.sliceLimitPath h₁ m).2
      obtain ⟨T, hT, hsub⟩ := spec.definingSequence.exists_ancestor (S.depthSeq_strictMono.id_le m) hstage
      exact ⟨T, hT, hsub hx₁R, hsub hx₂R⟩
  · rintro (rfl | ⟨x₁, x₂, hx₁u, hx₂u, hrel⟩)
    · exact Or.inl rfl
    · have hq₁_eq : q₁ = solidTorusToHandle x₁ := handleToBall4.injective
        (hq₁_ball.trans ((congrArg sphereToBall4 hx₁u.symm).trans (handleToBall4_solidTorusToHandle x₁).symm))
      have hq₂_eq : q₂ = solidTorusToHandle x₂ := handleToBall4.injective
        (hq₂_ball.trans ((congrArg sphereToBall4 hx₂u.symm).trans (handleToBall4_solidTorusToHandle x₂).symm))
      rcases hrel with rfl | ⟨Δ, ⟨c, rfl⟩, hx₁Δ, hx₂Δ⟩
      · exact Or.inl (hq₁_eq.trans hq₂_eq.symm)
      · have hex_path : ∀ k : ℕ, ∃ p : {p : List ℕ // p ∈ (spec.paths (S.depthSeq k)).toFinset},
            q₁ ∈ Set.range ((S.carvedSeq k).ballEmb p) ∧ q₂ ∈ Set.range ((S.carvedSeq k).ballEmb p) := fun k => by
          rcases Finset.mem_image.mp (c.mem_stage (S.depthSeq k)) with ⟨p, hp, hcp⟩
          have hx₁R : x₁ ∈ Set.range (spec.emb p).toFun := hcp ▸ mem_iInter.mp hx₁Δ (S.depthSeq k)
          have hx₂R : x₂ ∈ Set.range (spec.emb p).toFun := hcp ▸ mem_iInter.mp hx₂Δ (S.depthSeq k)
          exact ⟨⟨p, hp⟩,
            (S.mem_ballRange_inter_handleBoundary_iff k ⟨p, hp⟩ hq₁B).mpr ⟨x₁, hq₁_eq.symm, hx₁R⟩,
            (S.mem_ballRange_inter_handleBoundary_iff k ⟨p, hp⟩ hq₂B).mpr ⟨x₂, hq₂_eq.symm, hx₂R⟩⟩
        have h₁ : q₁ ∈ S.sliceLimitSet := mem_iInter.mpr fun k =>
          let ⟨p, hp1, _⟩ := hex_path k; mem_iUnion.mpr ⟨p, hp1⟩
        have h₂ : q₂ ∈ S.sliceLimitSet := mem_iInter.mpr fun k =>
          let ⟨p, _, hp2⟩ := hex_path k; mem_iUnion.mpr ⟨p, hp2⟩
        refine Or.inr ⟨h₁, h₂, fun k => ?_⟩
        obtain ⟨p, hp1, hp2⟩ := hex_path (k + 1)
        have h1_open := S.nextCarved_nested (S.stageSeq k) p.1 (List.mem_toFinset.mp p.2) hp1
        have h2_open := S.nextCarved_nested (S.stageSeq k) p.1 (List.mem_toFinset.mp p.2) hp2
        exact (S.sliceLimitPath_unique h₁ k _ h1_open).symm.trans (S.sliceLimitPath_unique h₂ k _ h2_open)

lemma isEmbedding_attaching (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    Topology.IsEmbedding S.embedSky.attaching := by
  rw [← S.embedSky.isEmbedding.of_comp_iff]
  have hcomp : S.embedSky.embed ∘ S.embedSky.attaching = b.map := funext S.embedSky.agrees_boundary
  rw [hcomp]
  exact b.isEmbedding

def attachingHomeo (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    attachingRegion ≃ₜ Set.range S.embedSky.attaching :=
  S.isEmbedding_attaching.toHomeomorph

lemma isClosed_bdryS (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    IsClosed S.embedSky.interiorSetᶜ := by
  rw [isClosed_compl_iff]
  have hEq : S.embedSky.interiorSet =
      S.embedSky.embed ⁻¹' (S.embedSky.embed '' S.embedSky.interiorSet) :=
    (Set.preimage_image_eq _ S.embedSky.isEmbedding.injective).symm
  rw [hEq]
  exact S.embedSky.isOpen_interior_image.preimage S.embedSky.isEmbedding.continuous

lemma isClosed_attachingBdryS (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    IsClosed (Set.range S.embedSky.attaching) := by
  have : CompactSpace attachingBoundaryH :=
    isCompact_iff_compactSpace.mp isClosed_attachingBoundaryH.isCompact
  have : CompactSpace attachingRegion := attachingRegionEquivH.symm.compactSpace
  exact (isCompact_range S.isEmbedding_attaching.continuous).isClosed

lemma attachingBdryS_subset_bdryS (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    Set.range S.embedSky.attaching ⊆ S.embedSky.interiorSetᶜ := by
  rintro _ ⟨p, rfl⟩ hInt
  rw [← S.quotientMap_of_sliceDiscStep_attaching p] at hInt
  have hpInt : p.1 ∈ handleInterior := ((S.quotientMap_of_sliceDiscStep_mem_interiorSet_iff p.1).mp hInt).2
  rw [handleInterior_eq_compl_handleBoundary, mem_compl_iff, handleBoundary_eq_union] at hpInt
  exact hpInt (Or.inl (mem_sphere_zero_iff_norm.mp p.2))

lemma bdryS_eq_union_attaching_vertical (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    S.embedSky.interiorSetᶜ =
      Set.range S.embedSky.attaching ∪ (S.embedSky.interiorSetᶜ \ Set.range S.embedSky.attaching) :=
  (Set.union_sdiff_cancel S.attachingBdryS_subset_bdryS).symm

end ParallelSliceDiscTowerStep4D

private lemma parallelBWSpec_boundary_disjoint_stageUnion_succ (spec : ParallelRamifiedBWSpec)
    {d : ℕ} {p : List ℕ} (hp : p ∈ spec.paths d) :
    Disjoint ((spec.emb p).toFun '' solidTorusBoundary)
      (spec.definingSequence.stageUnion (d + 1)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, huB, rfl⟩ hmem
  rcases (spec.definingSequence.mem_stageUnion_iff).mp hmem with ⟨T, hT, hxT⟩
  rcases Finset.mem_image.mp hT with ⟨q, hq, rfl⟩
  rcases (spec.mem_paths_succ_iff d q).mp (List.mem_toFinset.mp hq) with ⟨par, hpar, c, hc, rfl⟩
  have hx_par : (spec.emb p).toFun u ∈ Set.range (spec.emb par).toFun :=
    spec.range_emb_cons_subset hc hxT
  have hpeq : p = par := by
    by_contra hne
    exact Set.disjoint_left.mp (spec.disjoint_range_emb hp hpar hne) ⟨u, rfl⟩ hx_par
  subst hpeq
  rw [spec.emb_cons_toFun hc] at hxT
  rcases hxT with ⟨y, hyEq⟩
  have hu_eq : (spec.childEmb p c).toFun y = u := (spec.emb p).injective hyEq
  have hint : u ∈ intSolidTorus := hu_eq ▸ spec.childEmb_range_subset_int p c hc ⟨y, rfl⟩
  exact mem_solidTorusBoundary_iff_not_int.mp huB hint

private def collarPresentationSpec (b_sched : ℕ → ℕ) : RamifiedBWSpec where
  sched := bwSchedule b_sched
  bingLeftMul := fun _ => 1
  bingRightMul := fun _ => 1
  whiteheadMul := fun _ => 1
  bingLeftMul_pos := fun _ => Nat.one_pos
  bingRightMul_pos := fun _ => Nat.one_pos
  whiteheadMul_pos := fun _ => Nat.one_pos

private lemma repositionMap_image_sphere
    (H : ℕ → I → UnitSphere 4 ≃ₜ UnitSphere 4)
    (hH_cont : ∀ k, Continuous (fun p : I × UnitSphere 4 => H k p.1 p.2))
    (hH0 : ∀ k, H k 0 = Homeomorph.refl (UnitSphere 4))
    (G : UnitSphere 4 → UnitSphere 4)
    (hconv : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ s : I, ∀ u : UnitSphere 4,
      dist (H k s (partialComp H k u)) (G u) < ε) :
    collarRepositionMap standardBall4Collar H G '' Set.range sphereToBall4 =
      Set.range sphereToBall4 := by
  obtain ⟨-, -, hon, -, -⟩ := collarRepositionMap_basic_props standardBall4Collar
    isEmbedding_standardBall4Collar isOpen_standardBall4Collar_open H hH_cont hH0 G hconv
  have hAt (u : UnitSphere 4) :
      collarRepositionMap standardBall4Collar H G (sphereToBall4 u) = sphereToBall4 (G u) := by
    rw [← standardBall4Collar_zero u, hon, taperedCollarMap_at_zero, standardBall4Collar_zero]
  have hGsurj := (continuous_and_surjective_of_tapered_conv H hH0 G hconv).2
  ext x
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨G u, (hAt u).symm⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨v, rfl⟩ := hGsurj u
    exact ⟨sphereToBall4 v, ⟨v, rfl⟩, hAt v⟩

/-- Re-present a parallel collar-adding quotient in the legacy record consumed by Chapter 28.
The parallel shrinking determines the repositioned decomposition. Pulling back its quotient
along a legacy collar repositioning gives a presentation with the same repositioned
relation and the same marked boundary. -/
private def kirbyCollarAddingData_of_repositionedQuotient
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] {bdryS : Set S}
    (D : Decomposition Ball4) (hD : D.IsUSC) (qH : S ≃ₜ D.QuotSpace)
    (hqH_bdry : qH '' bdryS = D.proj '' Set.range sphereToBall4)
    (iso : SliceDiscBoundaryShrinking D) (CS : CollaredDefiningSequence)
    (hCS : ∀ x y : Ball4, CS.ball4Decomp.rel x y ↔
      (repositionedDecomp standardBall4Collar isEmbedding_standardBall4Collar
        iso.H iso.G_inf D iso.hfib).rel x y) :
    KirbyCollarAddingData S bdryS := by
  classical
  let c := standardBall4Collar
  let D' := repositionedDecomp c isEmbedding_standardBall4Collar iso.H iso.G_inf D iso.hfib
  let Ψ := collarRepositionMap c iso.H iso.G_inf
  have hrep := reposition_boundary_decomp_in_collar c isEmbedding_standardBall4Collar
    isOpen_standardBall4Collar_open iso.H iso.hH_cont iso.hH0 iso.G_inf iso.hconv D hD iso.hfib
  have hD' : D'.IsUSC := hrep.1
  have hD'bdry : Function.Injective (fun u => D'.proj (c (u, 0))) := hrep.2.2.1
  let q := hrep.2.2.2.choose
  have hq : ∀ x, q (D.proj x) = D'.proj (Ψ x) :=
    hrep.2.2.2.choose_spec.choose_spec.choose_spec.1
  let L := collarPresentationSpec skyscraperStageHeight
  let I₀ := sliceDiscBoundaryIsotopy L rfl
  let Ψ₀ := collarRepositionMap c I₀.H I₀.G_inf
  obtain ⟨hΨ₀c, hΨ₀s, hΨ₀on, -, -⟩ := collarRepositionMap_basic_props c
    isEmbedding_standardBall4Collar isOpen_standardBall4Collar_open
    I₀.H I₀.hH_cont I₀.hH0 I₀.G_inf I₀.hconv
  letI : T2Space D'.QuotSpace := D'.t2Space_quotSpace hD'
  let f : Ball4 → D'.QuotSpace := D'.proj ∘ Ψ₀
  let D₀ : Decomposition Ball4 :=
    { elements := Set.range (fun y => f ⁻¹' {y})
      pairwiseDisjoint := by
        rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
        change Disjoint (f ⁻¹' {x}) (f ⁻¹' {y})
        rw [Set.disjoint_left]
        intro z hx hy
        exact hne (by rw [← (show f z = x from hx), ← (show f z = y from hy)]) }
  have hrel₀ (x y : Ball4) : D₀.rel x y ↔ f x = f y := by
    constructor
    · rintro (rfl | ⟨_, ⟨v, rfl⟩, hx, hy⟩)
      · rfl
      · exact (show f x = v from hx).trans (show f y = v from hy).symm
    · intro h
      exact Or.inr ⟨f ⁻¹' {f y}, ⟨f y, rfl⟩, h, rfl⟩
  have hfc : Continuous f := D'.proj_continuous.comp hΨ₀c
  have hfs : Function.Surjective f := D'.proj_surjective.comp hΨ₀s
  obtain ⟨e₀, he₀⟩ := homeomorphOfQuotientMaps D₀.proj_isQuotientMap
    (hfc.isClosedMap.isQuotientMap hfc hfs) (fun x y => D₀.proj_eq_iff.trans (hrel₀ x y))
  have hD₀ : D₀.IsUSC := by
    have hcompact (E : Set Ball4) (hE : E ∈ D₀.elements) : IsClosed E ∧ IsCompact E := by
      rcases hE with ⟨y, rfl⟩
      exact ⟨isClosed_singleton.preimage hfc, (isClosed_singleton.preimage hfc).isCompact⟩
    apply (D₀.isUSC_iff_isClosedMap hcompact).mpr
    intro A hA
    have himg : e₀ '' (D₀.proj '' A) = f '' A := by
      rw [← Set.image_comp, show e₀ ∘ D₀.proj = f from funext he₀]
    apply e₀.isClosedEmbedding.isClosed_iff_image_isClosed.mpr
    rw [himg]
    exact hfc.isClosedMap A hA
  have hbdry₀ (u v : UnitSphere 4) :
      I₀.G_inf u = I₀.G_inf v ↔ D₀.rel (c (u, 0)) (c (v, 0)) := by
    rw [hrel₀]
    change I₀.G_inf u = I₀.G_inf v ↔ D'.proj (Ψ₀ (c (u, 0))) = D'.proj (Ψ₀ (c (v, 0)))
    rw [show Ψ₀ (c (u, 0)) = _ from hΨ₀on (u, 0),
      show Ψ₀ (c (v, 0)) = _ from hΨ₀on (v, 0),
      taperedCollarMap_at_zero, taperedCollarMap_at_zero]
    exact hD'bdry.eq_iff.symm
  have hrep₀ := reposition_boundary_decomp_in_collar c isEmbedding_standardBall4Collar
    isOpen_standardBall4Collar_open I₀.H I₀.hH_cont I₀.hH0 I₀.G_inf I₀.hconv D₀ hD₀ hbdry₀
  let q₀ := hrep₀.2.2.2.choose
  have hq₀ := hrep₀.2.2.2.choose_spec.choose_spec.choose_spec.1
  have hreposition₀ (x y : Ball4) :
      (repositionedDecomp c isEmbedding_standardBall4Collar
        I₀.H I₀.G_inf D₀ hbdry₀).rel x y ↔ D'.rel x y := by
    obtain ⟨a, rfl⟩ := hΨ₀s x
    obtain ⟨b, rfl⟩ := hΨ₀s y
    rw [← Decomposition.proj_eq_iff, ← hq₀ a, ← hq₀ b, q₀.injective.eq_iff,
      D₀.proj_eq_iff, hrel₀, ← D'.proj_eq_iff]
    rfl
  let qH₀ := (qH.trans q).trans e₀.symm
  have hqH₀_bdry : qH₀ '' bdryS = D₀.proj '' Set.range sphereToBall4 := by
    apply Set.image_injective.mpr e₀.injective
    rw [← Set.image_comp, ← Set.image_comp]
    have hleft : e₀ ∘ qH₀ = q ∘ qH := funext fun x => e₀.apply_symm_apply _
    rw [hleft, Set.image_comp, hqH_bdry, ← Set.image_comp,
      show q ∘ D.proj = D'.proj ∘ Ψ from funext hq, Set.image_comp,
      show e₀ ∘ D₀.proj = f from funext he₀,
      show f = D'.proj ∘ Ψ₀ from rfl, Set.image_comp,
      repositionMap_image_sphere iso.H iso.hH_cont iso.hH0 iso.G_inf iso.hconv,
      repositionMap_image_sphere I₀.H I₀.hH_cont I₀.hH0 I₀.G_inf I₀.hconv]
  exact KirbyCollarAddingData.ofRamifiedBW L skyscraperStageHeight rfl
    not_summable_skyscraperStageHeight verticalSolidTorusEmb isEmbedding_verticalSolidTorusEmb
    isOpen_verticalSolidTorusEmb_int D₀ hD₀ qH₀ hqH₀_bdry c isEmbedding_standardBall4Collar
    standardBall4Collar_zero isOpen_standardBall4Collar_open
    (fun u v => (hbdry₀ u v).symm.trans (I₀.hfib_bw u v)) CS
    (fun x y => (hCS x y).trans (hreposition₀ x y).symm)

private def parallelBoundaryShrinkingOfTrace
    {spec : ParallelRamifiedBWSpec} (D : Decomposition Ball4)
    (iso : TaperedParallelBWBoundaryIsotopy spec verticalSolidTorusEmb)
    (htrace : ∀ u v : UnitSphere 4,
      D.rel (standardBall4Collar (u, 0)) (standardBall4Collar (v, 0)) ↔
        u = v ∨ ∃ x y : SolidTorus, verticalSolidTorusEmb x = u ∧
          verticalSolidTorusEmb y = v ∧ spec.definingSequence.decomp.rel x y) :
    SliceDiscBoundaryShrinking D :=
  ⟨iso.H, iso.hH_cont, iso.hH0, iso.G_inf, iso.hconv, fun u v =>
    (iso.hfib_bw u v).trans (htrace u v).symm⟩

/-- Collar adding for a quotient with the boundary traces of a parallel spec. -/
def KirbyCollarAddingData.ofParallelRamifiedBW
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] {bdryS : Set S}
    {spec : ParallelRamifiedBWSpec} (D : Decomposition Ball4) (hD : D.IsUSC)
    (qH : S ≃ₜ D.QuotSpace) (hqH_bdry : qH '' bdryS = D.proj '' Set.range sphereToBall4)
    (iso : TaperedParallelBWBoundaryIsotopy spec verticalSolidTorusEmb)
    (htrace : ∀ u v : UnitSphere 4,
      D.rel (standardBall4Collar (u, 0)) (standardBall4Collar (v, 0)) ↔
        u = v ∨ ∃ x y : SolidTorus, verticalSolidTorusEmb x = u ∧
          verticalSolidTorusEmb y = v ∧ spec.definingSequence.decomp.rel x y)
    (CS : CollaredDefiningSequence)
    (hCS : ∀ x y : Ball4, CS.ball4Decomp.rel x y ↔
      (repositionedDecomp standardBall4Collar isEmbedding_standardBall4Collar
        iso.H iso.G_inf D (fun u v => (iso.hfib_bw u v).trans (htrace u v).symm)).rel x y) :
    KirbyCollarAddingData S bdryS :=
  kirbyCollarAddingData_of_repositionedQuotient D hD qH hqH_bdry
    (parallelBoundaryShrinkingOfTrace D iso htrace) CS hCS

section ParallelSliceDiscCollaredSeq

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
  {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
  {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
  {spec : ParallelRamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}

/-- The canonical boundary-shrinking isotopy on `UnitSphere 4` associated with `spec`. -/
def parallelSliceDiscBoundaryIsotopy (spec : ParallelRamifiedBWSpec)
    (hsched : spec.sched = bwSchedule skyscraperStageHeight) :
    TaperedParallelBWBoundaryIsotopy spec verticalSolidTorusEmb :=
  taperedParallelBWBoundaryIsotopy_of_not_summable spec hsched not_summable_skyscraperStageHeight
    verticalSolidTorusEmb isEmbedding_verticalSolidTorusEmb isOpen_verticalSolidTorusEmb_int

private def parallelSliceDiscCollarSequence
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) : SliceDiscCollarSequence where
  paths i := spec.paths (S.depthSeq i)
  carvedSeq := S.carvedSeq
  parent i q := ⟨q.1.drop (S.depthSeq (i + 1) - S.depthSeq i),
    List.mem_toFinset.mpr (S.sliceDrop_mem_of_lt (Nat.lt_succ_self i) (List.mem_toFinset.mp q.2))⟩
  nextCarved_nested i q := S.nextCarved_nested (S.stageSeq i) q.1 (List.mem_toFinset.mp q.2)
  sliceLimitSet := S.sliceLimitSet
  sliceLimitPath := S.sliceLimitPath
  sliceLimitSet_eq := rfl
  sliceLimitPath_mem_openCarve := S.sliceLimitPath_mem_openCarve
  sliceLimitComponent := S.sliceLimitComponent
  sliceLimitComponent_eq := fun _ => rfl
  sliceLimitDecomp := S.sliceLimitDecomp
  sliceLimitDecomp_elements := rfl
  sliceLimitDecomp_rel_handleToBall4_iff := S.sliceLimitDecomp_rel_handleToBall4_iff

private def parallelSliceDiscBoundaryShrinking
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    SliceDiscBoundaryShrinking (parallelSliceDiscCollarSequence S).sliceLimitDecomp :=
  parallelBoundaryShrinkingOfTrace S.sliceLimitDecomp (parallelSliceDiscBoundaryIsotopy spec hsched)
    S.sliceLimitDecomp_bdry_rel

private theorem parallelSliceDiscHasLocalShrinking
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    (parallelSliceDiscCollarSequence S).HasLocalShrinking (parallelSliceDiscBoundaryShrinking S) := by
  intro i p
  let e := (S.carvedSeq i).ballEmb_verticalTrace_emb p
  have he := S.carved_verticalTrace_range_eq (S.stageSeq i) p
  have hstage : Set.range e.toFun ∈ spec.definingSequence.stage (S.depthSeq i) := by
    rw [he]
    exact Finset.mem_image_of_mem _ p.2
  have hbdry : Disjoint (e.toFun '' solidTorusBoundary)
      (spec.definingSequence.stageUnion (S.depthSeq i + 1)) := by
    rw [solidTorusEmb_boundary_eq_of_range_eq e (spec.emb p.1)
      ((S.carvedSeq i).ballEmb_verticalTrace_range_subset_int p) he]
    exact parallelBWSpec_boundary_disjoint_stageUnion_succ spec (List.mem_toFinset.mp p.2)
  obtain ⟨K, G, hK, h0, -, -, hconv, hfib⟩ :=
    shiftedBWBoundaryIsotopy_of_scholium spec.definingSequence
      (spec.parallelRamifiedBW_scholium_8_13 hsched not_summable_skyscraperStageHeight) e hstage hbdry
  refine ⟨K, G, hK, h0, hconv, fun u v => (hfib u v).trans ?_⟩
  change _ ↔ (parallelSliceDiscBoundaryIsotopy spec hsched).G_inf (verticalSolidTorusEmb (e.toFun u)) =
    (parallelSliceDiscBoundaryIsotopy spec hsched).G_inf (verticalSolidTorusEmb (e.toFun v))
  rw [(parallelSliceDiscBoundaryIsotopy spec hsched).hfib_bw]
  constructor
  · exact fun h => Or.inr ⟨e.toFun u, e.toFun v, rfl, rfl, h⟩
  · rintro (h | ⟨x, y, hx, hy, h⟩)
    · rw [isEmbedding_verticalSolidTorusEmb.injective h]
      exact spec.definingSequence.decomp.rel_refl _
    · rwa [← isEmbedding_verticalSolidTorusEmb.injective hx,
        ← isEmbedding_verticalSolidTorusEmb.injective hy]

/-- The collared defining sequence supplied by the carved stages. -/
def collaredDefiningSequence_of_parallelSliceDiscStep
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) : CollaredDefiningSequence :=
  (parallelSliceDiscCollarSequence S).collaredDefiningSequence
    (parallelSliceDiscBoundaryShrinking S) (parallelSliceDiscHasLocalShrinking S)

/-- The carved stages realize precisely the decomposition used for collar adding. -/
theorem collaredDefiningSequence_of_parallelSliceDiscStep_rel
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (x y : Ball4) :
    (collaredDefiningSequence_of_parallelSliceDiscStep S).ball4Decomp.rel x y ↔
      (repositionedDecomp standardBall4Collar isEmbedding_standardBall4Collar
        (parallelSliceDiscBoundaryIsotopy spec hsched).H (parallelSliceDiscBoundaryIsotopy spec hsched).G_inf
        S.sliceLimitDecomp (fun u v =>
          ((parallelSliceDiscBoundaryIsotopy spec hsched).hfib_bw u v).trans
            (S.sliceLimitDecomp_bdry_rel u v).symm)).rel x y :=
  (parallelSliceDiscCollarSequence S).collaredDefiningSequence_rel
    (parallelSliceDiscBoundaryShrinking S) (parallelSliceDiscHasLocalShrinking S) x y

/-- Collar-adding data assembled from the parallel tower step and its carved stages. -/
def unconditional_kirbyCollarAddingData_of_parallelSliceDiscStep
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    KirbyCollarAddingData S.embedSky.carrier S.embedSky.interiorSetᶜ :=
  KirbyCollarAddingData.ofParallelRamifiedBW S.sliceLimitDecomp S.sliceLimitDecomp_isUSC
    S.quotientHomeo_of_sliceDiscStep.1 S.quotientHomeo_of_sliceDiscStep.2.1
    (parallelSliceDiscBoundaryIsotopy spec hsched) S.sliceLimitDecomp_bdry_rel
    (collaredDefiningSequence_of_parallelSliceDiscStep S)
    (collaredDefiningSequence_of_parallelSliceDiscStep_rel S)

/-- The collar-adding homeomorphism takes the outer boundary of the attached collar to
`BallBdry 4`. -/
theorem unconditional_collarHomeo_of_parallelSliceDiscStep
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    ∃ collarHomeo : AttachCollar S.embedSky.carrier (↑(S.embedSky.interiorSetᶜ) : Type) Subtype.val ≃ₜ Ball4,
      collarHomeo '' (Set.range fun b : (↑(S.embedSky.interiorSetᶜ) : Type) =>
          attachCollarInr (Subtype.val : (↑(S.embedSky.interiorSetᶜ) : Type) → S.embedSky.carrier) (b, 1)) =
        BallBdry 4 :=
  collarHomeo_of_kirbyCollarAdding (unconditional_kirbyCollarAddingData_of_parallelSliceDiscStep S)

/-- Chapter 28 geometry on the squeezed slice-disc skyscraper. The collared defining
sequence is supplied by `collaredDefiningSequence_of_parallelSliceDiscStep`. -/
structure ParallelSliceDiscCh28DesignExtension
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) where
  /-- Attaching collar `c₋ : ∂₋S × I ↪ S`. -/
  collarMinusS : Set.range S.embedSky.attaching → I → S.embedSky.carrier
  collarMinusS_isEmbedding : Topology.IsEmbedding (Function.uncurry collarMinusS)
  collarMinusS_zero : ∀ p : Set.range S.embedSky.attaching, collarMinusS p 0 = p.1
  /-- BKKPR §28.3 binary skyscraper tree and word-branching multiplicities. -/
  tree : @SkyscraperBranchTree S.embedSky.carrier
    ((embeddedSkyscraperInducedMetric S.embedSky).replaceTopology
      (embeddedSkyscraperInducedMetric_top_eq S.embedSky).symm)
  branch : FinWord → ℕ
  /-- BKKPR §28.5 perturbed topological Red Blood Cell holes⁺ in `handleCoreOpen ⊆ D² × D²`. -/
  rbcData : PerturbedRBCHoleData branch
  /-- Closed design `Design_S ⊆ S` and dense finite-word sub-designs `D_fin`, `D_fin_H`. -/
  Design_S : Set S.embedSky.carrier
  isClosed_Design_S : IsClosed Design_S
  bdryS_subset_Design_S : S.embedSky.interiorSetᶜ ⊆ Design_S
  attachingCollarS_subset_Design_S : Set.range (Function.uncurry collarMinusS) ⊆ Design_S
  D_fin : Set S.embedSky.carrier
  D_fin_subset_Design_S : D_fin ⊆ Design_S
  closure_D_fin : closure D_fin = Design_S
  D_fin_H : Set StandardHandleH
  D_fin_H_subset_Design_H : D_fin_H ⊆ rbcData.toStandardHandleRBCData.Design_H
  closure_D_fin_H : closure D_fin_H = rbcData.toStandardHandleRBCData.Design_H
  /-- BKKPR §28.4 finite-word collar slices and finite-word bijection `e_fin : D_fin ≃ D_fin_H`. -/
  wordDom : FinWord → Set S.embedSky.carrier
  wordCollar : ∀ w : FinWord, wordDom w → I → S.embedSky.carrier
  wordCollar_mem_D_fin : ∀ (w : FinWord) (x : wordDom w) (t : I), wordCollar w x t ∈ D_fin
  wordSliceMap : ∀ w : FinWord, wordDom w → SolidTorus
  e_fin : D_fin ≃ D_fin_H
  hbasis_fwd : ∀ (x : S.embedSky.carrier) (ε : ℝ), 0 < ε →
    ∃ U : Set S.embedSky.carrier, IsOpen U ∧ x ∈ U ∧
      ∀ a₁ a₂ : D_fin, a₁.1 ∈ U → a₂.1 ∈ U → dist (e_fin a₁).1 (e_fin a₂).1 < ε
  hbasis_inv : ∀ (y : StandardHandleH) (ε : ℝ), 0 < ε →
    ∃ V : Set StandardHandleH, IsOpen V ∧ y ∈ V ∧
      ∀ b₁ b₂ : D_fin_H, b₁.1 ∈ V → b₂.1 ∈ V →
        @dist S.embedSky.carrier
          ((embeddedSkyscraperInducedMetric S.embedSky).replaceTopology
            (embeddedSkyscraperInducedMetric_top_eq S.embedSky).symm).toDist
          (e_fin.symm b₁).1 (e_fin.symm b₂).1 < ε
  e_fin_wordChart : ∀ (w : FinWord) (x : wordDom w) (t : I),
    (e_fin ⟨wordCollar w x t, wordCollar_mem_D_fin w x t⟩).1 =
      wordDesignPoint w (wordSliceMap w x) t
  closure_bdryS_inter_D_fin : closure (S.embedSky.interiorSetᶜ ∩ D_fin) = S.embedSky.interiorSetᶜ
  closure_handleBoundary_inter_D_fin_H : closure (HandleBoundary ∩ D_fin_H) = HandleBoundary
  e_fin_mem_handleBoundary_iff : ∀ a : D_fin,
    (e_fin a).1 ∈ HandleBoundary ↔ a.1 ∈ S.embedSky.interiorSetᶜ
  attachingCollarS_subset_D_fin : Set.range (Function.uncurry collarMinusS) ⊆ D_fin
  e_fin_collarMinus : ∀ (p : attachingRegion) (t : I),
    (e_fin ⟨collarMinusS (S.attachingHomeo p) t,
      attachingCollarS_subset_D_fin ⟨(S.attachingHomeo p, t), rfl⟩⟩).1 =
      collarMinus (attachingRegionEquivH p) t
  /-- BKKPR §28.5 closed pairwise-disjoint gaps⁺ matching `rbcData.hole` across `D_fin`. -/
  gapPlus : HoleIndex branch → Set S.embedSky.carrier
  gapPlus_closed : ∀ idx : HoleIndex branch, IsClosed (gapPlus idx)
  gapPlus_pairwiseDisjoint : Pairwise fun idx₁ idx₂ => Disjoint (gapPlus idx₁) (gapPlus idx₂)
  gapPlus_subset_branchBall : ∀ idx : HoleIndex branch,
    ∃ B ∈ @SkyscraperBranchTree.branchBalls S.embedSky.carrier
      ((embeddedSkyscraperInducedMetric S.embedSky).replaceTopology
        (embeddedSkyscraperInducedMetric_top_eq S.embedSky).symm) tree idx.1,
      gapPlus idx ⊆ B
  gapPlus_dense_S : ∀ idx : HoleIndex branch,
    closure (gapPlus idx ∩ D_fin) = gapPlus idx ∩ Design_S
  hole_dense_H : ∀ idx : HoleIndex branch,
    closure (rbcData.hole idx ∩ D_fin_H) =
      rbcData.hole idx ∩ rbcData.toStandardHandleRBCData.Design_H
  gapPlus_compat_fin : ∀ (a : D_fin) (idx : HoleIndex branch),
    a.1 ∈ gapPlus idx ↔ (e_fin a).1 ∈ rbcData.hole idx
  gapPlus_cover : ∀ x : S.embedSky.carrier, x ∉ Design_S →
    ∃ idx : HoleIndex branch, x ∈ gapPlus idx

/-- Assemble the Chapter 28 geometry and the collar-adding data into the existing
single-neighborhood design package. -/
def ParallelSliceDiscCh28DesignExtension.toSingleNhdSkyscraperDesignData
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
    {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
    {spec : ParallelRamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    {S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched}
    (ext : ParallelSliceDiscCh28DesignExtension S) :
    SingleNhdSkyscraperDesignData b N where
  embedSky := S.embedSky
  embed_subset_N := (squeezedSkyscraperOfPermit_spec b T₀ hDisjK S.permit).2.1.trans hT₀_sub
  metric := embeddedSkyscraperInducedMetric S.embedSky
  metric_top_eq := embeddedSkyscraperInducedMetric_top_eq S.embedSky
  bdryS := S.embedSky.interiorSetᶜ
  attachingBdryS := Set.range S.embedSky.attaching
  verticalBdryS := S.embedSky.interiorSetᶜ \ Set.range S.embedSky.attaching
  isClosed_bdryS := S.isClosed_bdryS
  isClosed_attachingBdryS := S.isClosed_attachingBdryS
  bdryS_eq_union := S.bdryS_eq_union_attaching_vertical
  interiorSet_eq := (compl_compl _).symm
  attachingHomeo := S.attachingHomeo
  attaching_eq _ := rfl
  collarMinusS := ext.collarMinusS
  collarMinusS_isEmbedding := ext.collarMinusS_isEmbedding
  collarMinusS_zero := ext.collarMinusS_zero
  tree := ext.tree
  branch := ext.branch
  rbcData := ext.rbcData
  Design_S := ext.Design_S
  isClosed_Design_S := ext.isClosed_Design_S
  bdryS_subset_Design_S := ext.bdryS_subset_Design_S
  attachingCollarS_subset_Design_S := ext.attachingCollarS_subset_Design_S
  D_fin := ext.D_fin
  D_fin_subset_Design_S := ext.D_fin_subset_Design_S
  closure_D_fin := ext.closure_D_fin
  D_fin_H := ext.D_fin_H
  D_fin_H_subset_Design_H := ext.D_fin_H_subset_Design_H
  closure_D_fin_H := ext.closure_D_fin_H
  wordDom := ext.wordDom
  wordCollar := ext.wordCollar
  wordCollar_mem_D_fin := ext.wordCollar_mem_D_fin
  wordSliceMap := ext.wordSliceMap
  e_fin := ext.e_fin
  hbasis_fwd := ext.hbasis_fwd
  hbasis_inv := ext.hbasis_inv
  e_fin_wordChart := ext.e_fin_wordChart
  closure_bdryS_inter_D_fin := ext.closure_bdryS_inter_D_fin
  closure_handleBoundary_inter_D_fin_H := ext.closure_handleBoundary_inter_D_fin_H
  e_fin_mem_handleBoundary_iff := ext.e_fin_mem_handleBoundary_iff
  attachingCollarS_subset_D_fin := ext.attachingCollarS_subset_D_fin
  e_fin_collarMinus := ext.e_fin_collarMinus
  gapPlus := ext.gapPlus
  gapPlus_closed := ext.gapPlus_closed
  gapPlus_pairwiseDisjoint := ext.gapPlus_pairwiseDisjoint
  gapPlus_subset_branchBall := ext.gapPlus_subset_branchBall
  gapPlus_dense_S := ext.gapPlus_dense_S
  hole_dense_H := ext.hole_dense_H
  gapPlus_compat_fin := ext.gapPlus_compat_fin
  gapPlus_cover := ext.gapPlus_cover
  collarData := unconditional_kirbyCollarAddingData_of_parallelSliceDiscStep S

/-- **Extracted Locally Flat Framed Disc Embedding inside `N`** from `(S, ext)` via BKKPR Thm. 27.1! -/
def flatFramedDiskEmbedding_of_parallelSliceDiscDesign
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
    {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
    {spec : ParallelRamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (ext : ParallelSliceDiscCh28DesignExtension S) :
    FlatFramedDiskEmbedding b :=
  (flatFramedDiskEmbedding_of_singleNhdDesign ext.toSingleNhdSkyscraperDesignData).1

lemma range_flatFramedDiskEmbedding_of_parallelSliceDiscDesign_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
    {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
    {spec : ParallelRamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (ext : ParallelSliceDiscCh28DesignExtension S) :
    Set.range (flatFramedDiskEmbedding_of_parallelSliceDiscDesign S ext).map ⊆ N :=
  (flatFramedDiskEmbedding_of_singleNhdDesign ext.toSingleNhdSkyscraperDesignData).2

/-- **Open Interior Preservation under Stage-0 Squeezing (`subset_handleInterior_of_parallelSliceDiscDesign`)**:
Any subset `U_base ⊆ S.openInt S.initStage` disjoint from all stage-0 cap charts lies strictly inside
`(flatFramedDiskEmbedding_of_parallelSliceDiscDesign S ext).map '' handleInterior`! -/
theorem subset_handleInterior_of_parallelSliceDiscDesign
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
    {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
    {spec : ParallelRamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : ParallelSliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (ext : ParallelSliceDiscCh28DesignExtension S)
    {U_base : Set M}
    (hU_sub : U_base ⊆ S.openInt S.initStage)
    (hU_disj : ∀ (p : List ℕ) (hp : p ∈ spec.paths (S.depth S.initStage)),
      Disjoint U_base (S.capChart S.initStage p hp).imgBall) :
    U_base ⊆ (flatFramedDiskEmbedding_of_parallelSliceDiscDesign S ext).map '' handleInterior := by
  let step := S.smoothCapReplacementStep_of_sliceDiscStep
  unfold flatFramedDiskEmbedding_of_parallelSliceDiscDesign flatFramedDiskEmbedding_of_singleNhdDesign
  rw [image_handleInterior_ofStandardSkyscraper]
  change U_base ⊆ S.embedSky.embed '' S.embedSky.interiorSet
  rw [(squeezedSkyscraperOfPermit_spec b T₀ hDisjK S.permit).2.2.1]
  refine Subset.trans ?_ (subset_iUnion (fun j => (squeezedTowerSeq S.permit j).openInt) 0)
  rw [show (squeezedTowerSeq S.permit 0).openInt =
      initSqueezingHomeo step (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0)
        (1 / (2 : ℝ) ^ 0) (by positivity) '' step.initOpenInt
          (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0) from rfl]
  intro x hxU
  have hspec := (exists_simultaneous_cap_squeezing_homeo (W := T₀.intSet)
    (step.initCharts (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0))
    (step.initCharts_scale (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0))
    (fun j => fun y hy => ⟨step.initCharts_sub_int _ _ j hy, Set.notMem_empty y⟩)
    (step.initCharts_disj (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0))
    (step.initCaps (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0))
    (step.initCaps_compact (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0))
    (step.initCaps_sub_ball (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0))
    (show (0 : ℝ) < 1 / (2 : ℝ) ^ 0 by positivity)).choose_spec
  have hfix : initSqueezingHomeo step (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0)
      (1 / (2 : ℝ) ^ 0) (by positivity) x = x := by
    apply hspec.1 x
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨j, hxj⟩
    exact Set.disjoint_left.mp (hU_disj (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)) hxU
      ((step.initCharts _ _ j).scaledEmbed_ball_one_subset_imgBall
        (step.initCharts_scale _ _ j) hxj)
  exact ⟨x, hU_sub hxU, hfix⟩

/-- **Outer Collar Gluing (`FlatFramedDiskEmbedding.glueOuterCollar`) from Non-Contractible
`(ParallelSliceDiscTowerStep4D, ParallelSliceDiscCh28DesignExtension)`**:
Verifies BOTH `hOuter_disj` and `hInner_sub` from the `hP1B` hypotheses! -/
def glueOuterCollar_of_parallelSliceDiscDesign
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (N₀ : OG.κ → Set M)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
    (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
    (hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
      (G_W k).stage1.toThickened.intSet)
    (k : OG.κ) (N_k : Set M) (hNk_sub : N_k ⊆ N₀ k ∪ (OG.obstacleWExt)ᶜ)
    {n : ℕ} (T₀ : OneStoreyCappedTower M (Set.range (OG.b_W k).map) n)
    (hT₀_sub : T₀.carrier ⊆ N_k)
    {spec : ParallelRamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : ParallelSliceDiscTowerStep4D (OG.b_W k) N_k T₀ hT₀_sub
      ((hP1B_disjoint_outerCollarOuterHalf_of_subset OG N₀ hN₀_disj hN₀_outer hNk_sub).1.mono_left hT₀_sub)
      spec hsched)
    (ext : ParallelSliceDiscCh28DesignExtension S)
    (hStage1_open : (G_W k).stage1.toThickened.intSet ⊆ S.openInt S.initStage)
    (hStage1_disj_init : ∀ (p : List ℕ) (hp : p ∈ spec.paths (S.depth S.initStage)),
      Disjoint (G_W k).stage1.toThickened.intSet (S.capChart S.initStage p hp).imgBall) :
    FlatFramedDiskEmbedding (OG.b_W_K k) :=
  let W_int := flatFramedDiskEmbedding_of_parallelSliceDiscDesign S ext
  have hOuter_disj :
      Disjoint ((OG.outerCollar k).collarMap '' outerCollarOuterHalf) (Set.range W_int.map) :=
    ((hP1B_disjoint_outerCollarOuterHalf_of_subset OG N₀ hN₀_disj hN₀_outer hNk_sub).2 k).mono_right
      (range_flatFramedDiskEmbedding_of_parallelSliceDiscDesign_subset S ext)
  have hInner_sub :
      (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆ W_int.map '' handleInterior :=
    (hInner_GW k).trans (subset_handleInterior_of_parallelSliceDiscDesign S ext hStage1_open hStage1_disj_init)
  W_int.glueOuterCollar (OG.outerCollar k) hOuter_disj hInner_sub

end ParallelSliceDiscCollaredSeq

end Poincare4DModern.Core
