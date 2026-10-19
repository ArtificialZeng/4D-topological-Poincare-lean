import WhiteheadStages
import DefiningSequenceCompact

/-!
# Charted standard Whitehead decompositions shrink (Step 1 and Lemma 8.1 for one charted decomposition)

For any metric space `X` and any chart `e : Ambient ⇀ X` whose source contains the model torus `solidTorus 2`,
the transported standard Whitehead stages `chartStage e k = e '' wStage k` (`WhiteheadStages.lean`) shrink inside
each other relative to the transported plane disk `e '' (relPlane ∩ solidTorus 2)`; the transported unshifted stages
shrink absolutely. For compact `X` and `Y`, a continuous surjection `f : X → Y` whose nondegenerate fibres are the
components of `⋂ chartStage e k` is therefore a near-homeomorphism relative to the plane disk (Freedman 1982,
Lemma 8.1 and Step 1 of §8, p. 426–431, for one charted standard decomposition; through
`nearHomeomorphismRel_of_definingSequence`, Theorem 7.1 / Addendum).

The fibre hypotheses are those of `definingSequenceData_of_nested`; they are to be discharged by whoever constructs
`f` (the decomposition map). The full design (Cantor levels, ramification) is not treated here.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Topology Function Real Filter

theorem stageChart_mem_solidTorus : ∀ k, ∀ p ∈ solidTorus 2, stageChart k p ∈ solidTorus 2
  | 0 => fun _ hp => hp
  | k + 1 => fun p hp => by
      rw [stageChart_succ_apply]
      exact stageChart_mem_solidTorus k _ (ιW_mem_solidTorus hp)

theorem stageChart₀_mem_solidTorus : ∀ k, ∀ p ∈ solidTorus 1, stageChart₀ k p ∈ solidTorus 1
  | 0 => fun _ hp => hp
  | k + 1 => fun p hp => by
      show stageChart₀ k (ι₀ p) ∈ solidTorus 1
      exact stageChart₀_mem_solidTorus k _ (ι₀_mem_solidTorus (solidTorus_one_subset_two hp))

variable {X : Type*} [MetricSpace X]

/-- The standard Whitehead stages transported by a chart `e` of the model torus. -/
def chartStage (e : OpenPartialHomeomorph Ambient X) (k : ℕ) : Set X := e '' wStage k

/-- The unshifted standard Whitehead stages transported by a chart `e`. -/
def chartStage₀ (e : OpenPartialHomeomorph Ambient X) (k : ℕ) : Set X := e '' wStage₀ k

section Chart

variable (e : OpenPartialHomeomorph Ambient X) (he : solidTorus 2 ⊆ e.source)
include he

theorem solidTorus_subset_chartStage_source (k : ℕ) : solidTorus 2 ⊆ ((stageChart k).trans e).source := by
  intro p hp
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨solidTorus_subset_stageChart_source k hp, he (stageChart_mem_solidTorus k p hp)⟩

omit he in
theorem chartStage_eq (k : ℕ) : chartStage e k = ((stageChart k).trans e) '' solidTorus 2 := by
  unfold chartStage wStage
  rw [← image_comp]
  rfl

omit he in
theorem chartStage_succ_subset (k : ℕ) : chartStage e (k + 1) ⊆ chartStage e k :=
  image_mono (wStage_succ_subset k)

theorem isClosed_chartStage (k : ℕ) : IsClosed (chartStage e k) := by
  rw [chartStage_eq]
  exact ((isCompact_solidTorus 2).image_of_continuousOn
    (((stageChart k).trans e).continuousOn.mono (solidTorus_subset_chartStage_source e he k))).isClosed

/-- **Lemma 8.1 for one charted standard Whitehead decomposition**: the transported stages shrink inside each
other by homeomorphisms of `X` fixing the transported plane disk. -/
theorem shrinksInside_rel_chartStage : ShrinksInside (chartStage e) (e '' (relPlane ∩ solidTorus 2)) := by
  refine shrinksInside_rel_of_localLevelStages (T := chartStage e) (A := e '' (relPlane ∩ solidTorus 2))
    (chartStage_succ_subset e) (n := fun _ => 1) (fun k _ => (stageChart k).trans e)
    (fun k _ => solidTorus_subset_chartStage_source e he k) (fun k _ => (chartStage_eq e k).symm.subset)
    (fun k m m' hmm' => absurd (Subsingleton.elim m m') hmm') ?_ ?_ ?_
  · -- the plane disk meets a stage only in the image of the model plane disk
    rintro k - x ⟨⟨p, ⟨hpP, hpS⟩, rfl⟩, q, hqS, hq⟩
    have hq' : e (stageChart k q) = e p := hq
    have hinj : stageChart k q = p :=
      e.injOn (he (stageChart_mem_solidTorus k q hqS)) (he hpS) hq'
    obtain ⟨q', ⟨hq'P, hq'S⟩, hq'e⟩ := relPlane_inter_wStage k ⟨hinj ▸ hpP, q, hqS, rfl⟩
    refine ⟨q', ⟨hq'P, hq'S⟩, ?_⟩
    show e (stageChart k q') = e p
    rw [hq'e, hinj]
  · -- the next components lie in the charted shifted child
    intro k x hx
    refine ⟨0, (connectedComponentIn_subset _ _).trans ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := wStage_succ_subset_relLocalTube k hy
    exact ⟨z, hz, rfl⟩
  · -- the charted plane disk becomes small at deep stages
    intro ε hε
    have hc : ContinuousOn e (solidTorus 2) := e.continuousOn.mono he
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_solidTorus 2).uniformContinuousOn_of_continuous hc) ε hε
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < 32 * δ by positivity) (show wtr < 1 by norm_num [wtr])
    refine ⟨K, fun k hk _ q hq q' hq' => ?_⟩
    obtain ⟨hk1, hk2⟩ := stageChart_Dz k q hq q' hq'
    have hk1' := (stageChart_Dz k q' hq' q hq).1
    have h2 := dist_le_of_mem_Dz hq hq'
    have hpow : wtr ^ k ≤ wtr ^ K := pow_le_pow_of_le_one (by norm_num [wtr]) (by norm_num [wtr]) hk
    have hd : dist (stageChart k q) (stageChart k q') < δ :=
      calc dist (stageChart k q) (stageChart k q') ≤ wtr ^ k * dist q q' := hk2
        _ ≤ wtr ^ K * (1 / 32) := mul_le_mul hpow h2 dist_nonneg (pow_nonneg (by norm_num [wtr]) K)
        _ < 32 * δ * (1 / 32) := by gcongr
        _ = δ := by ring
    exact hδ' _ (mem_solidTorus_of_mem_Dz hk1) _ (mem_solidTorus_of_mem_Dz hk1') hd

end Chart

section Chart₀

variable (e : OpenPartialHomeomorph Ambient X) (he : solidTorus 1 ⊆ e.source)
include he

theorem solidTorus_subset_chartStage₀_source (k : ℕ) : solidTorus 1 ⊆ ((stageChart₀ k).trans e).source := by
  intro p hp
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨solidTorus_subset_stageChart₀_source k hp, he (stageChart₀_mem_solidTorus k p hp)⟩

omit he in
theorem chartStage₀_eq (k : ℕ) : chartStage₀ e k = ((stageChart₀ k).trans e) '' solidTorus 1 := by
  unfold chartStage₀ wStage₀
  rw [← image_comp]
  rfl

omit he in
theorem chartStage₀_succ_subset (k : ℕ) : chartStage₀ e (k + 1) ⊆ chartStage₀ e k :=
  image_mono (wStage₀_succ_subset k)

theorem isClosed_chartStage₀ (k : ℕ) : IsClosed (chartStage₀ e k) := by
  rw [chartStage₀_eq]
  exact ((isCompact_solidTorus 1).image_of_continuousOn
    (((stageChart₀ k).trans e).continuousOn.mono (solidTorus_subset_chartStage₀_source e he k))).isClosed

/-- **Addendum D (Step 1) for one charted standard Whitehead decomposition.** -/
theorem shrinksInside_chartStage₀ : ShrinksInside (chartStage₀ e) ∅ :=
  shrinksInside_of_localLevelStages fun i =>
    ⟨1, fun _ => (stageChart₀ i).trans e, fun _ => solidTorus_subset_chartStage₀_source e he i,
      fun _ => (chartStage₀_eq e i).symm.subset, fun m m' hmm' => absurd (Subsingleton.elim m m') hmm',
      fun _ _ => ⟨0, (connectedComponentIn_subset _ _).trans (by
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨z, hz, rfl⟩ := wStage₀_succ_subset_localTube i hy
        exact ⟨z, hz, rfl⟩)⟩⟩

end Chart₀

/-! ### The decomposition maps -/

variable [CompactSpace X] {Y : Type*} [MetricSpace Y] [CompactSpace Y]

/-- **Lemma 8.1 for one charted standard Whitehead decomposition**, as a statement about the decomposition map:
a continuous surjection whose nondegenerate fibres are the components of `⋂ chartStage e k` is a
near-homeomorphism relative to the transported plane disk. -/
theorem nearHomeomorphismRel_of_chartStage (e : OpenPartialHomeomorph Ambient X) (he : solidTorus 2 ⊆ e.source)
    {f : X → Y} (hf : Continuous f) (hsurj : Surjective f)
    (hfib : ∀ x, ∀ x' ∈ ⋂ i, connectedComponentIn (chartStage e i) x, f x' = f x)
    (hsub : ∀ i, ∀ x ∈ chartStage e i, f ⁻¹' {f x} ⊆ connectedComponentIn (chartStage e i) x)
    (hsing : ∀ i, ∀ x, x ∉ chartStage e i → ∀ x', f x' = f x → x' = x) :
    NearHomeomorphismRel f (e '' (relPlane ∩ solidTorus 2)) :=
  nearHomeomorphismRel_of_definingSequence hf hsurj
    (definingSequenceData_of_nested hf (isClosed_chartStage e he) (chartStage_succ_subset e) hfib hsub hsing)
    (shrinksInside_rel_chartStage e he)

/-- **Step 1 for one charted standard Whitehead decomposition**, as a statement about the decomposition map. -/
theorem nearHomeomorphism_of_chartStage₀ (e : OpenPartialHomeomorph Ambient X) (he : solidTorus 1 ⊆ e.source)
    {f : X → Y} (hf : Continuous f) (hsurj : Surjective f)
    (hfib : ∀ x, ∀ x' ∈ ⋂ i, connectedComponentIn (chartStage₀ e i) x, f x' = f x)
    (hsub : ∀ i, ∀ x ∈ chartStage₀ e i, f ⁻¹' {f x} ⊆ connectedComponentIn (chartStage₀ e i) x)
    (hsing : ∀ i, ∀ x, x ∉ chartStage₀ e i → ∀ x', f x' = f x → x' = x) : NearHomeomorphism f :=
  nearHomeomorphism_of_definingSequence hf hsurj
    (definingSequenceData_of_nested hf (isClosed_chartStage₀ e he) (chartStage₀_succ_subset e) hfib hsub hsing)
    (shrinksInside_chartStage₀ e he)

end Poincare4D.BingShrinking.Whitehead
