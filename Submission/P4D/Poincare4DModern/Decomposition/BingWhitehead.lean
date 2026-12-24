import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Decomposition.USC
import Submission.P4D.Poincare4DModern.Decomposition.BingShrinking
import Submission.P4D.Poincare4DModern.Decomposition.Starlike
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.Arg

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

open scoped Topology BigOperators

namespace Poincare4DModern.Decomposition

/-!
# Shrinking of Mixed Ramified Bing–Whitehead Decompositions

This module formalizes Chapters 5 and 8 (and Theorem 26.1 / Scholium 26.2) of
Behrens–Kalmár–Kim–Powell–Ray (2021), *The Disc Embedding Theorem* (BKKPR):

* **Part 1**: Abstract nested defining sequences (`DefiningSequence`), upper semicontinuity
  (`DefiningSequence.isUSC`), BKKPR **Lemma 8.8** (`definingSequence_shrinks_of_stage_shrink`),
  and BKKPR **Scholium 8.13** (`definingSequence_scholium_limit`).
* **Part 2**: Arithmetic of disc replicating functions for mixed Bing–Whitehead sequences
  (`bingStep`, `whiteheadStep`, `bwIter_hits_zero_of_not_summable`,
  `bwSchedule_hits_zero_of_not_summable`).
* **Part 3**: Concrete solid torus `SolidTorus = D² × S¹`, degree-1 circle homeomorphism lifts,
  damped angular twists, radial squeezes, explicit 3D Bing double (`bingL`, `bingR`), explicit 3D
  Whitehead double (`whiteheadEmb`), ramified parallel copies (`parallelCopy`), meridional
  `k`-interlacings (`HasInterlacing`), Bing's rotation trick (`bing_rotation_trick`), Whitehead
  interlacing bound (`whitehead_interlacing_bound`), and the concrete sufficiency theorems:
  **Theorem 8.4**, **Theorem 8.1 (= Theorem 26.1)**, **Scholium 8.13 (= Scholium 26.2)**, and
  **Theorem 5.4** (Bing decomposition shrinks).
-/

/-! ## Part 1: Abstract Nested Defining Sequences, Lemma 8.8, and Scholium 8.13 -/

/-- A defining sequence on a compact metric space `X`: a sequence of finite collections of
nonempty, compact, pairwise disjoint subsets of `X` such that every component at stage `n + 1` is
contained in a component at stage `n`. -/
structure DefiningSequence (X : Type*) [MetricSpace X] [CompactSpace X] where
  stage : ℕ → Finset (Set X)
  nonempty : ∀ n, ∀ T ∈ stage n, T.Nonempty
  compact : ∀ n, ∀ T ∈ stage n, IsCompact T
  pairwiseDisjoint : ∀ n, (stage n : Set (Set X)).PairwiseDisjoint id
  nested : ∀ n, ∀ T ∈ stage (n + 1), ∃ T' ∈ stage n, T ⊆ T'

namespace DefiningSequence

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- The union of all components at stage `n`. -/
def stageUnion (DS : DefiningSequence X) (n : ℕ) : Set X :=
  ⋃ T ∈ DS.stage n, T

lemma mem_stageUnion_iff (DS : DefiningSequence X) {n : ℕ} {x : X} :
    x ∈ DS.stageUnion n ↔ ∃ T ∈ DS.stage n, x ∈ T := by
  simp [stageUnion]

lemma subset_stageUnion (DS : DefiningSequence X) {n : ℕ} {T : Set X} (hT : T ∈ DS.stage n) :
    T ⊆ DS.stageUnion n := fun _ hx => (DS.mem_stageUnion_iff).mpr ⟨T, hT, hx⟩

lemma stageUnion_antitone_step (DS : DefiningSequence X) (n : ℕ) :
    DS.stageUnion (n + 1) ⊆ DS.stageUnion n := by
  intro x hx
  rcases (DS.mem_stageUnion_iff).mp hx with ⟨T, hT, hxT⟩
  obtain ⟨T', hT', hTT'⟩ := DS.nested n T hT
  exact (DS.mem_stageUnion_iff).mpr ⟨T', hT', hTT' hxT⟩

lemma stageUnion_antitone (DS : DefiningSequence X) : Antitone DS.stageUnion :=
  antitone_nat_of_succ_le DS.stageUnion_antitone_step

lemma stageUnion_isCompact (DS : DefiningSequence X) (n : ℕ) :
    IsCompact (DS.stageUnion n) :=
  (DS.stage n).isCompact_biUnion fun T hT => DS.compact n T hT

lemma stageUnion_isClosed (DS : DefiningSequence X) (n : ℕ) :
    IsClosed (DS.stageUnion n) :=
  (DS.stageUnion_isCompact n).isClosed

lemma eq_of_mem_stage_of_mem (DS : DefiningSequence X) {n : ℕ} {T₁ T₂ : Set X}
    (hT₁ : T₁ ∈ DS.stage n) (hT₂ : T₂ ∈ DS.stage n) {x : X} (hx₁ : x ∈ T₁) (hx₂ : x ∈ T₂) :
    T₁ = T₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (DS.pairwiseDisjoint n hT₁ hT₂ hne) hx₁ hx₂

lemma exists_ancestor (DS : DefiningSequence X) {m n : ℕ} (hmn : m ≤ n) {T : Set X}
    (hT : T ∈ DS.stage n) :
    ∃ T' ∈ DS.stage m, T ⊆ T' := by
  induction n, hmn using Nat.le_induction generalizing T with
  | base => exact ⟨T, hT, Set.Subset.rfl⟩
  | succ k hmk ih =>
    obtain ⟨T₁, hT₁, hsub₁⟩ := DS.nested k T hT
    obtain ⟨T', hT', hsub'⟩ := ih hT₁
    exact ⟨T', hT', hsub₁.trans hsub'⟩

/-- A nested chain of components across all stages of a defining sequence. -/
structure Chain (DS : DefiningSequence X) where
  comp : ℕ → Set X
  mem_stage : ∀ n, comp n ∈ DS.stage n
  antitone_step : ∀ n, comp (n + 1) ⊆ comp n

namespace Chain

lemma antitone {DS : DefiningSequence X} (c : DS.Chain) : Antitone c.comp :=
  antitone_nat_of_succ_le c.antitone_step

/-- The compact nonempty intersection of a nested chain of components. -/
def inter {DS : DefiningSequence X} (c : DS.Chain) : Set X :=
  ⋂ n : ℕ, c.comp n

lemma inter_subset {DS : DefiningSequence X} (c : DS.Chain) (n : ℕ) :
    c.inter ⊆ c.comp n :=
  Set.iInter_subset c.comp n

lemma inter_nonempty {DS : DefiningSequence X} (c : DS.Chain) :
    c.inter.Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed c.comp
    c.antitone_step
    (fun n => DS.nonempty n (c.comp n) (c.mem_stage n))
    (DS.compact 0 (c.comp 0) (c.mem_stage 0))
    (fun n => (DS.compact n (c.comp n) (c.mem_stage n)).isClosed)

lemma inter_isClosed {DS : DefiningSequence X} (c : DS.Chain) :
    IsClosed c.inter :=
  isClosed_iInter fun n => (DS.compact n (c.comp n) (c.mem_stage n)).isClosed

lemma inter_isCompact {DS : DefiningSequence X} (c : DS.Chain) :
    IsCompact c.inter :=
  c.inter_isClosed.isCompact

lemma eq_of_mem_inter {DS : DefiningSequence X} {c₁ c₂ : DS.Chain} {x : X}
    (hx₁ : x ∈ c₁.inter) (hx₂ : x ∈ c₂.inter) :
    c₁ = c₂ := by
  cases c₁ with | mk comp₁ hm₁ ha₁ =>
  cases c₂ with | mk comp₂ hm₂ ha₂ =>
  have hfun : comp₁ = comp₂ := by
    funext n
    exact DS.eq_of_mem_stage_of_mem (hm₁ n) (hm₂ n)
      (Set.mem_iInter.mp hx₁ n) (Set.mem_iInter.mp hx₂ n)
  subst hfun
  rfl

lemma comp_eq_of_mem {DS : DefiningSequence X} (c : DS.Chain) {n : ℕ} {T : Set X}
    (hT : T ∈ DS.stage n) {x : X} (hx : x ∈ c.inter) (hxT : x ∈ T) :
    c.comp n = T :=
  DS.eq_of_mem_stage_of_mem (c.mem_stage n) hT (Set.mem_iInter.mp hx n) hxT

end Chain

lemma mem_iInter_stageUnion_iff (DS : DefiningSequence X) {x : X} :
    x ∈ ⋂ n : ℕ, DS.stageUnion n ↔ ∃ c : DS.Chain, x ∈ c.inter := by
  constructor
  · intro hx
    have hstep : ∀ n, ∃ T ∈ DS.stage n, x ∈ T := fun n =>
      (DS.mem_stageUnion_iff).mp (Set.mem_iInter.mp hx n)
    choose comp hmem hxcomp using hstep
    refine ⟨⟨comp, hmem, fun n => ?_⟩, Set.mem_iInter.mpr hxcomp⟩
    obtain ⟨T', hT', hsub⟩ := DS.nested n (comp (n + 1)) (hmem (n + 1))
    have hEq : T' = comp n :=
      DS.eq_of_mem_stage_of_mem hT' (hmem n) (hsub (hxcomp (n + 1))) (hxcomp n)
    rwa [hEq] at hsub
  · rintro ⟨c, hxc⟩
    refine Set.mem_iInter.mpr fun n => ?_
    exact (DS.mem_stageUnion_iff).mpr ⟨c.comp n, c.mem_stage n, Set.mem_iInter.mp hxc n⟩

/-- The decomposition associated with a defining sequence: its elements are the chain
intersections `⋂ n, c.comp n`. -/
def decomp (DS : DefiningSequence X) : Decomposition X where
  elements := {Δ | ∃ c : DS.Chain, Δ = c.inter}
  pairwiseDisjoint := by
    rintro Δ₁ ⟨c₁, rfl⟩ Δ₂ ⟨c₂, rfl⟩ hne
    change Disjoint c₁.inter c₂.inter
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hc : c₁ = c₂ := Chain.eq_of_mem_inter hx₁ hx₂
    exact hne (by rw [hc])

lemma rel_iff (DS : DefiningSequence X) {x y : X} :
    DS.decomp.rel x y ↔ x = y ∨ ∀ n : ℕ, ∃ T ∈ DS.stage n, x ∈ T ∧ y ∈ T := by
  constructor
  · rintro (rfl | ⟨Δ, ⟨c, rfl⟩, hx, hy⟩)
    · exact Or.inl rfl
    · right
      intro n
      exact ⟨c.comp n, c.mem_stage n, Set.mem_iInter.mp hx n, Set.mem_iInter.mp hy n⟩
  · rintro (rfl | h)
    · exact Or.inl rfl
    · have hx_inter : x ∈ ⋂ n : ℕ, DS.stageUnion n := by
        refine Set.mem_iInter.mpr fun n => ?_
        rcases h n with ⟨T, hT, hxT, -⟩
        exact (DS.mem_stageUnion_iff).mpr ⟨T, hT, hxT⟩
      obtain ⟨c, hxc⟩ := (DS.mem_iInter_stageUnion_iff).mp hx_inter
      have hyc : y ∈ c.inter := by
        refine Set.mem_iInter.mpr fun n => ?_
        rcases h n with ⟨T, hT, hxT, hyT⟩
        have hEq : c.comp n = T := c.comp_eq_of_mem hT hxc hxT
        rwa [hEq]
      exact Or.inr ⟨c.inter, ⟨c, rfl⟩, hxc, hyc⟩

/-- Every decomposition defined by a defining sequence of compact sets is upper semicontinuous. -/
theorem isUSC (DS : DefiningSequence X) : DS.decomp.IsUSC := by
  refine ⟨?_, ?_⟩
  · rintro Δ ⟨c, rfl⟩
    exact ⟨c.inter_isClosed, c.inter_isCompact⟩
  · intro U hU
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    have hfib : DS.decomp.proj ⁻¹' {DS.decomp.proj x} ⊆ U :=
      (DS.decomp.mem_saturatedInterior_iff).mp hx
    by_cases hx_all : x ∈ ⋂ n : ℕ, DS.stageUnion n
    · obtain ⟨c, hxc⟩ := (DS.mem_iInter_stageUnion_iff).mp hx_all
      have hsubU : c.inter ⊆ U := by
        rwa [DS.decomp.preimage_proj_singleton_of_mem ⟨c, rfl⟩ hxc] at hfib
      have hexN : ∃ n : ℕ, c.comp n ⊆ U := by
        by_contra hall
        push Not at hall
        let K : ℕ → Set X := fun n => c.comp n \ U
        have hKne : ∀ n, (K n).Nonempty := fun n => Set.sdiff_nonempty.mpr (hall n)
        have hKanti : ∀ n, K (n + 1) ⊆ K n := fun n =>
          Set.sdiff_subset_sdiff_left (c.antitone_step n)
        have hKclosed : ∀ n, IsClosed (K n) := fun n =>
          (DS.compact n (c.comp n) (c.mem_stage n)).isClosed.sdiff hU
        have hK0 : IsCompact (K 0) :=
          (DS.compact 0 (c.comp 0) (c.mem_stage 0)).diff hU
        obtain ⟨z, hz⟩ :=
          IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hKanti hKne hK0 hKclosed
        have hz_inter : z ∈ c.inter :=
          Set.mem_iInter.mpr fun n => (Set.mem_iInter.mp hz n).1
        have hz_notU : z ∉ U := (Set.mem_iInter.mp hz 0).2
        exact hz_notU (hsubU hz_inter)
      obtain ⟨n, hnU⟩ := hexN
      let others : Set X := ⋃ T ∈ (DS.stage n).erase (c.comp n), T
      have hothers_closed : IsClosed others :=
        ((DS.stage n).erase (c.comp n)).finite_toSet.isClosed_biUnion fun T hT =>
          (DS.compact n T (Finset.mem_of_mem_erase hT)).isClosed
      refine ⟨U ∩ othersᶜ, ?_, hU.inter hothers_closed.isOpen_compl, ?_⟩
      · intro y ⟨hyU, hyNot⟩
        rw [DS.decomp.mem_saturatedInterior_iff]
        by_cases hy_all : y ∈ ⋂ k : ℕ, DS.stageUnion k
        · obtain ⟨c', hyc'⟩ := (DS.mem_iInter_stageUnion_iff).mp hy_all
          rw [DS.decomp.preimage_proj_singleton_of_mem ⟨c', rfl⟩ hyc']
          have hEq : c'.comp n = c.comp n := by
            by_contra hne
            have hmem : c'.comp n ∈ (DS.stage n).erase (c.comp n) :=
              Finset.mem_erase.mpr ⟨hne, c'.mem_stage n⟩
            exact hyNot (Set.mem_biUnion hmem (Set.mem_iInter.mp hyc' n))
          exact (c'.inter_subset n).trans (hEq ▸ hnU)
        · have hy_none : ∀ Δ ∈ DS.decomp.elements, y ∉ Δ := by
            rintro Δ ⟨c', rfl⟩ hyc'
            exact hy_all ((DS.mem_iInter_stageUnion_iff).mpr ⟨c', hyc'⟩)
          rw [DS.decomp.preimage_proj_singleton_of_not_mem hy_none]
          exact Set.singleton_subset_iff.mpr hyU
      · refine ⟨hnU (Set.mem_iInter.mp hxc n), ?_⟩
        intro hxO
        rcases Set.mem_iUnion₂.mp hxO with ⟨T, hT, hxT⟩
        have hEq : c.comp n = T := c.comp_eq_of_mem (Finset.mem_of_mem_erase hT) hxc hxT
        exact (Finset.mem_erase.mp hT).1 hEq.symm
    · have hexN : ∃ n : ℕ, x ∉ DS.stageUnion n := by
        simpa [Set.mem_iInter] using hx_all
      obtain ⟨n, hxn⟩ := hexN
      have hxU : x ∈ U := DS.decomp.saturatedInterior_subset U hx
      refine ⟨U ∩ (DS.stageUnion n)ᶜ, ?_, hU.inter (DS.stageUnion_isClosed n).isOpen_compl, ⟨hxU, hxn⟩⟩
      intro y ⟨hyU, hyn⟩
      rw [DS.decomp.mem_saturatedInterior_iff]
      have hy_none : ∀ Δ ∈ DS.decomp.elements, y ∉ Δ := by
        rintro Δ ⟨c', rfl⟩ hyc'
        exact hyn ((DS.mem_stageUnion_iff).mpr ⟨c'.comp n, c'.mem_stage n, Set.mem_iInter.mp hyc' n⟩)
      rw [DS.decomp.preimage_proj_singleton_of_not_mem hy_none]
      exact Set.singleton_subset_iff.mpr hyU

/-- Claim in BKKPR Lemma 8.8: for any compatible metric on `X / D` and any `ε > 0`, there is a
stage `N` such that every stage-`N` component has quotient image of diameter `< ε`. -/
theorem exists_stage_diam_proj_lt (DS : DefiningSequence X)
    (mQ : MetricSpace DS.decomp.QuotSpace)
    (hmQ : mQ.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace DS.decomp.QuotSpace))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ T ∈ DS.stage N,
      @Metric.diam DS.decomp.QuotSpace mQ.toPseudoMetricSpace (DS.decomp.proj '' T) < ε := by
  let _ : MetricSpace DS.decomp.QuotSpace := mQ.replaceTopology hmQ.symm
  change ∃ N : ℕ, ∀ T ∈ DS.stage N, Metric.diam (DS.decomp.proj '' T) < ε
  by_contra hall
  push Not at hall
  let K : ℕ → Set (X × X) := fun n =>
    (⋃ T ∈ DS.stage n, T ×ˢ T) ∩ {p : X × X | ε ≤ dist (DS.decomp.proj p.1) (DS.decomp.proj p.2)}
  have hK_anti : ∀ n, K (n + 1) ⊆ K n := by
    intro n p hp
    refine ⟨?_, hp.2⟩
    rcases Set.mem_iUnion₂.mp hp.1 with ⟨T, hT, hpT⟩
    obtain ⟨T', hT', hsub⟩ := DS.nested n T hT
    exact Set.mem_iUnion₂.mpr ⟨T', hT', hsub hpT.1, hsub hpT.2⟩
  have hK_closed : ∀ n, IsClosed (K n) := by
    intro n
    have h1 : IsClosed (⋃ T ∈ DS.stage n, T ×ˢ T) :=
      (DS.stage n).finite_toSet.isClosed_biUnion fun T hT =>
        (DS.compact n T hT).isClosed.prod (DS.compact n T hT).isClosed
    have hcont : Continuous (fun p : X × X => dist (DS.decomp.proj p.1) (DS.decomp.proj p.2)) :=
      (DS.decomp.proj_continuous.comp continuous_fst).dist
        (DS.decomp.proj_continuous.comp continuous_snd)
    exact h1.inter (isClosed_Ici.preimage hcont)
  have hK_ne : ∀ n, (K n).Nonempty := by
    intro n
    obtain ⟨T, hT, hdiam⟩ := hall n
    have hTne : T.Nonempty := DS.nonempty n T hT
    have hTc : IsCompact T := DS.compact n T hT
    have hcont : Continuous (fun p : X × X => dist (DS.decomp.proj p.1) (DS.decomp.proj p.2)) :=
      (DS.decomp.proj_continuous.comp continuous_fst).dist
        (DS.decomp.proj_continuous.comp continuous_snd)
    obtain ⟨p, hpT, hmax⟩ := (hTc.prod hTc).exists_isMaxOn (hTne.prod hTne) hcont.continuousOn
    have hle : Metric.diam (DS.decomp.proj '' T) ≤ dist (DS.decomp.proj p.1) (DS.decomp.proj p.2) := by
      refine Metric.diam_le_of_forall_dist_le dist_nonneg ?_
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact hmax (show (a, b) ∈ T ×ˢ T from ⟨ha, hb⟩)
    exact ⟨p, Set.mem_iUnion₂.mpr ⟨T, hT, hpT⟩, le_trans hdiam hle⟩
  obtain ⟨p, hp⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hK_anti hK_ne
      (hK_closed 0).isCompact hK_closed
  have hrel : DS.decomp.rel p.1 p.2 := by
    rw [DS.rel_iff]
    right
    intro n
    rcases Set.mem_iUnion₂.mp (Set.mem_iInter.mp hp n).1 with ⟨T, hT, hpT⟩
    exact ⟨T, hT, hpT.1, hpT.2⟩
  have hproj : DS.decomp.proj p.1 = DS.decomp.proj p.2 := (DS.decomp.proj_eq_iff).mpr hrel
  have hge : ε ≤ dist (DS.decomp.proj p.1) (DS.decomp.proj p.2) := (Set.mem_iInter.mp hp 0).2
  rw [hproj, dist_self] at hge
  linarith

end DefiningSequence

/-! ### Collection-Preserving Homeomorphisms and Isotopies -/

/-- A self-homeomorphism `h : X ≃ₜ X` is supported in a finite collection `C` of subsets of `X`
(and preserves each member of `C`) if it fixes every point outside `⋃ T ∈ C, T` and maps each
`T ∈ C` into itself. -/
def PreservesCollection {X : Type*} [TopologicalSpace X] (C : Finset (Set X)) (h : X ≃ₜ X) : Prop :=
  (∀ x, (∀ T ∈ C, x ∉ T) → h x = x) ∧ (∀ T ∈ C, ∀ x ∈ T, h x ∈ T)

namespace PreservesCollection

variable {X : Type*} [TopologicalSpace X]

lemma refl (C : Finset (Set X)) : PreservesCollection C (Homeomorph.refl X) :=
  ⟨fun _ _ => rfl, fun _ _ _ hx => hx⟩

lemma trans {C : Finset (Set X)} {h₁ h₂ : X ≃ₜ X}
    (h1 : PreservesCollection C h₁) (h2 : PreservesCollection C h₂) :
    PreservesCollection C (h₁.trans h₂) := by
  refine ⟨fun x hx => ?_, fun T hT x hx => ?_⟩
  · change h₂ (h₁ x) = x
    rw [h1.1 x hx, h2.1 x hx]
  · change h₂ (h₁ x) ∈ T
    exact h2.2 T hT (h₁ x) (h1.2 T hT x hx)

lemma symm {C : Finset (Set X)} (hdisj : (C : Set (Set X)).PairwiseDisjoint id)
    {h : X ≃ₜ X} (hp : PreservesCollection C h) :
    PreservesCollection C h.symm := by
  refine ⟨fun x hx => ?_, fun T hT x hx => ?_⟩
  · exact (h.symm_apply_eq).mpr (hp.1 x hx).symm
  · by_cases hall : ∀ T' ∈ C, h.symm x ∉ T'
    · have hfix : h (h.symm x) = h.symm x := hp.1 (h.symm x) hall
      rw [h.apply_symm_apply] at hfix
      exact (hall T hT (hfix ▸ hx)).elim
    · push Not at hall
      rcases hall with ⟨T', hT', hmem⟩
      have hmem' : x ∈ T' := by
        simpa [h.apply_symm_apply] using hp.2 T' hT' (h.symm x) hmem
      have hEq : T' = T := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hT' hT hne) hmem' hx
      rwa [← hEq]

lemma image_eq {C : Finset (Set X)} (hdisj : (C : Set (Set X)).PairwiseDisjoint id)
    {h : X ≃ₜ X} (hp : PreservesCollection C h) {T : Set X} (hT : T ∈ C) :
    h '' T = T := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hp.2 T hT x hx
  · intro hy
    exact ⟨h.symm y, (hp.symm hdisj).2 T hT y hy, h.apply_symm_apply y⟩

lemma conj {C : Finset (Set X)} {h : X ≃ₜ X}
    (hp : PreservesCollection C h) (g : X ≃ₜ X) :
    PreservesCollection (C.image (fun T => g '' T)) (g.symm.trans (h.trans g)) := by
  refine ⟨fun x hx => ?_, fun T hT x hx => ?_⟩
  · change g (h (g.symm x)) = x
    have hgx : ∀ T ∈ C, g.symm x ∉ T := by
      intro T hT hmem
      exact hx (g '' T) (Finset.mem_image_of_mem _ hT) ⟨g.symm x, hmem, g.apply_symm_apply x⟩
    rw [hp.1 (g.symm x) hgx, g.apply_symm_apply]
  · rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
    rcases hx with ⟨y, hyS, rfl⟩
    change g (h (g.symm (g y))) ∈ g '' S
    rw [g.symm_apply_apply]
    exact ⟨h y, hp.2 S hS y hyS, rfl⟩

lemma mono_stage {X : Type*} [MetricSpace X] [CompactSpace X] (DS : DefiningSequence X)
    {m n : ℕ} (hmn : m ≤ n) (g : X ≃ₜ X) {h : X ≃ₜ X}
    (hp : PreservesCollection ((DS.stage n).image (fun T => g '' T)) h) :
    PreservesCollection ((DS.stage m).image (fun T => g '' T)) h := by
  refine ⟨fun x hx => ?_, fun U hU x hx => ?_⟩
  · apply hp.1
    intro V hV hxV
    rcases Finset.mem_image.mp hV with ⟨T, hT, rfl⟩
    obtain ⟨T', hT', hsub⟩ := DS.exists_ancestor hmn hT
    exact hx (g '' T') (Finset.mem_image_of_mem _ hT') (Set.image_mono hsub hxV)
  · rcases Finset.mem_image.mp hU with ⟨Tm, hTm, rfl⟩
    by_cases hxn : ∃ V ∈ (DS.stage n).image (fun T => g '' T), x ∈ V
    · rcases hxn with ⟨V, hV, hxV⟩
      rcases Finset.mem_image.mp hV with ⟨Tn, hTn, rfl⟩
      obtain ⟨Tm', hTm', hsub⟩ := DS.exists_ancestor hmn hTn
      rcases hx with ⟨a, ha, rfl⟩
      rcases hxV with ⟨b, hb, hba⟩
      have hab : b = a := g.injective hba
      subst hab
      have hEq : Tm' = Tm := DS.eq_of_mem_stage_of_mem hTm' hTm (hsub hb) ha
      subst hEq
      have hmem : h (g b) ∈ g '' Tn :=
        hp.2 (g '' Tn) (Finset.mem_image_of_mem _ hTn) (g b) ⟨b, hb, rfl⟩
      exact Set.image_mono hsub hmem
    · push Not at hxn
      rw [hp.1 x hxn]
      exact hx

end PreservesCollection

/-- `h : X ≃ₜ X` is ambiently isotopic to `id` via an isotopy supported in the collection `C`
(preserving every member of `C` and fixing all points outside `⋃ T ∈ C, T` at all times). -/
def IsotopicToIdPreserving {X : Type*} [TopologicalSpace X]
    (C : Finset (Set X)) (h : X ≃ₜ X) : Prop :=
  ∃ H : Set.Icc (0 : ℝ) 1 → X ≃ₜ X,
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × X => H p.1 p.2) ∧
    H 0 = Homeomorph.refl X ∧
    H 1 = h ∧
    ∀ t, PreservesCollection C (H t)

namespace IsotopicToIdPreserving

variable {X : Type*} [TopologicalSpace X]

lemma refl (C : Finset (Set X)) : IsotopicToIdPreserving C (Homeomorph.refl X) :=
  ⟨fun _ => Homeomorph.refl X, continuous_snd, rfl, rfl, fun _ => PreservesCollection.refl C⟩

lemma preserves {C : Finset (Set X)} {h : X ≃ₜ X} (hi : IsotopicToIdPreserving C h) :
    PreservesCollection C h := by
  rcases hi with ⟨H, -, -, h1, hp⟩
  simpa [h1] using hp 1

lemma trans {C : Finset (Set X)} {h₁ h₂ : X ≃ₜ X}
    (hi₁ : IsotopicToIdPreserving C h₁) (hi₂ : IsotopicToIdPreserving C h₂) :
    IsotopicToIdPreserving C (h₁.trans h₂) := by
  rcases hi₁ with ⟨H₁, hc₁, h0₁, h1₁, hp₁⟩
  rcases hi₂ with ⟨H₂, hc₂, h0₂, h1₂, hp₂⟩
  refine ⟨fun t => (H₁ t).trans (H₂ t), ?_, ?_, ?_, fun t => (hp₁ t).trans (hp₂ t)⟩
  · exact hc₂.comp (continuous_fst.prodMk hc₁)
  · ext x; simp [h0₁, h0₂]
  · ext x; simp [h1₁, h1₂]

lemma conj {C : Finset (Set X)} {h : X ≃ₜ X} (hi : IsotopicToIdPreserving C h) (g : X ≃ₜ X) :
    IsotopicToIdPreserving (C.image (fun T => g '' T)) (g.symm.trans (h.trans g)) := by
  rcases hi with ⟨H, hc, h0, h1, hp⟩
  refine ⟨fun t => g.symm.trans ((H t).trans g), ?_, ?_, ?_, fun t => (hp t).conj g⟩
  · have hstep : Continuous (fun p : Set.Icc (0 : ℝ) 1 × X => H p.1 (g.symm p.2)) :=
      hc.comp (continuous_fst.prodMk (g.symm.continuous.comp continuous_snd))
    exact g.continuous.comp hstep
  · ext x; simp [h0]
  · ext x; simp [h1]

lemma mono_stage {X : Type*} [MetricSpace X] [CompactSpace X] (DS : DefiningSequence X)
    {m n : ℕ} (hmn : m ≤ n) (g : X ≃ₜ X) {h : X ≃ₜ X}
    (hi : IsotopicToIdPreserving ((DS.stage n).image (fun T => g '' T)) h) :
    IsotopicToIdPreserving ((DS.stage m).image (fun T => g '' T)) h := by
  rcases hi with ⟨H, hc, h0, h1, hp⟩
  exact ⟨H, hc, h0, h1, fun t => (hp t).mono_stage DS hmn g⟩

lemma subset {C₁ C₂ : Finset (Set X)} (hsub : C₁ ⊆ C₂)
    (hdisj : (C₂ : Set (Set X)).PairwiseDisjoint id) {h : X ≃ₜ X}
    (hi : IsotopicToIdPreserving C₁ h) :
    IsotopicToIdPreserving C₂ h := by
  rcases hi with ⟨H, hc, h0, h1, hp⟩
  refine ⟨H, hc, h0, h1, fun t => ⟨fun x hx => ?_, fun T hT x hx => ?_⟩⟩
  · exact (hp t).1 x fun S hS => hx S (hsub hS)
  · by_cases hTC₁ : T ∈ C₁
    · exact (hp t).2 T hTC₁ x hx
    · have hxC₁ : ∀ S ∈ C₁, x ∉ S := by
        intro S hS hxS
        have hne : S ≠ T := fun hEq => hTC₁ (hEq ▸ hS)
        exact Set.disjoint_left.mp (hdisj (hsub hS) hT hne) hxS hx
      rw [(hp t).1 x hxC₁]
      exact hx

end IsotopicToIdPreserving

/-- Partial composition of a finite sequence `h : Fin p → X ≃ₜ X`:
`partialComp h 0 = id`, `partialComp h (j + 1) = (partialComp h j).trans (h j) = h j ∘ ⋯ ∘ h 0`. -/
def partialComp {X : Type*} [TopologicalSpace X] {p : ℕ} (h : Fin p → X ≃ₜ X) :
    (j : ℕ) → j ≤ p → X ≃ₜ X
  | 0, _ => Homeomorph.refl X
  | j + 1, hj => (partialComp h j (Nat.le_of_succ_le hj)).trans (h ⟨j, hj⟩)

/-- Partial composition of an infinite sequence `h : ℕ → X ≃ₜ X`:
`seqComp h 0 = id`, `seqComp h (n + 1) = (seqComp h n).trans (h n) = h n ∘ ⋯ ∘ h 0`. -/
def seqComp {X : Type*} [TopologicalSpace X] (h : ℕ → X ≃ₜ X) : ℕ → X ≃ₜ X
  | 0 => Homeomorph.refl X
  | n + 1 => (seqComp h n).trans (h n)

namespace DefiningSequence

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- A self-homeomorphism `h : X ≃ₜ X` preserves stage `m` of `DS` if it fixes `(DS.stageUnion m)ᶜ`
and maps each `T ∈ DS.stage m` into itself. -/
abbrev PreservesStage (DS : DefiningSequence X) (m : ℕ) (h : X ≃ₜ X) : Prop :=
  PreservesCollection (DS.stage m) h

/-- **BKKPR Lemma 8.8**: If for every stage `m` and every `ε > 0`, there exist `p` and a
self-homeomorphism `h` preserving stage `m` that shrinks every stage-`(m + p)` component to
diameter `< ε`, then for any starting stage `m₀` and any compatible metric on `X / D`, the
quotient map `D.proj` is approximable by homeomorphisms rel `(DS.stageUnion m₀)ᶜ`. -/
theorem definingSequence_shrinks_of_stage_shrink (DS : DefiningSequence X)
    (hstage : ∀ (m : ℕ) (ε : ℝ), 0 < ε →
      ∃ (p : ℕ) (h : X ≃ₜ X),
        DS.PreservesStage m h ∧
        ∀ T ∈ DS.stage (m + p), Metric.diam (h '' T) < ε)
    (m₀ : ℕ)
    (mQ : MetricSpace DS.decomp.QuotSpace)
    (hmQ : mQ.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace DS.decomp.QuotSpace)) :
    @ApproximableByHomeomorphsRel X DS.decomp.QuotSpace _ (mQ.replaceTopology hmQ.symm)
      ⟨DS.decomp.proj, DS.decomp.proj_continuous⟩ (DS.stageUnion m₀)ᶜ := by
  rw [bing_shrinking_decomposition DS.decomp DS.isUSC mQ hmQ (DS.stageUnion m₀)ᶜ]
  let _ : MetricSpace DS.decomp.QuotSpace := mQ.replaceTopology hmQ.symm
  intro ε hε
  obtain ⟨N, hN⟩ := DS.exists_stage_diam_proj_lt mQ hmQ hε
  let m : ℕ := max N m₀
  have hNm : N ≤ m := le_max_left N m₀
  have hm₀m : m₀ ≤ m := le_max_right N m₀
  obtain ⟨p, h, hpres, hdiam⟩ := hstage m ε hε
  refine ⟨h, ?_, ?_, ?_⟩
  · intro x hx
    apply hpres.1
    intro T hT hxT
    exact hx (DS.stageUnion_antitone hm₀m (DS.subset_stageUnion hT hxT))
  · intro x
    by_cases hx : x ∈ DS.stageUnion m
    · rcases (DS.mem_stageUnion_iff).mp hx with ⟨T, hT, hxT⟩
      have hhxT : h x ∈ T := hpres.2 T hT x hxT
      obtain ⟨TN, hTN, hsub⟩ := DS.exists_ancestor hNm hT
      have hbd : Bornology.IsBounded (DS.decomp.proj '' TN) :=
        ((DS.compact N TN hTN).image DS.decomp.proj_continuous).isBounded
      have hle : dist (DS.decomp.proj x) (DS.decomp.proj (h x)) ≤
          Metric.diam (DS.decomp.proj '' TN) :=
        Metric.dist_le_diam_of_mem hbd ⟨x, hsub hxT, rfl⟩ ⟨h x, hsub hhxT, rfl⟩
      exact lt_of_le_of_lt hle (hN TN hTN)
    · have hfix : h x = x := hpres.1 x fun T hT hxT => hx ((DS.mem_stageUnion_iff).mpr ⟨T, hT, hxT⟩)
      simpa [hfix] using hε
  · rintro Δ ⟨c, rfl⟩
    have hsub : h '' c.inter ⊆ h '' c.comp (m + p) := Set.image_mono (c.inter_subset (m + p))
    have hbd : Bornology.IsBounded (h '' c.comp (m + p)) :=
      ((DS.compact (m + p) (c.comp (m + p)) (c.mem_stage (m + p))).image h.continuous).isBounded
    exact lt_of_le_of_lt (Metric.diam_mono hsub hbd) (hdiam (c.comp (m + p)) (c.mem_stage (m + p)))

/-- Staged isotopic shrinking hypothesis for BKKPR Scholium 8.13: starting at any stage `m`, for any
`ε > 0`, there is a finite sequence of `p` homeomorphisms `h_0, …, h_{p-1}` where each `h_j` is
isotopic to the identity inside the repositioned `(m + j)`-th stage, such that after all `p` steps
every stage-`(m + p)` component has diameter `< ε`. -/
def StageIsotopicallyShrinkable (DS : DefiningSequence X) : Prop :=
  ∀ (m : ℕ) (ε : ℝ), 0 < ε →
    ∃ (p : ℕ) (h : Fin p → X ≃ₜ X),
      (∀ j : Fin p,
        IsotopicToIdPreserving
          ((DS.stage (m + j.val)).image (fun T => partialComp h j.val (Nat.le_of_lt j.isLt) '' T))
          (h j)) ∧
      ∀ T ∈ DS.stage (m + p), Metric.diam (partialComp h p le_rfl '' T) < ε

lemma StageIsotopicallyShrinkable.stage_shrink {DS : DefiningSequence X}
    (hS : DS.StageIsotopicallyShrinkable) :
    ∀ (m : ℕ) (ε : ℝ), 0 < ε →
      ∃ (p : ℕ) (h : X ≃ₜ X),
        DS.PreservesStage m h ∧
        ∀ T ∈ DS.stage (m + p), Metric.diam (h '' T) < ε := by
  intro m ε hε
  obtain ⟨p, hs, hisot, hdiam⟩ := hS m ε hε
  have hpres_aux : ∀ (j : ℕ) (hj : j ≤ p),
      DS.PreservesStage m (partialComp hs j hj) := by
    intro j
    induction j with
    | zero => intro _; exact PreservesCollection.refl (DS.stage m)
    | succ j ih =>
      intro hj
      have hj_le : j ≤ p := Nat.le_of_succ_le hj
      have hG := ih hj_le
      have hdisj : (DS.stage m : Set (Set X)).PairwiseDisjoint id := DS.pairwiseDisjoint m
      have himg : (DS.stage m).image (fun T => partialComp hs j hj_le '' T) = DS.stage m := by
        ext S
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨T, hT, rfl⟩
          rwa [hG.image_eq hdisj hT]
        · intro hS
          exact ⟨S, hS, hG.image_eq hdisj hS⟩
      have hstep : PreservesCollection
          ((DS.stage m).image (fun T => partialComp hs j hj_le '' T)) (hs ⟨j, hj⟩) :=
        (hisot ⟨j, hj⟩).preserves.mono_stage DS (Nat.le_add_right m j) (partialComp hs j hj_le)
      rw [himg] at hstep
      exact hG.trans hstep
  exact ⟨p, partialComp hs p le_rfl, hpres_aux p le_rfl, hdiam⟩

private structure ScholiumState (DS : DefiningSequence X) (m₀ : ℕ) (i : ℕ) where
  len : ℕ
  hs : Fin len → X ≃ₜ X
  hisot : ∀ j : Fin len,
    IsotopicToIdPreserving
      ((DS.stage (m₀ + j.val)).image (fun T => partialComp hs j.val (Nat.le_of_lt j.isLt) '' T))
      (hs j)
  hlen_ge : i ≤ len
  hsmall : 0 < i → ∀ T ∈ DS.stage (m₀ + len),
    Metric.diam (partialComp hs len le_rfl '' T) < (1 / 2 : ℝ) ^ (i - 1)

omit [CompactSpace X] in
private lemma partialComp_congr_prefix {p q : ℕ} (hpq : p ≤ q)
    (h₁ : Fin p → X ≃ₜ X) (h₂ : Fin q → X ≃ₜ X)
    (heq : ∀ j : Fin p, h₂ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hpq⟩ = h₁ j)
    (j : ℕ) (hj : j ≤ p) :
    partialComp h₂ j (le_trans hj hpq) = partialComp h₁ j hj := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [partialComp]
    rw [ih (Nat.le_of_succ_le hj), heq ⟨j, hj⟩]

omit [CompactSpace X] in
private lemma partialComp_append_conj {p q : ℕ}
    (h₁ : Fin p → X ≃ₜ X) (ψ : Fin q → X ≃ₜ X)
    (h₂ : Fin (p + q) → X ≃ₜ X)
    (hleft : ∀ j : Fin p, h₂ ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right p q)⟩ = h₁ j)
    (hright : ∀ j : Fin q,
      h₂ ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩ =
        (partialComp h₁ p le_rfl).symm.trans ((ψ j).trans (partialComp h₁ p le_rfl)))
    (r : ℕ) (hr : r ≤ q) :
    partialComp h₂ (p + r) (Nat.add_le_add_left hr p) =
      (partialComp ψ r hr).trans (partialComp h₁ p le_rfl) := by
  induction r with
  | zero =>
    have hpre := partialComp_congr_prefix (Nat.le_add_right p q) h₁ h₂ hleft p le_rfl
    ext x
    simpa [partialComp] using congrArg (fun f : X ≃ₜ X => f x) hpre
  | succ r ih =>
    have hr_le : r ≤ q := Nat.le_of_succ_le hr
    have hrec : partialComp h₂ (p + (r + 1)) (Nat.add_le_add_left hr p) =
        (partialComp h₂ (p + r) (Nat.add_le_add_left hr_le p)).trans
          (h₂ ⟨p + r, Nat.add_lt_add_left hr p⟩) := rfl
    rw [hrec, ih hr_le, hright ⟨r, hr⟩]
    ext x
    simp [partialComp]

private theorem exists_scholiumNextStep (DS : DefiningSequence X)
    (hS : DS.StageIsotopicallyShrinkable) (m₀ : ℕ) (i : ℕ)
    (st : ScholiumState DS m₀ i) :
    ∃ (st' : ScholiumState DS m₀ (i + 1)) (hlt : st.len < st'.len),
      ∀ j : Fin st.len,
        st'.hs ⟨j.val, Nat.lt_trans j.isLt hlt⟩ = st.hs j := by
  let G : X ≃ₜ X := partialComp st.hs st.len le_rfl
  let ε : ℝ := (1 / 2 : ℝ) ^ i
  have hε : 0 < ε := by positivity
  have hG_uc : UniformContinuous G := CompactSpace.uniformContinuous_of_continuous G.continuous
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp hG_uc (ε / 2) (half_pos hε)
  obtain ⟨p, ψ, hψ_isot, hψ_diam⟩ := hS (m₀ + st.len) δ hδ
  let q : ℕ := p + 1
  let ψ' : Fin q → X ≃ₜ X := fun j =>
    if hj : j.val < p then ψ ⟨j.val, hj⟩ else Homeomorph.refl X
  have hψ'_prefix : ∀ (r : ℕ) (hr : r ≤ p),
      partialComp ψ' r (le_trans hr (Nat.le_succ p)) = partialComp ψ r hr := by
    intro r hr
    exact partialComp_congr_prefix (Nat.le_succ p) ψ ψ' (fun j => by simp [ψ', j.isLt]) r hr
  have hψ'_last : partialComp ψ' q le_rfl = partialComp ψ p le_rfl := by
    change (partialComp ψ' p (Nat.le_succ p)).trans (ψ' ⟨p, Nat.lt_succ_self p⟩) =
      partialComp ψ p le_rfl
    rw [hψ'_prefix p le_rfl]
    ext x
    simp [ψ']
  have hψ'_isot : ∀ j : Fin q,
      IsotopicToIdPreserving
        ((DS.stage (m₀ + st.len + j.val)).image
          (fun T => partialComp ψ' j.val (Nat.le_of_lt j.isLt) '' T))
        (ψ' j) := by
    intro j
    by_cases hj : j.val < p
    · rw [hψ'_prefix j.val (Nat.le_of_lt hj)]
      simpa [ψ', hj] using hψ_isot ⟨j.val, hj⟩
    · simp only [ψ', hj, ↓reduceDIte]
      exact IsotopicToIdPreserving.refl _
  let hs' : Fin (st.len + q) → X ≃ₜ X := fun j =>
    if hj : j.val < st.len then st.hs ⟨j.val, hj⟩
    else G.symm.trans ((ψ' ⟨j.val - st.len, by omega⟩).trans G)
  have hleft : ∀ j : Fin st.len,
      hs' ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right st.len q)⟩ = st.hs j := by
    intro j
    simp [hs', j.isLt]
  have hright : ∀ j : Fin q,
      hs' ⟨st.len + j.val, Nat.add_lt_add_left j.isLt st.len⟩ =
        G.symm.trans ((ψ' j).trans G) := by
    intro j
    have hnot : ¬ (st.len + j.val < st.len) := by omega
    simp [hs', hnot]
  have hlt : st.len < st.len + q := by omega
  refine ⟨⟨st.len + q, hs', ?_, ?_, ?_⟩, hlt, fun j => hleft j⟩
  · intro j
    by_cases hj : j.val < st.len
    · have hpre := partialComp_congr_prefix (Nat.le_add_right st.len q) st.hs hs' hleft j.val
        (Nat.le_of_lt hj)
      rw [hpre]
      simpa [hs', hj] using st.hisot ⟨j.val, hj⟩
    · let r : ℕ := j.val - st.len
      have hr : r < q := by omega
      have hj_eq : j.val = st.len + r := by omega
      have hGcomp : partialComp hs' j.val (Nat.le_of_lt j.isLt) =
          (partialComp ψ' r (Nat.le_of_lt hr)).trans G := by
        simpa [hj_eq] using partialComp_append_conj st.hs ψ' hs' hleft hright r (Nat.le_of_lt hr)
      have hconj := (hψ'_isot ⟨r, hr⟩).conj G
      have hstage_eq : m₀ + j.val = m₀ + st.len + r := by omega
      have himg_eq :
          ((DS.stage (m₀ + st.len + r)).image
            (fun T => partialComp ψ' r (Nat.le_of_lt hr) '' T)).image (fun T => G '' T) =
          (DS.stage (m₀ + j.val)).image
            (fun T => partialComp hs' j.val (Nat.le_of_lt j.isLt) '' T) := by
        rw [hstage_eq, hGcomp, Finset.image_image]
        refine Finset.image_congr fun T _ => ?_
        ext y
        simp [Set.image_image, Homeomorph.trans_apply]
      rw [← himg_eq]
      have hhs' : hs' j = G.symm.trans ((ψ' ⟨r, hr⟩).trans G) := by
        simp [hs', hj, r]
      rw [hhs']
      exact hconj
  · have := st.hlen_ge
    omega
  · intro _ T hT
    have hGend : partialComp hs' (st.len + q) le_rfl = (partialComp ψ p le_rfl).trans G := by
      have h1 := partialComp_append_conj st.hs ψ' hs' hleft hright q le_rfl
      rw [hψ'_last] at h1
      exact h1
    rw [hGend]
    have hstage_eq : m₀ + (st.len + q) = (m₀ + st.len + p) + 1 := by omega
    rw [hstage_eq] at hT
    obtain ⟨Tp, hTp, hsub⟩ := DS.nested (m₀ + st.len + p) T hT
    have hdiamTp : Metric.diam (partialComp ψ p le_rfl '' Tp) < δ := hψ_diam Tp hTp
    have hbdTp : Bornology.IsBounded (partialComp ψ p le_rfl '' Tp) :=
      ((DS.compact _ Tp hTp).image (partialComp ψ p le_rfl).continuous).isBounded
    have hdiam_le : Metric.diam (((partialComp ψ p le_rfl).trans G) '' T) ≤ ε / 2 := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      have ha' : partialComp ψ p le_rfl a ∈ partialComp ψ p le_rfl '' Tp := ⟨a, hsub ha, rfl⟩
      have hb' : partialComp ψ p le_rfl b ∈ partialComp ψ p le_rfl '' Tp := ⟨b, hsub hb, rfl⟩
      have hdist : dist (partialComp ψ p le_rfl a) (partialComp ψ p le_rfl b) < δ :=
        lt_of_le_of_lt (Metric.dist_le_diam_of_mem hbdTp ha' hb') hdiamTp
      exact le_of_lt (hδ_uc hdist)
    exact lt_of_le_of_lt hdiam_le (half_lt_self hε)

/-- **BKKPR Scholium 8.13 (Abstract Metric Version)**: Under the staged isotopic shrinking
hypothesis, for any starting stage `m₀`, there exists a sequence of homeomorphisms
`h : ℕ → X ≃ₜ X` such that:
1. Each `h n` is isotopic to the identity inside the repositioned stage `m₀ + n`
   (i.e. preserving `seqComp h n '' T` for every `T ∈ DS.stage (m₀ + n)` and fixing its complement);
2. The partial compositions `G_n := seqComp h n` converge uniformly in `C(X, X)` to a surjective
   continuous map `G_∞ : C(X, X)`;
3. `G_∞` fixes `(DS.stageUnion m₀)ᶜ` pointwise;
4. The fibers of `G_∞` coincide **exactly** with the decomposition `DS.decomp`:
   `∀ x y, G_∞ x = G_∞ y ↔ DS.decomp.rel x y`;
5. `G_∞` induces a homeomorphism `e : DS.decomp.QuotSpace ≃ₜ X` with `e ∘ DS.decomp.proj = G_∞`,
   so every repositioned decomposition element `G_∞ '' Δ` (`Δ ∈ DS.decomp.elements`) is a singleton.
-/
theorem definingSequence_scholium_limit (DS : DefiningSequence X)
    (hS : DS.StageIsotopicallyShrinkable) (m₀ : ℕ) :
    ∃ (h : ℕ → X ≃ₜ X) (G_inf : C(X, X)) (e : DS.decomp.QuotSpace ≃ₜ X),
      (∀ n : ℕ,
        IsotopicToIdPreserving
          ((DS.stage (m₀ + n)).image (fun T => seqComp h n '' T)) (h n)) ∧
      Filter.Tendsto (fun n : ℕ => (⟨seqComp h n, (seqComp h n).continuous⟩ : C(X, X)))
        Filter.atTop (nhds G_inf) ∧
      Function.Surjective G_inf ∧
      (∀ x ∈ (DS.stageUnion m₀)ᶜ, G_inf x = x) ∧
      (∀ x y : X, G_inf x = G_inf y ↔ DS.decomp.rel x y) ∧
      (∀ x : X, e (DS.decomp.proj x) = G_inf x) := by
  let st0 : ScholiumState DS m₀ 0 :=
    ⟨0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, le_rfl, fun h => (Nat.lt_irrefl 0 h).elim⟩
  let build : ∀ i : ℕ, ScholiumState DS m₀ i :=
    Nat.rec st0 fun i st => Classical.choose (exists_scholiumNextStep DS hS m₀ i st)
  have hstep_spec : ∀ i : ℕ,
      ∃ hlt : (build i).len < (build (i + 1)).len,
        ∀ j : Fin (build i).len,
          (build (i + 1)).hs ⟨j.val, Nat.lt_trans j.isLt hlt⟩ = (build i).hs j := fun i =>
    Classical.choose_spec (exists_scholiumNextStep DS hS m₀ i (build i))
  have hstep_lt : ∀ i : ℕ, (build i).len < (build (i + 1)).len := fun i =>
    (hstep_spec i).1
  have hstep_eq : ∀ i : ℕ, ∀ j : Fin (build i).len,
      (build (i + 1)).hs ⟨j.val, Nat.lt_trans j.isLt (hstep_lt i)⟩ = (build i).hs j := fun i =>
    (hstep_spec i).2
  have hlen_mono : ∀ {a b : ℕ}, a ≤ b → (build a).len ≤ (build b).len := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact le_trans ih (Nat.le_of_lt (hstep_lt k))
  have hhs_agree : ∀ {a b : ℕ} (hab : a ≤ b) (j : Fin (build a).len),
      (build b).hs ⟨j.val, Nat.lt_of_lt_of_le j.isLt (hlen_mono hab)⟩ = (build a).hs j := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intro j; rfl
    | succ k hak ih =>
      intro j
      exact (hstep_eq k ⟨j.val, Nat.lt_of_lt_of_le j.isLt (hlen_mono hak)⟩).trans (ih j)
  let h : ℕ → X ≃ₜ X := fun n =>
    (build (n + 1)).hs ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (build (n + 1)).hlen_ge⟩
  have h_eq_build : ∀ (i n : ℕ) (hn : n < (build i).len),
      h n = (build i).hs ⟨n, hn⟩ := by
    intro i n hn
    by_cases hle : n + 1 ≤ i
    · exact (hhs_agree hle ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (build (n + 1)).hlen_ge⟩).symm
    · have hle' : i ≤ n + 1 := Nat.le_of_not_ge hle
      exact hhs_agree hle' ⟨n, hn⟩
  have hseq_eq_partial : ∀ (i n : ℕ) (hn : n ≤ (build i).len),
      seqComp h n = partialComp (build i).hs n hn := by
    intro i n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      simp only [seqComp, partialComp]
      rw [ih (Nat.le_of_succ_le hn), h_eq_build i n hn]
  have hisot_all : ∀ n : ℕ,
      IsotopicToIdPreserving
        ((DS.stage (m₀ + n)).image (fun T => seqComp h n '' T)) (h n) := by
    intro n
    have hn : n < (build (n + 1)).len :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (build (n + 1)).hlen_ge
    rw [hseq_eq_partial (n + 1) n (Nat.le_of_lt hn)]
    exact (build (n + 1)).hisot ⟨n, hn⟩
  have htail_inv : ∀ (M n : ℕ), M ≤ n →
      (∀ x ∉ DS.stageUnion (m₀ + M), seqComp h n x = seqComp h M x) ∧
      (∀ T ∈ DS.stage (m₀ + M), ∀ x ∈ T, seqComp h n x ∈ seqComp h M '' T) := by
    intro M n hMn
    have hdisj : ((DS.stage (m₀ + M)).image (fun T => seqComp h M '' T) : Set (Set X)).PairwiseDisjoint id := by
      intro U₁ hU₁ U₂ hU₂ hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hU₁) with ⟨T₁, hT₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hU₂) with ⟨T₂, hT₂, rfl⟩
      have hTne : T₁ ≠ T₂ := fun hEq => hne (by rw [hEq])
      change Disjoint (seqComp h M '' T₁) (seqComp h M '' T₂)
      exact (DS.pairwiseDisjoint (m₀ + M) hT₁ hT₂ hTne).image
        (seqComp h M).injective.injOn (Set.subset_univ _) (Set.subset_univ _)
    have haux : ∀ (n : ℕ), M ≤ n →
        (∀ x ∉ DS.stageUnion (m₀ + M), seqComp h n x = seqComp h M x) ∧
        (∀ T ∈ DS.stage (m₀ + M), seqComp h n '' T = seqComp h M '' T) := by
      intro n hMn
      induction n, hMn using Nat.le_induction with
      | base => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      | succ k hMk ih =>
        have hstep : PreservesCollection
            ((DS.stage (m₀ + M)).image (fun T => seqComp h k '' T)) (h k) :=
          (hisot_all k).preserves.mono_stage DS (Nat.add_le_add_left hMk m₀) (seqComp h k)
        have himg_eq : (DS.stage (m₀ + M)).image (fun T => seqComp h k '' T) =
            (DS.stage (m₀ + M)).image (fun T => seqComp h M '' T) :=
          Finset.image_congr fun T hT => ih.2 T hT
        rw [himg_eq] at hstep
        refine ⟨fun x hx => ?_, fun T hT => ?_⟩
        · change h k (seqComp h k x) = seqComp h M x
          rw [ih.1 x hx]
          apply hstep.1
          intro U hU hmem
          rcases Finset.mem_image.mp hU with ⟨T, hT, rfl⟩
          rcases hmem with ⟨y, hyT, hyx⟩
          have hy : y = x := (seqComp h M).injective hyx
          exact hx (DS.subset_stageUnion hT (hy ▸ hyT))
        · have hcomp : seqComp h (k + 1) '' T = h k '' (seqComp h k '' T) := by
            ext y; simp [seqComp, Set.image_image]
          rw [hcomp, ih.2 T hT]
          exact hstep.image_eq hdisj (Finset.mem_image_of_mem _ hT)
    refine ⟨(haux n hMn).1, fun T hT x hx => ?_⟩
    rw [← (haux n hMn).2 T hT]
    exact ⟨x, hx, rfl⟩
  have htail_dist : ∀ (i n : ℕ), (build (i + 1)).len ≤ n → ∀ x : X,
      dist (seqComp h n x) (seqComp h (build (i + 1)).len x) ≤ (1 / 2 : ℝ) ^ i := by
    intro i n hn x
    set M := (build (i + 1)).len
    by_cases hx : x ∈ DS.stageUnion (m₀ + M)
    · rcases (DS.mem_stageUnion_iff).mp hx with ⟨T, hT, hxT⟩
      have h1 : seqComp h n x ∈ seqComp h M '' T := (htail_inv M n hn).2 T hT x hxT
      have h2 : seqComp h M x ∈ seqComp h M '' T := ⟨x, hxT, rfl⟩
      have hbd : Bornology.IsBounded (seqComp h M '' T) :=
        ((DS.compact (m₀ + M) T hT).image (seqComp h M).continuous).isBounded
      have hdiam : Metric.diam (seqComp h M '' T) < (1 / 2 : ℝ) ^ i := by
        rw [hseq_eq_partial (i + 1) M le_rfl]
        simpa using (build (i + 1)).hsmall (Nat.succ_pos i) T hT
      exact le_trans (Metric.dist_le_diam_of_mem hbd h1 h2) (le_of_lt hdiam)
    · rw [(htail_inv M n hn).1 x hx, dist_self]
      positivity
  let F : ℕ → C(X, X) := fun n => ⟨seqComp h n, (seqComp h n).continuous⟩
  have hCauchy : CauchySeq F := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend : Filter.Tendsto (fun i : ℕ => (2 : ℝ) * (1 / 2 : ℝ) ^ i) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 : ℝ)
    obtain ⟨i, hi⟩ := Metric.tendsto_atTop.mp htend ε hε
    refine ⟨(build (i + 1)).len, fun m hm n hn => ?_⟩
    have hle : dist (F m) (F n) ≤ 2 * (1 / 2 : ℝ) ^ i := by
      rw [ContinuousMap.dist_le (by positivity)]
      intro x
      calc
        dist (seqComp h m x) (seqComp h n x)
          ≤ dist (seqComp h m x) (seqComp h (build (i + 1)).len x) +
            dist (seqComp h (build (i + 1)).len x) (seqComp h n x) := dist_triangle _ _ _
        _ ≤ (1 / 2 : ℝ) ^ i + (1 / 2 : ℝ) ^ i := by
            rw [dist_comm (seqComp h (build (i + 1)).len x)]
            exact add_le_add (htail_dist i m hm x) (htail_dist i n hn x)
        _ = 2 * (1 / 2 : ℝ) ^ i := by ring
    have hlt : 2 * (1 / 2 : ℝ) ^ i < ε := by
      have := hi i le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
      exact this
    exact lt_of_le_of_lt hle hlt
  obtain ⟨G_inf, hG_tend⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hpt_tend : ∀ x : X, Filter.Tendsto (fun n : ℕ => seqComp h n x) Filter.atTop (nhds (G_inf x)) := by
    intro x
    rw [Metric.tendsto_atTop] at hG_tend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hG_tend ε hε
    exact ⟨N, fun n hn =>
      lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := F n) (g := G_inf) x) (hN n hn)⟩
  have hG_surj : Function.Surjective G_inf := by
    intro y
    have hclosed : IsClosed (Set.range G_inf) := (isCompact_range G_inf.continuous).isClosed
    suffices hy : y ∈ closure (Set.range G_inf) by
      rwa [hclosed.closure_eq] at hy
    rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hG_tend δ hδ
    let x : X := (seqComp h N).symm y
    refine ⟨G_inf x, ⟨x, rfl⟩, ?_⟩
    have hx : F N x = y := (seqComp h N).apply_symm_apply y
    rw [← hx]
    exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := F N) (g := G_inf) x) (hN N le_rfl)
  have hG_fix : ∀ x ∈ (DS.stageUnion m₀)ᶜ, G_inf x = x := by
    intro x hx
    have hconst : ∀ n : ℕ, seqComp h n x = x := fun n => by
      simpa [seqComp] using (htail_inv 0 n (Nat.zero_le n)).1 x hx
    exact tendsto_nhds_unique (hpt_tend x) (by simp [hconst])
  have hG_fib : ∀ x y : X, G_inf x = G_inf y ↔ DS.decomp.rel x y := by
    intro x y
    constructor
    · intro hxy
      by_contra hnot
      rw [DS.rel_iff] at hnot
      push Not at hnot
      rcases hnot with ⟨hne, ⟨N, hN⟩⟩
      let i : ℕ := N
      let M : ℕ := (build (i + 1)).len
      have hNM : N ≤ m₀ + M := by
        have h1 : i + 1 ≤ M := (build (i + 1)).hlen_ge
        omega
      have hno_common : ∀ T ∈ DS.stage (m₀ + M), ¬ (x ∈ T ∧ y ∈ T) := by
        intro T hT ⟨hxT, hyT⟩
        obtain ⟨TN, hTN, hsub⟩ := DS.exists_ancestor hNM hT
        exact hN TN hTN (hsub hxT) (hsub hyT)
      by_cases hxM : x ∈ DS.stageUnion (m₀ + M)
      · rcases (DS.mem_stageUnion_iff).mp hxM with ⟨Tx, hTx, hxTx⟩
        have hGx_mem : G_inf x ∈ seqComp h M '' Tx := by
          have hclosed : IsClosed (seqComp h M '' Tx) :=
            ((DS.compact (m₀ + M) Tx hTx).image (seqComp h M).continuous).isClosed
          exact hclosed.mem_of_tendsto (hpt_tend x)
            (Filter.eventually_atTop.mpr ⟨M, fun n hn => (htail_inv M n hn).2 Tx hTx x hxTx⟩)
        by_cases hyM : y ∈ DS.stageUnion (m₀ + M)
        · rcases (DS.mem_stageUnion_iff).mp hyM with ⟨Ty, hTy, hyTy⟩
          have hGy_mem : G_inf y ∈ seqComp h M '' Ty := by
            have hclosed : IsClosed (seqComp h M '' Ty) :=
              ((DS.compact (m₀ + M) Ty hTy).image (seqComp h M).continuous).isClosed
            exact hclosed.mem_of_tendsto (hpt_tend y)
              (Filter.eventually_atTop.mpr ⟨M, fun n hn => (htail_inv M n hn).2 Ty hTy y hyTy⟩)
          have hTne : Tx ≠ Ty := fun hEq => hno_common Tx hTx ⟨hxTx, hEq ▸ hyTy⟩
          have hdisj : Disjoint (seqComp h M '' Tx) (seqComp h M '' Ty) :=
            (DS.pairwiseDisjoint (m₀ + M) hTx hTy hTne).image
              (seqComp h M).injective.injOn (Set.subset_univ _) (Set.subset_univ _)
          exact Set.disjoint_left.mp hdisj hGx_mem (hxy ▸ hGy_mem)
        · have hGy_eq : G_inf y = seqComp h M y :=
            tendsto_nhds_unique (hpt_tend y)
              (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
                ⟨M, fun n hn => ((htail_inv M n hn).1 y hyM).symm⟩))
          rcases hGx_mem with ⟨a, haTx, haEq⟩
          have hay : a = y := (seqComp h M).injective (haEq.trans (hxy.trans hGy_eq))
          exact hyM (DS.subset_stageUnion hTx (hay ▸ haTx))
      · have hGx_eq : G_inf x = seqComp h M x :=
          tendsto_nhds_unique (hpt_tend x)
            (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
              ⟨M, fun n hn => ((htail_inv M n hn).1 x hxM).symm⟩))
        by_cases hyM : y ∈ DS.stageUnion (m₀ + M)
        · rcases (DS.mem_stageUnion_iff).mp hyM with ⟨Ty, hTy, hyTy⟩
          have hGy_mem : G_inf y ∈ seqComp h M '' Ty := by
            have hclosed : IsClosed (seqComp h M '' Ty) :=
              ((DS.compact (m₀ + M) Ty hTy).image (seqComp h M).continuous).isClosed
            exact hclosed.mem_of_tendsto (hpt_tend y)
              (Filter.eventually_atTop.mpr ⟨M, fun n hn => (htail_inv M n hn).2 Ty hTy y hyTy⟩)
          rcases hGy_mem with ⟨b, hbTy, hbEq⟩
          have hbx : b = x := (seqComp h M).injective (hbEq.trans (hxy.symm.trans hGx_eq))
          exact hxM (DS.subset_stageUnion hTy (hbx ▸ hbTy))
        · have hGy_eq : G_inf y = seqComp h M y :=
            tendsto_nhds_unique (hpt_tend y)
              (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
                ⟨M, fun n hn => ((htail_inv M n hn).1 y hyM).symm⟩))
          exact hne ((seqComp h M).injective (hGx_eq.symm.trans (hxy.trans hGy_eq)))
    · intro hrel
      rcases (DS.rel_iff).mp hrel with rfl | hcommon
      · rfl
      · apply eq_of_forall_dist_le
        intro ε hε
        have htend : Filter.Tendsto (fun i : ℕ => (1 / 2 : ℝ) ^ i) Filter.atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        obtain ⟨i, hi⟩ := Metric.tendsto_atTop.mp htend ε hε
        let M : ℕ := (build (i + 1)).len
        rcases hcommon (m₀ + M) with ⟨T, hT, hxT, hyT⟩
        have hbd : Bornology.IsBounded (seqComp h M '' T) :=
          ((DS.compact (m₀ + M) T hT).image (seqComp h M).continuous).isBounded
        have hdiam : Metric.diam (seqComp h M '' T) < (1 / 2 : ℝ) ^ i := by
          rw [hseq_eq_partial (i + 1) M le_rfl]
          simpa using (build (i + 1)).hsmall (Nat.succ_pos i) T hT
        have hdist_le : ∀ n : ℕ, M ≤ n → dist (seqComp h n x) (seqComp h n y) ≤ (1 / 2 : ℝ) ^ i := by
          intro n hn
          exact le_trans (Metric.dist_le_diam_of_mem hbd
            ((htail_inv M n hn).2 T hT x hxT) ((htail_inv M n hn).2 T hT y hyT)) (le_of_lt hdiam)
        have hlim_dist : dist (G_inf x) (G_inf y) ≤ (1 / 2 : ℝ) ^ i :=
          le_of_tendsto ((hpt_tend x).dist (hpt_tend y))
            (Filter.eventually_atTop.mpr ⟨M, hdist_le⟩)
        have hi_lt : (1 / 2 : ℝ) ^ i < ε := by
          have := hi i le_rfl
          rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
          exact this
        exact le_trans hlim_dist (le_of_lt hi_lt)
  have _ : CompactSpace DS.decomp.QuotSpace := DS.decomp.compactSpace_quotSpace
  let fQ : DS.decomp.QuotSpace → X :=
    Quotient.lift G_inf fun x y hrel => (hG_fib x y).mpr hrel
  have hfQ_cont : Continuous fQ := G_inf.continuous.quotient_lift _
  have hfQ_inj : Function.Injective fQ := by
    intro q₁ q₂ hq
    obtain ⟨x₁, rfl⟩ := DS.decomp.proj_surjective q₁
    obtain ⟨x₂, rfl⟩ := DS.decomp.proj_surjective q₂
    exact (DS.decomp.proj_eq_iff).mpr ((hG_fib x₁ x₂).mp hq)
  have hfQ_surj : Function.Surjective fQ := by
    intro y
    obtain ⟨x, rfl⟩ := hG_surj y
    exact ⟨DS.decomp.proj x, rfl⟩
  let e : DS.decomp.QuotSpace ≃ₜ X :=
    hfQ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fQ ⟨hfQ_inj, hfQ_surj⟩)
  exact ⟨h, G_inf, e, hisot_all, hG_tend, hG_surj, hG_fix, hG_fib, fun _ => rfl⟩

end DefiningSequence

/-! ## Part 2: Pure Arithmetic of Mixed Bing–Whitehead Sequences -/

/-- Disc replicating step for a Bing double (`L_{2,1}`): `D_B(k) = k - 1`. -/
def bingStep (k : ℕ) : ℕ := k - 1

/-- Disc replicating step for a Whitehead double (`L_{1,1}`): `D_W(0) = 0`, `D_W(k) = 2k - 1`. -/
def whiteheadStep (k : ℕ) : ℕ := if k = 0 then 0 else 2 * k - 1

lemma bingStep_zero : bingStep 0 = 0 := rfl

lemma whiteheadStep_zero : whiteheadStep 0 = 0 := rfl

lemma bingStep_mono : Monotone bingStep := fun _ _ h => Nat.sub_le_sub_right h 1

lemma whiteheadStep_mono : Monotone whiteheadStep := by
  intro a b hab
  unfold whiteheadStep
  split_ifs <;> omega

lemma iterate_bingStep (r k : ℕ) : bingStep^[r] k = k - r := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [bingStep]
    omega

/-- The kind of doubling applied at a stage of a mixed Bing–Whitehead defining sequence. -/
inductive LayerKind where
  | bing
  | whitehead
  deriving DecidableEq, Repr

/-- Disc replicating function associated with a single stage of type `LayerKind`. -/
def layerStep : LayerKind → ℕ → ℕ
  | .bing => bingStep
  | .whitehead => whiteheadStep

lemma layerStep_zero (lk : LayerKind) : layerStep lk 0 = 0 := by
  cases lk <;> rfl

lemma layerStep_mono (lk : LayerKind) : Monotone (layerStep lk) := by
  cases lk
  · exact bingStep_mono
  · exact whiteheadStep_mono

/-- Iterate a layer schedule `sched : ℕ → LayerKind` for `p` steps starting at stage `m`. -/
def scheduleIter (sched : ℕ → LayerKind) (m : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | p + 1, k => layerStep (sched (m + p)) (scheduleIter sched m p k)

lemma scheduleIter_zero (sched : ℕ → LayerKind) (m p : ℕ) :
    scheduleIter sched m p 0 = 0 := by
  induction p with
  | zero => rfl
  | succ p ih => simp [scheduleIter, ih, layerStep_zero]

lemma scheduleIter_add (sched : ℕ → LayerKind) (m p q k : ℕ) :
    scheduleIter sched m (p + q) k = scheduleIter sched (m + p) q (scheduleIter sched m p k) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have h1 : m + (p + q) = m + p + q := by omega
    change scheduleIter sched m ((p + q) + 1) k = _
    simp only [scheduleIter, ih, h1]

lemma scheduleIter_mono (sched : ℕ → LayerKind) (m p : ℕ) :
    Monotone (scheduleIter sched m p) := by
  induction p with
  | zero => exact monotone_id
  | succ p ih => intro a b hab; exact layerStep_mono _ (ih hab)

/-- One block transition: 1 Whitehead layer followed by `b i` Bing layers. -/
def bwBlock (b : ℕ → ℕ) (i : ℕ) (k : ℕ) : ℕ :=
  bingStep^[b i] (whiteheadStep k)

/-- Iterate block transitions `bwBlock b (m + j)` for `j = 0, …, p - 1`. -/
def bwIter (b : ℕ → ℕ) (m : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | p + 1, k => bwBlock b (m + p) (bwIter b m p k)

/-- **Arithmetic heart of BKKPR Theorem 8.1**: If `∑ b_i / 2^i` diverges, then starting at any
block `m` and any interlacing number `k`, iterating the Bing–Whitehead blocks hits `0` in finitely
many steps. -/
theorem bwIter_hits_zero_of_not_summable {b : ℕ → ℕ}
    (hdiv : ¬ Summable (fun i : ℕ => (b i : ℝ) / (2 : ℝ) ^ i))
    (m k : ℕ) :
    ∃ p : ℕ, bwIter b m p k = 0 := by
  by_contra hall
  push Not at hall
  let x : ℕ → ℕ := fun p => bwIter b m p k
  have hx_pos : ∀ p, 1 ≤ x p := fun p => Nat.pos_of_ne_zero (hall p)
  have hstep_nat : ∀ p, x (p + 1) + b (m + p) + 1 = 2 * x p := by
    intro p
    have h1 : x (p + 1) = (2 * x p - 1) - b (m + p) := by
      change bingStep^[b (m + p)] (whiteheadStep (x p)) = _
      rw [iterate_bingStep]
      unfold whiteheadStep
      have hne : x p ≠ 0 := hall p
      simp [hne]
    have hpos : 1 ≤ x (p + 1) := hx_pos (p + 1)
    omega
  have hstep_real : ∀ p,
      (b (m + p) : ℝ) / (2 : ℝ) ^ (p + 1) ≤
        (x p : ℝ) / (2 : ℝ) ^ p - (x (p + 1) : ℝ) / (2 : ℝ) ^ (p + 1) := by
    intro p
    have hnat : (x (p + 1) : ℝ) + (b (m + p) : ℝ) + 1 = 2 * (x p : ℝ) := by
      exact_mod_cast hstep_nat p
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (p + 1) := by positivity
    rw [show (x p : ℝ) / (2 : ℝ) ^ p = (2 * (x p : ℝ)) / (2 : ℝ) ^ (p + 1) by
      rw [pow_succ]; ring]
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hpow.le
  have hsum_le : ∀ P : ℕ,
      ∑ p ∈ Finset.range P, (b (m + p) : ℝ) / (2 : ℝ) ^ (m + p) ≤
        (2 / (2 : ℝ) ^ m) * (k : ℝ) := by
    intro P
    have h1 : ∑ p ∈ Finset.range P, (b (m + p) : ℝ) / (2 : ℝ) ^ (p + 1) ≤ (k : ℝ) := by
      calc
        ∑ p ∈ Finset.range P, (b (m + p) : ℝ) / (2 : ℝ) ^ (p + 1)
          ≤ ∑ p ∈ Finset.range P,
              ((x p : ℝ) / (2 : ℝ) ^ p - (x (p + 1) : ℝ) / (2 : ℝ) ^ (p + 1)) :=
            Finset.sum_le_sum fun p _ => hstep_real p
        _ = (x 0 : ℝ) / (2 : ℝ) ^ 0 - (x P : ℝ) / (2 : ℝ) ^ P :=
            Finset.sum_range_sub' (fun p => (x p : ℝ) / (2 : ℝ) ^ p) P
        _ ≤ (x 0 : ℝ) / (2 : ℝ) ^ 0 := sub_le_self _ (by positivity)
        _ = (k : ℝ) := by simp [x, bwIter]
    have hfactor : ∀ p : ℕ,
        (b (m + p) : ℝ) / (2 : ℝ) ^ (m + p) =
          (2 / (2 : ℝ) ^ m) * ((b (m + p) : ℝ) / (2 : ℝ) ^ (p + 1)) := by
      intro p
      rw [pow_add, pow_succ]
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      have h2p : (2 : ℝ) ^ p ≠ 0 := by positivity
      field_simp
    simp_rw [hfactor, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hsum_shift : Summable (fun p : ℕ => (b (p + m) : ℝ) / (2 : ℝ) ^ (p + m)) := by
    refine summable_of_sum_range_le (c := (2 / (2 : ℝ) ^ m) * (k : ℝ))
      (fun p => by positivity) fun P => ?_
    simpa [Nat.add_comm] using hsum_le P
  exact hdiv ((summable_nat_add_iff m).mp hsum_shift)

/-- Start index of block `i` in the BKKPR (8.1) schedule `B^{b_0} W B^{b_1} W B^{b_2} W ⋯`.
Block `i` occupies `[blockStart b i, blockStart b (i + 1))`: `b i` Bing stages followed by 1
Whitehead stage at index `blockStart b i + b i`. -/
def blockStart (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => blockStart b i + b i + 1

lemma blockStart_strictMono (b : ℕ → ℕ) : StrictMono (blockStart b) :=
  strictMono_nat_of_lt_succ fun i => by simp [blockStart]

lemma le_blockStart (b : ℕ → ℕ) (i : ℕ) : i ≤ blockStart b i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => simp [blockStart]; omega

/-- Explicit layer schedule `B^{b_0} W B^{b_1} W B^{b_2} W ⋯` matching BKKPR equation (8.1). -/
def bwSchedule (b : ℕ → ℕ) (n : ℕ) : LayerKind :=
  if (List.range (n + 1)).any (fun i => decide (n = blockStart b i + b i)) then
    .whitehead
  else .bing

lemma bwSchedule_whitehead (b : ℕ → ℕ) (i : ℕ) :
    bwSchedule b (blockStart b i + b i) = .whitehead := by
  unfold bwSchedule
  have htrue :
      (List.range (blockStart b i + b i + 1)).any
        (fun j => decide (blockStart b i + b i = blockStart b j + b j)) = true := by
    rw [List.any_eq_true]
    refine ⟨i, ?_, by simp⟩
    rw [List.mem_range]
    have := le_blockStart b i
    omega
  simp [htrue]

lemma bwSchedule_bing_between (b : ℕ → ℕ) (i r : ℕ) (hr : r < b i) :
    bwSchedule b (blockStart b i + r) = .bing := by
  unfold bwSchedule
  have hfalse :
      (List.range (blockStart b i + r + 1)).any
        (fun j => decide (blockStart b i + r = blockStart b j + b j)) = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    rw [List.any_eq_true] at htrue
    rcases htrue with ⟨j, -, hj⟩
    rw [decide_eq_true_eq] at hj
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · have hle : blockStart b (j + 1) ≤ blockStart b i :=
        (blockStart_strictMono b).monotone (Nat.succ_le_of_lt hlt)
      simp only [blockStart] at hle
      omega
    · omega
    · have hle : blockStart b (i + 1) ≤ blockStart b j :=
        (blockStart_strictMono b).monotone (Nat.succ_le_of_lt hgt)
      simp only [blockStart] at hle
      omega
  simp [hfalse]

lemma scheduleIter_bwBlock (b : ℕ → ℕ) (i k : ℕ) :
    scheduleIter (bwSchedule b) (blockStart b i + b i) (1 + b (i + 1)) k =
      bwBlock b (i + 1) k := by
  rw [scheduleIter_add]
  have hW : scheduleIter (bwSchedule b) (blockStart b i + b i) 1 k = whiteheadStep k := by
    simp [scheduleIter, bwSchedule_whitehead, layerStep]
  rw [hW]
  have hstart : blockStart b i + b i + 1 = blockStart b (i + 1) := rfl
  rw [hstart]
  have hB : ∀ r ≤ b (i + 1),
      scheduleIter (bwSchedule b) (blockStart b (i + 1)) r (whiteheadStep k) =
        bingStep^[r] (whiteheadStep k) := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [scheduleIter, ih (Nat.le_of_succ_le hr),
        bwSchedule_bing_between b (i + 1) r (Nat.lt_of_succ_le hr),
        Function.iterate_succ_apply']
      rfl
  exact hB (b (i + 1)) le_rfl

lemma scheduleIter_bwIter (b : ℕ → ℕ) (i p k : ℕ) :
    scheduleIter (bwSchedule b) (blockStart b i + b i)
      ((blockStart b (i + p) + b (i + p)) - (blockStart b i + b i)) k =
      bwIter b (i + 1) p k := by
  induction p with
  | zero => simp [scheduleIter, bwIter]
  | succ p ih =>
    have hle1 : blockStart b i + b i ≤ blockStart b (i + p) + b (i + p) := by
      by_cases hp : p = 0
      · subst hp; simp
      · have hlt : i < i + p := by omega
        have hstep : blockStart b (i + 1) ≤ blockStart b (i + p) :=
          (blockStart_strictMono b).monotone (Nat.succ_le_of_lt hlt)
        simp only [blockStart] at hstep
        omega
    have hsplit : (blockStart b (i + (p + 1)) + b (i + (p + 1))) - (blockStart b i + b i) =
        ((blockStart b (i + p) + b (i + p)) - (blockStart b i + b i)) + (1 + b (i + p + 1)) := by
      have hsucc : blockStart b (i + (p + 1)) = blockStart b (i + p) + b (i + p) + 1 := rfl
      have hidx : i + (p + 1) = i + p + 1 := by omega
      rw [hsucc, hidx]
      omega
    rw [hsplit, scheduleIter_add, ih]
    have hadd : blockStart b i + b i +
        (blockStart b (i + p) + b (i + p) - (blockStart b i + b i)) =
        blockStart b (i + p) + b (i + p) := by omega
    rw [hadd]
    have hidx : i + 1 + p = i + p + 1 := by omega
    rw [bwIter, hidx]
    exact scheduleIter_bwBlock b (i + p) (bwIter b (i + 1) p k)

/-- **Full schedule form of BKKPR Theorem 8.1 arithmetic**: If `∑ b_i / 2^i` diverges, then for
every starting stage `m` and every interlacing number `k`, the mixed Bing–Whitehead schedule
`bwSchedule b` drives `k` to `0` in finitely many steps. -/
theorem bwSchedule_hits_zero_of_not_summable {b : ℕ → ℕ}
    (hdiv : ¬ Summable (fun i : ℕ => (b i : ℝ) / (2 : ℝ) ^ i))
    (m k : ℕ) :
    ∃ p : ℕ, scheduleIter (bwSchedule b) m p k = 0 := by
  let i₀ : ℕ := m
  have hm_le : m ≤ blockStart b i₀ + b i₀ := le_trans (le_blockStart b m) (Nat.le_add_right _ _)
  let d₁ : ℕ := (blockStart b i₀ + b i₀) - m
  let k' : ℕ := scheduleIter (bwSchedule b) m d₁ k
  obtain ⟨q, hq⟩ := bwIter_hits_zero_of_not_summable hdiv (i₀ + 1) k'
  let d₂ : ℕ := (blockStart b (i₀ + q) + b (i₀ + q)) - (blockStart b i₀ + b i₀)
  refine ⟨d₁ + d₂, ?_⟩
  rw [scheduleIter_add]
  have hm_eq : m + d₁ = blockStart b i₀ + b i₀ := by omega
  rw [hm_eq]
  exact (scheduleIter_bwIter b i₀ q k').trans hq

/-- Pure Bing schedule (`∀ n, sched n = .bing`) drives any `k` to `0` in `k` steps. -/
theorem pureBing_hits_zero (m k : ℕ) :
    scheduleIter (fun _ => LayerKind.bing) m k k = 0 := by
  have h : ∀ p k : ℕ, scheduleIter (fun _ => LayerKind.bing) m p k = k - p := by
    intro p
    induction p with
    | zero => intro k; simp [scheduleIter]
    | succ p ih =>
      intro k
      simp only [scheduleIter, layerStep, bingStep, ih]
      omega
  simpa using h k k

/-! ## Part 3 (Section 3): Concrete Solid Torus `D² × S¹`, Circle Lifts, and Isotopy Extension -/

/-- The closed unit ball `Dⁿ ⊆ ℝⁿ` is compact. -/
instance instCompactSpaceClosedUnitBall (n : ℕ) : CompactSpace (ClosedUnitBall n) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc n) 1)

/-- The standard solid torus `D² × S¹`, realized as `ClosedUnitBall 2 × UnitSphere 2`. -/
abbrev SolidTorus := ClosedUnitBall 2 × UnitSphere 2

/-- The boundary torus `∂(D² × S¹) = S¹ × S¹`. -/
def solidTorusBoundary : Set SolidTorus :=
  {p : SolidTorus | (p.1 : Euc 2) ∈ UnitSphere 2}

/-- The manifold interior `int(D²) × S¹` of the solid torus. -/
def intSolidTorus : Set SolidTorus :=
  {p : SolidTorus | (p.1 : Euc 2) ∈ OpenUnitBall 2}

lemma isOpen_intSolidTorus : IsOpen intSolidTorus :=
  Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_fst)

lemma norm_closedUnitBall2 (z : ClosedUnitBall 2) : ‖(z : Euc 2)‖ ≤ 1 := by
  have h : (z : Euc 2) ∈ Metric.closedBall (0 : Euc 2) 1 := z.2
  rwa [Metric.mem_closedBall, dist_zero_right] at h

lemma mem_solidTorusBoundary_iff {p : SolidTorus} :
    p ∈ solidTorusBoundary ↔ ‖(p.1 : Euc 2)‖ = 1 := by
  simp [solidTorusBoundary, UnitSphere]

lemma mem_intSolidTorus_iff {p : SolidTorus} :
    p ∈ intSolidTorus ↔ ‖(p.1 : Euc 2)‖ < 1 := by
  simp [intSolidTorus, OpenUnitBall]

lemma mem_solidTorusBoundary_iff_not_int {p : SolidTorus} :
    p ∈ solidTorusBoundary ↔ p ∉ intSolidTorus := by
  rw [mem_solidTorusBoundary_iff, mem_intSolidTorus_iff]
  have hle : ‖(p.1 : Euc 2)‖ ≤ 1 := norm_closedUnitBall2 p.1
  constructor
  · intro h; linarith
  · intro h; linarith

/-- Construct an element of `Euc 2 = EuclideanSpace ℝ (Fin 2)` from Cartesian coordinates. -/
def mkEuc2 (x y : ℝ) : Euc 2 :=
  WithLp.toLp 2 ![x, y]

@[simp] lemma mkEuc2_apply_zero (x y : ℝ) : mkEuc2 x y 0 = x := rfl
@[simp] lemma mkEuc2_apply_one (x y : ℝ) : mkEuc2 x y 1 = y := rfl

lemma norm_sq_euc2 (v : Euc 2) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

lemma norm_sq_mkEuc2 (x y : ℝ) : ‖mkEuc2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_sq_euc2]
  rfl

lemma mkEuc2_eta (v : Euc 2) : mkEuc2 (v 0) (v 1) = v := by
  ext i
  fin_cases i <;> rfl

lemma mkEuc2_eq_basis (x y : ℝ) :
    mkEuc2 x y = x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [mkEuc2, EuclideanSpace.single]

lemma continuous_mkEuc2 : Continuous (fun p : ℝ × ℝ => mkEuc2 p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => mkEuc2 p.1 p.2) =
      fun p => p.1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        p.2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    funext p; exact mkEuc2_eq_basis p.1 p.2
  rw [heq]
  exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

lemma continuous_euc2_coord (i : Fin 2) : Continuous (fun v : Euc 2 => v i) :=
  (EuclideanSpace.proj i).continuous

/-- Standard 1-periodic parameterization of the unit circle `S¹ = UnitSphere 2`:
`s ↦ (cos(2π s), sin(2π s))`. -/
noncomputable def circleOfPhase (s : ℝ) : UnitSphere 2 :=
  ⟨mkEuc2 (Real.cos (2 * Real.pi * s)) (Real.sin (2 * Real.pi * s)), by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖mkEuc2 (Real.cos (2 * Real.pi * s)) (Real.sin (2 * Real.pi * s))‖ ^ 2 = 1 := by
      rw [norm_sq_mkEuc2, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (mkEuc2 (Real.cos (2 * Real.pi * s)) (Real.sin (2 * Real.pi * s)))]⟩

lemma continuous_circleOfPhase : Continuous circleOfPhase := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_mkEuc2.comp
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).prodMk
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))

lemma circleOfPhase_add_int (s : ℝ) (n : ℤ) :
    circleOfPhase (s + n) = circleOfPhase s := by
  apply Subtype.ext
  apply mkEuc2_eta _ |>.symm.trans
  have h1 : 2 * Real.pi * (s + n) = 2 * Real.pi * s + (n : ℝ) * (2 * Real.pi) := by ring
  ext i
  fin_cases i
  · simp [circleOfPhase, h1, Real.cos_add_int_mul_two_pi]
  · simp [circleOfPhase, h1, Real.sin_add_int_mul_two_pi]

lemma circleOfPhase_add_one (s : ℝ) : circleOfPhase (s + 1) = circleOfPhase s := by
  simpa using circleOfPhase_add_int s 1

lemma circleOfPhase_eq_iff (s₁ s₂ : ℝ) :
    circleOfPhase s₁ = circleOfPhase s₂ ↔ ∃ n : ℤ, s₁ - s₂ = n := by
  constructor
  · intro h
    have h0 : Real.cos (2 * Real.pi * s₁) = Real.cos (2 * Real.pi * s₂) := by
      simpa [circleOfPhase] using congrArg (fun w : UnitSphere 2 => (w : Euc 2) 0) h
    have h1 : Real.sin (2 * Real.pi * s₁) = Real.sin (2 * Real.pi * s₂) := by
      simpa [circleOfPhase] using congrArg (fun w : UnitSphere 2 => (w : Euc 2) 1) h
    have hcos1 : Real.cos (2 * Real.pi * s₁ - 2 * Real.pi * s₂) = 1 := by
      rw [Real.cos_sub, ← h0, ← h1, ← sq, ← sq]
      exact Real.cos_sq_add_sin_sq _
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hcos1
    refine ⟨k, ?_⟩
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    apply mul_left_cancel₀ hpi
    linarith
  · rintro ⟨n, hn⟩
    have hs : s₁ = s₂ + n := by linarith
    rw [hs]
    exact circleOfPhase_add_int s₂ n

lemma circleOfPhase_surjective : Function.Surjective circleOfPhase := by
  intro w
  let z : ℂ := ⟨(w : Euc 2) 0, (w : Euc 2) 1⟩
  have hnorm_sq : (w : Euc 2) 0 ^ 2 + (w : Euc 2) 1 ^ 2 = 1 := by
    have h := norm_unitSphere w
    rw [← norm_sq_euc2, h, one_pow]
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_def]
    have hns : Complex.normSq z = 1 := by
      simp [z, Complex.normSq_apply, sq] at hnorm_sq ⊢
      linarith
    rw [hns, Real.sqrt_one]
  refine ⟨Complex.arg z / (2 * Real.pi), ?_⟩
  apply Subtype.ext
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hmul : 2 * Real.pi * (Complex.arg z / (2 * Real.pi)) = Complex.arg z :=
    mul_div_cancel₀ _ hpi
  ext i
  fin_cases i
  · simp only [circleOfPhase, hmul]
    rw [Complex.cos_arg (by intro hz0; rw [hz0, norm_zero] at hz_norm; norm_num at hz_norm),
      hz_norm, div_one]
    rfl
  · simp only [circleOfPhase, hmul]
    rw [Complex.sin_arg, hz_norm, div_one]
    rfl

private lemma abs_sin_le_abs' (x : ℝ) : |Real.sin x| ≤ |x| := by
  have hpos : ∀ y : ℝ, 0 ≤ y → |Real.sin y| ≤ y := by
    intro y hy
    by_cases hpi : y ≤ Real.pi
    · rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy hpi)]
      exact Real.sin_le hy
    · have h1 : |Real.sin y| ≤ 1 := Real.abs_sin_le_one y
      have h2 : (1 : ℝ) < Real.pi := by
        have hsin : Real.sin (Real.pi / 2) ≤ Real.pi / 2 := Real.sin_le (by positivity)
        rw [Real.sin_pi_div_two] at hsin
        linarith
      linarith
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact hpos x hx
  · rw [abs_of_nonpos hx, ← abs_neg (Real.sin x), ← Real.sin_neg]
    exact hpos (-x) (neg_nonneg.mpr hx)

lemma dist_circleOfPhase_le (s₁ s₂ : ℝ) :
    dist (circleOfPhase s₁) (circleOfPhase s₂) ≤ 2 * Real.pi * |s₁ - s₂| := by
  set a := 2 * Real.pi * s₁
  set b := 2 * Real.pi * s₂
  have hsq : dist (circleOfPhase s₁) (circleOfPhase s₂) ^ 2 =
      4 * Real.sin ((a - b) / 2) ^ 2 := by
    change ‖(circleOfPhase s₁ : Euc 2) - (circleOfPhase s₂ : Euc 2)‖ ^ 2 = _
    rw [norm_sq_euc2]
    have h0 : ((circleOfPhase s₁ : Euc 2) - (circleOfPhase s₂ : Euc 2)) 0 =
        Real.cos a - Real.cos b := rfl
    have h1 : ((circleOfPhase s₁ : Euc 2) - (circleOfPhase s₂ : Euc 2)) 1 =
        Real.sin a - Real.sin b := rfl
    rw [h0, h1]
    have hcos_sub : Real.cos (a - b) = Real.cos a * Real.cos b + Real.sin a * Real.sin b :=
      Real.cos_sub a b
    have hhalf : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
      have h := Real.cos_two_mul ((a - b) / 2)
      have h2 : 2 * ((a - b) / 2) = a - b := by ring
      rw [h2] at h
      have hcs := Real.cos_sq_add_sin_sq ((a - b) / 2)
      linarith
    have hca := Real.cos_sq_add_sin_sq a
    have hcb := Real.cos_sq_add_sin_sq b
    linarith
  have hab : |a - b| = 2 * Real.pi * |s₁ - s₂| := by
    have : a - b = 2 * Real.pi * (s₁ - s₂) := by ring
    rw [this, abs_mul, abs_of_pos (by positivity)]
  have hsin : |Real.sin ((a - b) / 2)| ≤ |a - b| / 2 := by
    have := abs_sin_le_abs' ((a - b) / 2)
    rwa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
  have hsq_le : dist (circleOfPhase s₁) (circleOfPhase s₂) ^ 2 ≤ (2 * Real.pi * |s₁ - s₂|) ^ 2 := by
    rw [hsq, ← hab]
    have h1 : Real.sin ((a - b) / 2) ^ 2 ≤ (|a - b| / 2) ^ 2 := by
      rw [← sq_abs (Real.sin ((a - b) / 2))]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    nlinarith
  have hnonneg : 0 ≤ 2 * Real.pi * |s₁ - s₂| := by positivity
  nlinarith [dist_nonneg (x := circleOfPhase s₁) (y := circleOfPhase s₂)]

instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- Canonical homeomorphism `AddCircle (1 : ℝ) ≃ₜ UnitSphere 2` sending `(s : AddCircle 1)` to
`circleOfPhase s`. -/
noncomputable def eCircle : AddCircle (1 : ℝ) ≃ₜ UnitSphere 2 := by
  letI : Setoid ℝ := QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ))
  let f : AddCircle (1 : ℝ) → UnitSphere 2 :=
    Quotient.lift circleOfPhase fun s₁ s₂ (h : s₁ ≈ s₂) => by
      change (QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ))) s₁ s₂ at h
      rw [QuotientAddGroup.leftRel_apply] at h
      rcases AddSubgroup.mem_zmultiples_iff.mp h with ⟨k, hk⟩
      have heq : s₂ - s₁ = k := by simpa [zsmul_eq_mul, sub_eq_neg_add] using hk.symm
      exact (circleOfPhase_eq_iff s₁ s₂).mpr ⟨-k, by push_cast; linarith⟩
  have hf_cont : Continuous f := continuous_circleOfPhase.quotient_lift _
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ hq
    obtain ⟨s₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨s₂, rfl⟩ := Quotient.exists_rep q₂
    obtain ⟨k, hk⟩ := (circleOfPhase_eq_iff s₁ s₂).mp hq
    apply Quotient.sound
    change (QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ))) s₁ s₂
    rw [QuotientAddGroup.leftRel_apply]
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-k, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
    linarith
  have hf_surj : Function.Surjective f := by
    intro w
    obtain ⟨s, rfl⟩ := circleOfPhase_surjective w
    exact ⟨(s : AddCircle (1 : ℝ)), rfl⟩
  exact hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)

@[simp] lemma eCircle_coe (s : ℝ) : eCircle (s : AddCircle (1 : ℝ)) = circleOfPhase s := rfl

lemma isOpen_circleOfPhase_Ioo (a b : ℝ) : IsOpen (circleOfPhase '' Set.Ioo a b) := by
  have heq : circleOfPhase '' Set.Ioo a b =
      eCircle '' ((QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Set.Ioo a b) := by
    ext w
    simp [Set.image_image]
  rw [heq]
  exact eCircle.isOpenMap _ (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo)

/-- Connectedness of `SolidTorus = ClosedUnitBall 2 × UnitSphere 2`. -/
instance connectedSpace_closedUnitBall2 : ConnectedSpace (ClosedUnitBall 2) :=
  { toPreconnectedSpace :=
      isPreconnected_iff_preconnectedSpace.mp (convex_closedBall (0 : Euc 2) 1).isPreconnected
    toNonempty := ⟨⟨0, by simp [ClosedUnitBall]⟩⟩ }

instance connectedSpace_unitSphere2 : ConnectedSpace (UnitSphere 2) :=
  { toPreconnectedSpace :=
      ⟨by
        rw [← Set.range_eq_univ.mpr circleOfPhase_surjective, ← Set.image_univ]
        exact isPreconnected_univ.image circleOfPhase continuous_circleOfPhase.continuousOn⟩
    toNonempty := ⟨circleOfPhase 0⟩ }

instance connectedSpace_solidTorus : ConnectedSpace SolidTorus :=
  inferInstance

/-- A preconnected subset of `S¹ = UnitSphere 2` avoiding `k ≥ 1` equally spaced points lies in a
single open arc of length `1 / k`, hence has diameter `≤ 2π / k`. -/
lemma circleArc_of_avoid_equispaced {k : ℕ} (hk : 0 < k) (offset : ℝ)
    {W : Set (UnitSphere 2)} (hW : IsPreconnected W)
    (havoid : ∀ j : Fin k, circleOfPhase (offset + (j.val : ℝ) / (k : ℝ)) ∉ W) :
    ∀ w₁ ∈ W, ∀ w₂ ∈ W, dist w₁ w₂ ≤ 2 * Real.pi / (k : ℝ) := by
  intro w₁ hw₁ w₂ hw₂
  let U : Fin k → Set (UnitSphere 2) := fun j =>
    circleOfPhase '' Set.Ioo (offset + (j.val : ℝ) / (k : ℝ))
      (offset + ((j.val : ℝ) + 1) / (k : ℝ))
  have hU_open : ∀ j : Fin k, IsOpen (U j) := fun j => isOpen_circleOfPhase_Ioo _ _
  have hU_disj : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Disjoint (U j₁) (U j₂) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, heq⟩
    obtain ⟨n, hn⟩ := (circleOfPhase_eq_iff s₂ s₁).mp heq
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hdiff_lt : |s₂ - s₁| < 1 := by
      have hj10 : 0 ≤ (j₁.val : ℝ) / (k : ℝ) := div_nonneg (Nat.cast_nonneg _) hkpos.le
      have hj20 : 0 ≤ (j₂.val : ℝ) / (k : ℝ) := div_nonneg (Nat.cast_nonneg _) hkpos.le
      have h1 : offset ≤ s₁ := by linarith [hs₁.1]
      have h2 : s₁ < offset + 1 := lt_of_lt_of_le hs₁.2 (by
        have hj : (j₁.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast j₁.isLt
        have : ((j₁.val : ℝ) + 1) / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr hj
        linarith)
      have h3 : offset ≤ s₂ := by linarith [hs₂.1]
      have h4 : s₂ < offset + 1 := lt_of_lt_of_le hs₂.2 (by
        have hj : (j₂.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast j₂.isLt
        have : ((j₂.val : ℝ) + 1) / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr hj
        linarith)
      rw [abs_lt]
      constructor <;> linarith
    have hn0 : n = 0 := by
      have hlt : |(n : ℝ)| < 1 := by rwa [← hn]
      have h1 : (-1 : ℝ) < (n : ℝ) ∧ (n : ℝ) < 1 := abs_lt.mp hlt
      have h2 : (-1 : ℤ) < n := by exact_mod_cast h1.1
      have h3 : n < (1 : ℤ) := by exact_mod_cast h1.2
      omega
    subst hn0
    have hsEq : s₁ = s₂ := by simp at hn; linarith
    subst hsEq
    have hj_lt : (j₁.val : ℝ) < (j₂.val : ℝ) + 1 := by
      have : (j₁.val : ℝ) / (k : ℝ) < ((j₂.val : ℝ) + 1) / (k : ℝ) := by linarith [hs₁.1, hs₂.2]
      exact (div_lt_div_iff_of_pos_right hkpos).mp this
    have hj_gt : (j₂.val : ℝ) < (j₁.val : ℝ) + 1 := by
      have : (j₂.val : ℝ) / (k : ℝ) < ((j₁.val : ℝ) + 1) / (k : ℝ) := by linarith [hs₂.1, hs₁.2]
      exact (div_lt_div_iff_of_pos_right hkpos).mp this
    have h1 : j₁.val < j₂.val + 1 := by exact_mod_cast hj_lt
    have h2 : j₂.val < j₁.val + 1 := by exact_mod_cast hj_gt
    exact hne (Fin.ext (by omega))
  have hcover : W ⊆ ⋃ j : Fin k, U j := by
    intro w hw
    obtain ⟨s, rfl⟩ := circleOfPhase_surjective w
    let t : ℝ := Int.fract (s - offset)
    have ht0 : 0 ≤ t := Int.fract_nonneg (s - offset)
    have ht1 : t < 1 := Int.fract_lt_one (s - offset)
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have htk0 : 0 ≤ t * (k : ℝ) := mul_nonneg ht0 hkpos.le
    have htk_lt : t * (k : ℝ) < (k : ℝ) := by nlinarith
    let jnat : ℕ := Int.toNat ⌊t * (k : ℝ)⌋
    have hjnat_eq : (jnat : ℝ) = (⌊t * (k : ℝ)⌋ : ℝ) := by
      have hfl : 0 ≤ ⌊t * (k : ℝ)⌋ := Int.floor_nonneg.mpr htk0
      exact_mod_cast Int.toNat_of_nonneg hfl
    have hj_lt : jnat < k := by
      have h1 : (jnat : ℝ) < (k : ℝ) := by
        rw [hjnat_eq]
        exact lt_of_le_of_lt (Int.floor_le _) htk_lt
      exact_mod_cast h1
    let j : Fin k := ⟨jnat, hj_lt⟩
    have ht_ge : (j.val : ℝ) / (k : ℝ) ≤ t := by
      rw [div_le_iff₀ hkpos]
      simpa [j, hjnat_eq] using Int.floor_le (t * (k : ℝ))
    have ht_lt : t < ((j.val : ℝ) + 1) / (k : ℝ) := by
      rw [lt_div_iff₀ hkpos]
      have hfl := Int.lt_floor_add_one (t * (k : ℝ))
      dsimp only [j]
      linarith [hjnat_eq]
    have hcircle_eq : circleOfPhase (offset + t) = circleOfPhase s := by
      have hfr : t + (⌊s - offset⌋ : ℝ) = s - offset := Int.fract_add_floor (s - offset)
      have hs : s = (offset + t) + (⌊s - offset⌋ : ℤ) := by linarith
      rw [hs]
      exact (circleOfPhase_add_int _ _).symm
    have ht_gt : (j.val : ℝ) / (k : ℝ) < t := by
      refine lt_of_le_of_ne ht_ge ?_
      intro heq
      apply havoid j
      rwa [heq, hcircle_eq]
    exact Set.mem_iUnion.mpr ⟨j, ⟨offset + t, ⟨by linarith, by linarith⟩, hcircle_eq⟩⟩
  rcases Set.mem_iUnion.mp (hcover hw₁) with ⟨j₀, hj₀⟩
  let V : Set (UnitSphere 2) := ⋃ j ∈ Finset.univ.erase j₀, U j
  have hV_open : IsOpen V := isOpen_biUnion fun j _ => hU_open j
  have hdisj : Disjoint (U j₀) V := by
    rw [Set.disjoint_iUnion₂_right]
    intro j hj
    exact hU_disj j₀ j (Finset.mem_erase.mp hj).1.symm
  have hsub_union : W ⊆ U j₀ ∪ V := by
    intro w hw
    rcases Set.mem_iUnion.mp (hcover hw) with ⟨j, hwj⟩
    by_cases hjj : j = j₀
    · exact Or.inl (hjj ▸ hwj)
    · exact Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hjj, Finset.mem_univ j⟩) hwj)
  have hW_sub : W ⊆ U j₀ :=
    hW.subset_left_of_subset_union (hU_open j₀) hV_open hdisj hsub_union ⟨w₁, hw₁, hj₀⟩
  rcases hW_sub hw₁ with ⟨s₁, hs₁, rfl⟩
  rcases hW_sub hw₂ with ⟨s₂, hs₂, rfl⟩
  have hdiff : |s₁ - s₂| ≤ 1 / (k : ℝ) := by
    rw [abs_le]
    have hlen : (offset + ((j₀.val : ℝ) + 1) / (k : ℝ)) - (offset + (j₀.val : ℝ) / (k : ℝ)) =
        1 / (k : ℝ) := by ring
    constructor <;> linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2]
  calc
    dist (circleOfPhase s₁) (circleOfPhase s₂)
      ≤ 2 * Real.pi * |s₁ - s₂| := dist_circleOfPhase_le s₁ s₂
    _ ≤ 2 * Real.pi * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = 2 * Real.pi / (k : ℝ) := by ring

/-! ### Degree-1 Circle Homeomorphism Lifts and Piecewise-Linear Builders -/

/-- A degree-1 lift of an orientation-preserving circle homeomorphism: a continuous strictly
increasing function `f : ℝ → ℝ` with `f (s + 1) = f s + 1`. -/
structure CircleLift where
  toFun : ℝ → ℝ
  continuous_toFun : Continuous toFun
  strictMono : StrictMono toFun
  periodic : ∀ s : ℝ, toFun (s + 1) = toFun s + 1

namespace CircleLift

lemma periodic_int (f : CircleLift) (s : ℝ) (n : ℤ) :
    f.toFun (s + n) = f.toFun s + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [show s + ((k : ℝ) + 1) = (s + (k : ℝ)) + 1 by ring, f.periodic, ih]
    ring
  | pred k ih =>
    push_cast at ih ⊢
    have h := f.periodic (s + (-(k : ℝ) - 1))
    have h1 : s + (-(k : ℝ) - 1) + 1 = s + -(k : ℝ) := by ring
    rw [h1] at h
    linarith

lemma surjective (f : CircleLift) : Function.Surjective f.toFun := by
  intro y
  let n₁ : ℤ := ⌊y - f.toFun 0⌋
  let n₂ : ℤ := n₁ + 1
  have hle1 : f.toFun (n₁ : ℝ) ≤ y := by
    have h := f.periodic_int 0 n₁
    simp only [zero_add] at h
    rw [h]
    linarith [Int.floor_le (y - f.toFun 0)]
  have hle2 : y ≤ f.toFun (n₂ : ℝ) := by
    have h := f.periodic_int 0 n₂
    simp only [zero_add] at h
    rw [h]
    have h2 : (n₂ : ℝ) = (n₁ : ℝ) + 1 := by simp [n₂]
    rw [h2]
    linarith [Int.lt_floor_add_one (y - f.toFun 0)]
  have h12 : (n₁ : ℝ) ≤ (n₂ : ℝ) := by simp [n₂]
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc h12 f.continuous_toFun.continuousOn ⟨hle1, hle2⟩
  exact ⟨s, hs⟩

lemma bijective (f : CircleLift) : Function.Bijective f.toFun :=
  ⟨f.strictMono.injective, f.surjective⟩

/-- Straight-line isotopy `t ↦ (1 - t) * id + t * f` from `id` to `f`. -/
def interp (f : CircleLift) (t : Set.Icc (0 : ℝ) 1) : CircleLift where
  toFun s := (1 - t.1) * s + t.1 * f.toFun s
  continuous_toFun :=
    (continuous_const.mul continuous_id).add (continuous_const.mul f.continuous_toFun)
  strictMono := by
    intro a b hab
    have ht0 : 0 ≤ t.1 := t.2.1
    have ht1 : 0 ≤ 1 - t.1 := sub_nonneg.mpr t.2.2
    have hfab : f.toFun a < f.toFun b := f.strictMono hab
    rcases eq_or_lt_of_le ht0 with hzero | hpos
    · rw [← hzero]; linarith
    · nlinarith
  periodic s := by
    rw [f.periodic]
    ring

/-- The circle homeomorphism `UnitSphere 2 ≃ₜ UnitSphere 2` induced by a degree-1 lift `f`. -/
noncomputable def toCircleHomeo (f : CircleLift) : UnitSphere 2 ≃ₜ UnitSphere 2 := by
  letI : Setoid ℝ := QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ))
  let g : AddCircle (1 : ℝ) → UnitSphere 2 :=
    Quotient.lift (fun s : ℝ => circleOfPhase (f.toFun s)) fun s₁ s₂ (h : s₁ ≈ s₂) => by
      change (QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ))) s₁ s₂ at h
      rw [QuotientAddGroup.leftRel_apply] at h
      rcases AddSubgroup.mem_zmultiples_iff.mp h with ⟨k, hk⟩
      have hs : s₂ = s₁ + (k : ℝ) := by
        have : s₂ - s₁ = (k : ℝ) := by simpa [zsmul_eq_mul, sub_eq_neg_add] using hk.symm
        linarith
      rw [hs, f.periodic_int, circleOfPhase_add_int]
  have hg_cont : Continuous g := (continuous_circleOfPhase.comp f.continuous_toFun).quotient_lift _
  have hg_inj : Function.Injective g := by
    intro q₁ q₂ hq
    obtain ⟨s₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨s₂, rfl⟩ := Quotient.exists_rep q₂
    obtain ⟨k, hk⟩ := (circleOfPhase_eq_iff (f.toFun s₁) (f.toFun s₂)).mp hq
    have hfeq : f.toFun s₁ = f.toFun (s₂ + k) := by
      rw [f.periodic_int]; linarith
    have hs : s₁ = s₂ + k := f.strictMono.injective hfeq
    apply Quotient.sound
    change (QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ))) s₁ s₂
    rw [QuotientAddGroup.leftRel_apply]
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-k, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
    linarith
  have hg_surj : Function.Surjective g := by
    intro w
    obtain ⟨y, rfl⟩ := circleOfPhase_surjective w
    obtain ⟨s, hs⟩ := f.surjective y
    exact ⟨(s : AddCircle (1 : ℝ)), by change circleOfPhase (f.toFun s) = _; rw [hs]⟩
  exact eCircle.symm.trans (hg_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩))

@[simp] lemma toCircleHomeo_circleOfPhase (f : CircleLift) (s : ℝ) :
    f.toCircleHomeo (circleOfPhase s) = circleOfPhase (f.toFun s) := by
  change (eCircle.symm.trans _) (eCircle (s : AddCircle (1 : ℝ))) = circleOfPhase (f.toFun s)
  simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  rfl

/-- Joint continuity of the straight-line circle isotopy `(t, w) ↦ (f.interp t).toCircleHomeo w`. -/
lemma continuous_interp_toCircleHomeo (f : CircleLift) :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × UnitSphere 2 => (f.interp p.1).toCircleHomeo p.2) := by
  let q : Set.Icc (0 : ℝ) 1 × ℝ → Set.Icc (0 : ℝ) 1 × AddCircle (1 : ℝ) :=
    Prod.map id QuotientAddGroup.mk
  have hq_open : IsOpenMap q := IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe
  have hq_surj : Function.Surjective q := Function.surjective_id.prodMap Quotient.exists_rep
  have hq_cont : Continuous q := continuous_id.prodMap continuous_quot_mk
  have hq_quot : Topology.IsQuotientMap q := hq_open.isQuotientMap hq_cont hq_surj
  let F : Set.Icc (0 : ℝ) 1 × AddCircle (1 : ℝ) → UnitSphere 2 :=
    fun p => (f.interp p.1).toCircleHomeo (eCircle p.2)
  have hF_comp : Continuous (F ∘ q) := by
    have heq : F ∘ q = fun p : Set.Icc (0 : ℝ) 1 × ℝ =>
        circleOfPhase ((1 - p.1.1) * p.2 + p.1.1 * f.toFun p.2) := by
      funext ⟨t, s⟩
      simp [F, q, interp]
    rw [heq]
    refine continuous_circleOfPhase.comp ?_
    have ht : Continuous (fun p : Set.Icc (0 : ℝ) 1 × ℝ => p.1.1) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).mul continuous_snd).add
      (ht.mul (f.continuous_toFun.comp continuous_snd))
  have hF_cont : Continuous F := hq_quot.continuous_iff.mpr hF_comp
  have heq2 : (fun p : Set.Icc (0 : ℝ) 1 × UnitSphere 2 => (f.interp p.1).toCircleHomeo p.2) =
      F ∘ Prod.map id eCircle.symm := by
    funext ⟨t, w⟩
    simp [F]
  rw [heq2]
  exact hF_cont.comp (continuous_id.prodMap eCircle.symm.continuous)

/-- Build a degree-1 `CircleLift` from a continuous strictly increasing base map `g` on `[0, 1]`
with `g 1 = g 0 + 1`, shifted to start at `x₀`. -/
noncomputable def ofIcc (x₀ : ℝ) (g : ℝ → ℝ)
    (hg_cont : ContinuousOn g (Set.Icc 0 1))
    (hg_mono : StrictMonoOn g (Set.Icc 0 1))
    (hg_per : g 1 = g 0 + 1) : CircleLift where
  toFun s := g (s - x₀ - ⌊s - x₀⌋) + ⌊s - x₀⌋
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro s
    let n : ℤ := ⌊s - x₀⌋
    have hfl : ∀ t : ℝ, x₀ + n ≤ t → t < x₀ + n + 1 → ⌊t - x₀⌋ = n := by
      intro t ht1 ht2
      exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    by_cases hgt : x₀ + n < s
    · have hlt : s < x₀ + n + 1 := by linarith [Int.lt_floor_add_one (s - x₀)]
      have hev : (fun t : ℝ => g (t - x₀ - ⌊t - x₀⌋) + ⌊t - x₀⌋) =ᶠ[nhds s]
          (fun t : ℝ => g (t - x₀ - n) + n) := by
        filter_upwards [Ioo_mem_nhds hgt hlt] with t ht
        rw [hfl t ht.1.le ht.2]
      refine ContinuousAt.congr ?_ hev.symm
      have hmem : s - x₀ - n ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hcont_g : ContinuousAt g (s - x₀ - n) :=
        hg_cont.continuousAt (Icc_mem_nhds hmem.1 hmem.2)
      have hlin : ContinuousAt (fun t : ℝ => t - x₀ - (n : ℝ)) s :=
        ((continuous_id.sub continuous_const).sub continuous_const).continuousAt
      exact (ContinuousAt.comp (f := fun t : ℝ => t - x₀ - (n : ℝ)) (g := g) hcont_g hlin).add
        continuousAt_const
    · have hsEq : s = x₀ + n := le_antisymm (le_of_not_gt hgt) (by linarith [Int.floor_le (s - x₀)])
      have hleft : ContinuousOn (fun t : ℝ => g (t - x₀ - ⌊t - x₀⌋) + ⌊t - x₀⌋)
          (Set.Icc (x₀ + n - 1) (x₀ + n)) := by
        have heq : Set.EqOn (fun t : ℝ => g (t - x₀ - ⌊t - x₀⌋) + ⌊t - x₀⌋)
            (fun t : ℝ => g (t - x₀ - (n - 1 : ℤ)) + (n - 1 : ℤ))
            (Set.Icc (x₀ + n - 1) (x₀ + n)) := by
          intro t ht
          dsimp only
          rcases eq_or_lt_of_le ht.2 with rfl | hlt
          · have hfl0 : ⌊x₀ + (n : ℝ) - x₀⌋ = n := by simp
            rw [hfl0]
            have h1 : x₀ + (n : ℝ) - x₀ - (n : ℝ) = 0 := by ring
            have h2 : x₀ + (n : ℝ) - x₀ - ((n - 1 : ℤ) : ℝ) = 1 := by push_cast; ring
            rw [h1, h2, hg_per]
            push_cast; ring
          · have hfl1 : ⌊t - x₀⌋ = n - 1 :=
              Int.floor_eq_iff.mpr ⟨by push_cast; linarith [ht.1], by push_cast; linarith⟩
            rw [hfl1]
        refine ContinuousOn.congr ?_ heq
        have hlin : ContinuousOn (fun t : ℝ => t - x₀ - ((n - 1 : ℤ) : ℝ))
            (Set.Icc (x₀ + n - 1) (x₀ + n)) :=
          ((continuous_id.sub continuous_const).sub continuous_const).continuousOn
        refine (hg_cont.comp hlin ?_).add continuousOn_const
        intro t ht
        exact ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩
      have hright : ContinuousOn (fun t : ℝ => g (t - x₀ - ⌊t - x₀⌋) + ⌊t - x₀⌋)
          (Set.Icc (x₀ + n) (x₀ + n + 1)) := by
        have heq : Set.EqOn (fun t : ℝ => g (t - x₀ - ⌊t - x₀⌋) + ⌊t - x₀⌋)
            (fun t : ℝ => g (t - x₀ - n) + n)
            (Set.Icc (x₀ + n) (x₀ + n + 1)) := by
          intro t ht
          dsimp only
          rcases eq_or_lt_of_le ht.2 with rfl | hlt
          · have hfl1 : ⌊x₀ + (n : ℝ) + 1 - x₀⌋ = n + 1 := by
              have : x₀ + (n : ℝ) + 1 - x₀ = ((n + 1 : ℤ) : ℝ) := by push_cast; ring
              rw [this, Int.floor_intCast]
            rw [hfl1]
            have h1 : x₀ + (n : ℝ) + 1 - x₀ - ((n + 1 : ℤ) : ℝ) = 0 := by push_cast; ring
            have h2 : x₀ + (n : ℝ) + 1 - x₀ - (n : ℝ) = 1 := by ring
            rw [h1, h2, hg_per]
            push_cast; ring
          · rw [hfl t ht.1 hlt]
        refine ContinuousOn.congr ?_ heq
        have hlin : ContinuousOn (fun t : ℝ => t - x₀ - (n : ℝ))
            (Set.Icc (x₀ + n) (x₀ + n + 1)) :=
          ((continuous_id.sub continuous_const).sub continuous_const).continuousOn
        refine (hg_cont.comp hlin ?_).add continuousOn_const
        intro t ht
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hunion := hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
      have hsub : Set.Icc (x₀ + n - 1) (x₀ + n + 1) ⊆
          Set.Icc (x₀ + n - 1) (x₀ + n) ∪ Set.Icc (x₀ + n) (x₀ + n + 1) := by
        intro t ht
        rcases le_total t (x₀ + n) with hle | hge
        · exact Or.inl ⟨ht.1, hle⟩
        · exact Or.inr ⟨hge, ht.2⟩
      exact (hunion.mono hsub).continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  strictMono := by
    intro a b hab
    dsimp only
    let na : ℤ := ⌊a - x₀⌋
    let nb : ℤ := ⌊b - x₀⌋
    have hna_le : na ≤ nb := Int.floor_mono (by linarith)
    have hua0 : 0 ≤ a - x₀ - na := Int.fract_nonneg (a - x₀)
    have hua1 : a - x₀ - na < 1 := Int.fract_lt_one (a - x₀)
    have hub0 : 0 ≤ b - x₀ - nb := Int.fract_nonneg (b - x₀)
    have hub1 : b - x₀ - nb < 1 := Int.fract_lt_one (b - x₀)
    change g (a - x₀ - na) + na < g (b - x₀ - nb) + nb
    rcases eq_or_lt_of_le hna_le with hEq | hlt
    · rw [← hEq]
      have hlt_u : a - x₀ - na < b - x₀ - na := by linarith
      have hglt : g (a - x₀ - na) < g (b - x₀ - na) :=
        hg_mono ⟨hua0, hua1.le⟩ ⟨by linarith, by rw [hEq]; exact hub1.le⟩ hlt_u
      linarith
    · have h1 : g (a - x₀ - na) < g 1 := hg_mono ⟨hua0, hua1.le⟩ ⟨by norm_num, le_rfl⟩ hua1
      have h2 : g 0 ≤ g (b - x₀ - nb) := by
        rcases eq_or_lt_of_le hub0 with h0 | hpos
        · rw [← h0]
        · exact (hg_mono ⟨le_rfl, by norm_num⟩ ⟨hub0, hub1.le⟩ hpos).le
      have hstep : (na : ℝ) + 1 ≤ (nb : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith
  periodic s := by
    have hfl : ⌊s + 1 - x₀⌋ = ⌊s - x₀⌋ + 1 := by
      have : s + 1 - x₀ = (s - x₀) + (1 : ℤ) := by push_cast; ring
      rw [this, Int.floor_add_intCast]
    rw [hfl]
    push_cast
    have h1 : s + 1 - x₀ - (⌊s - x₀⌋ + 1) = s - x₀ - ⌊s - x₀⌋ := by ring
    rw [h1]
    ring

lemma ofIcc_apply_of_mem {x₀ : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc 0 1))
    (hg_mono : StrictMonoOn g (Set.Icc 0 1))
    (hg_per : g 1 = g 0 + 1)
    {s : ℝ} (hs1 : x₀ ≤ s) (hs2 : s ≤ x₀ + 1) :
    (ofIcc x₀ g hg_cont hg_mono hg_per).toFun s = g (s - x₀) := by
  change g (s - x₀ - ⌊s - x₀⌋) + ⌊s - x₀⌋ = g (s - x₀)
  rcases eq_or_lt_of_le hs2 with rfl | hlt
  · have h1 : x₀ + 1 - x₀ = 1 := by ring
    rw [h1, Int.floor_one]
    simp [hg_per]
  · have hfl : ⌊s - x₀⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
    simp [hfl]

/-- Two-piece linear base map on `[0, 1]` mapping `0 ↦ y₀`, `1/4 ↦ y₁`, `1 ↦ y₀ + 1` (for Whitehead). -/
noncomputable def pwlBase2 (y₀ y₁ u : ℝ) : ℝ :=
  y₀ + (min (max u 0) (1 / 4)) * (4 * (y₁ - y₀)) +
    (min (max u (1 / 4)) 1 - 1 / 4) * ((4 / 3) * (y₀ + 1 - y₁))

lemma pwlBase2_on_left {y₀ y₁ u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    pwlBase2 y₀ y₁ u = y₀ + 4 * (y₁ - y₀) * u := by
  unfold pwlBase2
  rw [max_eq_left hu0, min_eq_left hu1, max_eq_right hu1, min_eq_left (by norm_num : (1 / 4 : ℝ) ≤ 1)]
  ring

lemma pwlBase2_on_right {y₀ y₁ u : ℝ} (hu1 : 1 / 4 ≤ u) (hu2 : u ≤ 1) :
    pwlBase2 y₀ y₁ u = y₁ + (4 / 3) * (y₀ + 1 - y₁) * (u - 1 / 4) := by
  unfold pwlBase2
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ u), min_eq_right hu1, max_eq_left hu1, min_eq_left hu2]
  ring

/-- Two-piece linear `CircleLift` mapping `[-1/8, 1/8] → [y₀, y₁]` and `[1/8, 7/8] → [y₁, y₀ + 1]`. -/
noncomputable def pwlCircleLift2 (y₀ y₁ : ℝ) (h01 : y₀ < y₁) (h12 : y₁ < y₀ + 1) : CircleLift :=
  ofIcc (-1 / 8) (pwlBase2 y₀ y₁)
    (by
      unfold pwlBase2
      fun_prop)
    (by
      intro a ha b hb hab
      rcases le_total a (1 / 4) with ha1 | ha1
      · rcases le_total b (1 / 4) with hb1 | hb1
        · rw [pwlBase2_on_left ha.1 ha1, pwlBase2_on_left hb.1 hb1]; nlinarith
        · rw [pwlBase2_on_left ha.1 ha1, pwlBase2_on_right hb1 hb.2]
          rcases eq_or_lt_of_le ha1 with rfl | ha1_lt <;> nlinarith
      · have hb1 : 1 / 4 ≤ b := le_trans ha1 hab.le
        rw [pwlBase2_on_right ha1 ha.2, pwlBase2_on_right hb1 hb.2]; nlinarith)
    (by
      rw [pwlBase2_on_left le_rfl (by norm_num), pwlBase2_on_right (by norm_num) le_rfl]
      ring)

/-- Four-piece linear base map on `[0, 1]` with knots `(0, y₀), (1/4, y₁), (1/2, y₂), (3/4, y₃),
(1, y₀ + 1)` (for the Bing rotation trick). -/
noncomputable def pwlBase4 (y₀ y₁ y₂ y₃ u : ℝ) : ℝ :=
  y₀ +
    (min (max u 0) (1 / 4)) * (4 * (y₁ - y₀)) +
    (min (max u (1 / 4)) (1 / 2) - 1 / 4) * (4 * (y₂ - y₁)) +
    (min (max u (1 / 2)) (3 / 4) - 1 / 2) * (4 * (y₃ - y₂)) +
    (min (max u (3 / 4)) 1 - 3 / 4) * (4 * (y₀ + 1 - y₃))

lemma pwlBase4_seg0 {y₀ y₁ y₂ y₃ u : ℝ} (h1 : 0 ≤ u) (h2 : u ≤ 1 / 4) :
    pwlBase4 y₀ y₁ y₂ y₃ u = y₀ + 4 * (y₁ - y₀) * u := by
  unfold pwlBase4
  rw [max_eq_left h1, min_eq_left h2,
    max_eq_right h2, min_eq_left (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2),
    max_eq_right (by linarith : u ≤ 1 / 2), min_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4),
    max_eq_right (by linarith : u ≤ 3 / 4), min_eq_left (by norm_num : (3 / 4 : ℝ) ≤ 1)]
  ring

lemma pwlBase4_seg1 {y₀ y₁ y₂ y₃ u : ℝ} (h1 : 1 / 4 ≤ u) (h2 : u ≤ 1 / 2) :
    pwlBase4 y₀ y₁ y₂ y₃ u = y₁ + 4 * (y₂ - y₁) * (u - 1 / 4) := by
  unfold pwlBase4
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ u), min_eq_right h1,
    max_eq_left h1, min_eq_left h2,
    max_eq_right h2, min_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4),
    max_eq_right (by linarith : u ≤ 3 / 4), min_eq_left (by norm_num : (3 / 4 : ℝ) ≤ 1)]
  ring

lemma pwlBase4_seg2 {y₀ y₁ y₂ y₃ u : ℝ} (h1 : 1 / 2 ≤ u) (h2 : u ≤ 3 / 4) :
    pwlBase4 y₀ y₁ y₂ y₃ u = y₂ + 4 * (y₃ - y₂) * (u - 1 / 2) := by
  unfold pwlBase4
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ u), min_eq_right (by linarith : 1 / 4 ≤ u),
    max_eq_left (by linarith : 1 / 4 ≤ u), min_eq_right h1,
    max_eq_left h1, min_eq_left h2,
    max_eq_right h2, min_eq_left (by norm_num : (3 / 4 : ℝ) ≤ 1)]
  ring

lemma pwlBase4_seg3 {y₀ y₁ y₂ y₃ u : ℝ} (h1 : 3 / 4 ≤ u) (h2 : u ≤ 1) :
    pwlBase4 y₀ y₁ y₂ y₃ u = y₃ + 4 * (y₀ + 1 - y₃) * (u - 3 / 4) := by
  unfold pwlBase4
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ u), min_eq_right (by linarith : 1 / 4 ≤ u),
    max_eq_left (by linarith : 1 / 4 ≤ u), min_eq_right (by linarith : 1 / 2 ≤ u),
    max_eq_left (by linarith : 1 / 2 ≤ u), min_eq_right h1,
    max_eq_left h1, min_eq_left h2]
  ring

/-- Four-piece linear `CircleLift` mapping:
`[-1/8, 1/8] → [y₀, y₁]`, `[1/8, 3/8] → [y₁, y₂]`, `[3/8, 5/8] → [y₂, y₃]`,
`[5/8, 7/8] → [y₃, y₀ + 1]`. -/
noncomputable def pwlCircleLift4 (y₀ y₁ y₂ y₃ : ℝ)
    (h01 : y₀ < y₁) (h12 : y₁ < y₂) (h23 : y₂ < y₃) (h34 : y₃ < y₀ + 1) : CircleLift :=
  ofIcc (-1 / 8) (pwlBase4 y₀ y₁ y₂ y₃)
    (by
      unfold pwlBase4
      fun_prop)
    (by
      intro a ha b hb hab
      have hseg : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, x < y →
          pwlBase4 y₀ y₁ y₂ y₃ x < pwlBase4 y₀ y₁ y₂ y₃ y := by
        intro x hx y hy hxy
        -- Compare via the 4 segments `[0, 1/4], [1/4, 1/2], [1/2, 3/4], [3/4, 1]`.
        by_cases hx1 : x ≤ 1 / 4
        · by_cases hy1 : y ≤ 1 / 4
          · rw [pwlBase4_seg0 hx.1 hx1, pwlBase4_seg0 hy.1 hy1]; nlinarith
          · by_cases hy2 : y ≤ 1 / 2
            · rw [pwlBase4_seg0 hx.1 hx1, pwlBase4_seg1 (le_of_not_ge hy1) hy2]; nlinarith
            · by_cases hy3 : y ≤ 3 / 4
              · rw [pwlBase4_seg0 hx.1 hx1, pwlBase4_seg2 (le_of_not_ge hy2) hy3]; nlinarith
              · rw [pwlBase4_seg0 hx.1 hx1, pwlBase4_seg3 (le_of_not_ge hy3) hy.2]; nlinarith
        · by_cases hx2 : x ≤ 1 / 2
          · by_cases hy2 : y ≤ 1 / 2
            · rw [pwlBase4_seg1 (le_of_not_ge hx1) hx2, pwlBase4_seg1 (by linarith) hy2]; nlinarith
            · by_cases hy3 : y ≤ 3 / 4
              · rw [pwlBase4_seg1 (le_of_not_ge hx1) hx2, pwlBase4_seg2 (le_of_not_ge hy2) hy3]; nlinarith
              · rw [pwlBase4_seg1 (le_of_not_ge hx1) hx2, pwlBase4_seg3 (le_of_not_ge hy3) hy.2]; nlinarith
          · by_cases hx3 : x ≤ 3 / 4
            · by_cases hy3 : y ≤ 3 / 4
              · rw [pwlBase4_seg2 (le_of_not_ge hx2) hx3, pwlBase4_seg2 (by linarith) hy3]; nlinarith
              · rw [pwlBase4_seg2 (le_of_not_ge hx2) hx3, pwlBase4_seg3 (le_of_not_ge hy3) hy.2]; nlinarith
            · rw [pwlBase4_seg3 (le_of_not_ge hx3) hx.2, pwlBase4_seg3 (by linarith) hy.2]; nlinarith
      exact hseg a ha b hb hab)
    (by
      rw [pwlBase4_seg0 le_rfl (by norm_num), pwlBase4_seg3 (by norm_num) le_rfl]
      ring)

end CircleLift

/-! ### Damped Angular Twists and Radial Squeezes on `SolidTorus` -/

/-- A boundary-fixing ambient isotopy on `SolidTorus = D² × S¹`. -/
structure BoundaryFixingIsotopy where
  toFun : Set.Icc (0 : ℝ) 1 → SolidTorus ≃ₜ SolidTorus
  continuous_eval : Continuous (fun p : Set.Icc (0 : ℝ) 1 × SolidTorus => toFun p.1 p.2)
  at_zero : toFun 0 = Homeomorph.refl SolidTorus
  fixes_boundary : ∀ t, ∀ p ∈ solidTorusBoundary, toFun t p = p

namespace BoundaryFixingIsotopy

def refl : BoundaryFixingIsotopy where
  toFun _ := Homeomorph.refl SolidTorus
  continuous_eval := continuous_snd
  at_zero := rfl
  fixes_boundary _ _ _ := rfl

def trans (H₁ H₂ : BoundaryFixingIsotopy) : BoundaryFixingIsotopy where
  toFun t := (H₁.toFun t).trans (H₂.toFun t)
  continuous_eval := H₂.continuous_eval.comp (continuous_fst.prodMk H₁.continuous_eval)
  at_zero := by
    apply Homeomorph.ext
    intro p
    change H₂.toFun 0 (H₁.toFun 0 p) = p
    simp [H₁.at_zero, H₂.at_zero]
  fixes_boundary t p hp := by
    change H₂.toFun t (H₁.toFun t p) = p
    rw [H₁.fixes_boundary t p hp, H₂.fixes_boundary t p hp]

noncomputable def ofBijective (F : Set.Icc (0 : ℝ) 1 → SolidTorus → SolidTorus)
    (hc : Continuous (fun q : Set.Icc (0 : ℝ) 1 × SolidTorus => F q.1 q.2))
    (hb : ∀ t, Function.Bijective (F t))
    (h0 : ∀ p, F 0 p = p)
    (hbd : ∀ t, ∀ p ∈ solidTorusBoundary, F t p = p) : BoundaryFixingIsotopy where
  toFun t :=
    (hc.comp (continuous_const.prodMk continuous_id)).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (F t) (hb t))
  continuous_eval := hc
  at_zero := by
    apply Homeomorph.ext
    intro p
    exact h0 p
  fixes_boundary t p hp := hbd t p hp

end BoundaryFixingIsotopy

/-- Radial damping bump equal to `1` for `‖z‖ ≤ r` and `0` for `‖z‖ = 1`. -/
private noncomputable def radialBump (r : ℝ) (z : ClosedUnitBall 2) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 ((1 - ‖(z : Euc 2)‖) / (1 - r))),
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

private lemma continuous_radialBump (r : ℝ) : Continuous (radialBump r) := by
  refine Continuous.subtype_mk ?_ _
  have hnorm : Continuous (fun z : ClosedUnitBall 2 => ‖(z : Euc 2)‖) :=
    continuous_subtype_val.norm
  fun_prop

/-- Damping parameter `t * radialBump r z ∈ [0, 1]`. -/
private noncomputable def dampedParam (r : ℝ) (t : Set.Icc (0 : ℝ) 1) (z : ClosedUnitBall 2) :
    Set.Icc (0 : ℝ) 1 :=
  ⟨t.1 * (radialBump r z).1,
    ⟨mul_nonneg t.2.1 (radialBump r z).2.1,
      calc t.1 * (radialBump r z).1 ≤ 1 * 1 :=
        mul_le_mul t.2.2 (radialBump r z).2.2 (radialBump r z).2.1 (by norm_num)
      _ = 1 := one_mul 1⟩⟩

private lemma continuous_dampedParam (r : ℝ) :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × ClosedUnitBall 2 => dampedParam r p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp ((continuous_radialBump r).comp continuous_snd))

/-- Underlying map of the damped angular twist on `SolidTorus`. -/
private noncomputable def dampedTwistFun (r : ℝ) (f : CircleLift)
    (t : Set.Icc (0 : ℝ) 1) (p : SolidTorus) : SolidTorus :=
  (p.1, (f.interp (dampedParam r t p.1)).toCircleHomeo p.2)

private lemma continuous_dampedTwistFun (r : ℝ) (f : CircleLift) :
    Continuous (fun q : Set.Icc (0 : ℝ) 1 × SolidTorus => dampedTwistFun r f q.1 q.2) := by
  refine (continuous_fst.comp continuous_snd).prodMk ?_
  have h1 : Continuous (fun q : Set.Icc (0 : ℝ) 1 × SolidTorus =>
      (dampedParam r q.1 q.2.1, q.2.2)) :=
    ((continuous_dampedParam r).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)
  exact Continuous.comp
    (g := fun p : Set.Icc (0 : ℝ) 1 × UnitSphere 2 => (f.interp p.1).toCircleHomeo p.2)
    (f := fun q : Set.Icc (0 : ℝ) 1 × SolidTorus => (dampedParam r q.1 q.2.1, q.2.2))
    f.continuous_interp_toCircleHomeo h1

private lemma bijective_dampedTwistFun (r : ℝ) (f : CircleLift) (t : Set.Icc (0 : ℝ) 1) :
    Function.Bijective (dampedTwistFun r f t) := by
  constructor
  · rintro ⟨z₁, w₁⟩ ⟨z₂, w₂⟩ h
    have hz : z₁ = z₂ := congrArg Prod.fst h
    subst hz
    have hw : w₁ = w₂ := (f.interp (dampedParam r t z₁)).toCircleHomeo.injective (congrArg Prod.snd h)
    exact Prod.ext rfl hw
  · rintro ⟨z, w⟩
    exact ⟨(z, (f.interp (dampedParam r t z)).toCircleHomeo.symm w), by simp [dampedTwistFun]⟩

private lemma dampedTwistFun_zero (r : ℝ) (f : CircleLift) (p : SolidTorus) :
    dampedTwistFun r f 0 p = p := by
  rcases p with ⟨z, w⟩
  obtain ⟨s, rfl⟩ := circleOfPhase_surjective w
  simp only [dampedTwistFun, CircleLift.toCircleHomeo_circleOfPhase]
  have hp0 : (dampedParam r 0 z).1 = 0 := by simp [dampedParam]
  simp [CircleLift.interp, hp0]

private lemma dampedTwistFun_boundary (r : ℝ) (f : CircleLift)
    (t : Set.Icc (0 : ℝ) 1) (p : SolidTorus) (hp : p ∈ solidTorusBoundary) :
    dampedTwistFun r f t p = p := by
  rcases p with ⟨z, w⟩
  obtain ⟨s, rfl⟩ := circleOfPhase_surjective w
  simp only [dampedTwistFun, CircleLift.toCircleHomeo_circleOfPhase]
  have hz1 : ‖(z : Euc 2)‖ = 1 := by
    have h : (z : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1 := hp
    rwa [Metric.mem_sphere, dist_zero_right] at h
  have hb0 : (radialBump r z).1 = 0 := by simp [radialBump, hz1]
  have hp0 : (dampedParam r t z).1 = 0 := by simp [dampedParam, hb0]
  simp [CircleLift.interp, hp0]

/-- Damped angular twist on `SolidTorus` induced by a degree-1 `CircleLift` `f`:
isotopic to `id` fixing `solidTorusBoundary`, and acting as `(z, circleOfPhase s) ↦
(z, circleOfPhase (f s))` on `‖z‖ ≤ r`. -/
noncomputable def dampedTwist (r : ℝ) (_hr1 : r < 1) (f : CircleLift) : BoundaryFixingIsotopy :=
  BoundaryFixingIsotopy.ofBijective (dampedTwistFun r f)
    (continuous_dampedTwistFun r f)
    (bijective_dampedTwistFun r f)
    (dampedTwistFun_zero r f)
    (dampedTwistFun_boundary r f)

lemma dampedTwist_at_one_of_norm_le {r : ℝ} (hr1 : r < 1) (f : CircleLift)
    {z : ClosedUnitBall 2} (hz : ‖(z : Euc 2)‖ ≤ r) (s : ℝ) :
    (dampedTwist r hr1 f).toFun 1 (z, circleOfPhase s) = (z, circleOfPhase (f.toFun s)) := by
  change dampedTwistFun r f 1 (z, circleOfPhase s) = _
  simp only [dampedTwistFun, CircleLift.toCircleHomeo_circleOfPhase]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hdiv : 1 ≤ (1 - ‖(z : Euc 2)‖) / (1 - r) := (one_le_div h1r).mpr (by linarith)
  have hb1 : (radialBump r z).1 = 1 := by
    simp only [radialBump]
    rw [min_eq_left hdiv, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
  have hp1 : (dampedParam r 1 z).1 = 1 := by simp [dampedParam, hb1]
  simp [CircleLift.interp, hp1]

/-- Radial squeeze scaling ratio `r ↦ ψ(r) / r` mapping `[0, 1/2] → [0, ρ]` and `[1/2, 1] → [ρ, 1]`. -/
private noncomputable def squeezeRatio (ρ r : ℝ) : ℝ :=
  if r ≤ 1 / 2 then 2 * ρ else (ρ + (1 - ρ) * (2 * r - 1)) / r

private lemma continuousOn_squeezeRatio (ρ : ℝ) :
    ContinuousOn (squeezeRatio ρ) (Set.Icc 0 1) := by
  have h1 : ContinuousOn (squeezeRatio ρ) (Set.Icc 0 (1 / 2)) := by
    refine (continuousOn_const (c := 2 * ρ)).congr fun r hr => ?_
    unfold squeezeRatio
    rw [ite_eq_left hr.2]
  have h2 : ContinuousOn (squeezeRatio ρ) (Set.Icc (1 / 2) 1) := by
    have heq : Set.EqOn (squeezeRatio ρ) (fun r => (ρ + (1 - ρ) * (2 * r - 1)) / r)
        (Set.Icc (1 / 2) 1) := by
      intro r hr
      rcases eq_or_lt_of_le hr.1 with rfl | hgt
      · simp [squeezeRatio]; ring
      · unfold squeezeRatio
        rw [ite_eq_right (not_le.mpr hgt)]
    refine ContinuousOn.congr ?_ heq
    refine ContinuousOn.div (by fun_prop) continuousOn_id fun r hr => by linarith [hr.1]
  have hunion := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  refine hunion.mono fun r hr => ?_
  rcases le_total r (1 / 2) with hle | hge
  · exact Or.inl ⟨hr.1, hle⟩
  · exact Or.inr ⟨hge, hr.2⟩

private lemma squeezeRatio_mul (ρ r : ℝ) :
    squeezeRatio ρ r * r = if r ≤ 1 / 2 then 2 * ρ * r else ρ + (1 - ρ) * (2 * r - 1) := by
  unfold squeezeRatio
  split_ifs with h
  · ring
  · have hpos : r ≠ 0 := by linarith
    exact div_mul_cancel₀ _ hpos

private noncomputable def squeezeMult (ρ : ℝ) (t : Set.Icc (0 : ℝ) 1) (r : ℝ) : ℝ :=
  (1 - t.1) + t.1 * squeezeRatio ρ r

private noncomputable def squeezeRad (ρ : ℝ) (t : Set.Icc (0 : ℝ) 1) (r : ℝ) : ℝ :=
  (1 - t.1) * r + t.1 * (if r ≤ 1 / 2 then 2 * ρ * r else ρ + (1 - ρ) * (2 * r - 1))

private lemma squeezeMult_mul (ρ : ℝ) (t : Set.Icc (0 : ℝ) 1) (r : ℝ) :
    squeezeMult ρ t r * r = squeezeRad ρ t r := by
  dsimp [squeezeMult, squeezeRad]
  rw [add_mul, mul_assoc, squeezeRatio_mul ρ r]

private lemma squeezeMult_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2)
    (t : Set.Icc (0 : ℝ) 1) {r : ℝ} (_hr0 : 0 ≤ r) (_hr1 : r ≤ 1) :
    0 < squeezeMult ρ t r := by
  have hsr : 0 < squeezeRatio ρ r := by
    unfold squeezeRatio
    split_ifs with h
    · linarith
    · exact div_pos (by nlinarith) (by linarith)
  rcases eq_or_lt_of_le t.2.1 with h0 | hpos
  · dsimp [squeezeMult]; rw [← h0]; norm_num
  · dsimp [squeezeMult]; nlinarith [t.2.2]

private lemma squeezeRad_strictMono {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2)
    (t : Set.Icc (0 : ℝ) 1) :
    StrictMonoOn (squeezeRad ρ t) (Set.Icc 0 1) := by
  intro a _ b _ hab
  have ht0 : 0 ≤ t.1 := t.2.1
  have ht1 : 0 ≤ 1 - t.1 := sub_nonneg.mpr t.2.2
  have hpsi : (if a ≤ 1 / 2 then 2 * ρ * a else ρ + (1 - ρ) * (2 * a - 1)) <
      (if b ≤ 1 / 2 then 2 * ρ * b else ρ + (1 - ρ) * (2 * b - 1)) := by
    split_ifs with ha1 hb1 hb1 <;> nlinarith
  rcases eq_or_lt_of_le ht0 with h0 | hpos
  · dsimp [squeezeRad]; rw [← h0]; linarith
  · dsimp [squeezeRad]; nlinarith

private lemma squeezeRad_zero (ρ : ℝ) (t : Set.Icc (0 : ℝ) 1) : squeezeRad ρ t 0 = 0 := by
  simp [squeezeRad]

private lemma squeezeRad_one (ρ : ℝ) (t : Set.Icc (0 : ℝ) 1) : squeezeRad ρ t 1 = 1 := by
  dsimp [squeezeRad]
  rw [ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
  ring

private lemma squeezeRad_le_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2)
    (t : Set.Icc (0 : ℝ) 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    squeezeRad ρ t r ≤ 1 := by
  rcases eq_or_lt_of_le hr1 with rfl | hlt
  · exact (squeezeRad_one ρ t).le
  · exact ((squeezeRad_strictMono hρ0 hρ1 t) ⟨hr0, hr1⟩ ⟨by norm_num, le_rfl⟩ hlt).le.trans
      (squeezeRad_one ρ t).le

private noncomputable def radialSqueezeFun (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2)
    (t : Set.Icc (0 : ℝ) 1) (p : SolidTorus) : SolidTorus :=
  (⟨squeezeMult ρ t ‖(p.1 : Euc 2)‖ • (p.1 : Euc 2), by
    show squeezeMult ρ t ‖(p.1 : Euc 2)‖ • (p.1 : Euc 2) ∈ Metric.closedBall (0 : Euc 2) 1
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have hn0 : 0 ≤ ‖(p.1 : Euc 2)‖ := norm_nonneg _
    have hn1 : ‖(p.1 : Euc 2)‖ ≤ 1 := norm_closedUnitBall2 p.1
    rw [abs_of_pos (squeezeMult_pos hρ0 hρ1 t hn0 hn1), squeezeMult_mul]
    exact squeezeRad_le_one hρ0 hρ1 t hn0 hn1⟩, p.2)

private lemma continuous_radialSqueezeFun (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    Continuous (fun q : Set.Icc (0 : ℝ) 1 × SolidTorus => radialSqueezeFun ρ hρ0 hρ1 q.1 q.2) := by
  refine (Continuous.subtype_mk ?_ _).prodMk (continuous_snd.comp continuous_snd)
  have hnorm : Continuous (fun q : Set.Icc (0 : ℝ) 1 × SolidTorus => ‖(q.2.1 : Euc 2)‖) :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).norm
  have hratio : Continuous (fun q : Set.Icc (0 : ℝ) 1 × SolidTorus =>
      squeezeRatio ρ ‖(q.2.1 : Euc 2)‖) :=
    (continuousOn_squeezeRatio ρ).comp_continuous hnorm fun q =>
      ⟨norm_nonneg _, norm_closedUnitBall2 q.2.1⟩
  have ht : Continuous (fun q : Set.Icc (0 : ℝ) 1 × SolidTorus => q.1.1) :=
    continuous_subtype_val.comp continuous_fst
  exact (((continuous_const.sub ht).add (ht.mul hratio)).smul
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))

private lemma bijective_radialSqueezeFun (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2)
    (t : Set.Icc (0 : ℝ) 1) :
    Function.Bijective (radialSqueezeFun ρ hρ0 hρ1 t) := by
  constructor
  · rintro ⟨z₁, w₁⟩ ⟨z₂, w₂⟩ h
    have hw : w₁ = w₂ := congrArg Prod.snd h
    subst hw
    have hz_vec : squeezeMult ρ t ‖(z₁ : Euc 2)‖ • (z₁ : Euc 2) =
        squeezeMult ρ t ‖(z₂ : Euc 2)‖ • (z₂ : Euc 2) :=
      congrArg (fun p : SolidTorus => (p.1 : Euc 2)) h
    have hn1_le : ‖(z₁ : Euc 2)‖ ≤ 1 := norm_closedUnitBall2 z₁
    have hn2_le : ‖(z₂ : Euc 2)‖ ≤ 1 := norm_closedUnitBall2 z₂
    have hnorm_eq : squeezeRad ρ t ‖(z₁ : Euc 2)‖ = squeezeRad ρ t ‖(z₂ : Euc 2)‖ := by
      have h := congrArg norm hz_vec
      simp only [norm_smul, Real.norm_eq_abs,
        abs_of_pos (squeezeMult_pos hρ0 hρ1 t (norm_nonneg _) hn1_le),
        abs_of_pos (squeezeMult_pos hρ0 hρ1 t (norm_nonneg _) hn2_le),
        squeezeMult_mul] at h
      exact h
    have hr_eq : ‖(z₁ : Euc 2)‖ = ‖(z₂ : Euc 2)‖ :=
      (squeezeRad_strictMono hρ0 hρ1 t).injOn ⟨norm_nonneg _, hn1_le⟩ ⟨norm_nonneg _, hn2_le⟩ hnorm_eq
    rw [hr_eq] at hz_vec
    have hz_eq : (z₁ : Euc 2) = (z₂ : Euc 2) :=
      smul_right_injective (Euc 2) (squeezeMult_pos hρ0 hρ1 t (norm_nonneg _) hn2_le).ne' hz_vec
    exact Prod.ext (Subtype.ext hz_eq) rfl
  · rintro ⟨z, w⟩
    have hnz0 : 0 ≤ ‖(z : Euc 2)‖ := norm_nonneg _
    have hnz1 : ‖(z : Euc 2)‖ ≤ 1 := norm_closedUnitBall2 z
    have hrad_cont : ContinuousOn (squeezeRad ρ t) (Set.Icc 0 1) :=
      ((continuousOn_squeezeRatio ρ).const_mul t.1 |>.const_add (1 - t.1) |>.mul
        continuousOn_id).congr fun r _ => (squeezeMult_mul ρ t r).symm
    have hmem : ‖(z : Euc 2)‖ ∈ Set.Icc (squeezeRad ρ t 0) (squeezeRad ρ t 1) := by
      rw [squeezeRad_zero, squeezeRad_one]
      exact ⟨hnz0, hnz1⟩
    obtain ⟨r, hr, hrad_r⟩ :=
      intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hrad_cont hmem
    by_cases hz0 : (z : Euc 2) = 0
    · refine ⟨(⟨0, by simp [ClosedUnitBall]⟩, w), ?_⟩
      apply Prod.ext
      · apply Subtype.ext; simp [radialSqueezeFun, hz0]
      · rfl
    · have hnz_pos : 0 < ‖(z : Euc 2)‖ := norm_pos_iff.mpr hz0
      have hr_pos : 0 < r := by
        rcases eq_or_lt_of_le hr.1 with rfl | hpos
        · rw [squeezeRad_zero] at hrad_r; linarith
        · exact hpos
      let z' : ClosedUnitBall 2 := ⟨(r / ‖(z : Euc 2)‖) • (z : Euc 2), by
        show (r / ‖(z : Euc 2)‖) • (z : Euc 2) ∈ Metric.closedBall (0 : Euc 2) 1
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hr_pos hnz_pos), div_mul_cancel₀ _ hnz_pos.ne']
        exact hr.2⟩
      have hz'_norm : ‖(z' : Euc 2)‖ = r := by
        simp only [z', norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr_pos hnz_pos),
          div_mul_cancel₀ _ hnz_pos.ne']
      refine ⟨(z', w), ?_⟩
      apply Prod.ext
      · apply Subtype.ext
        change squeezeMult ρ t ‖(z' : Euc 2)‖ • (z' : Euc 2) = (z : Euc 2)
        rw [hz'_norm]
        simp only [z', smul_smul]
        have hmul : squeezeMult ρ t r * (r / ‖(z : Euc 2)‖) = 1 := by
          rw [← mul_div_assoc, squeezeMult_mul, hrad_r, div_self hnz_pos.ne']
        rw [hmul, one_smul]
      · rfl

private lemma radialSqueezeFun_zero (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (p : SolidTorus) :
    radialSqueezeFun ρ hρ0 hρ1 0 p = p := by
  rcases p with ⟨z, w⟩
  apply Prod.ext
  · apply Subtype.ext; simp [radialSqueezeFun, squeezeMult]
  · rfl

private lemma radialSqueezeFun_boundary (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2)
    (t : Set.Icc (0 : ℝ) 1) (p : SolidTorus) (hp : p ∈ solidTorusBoundary) :
    radialSqueezeFun ρ hρ0 hρ1 t p = p := by
  rcases p with ⟨z, w⟩
  have hz1 : ‖(z : Euc 2)‖ = 1 := by
    have h : (z : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1 := hp
    rwa [Metric.mem_sphere, dist_zero_right] at h
  have hsr1 : squeezeRatio ρ 1 = 1 := by
    unfold squeezeRatio
    rw [ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
    ring
  apply Prod.ext
  · apply Subtype.ext
    change squeezeMult ρ t ‖(z : Euc 2)‖ • (z : Euc 2) = (z : Euc 2)
    rw [hz1]
    have hm1 : squeezeMult ρ t 1 = 1 := by dsimp [squeezeMult]; rw [hsr1]; ring
    rw [hm1, one_smul]
  · rfl

/-- Radial squeeze isotopy on `SolidTorus`: fixes `solidTorusBoundary`, preserves the `S¹`-coordinate
identically, and at `t = 1` maps `closedBall 0 (1/2) × S¹` into `closedBall 0 ρ × S¹`. -/
noncomputable def radialSqueeze (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) : BoundaryFixingIsotopy :=
  BoundaryFixingIsotopy.ofBijective (radialSqueezeFun ρ hρ0 hρ1)
    (continuous_radialSqueezeFun ρ hρ0 hρ1)
    (bijective_radialSqueezeFun ρ hρ0 hρ1)
    (radialSqueezeFun_zero ρ hρ0 hρ1)
    (radialSqueezeFun_boundary ρ hρ0 hρ1)

lemma radialSqueeze_snd (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2)
    (t : Set.Icc (0 : ℝ) 1) (p : SolidTorus) :
    ((radialSqueeze ρ hρ0 hρ1).toFun t p).2 = p.2 := rfl

lemma radialSqueeze_at_one_norm_le (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2)
    {p : SolidTorus} (hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2) :
    ‖(((radialSqueeze ρ hρ0 hρ1).toFun 1 p).1 : Euc 2)‖ ≤ ρ := by
  change ‖squeezeMult ρ 1 ‖(p.1 : Euc 2)‖ • (p.1 : Euc 2)‖ ≤ ρ
  have hm : squeezeMult ρ 1 ‖(p.1 : Euc 2)‖ = 2 * ρ := by
    dsimp [squeezeMult, squeezeRatio]
    rw [ite_eq_left hp]
    ring
  rw [hm, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 2 * ρ)]
  nlinarith

/-! ### Topological Solid Torus Embeddings and Isotopy Extension -/

/-- A continuous embedding `SolidTorus → SolidTorus` whose image of `intSolidTorus` is open in
`SolidTorus`. -/
structure SolidTorusEmb where
  toFun : SolidTorus → SolidTorus
  continuous_toFun : Continuous toFun
  injective : Function.Injective toFun
  isOpen_image_int : IsOpen (toFun '' intSolidTorus)

namespace SolidTorusEmb

def id : SolidTorusEmb where
  toFun := _root_.id
  continuous_toFun := continuous_id
  injective := Function.injective_id
  isOpen_image_int := by simpa using isOpen_intSolidTorus

/-- The homeomorphism `SolidTorus ≃ₜ Set.range e.toFun` induced by a compact-to-T2 embedding. -/
noncomputable def toHomeoRange (e : SolidTorusEmb) : SolidTorus ≃ₜ Set.range e.toFun :=
  (e.continuous_toFun.codRestrict Set.mem_range_self).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (Set.rangeFactorization e.toFun)
      ⟨fun _ _ h => e.injective (congrArg Subtype.val h),
        fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩)

@[simp] lemma toHomeoRange_apply (e : SolidTorusEmb) (p : SolidTorus) :
    (e.toHomeoRange p : SolidTorus) = e.toFun p := rfl

lemma toHomeoRange_symm_apply (e : SolidTorusEmb) (p : SolidTorus) :
    e.toHomeoRange.symm ⟨e.toFun p, ⟨p, rfl⟩⟩ = p :=
  e.toHomeoRange.symm_apply_apply p

lemma isCompact_range (e : SolidTorusEmb) : IsCompact (Set.range e.toFun) :=
  _root_.isCompact_range e.continuous_toFun

lemma isClosed_range (e : SolidTorusEmb) : IsClosed (Set.range e.toFun) :=
  e.isCompact_range.isClosed

lemma isConnected_range (e : SolidTorusEmb) : IsConnected (Set.range e.toFun) :=
  _root_.isConnected_range e.continuous_toFun

lemma frontier_range_subset (e : SolidTorusEmb) :
    frontier (Set.range e.toFun) ⊆ e.toFun '' solidTorusBoundary := by
  intro x hx
  rw [frontier, e.isClosed_range.closure_eq] at hx
  rcases hx.1 with ⟨p, rfl⟩
  refine ⟨p, ?_, rfl⟩
  rw [mem_solidTorusBoundary_iff_not_int]
  intro hpInt
  have hsub : e.toFun '' intSolidTorus ⊆ interior (Set.range e.toFun) :=
    interior_maximal (Set.image_subset_range _ _) e.isOpen_image_int
  exact hx.2 (hsub ⟨p, hpInt, rfl⟩)

/-- Compose two `SolidTorusEmb`s when the inner embedding lands inside `intSolidTorus`. -/
def comp (e₁ e₂ : SolidTorusEmb) (hsub : Set.range e₂.toFun ⊆ intSolidTorus) : SolidTorusEmb where
  toFun := e₁.toFun ∘ e₂.toFun
  continuous_toFun := e₁.continuous_toFun.comp e₂.continuous_toFun
  injective := e₁.injective.comp e₂.injective
  isOpen_image_int := by
    have hU_open : IsOpen (e₂.toFun '' intSolidTorus) := e₂.isOpen_image_int
    have hU_sub : e₂.toFun '' intSolidTorus ⊆ intSolidTorus :=
      (Set.image_subset_range _ _).trans hsub
    have hsub_open : IsOpen (e₁.toHomeoRange '' (e₂.toFun '' intSolidTorus)) :=
      e₁.toHomeoRange.isOpenMap _ hU_open
    rw [isOpen_induced_iff] at hsub_open
    rcases hsub_open with ⟨V, hV_open, hV_eq⟩
    have heq : (e₁.toFun ∘ e₂.toFun) '' intSolidTorus = (e₁.toFun '' intSolidTorus) ∩ V := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hmem : e₂.toFun p ∈ e₂.toFun '' intSolidTorus := ⟨p, hp, rfl⟩
        have hxV : (⟨e₁.toFun (e₂.toFun p), ⟨e₂.toFun p, rfl⟩⟩ : Set.range e₁.toFun) ∈
            Subtype.val ⁻¹' V := by
          rw [hV_eq]
          exact ⟨e₂.toFun p, hmem, rfl⟩
        exact ⟨⟨e₂.toFun p, hU_sub hmem, rfl⟩, hxV⟩
      · rintro ⟨⟨q, hqInt, rfl⟩, hxV⟩
        have hmem : (⟨e₁.toFun q, ⟨q, rfl⟩⟩ : Set.range e₁.toFun) ∈
            e₁.toHomeoRange '' (e₂.toFun '' intSolidTorus) := by
          rw [← hV_eq]
          exact hxV
        rcases hmem with ⟨q', ⟨p, hp, rfl⟩, hqq'⟩
        have hEq : e₂.toFun p = q := e₁.injective (congrArg Subtype.val hqq')
        exact ⟨p, hp, by simp [hEq]⟩
    rw [heq]
    exact e₁.isOpen_image_int.inter hV_open

/-- Post-compose a `SolidTorusEmb` with an ambient homeomorphism `g : SolidTorus ≃ₜ SolidTorus`. -/
def homeoComp (g : SolidTorus ≃ₜ SolidTorus) (e : SolidTorusEmb) : SolidTorusEmb where
  toFun := g ∘ e.toFun
  continuous_toFun := g.continuous.comp e.continuous_toFun
  injective := g.injective.comp e.injective
  isOpen_image_int := by
    rw [Set.image_comp]
    exact g.isOpenMap _ e.isOpen_image_int

/-- Extend a `BoundaryFixingIsotopy` on `SolidTorus` through any `SolidTorusEmb` `e` by the
identity outside `Set.range e.toFun`. -/
noncomputable def extendIsotopy (e : SolidTorusEmb) (H : BoundaryFixingIsotopy) :
    {h : SolidTorus ≃ₜ SolidTorus //
      IsotopicToIdPreserving {Set.range e.toFun} h ∧
      (∀ p : SolidTorus, h (e.toFun p) = e.toFun (H.toFun 1 p)) ∧
      (∀ x ∉ Set.range e.toFun, h x = x)} := by
  classical
  let T : Set SolidTorus := Set.range e.toFun
  let F : Set.Icc (0 : ℝ) 1 → SolidTorus → SolidTorus := fun t x =>
    if hx : x ∈ T then e.toFun (H.toFun t (e.toHomeoRange.symm ⟨x, hx⟩)) else x
  have hF_on_range : ∀ t p, F t (e.toFun p) = e.toFun (H.toFun t p) := by
    intro t p
    have hmem : e.toFun p ∈ T := ⟨p, rfl⟩
    simp only [F, hmem, ↓reduceDIte]
    rw [e.toHomeoRange_symm_apply]
  have hF_off_range : ∀ t x, x ∉ T → F t x = x := fun t x hx => by simp [F, hx]
  have hF_on_frontier : ∀ t x, x ∈ T ∩ closure Tᶜ → F t x = x := by
    intro t x ⟨hxT, hxcl⟩
    have hxfr : x ∈ frontier T := by
      rw [frontier_eq_closure_inter_closure]
      exact ⟨subset_closure hxT, hxcl⟩
    obtain ⟨p, hpB, rfl⟩ := e.frontier_range_subset hxfr
    rw [hF_on_range, H.fixes_boundary t p hpB]
  have hF_cont : Continuous (fun q : Set.Icc (0 : ℝ) 1 × SolidTorus => F q.1 q.2) := by
    let C₁ : Set (Set.Icc (0 : ℝ) 1 × SolidTorus) := Set.univ ×ˢ T
    let C₂ : Set (Set.Icc (0 : ℝ) 1 × SolidTorus) := Set.univ ×ˢ closure Tᶜ
    have hC₁ : IsClosed C₁ := isClosed_univ.prod e.isClosed_range
    have hC₂ : IsClosed C₂ := isClosed_univ.prod isClosed_closure
    have hcov : C₁ ∪ C₂ = Set.univ := by
      ext ⟨t, x⟩
      simp only [C₁, C₂, Set.mem_union, Set.mem_prod, Set.mem_univ, true_and, iff_true]
      by_cases hx : x ∈ T
      · exact Or.inl hx
      · exact Or.inr (subset_closure hx)
    have hc₁ : ContinuousOn (fun q : Set.Icc (0 : ℝ) 1 × SolidTorus => F q.1 q.2) C₁ := by
      have hmap : Continuous (fun q : Set.Icc (0 : ℝ) 1 × T =>
          e.toFun (H.toFun q.1 (e.toHomeoRange.symm q.2))) :=
        e.continuous_toFun.comp (H.continuous_eval.comp
          (continuous_fst.prodMk (e.toHomeoRange.symm.continuous.comp continuous_snd)))
      rw [continuousOn_iff_continuous_domRestrict]
      let iso : C₁ ≃ₜ Set.Icc (0 : ℝ) 1 × T :=
        { toFun := fun q => (q.1.1, ⟨q.1.2, q.2.2⟩)
          invFun := fun q => ⟨(q.1, q.2.1), ⟨trivial, q.2.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
            (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)
          continuous_invFun := Continuous.subtype_mk
            (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) _ }
      have heq : C₁.domRestrict (fun q : Set.Icc (0 : ℝ) 1 × SolidTorus => F q.1 q.2) =
          (fun q : Set.Icc (0 : ℝ) 1 × T => e.toFun (H.toFun q.1 (e.toHomeoRange.symm q.2))) ∘ iso := by
        funext ⟨⟨t, x⟩, ⟨_, hx⟩⟩
        simp [F, iso, hx]
      rw [heq]
      exact hmap.comp iso.continuous
    have hc₂ : ContinuousOn (fun q : Set.Icc (0 : ℝ) 1 × SolidTorus => F q.1 q.2) C₂ := by
      refine continuous_snd.continuousOn.congr fun ⟨t, x⟩ ⟨_, hx⟩ => ?_
      by_cases hxT : x ∈ T
      · exact hF_on_frontier t x ⟨hxT, hx⟩
      · exact hF_off_range t x hxT
    have hunion := hc₁.union_of_isClosed hc₂ hC₁ hC₂
    rwa [hcov, continuousOn_univ] at hunion
  have hF_bij : ∀ t, Function.Bijective (F t) := by
    intro t
    constructor
    · intro x₁ x₂ h
      by_cases h1 : x₁ ∈ T <;> by_cases h2 : x₂ ∈ T
      · rcases h1 with ⟨p₁, rfl⟩
        rcases h2 with ⟨p₂, rfl⟩
        rw [hF_on_range, hF_on_range] at h
        have hp : p₁ = p₂ := (H.toFun t).injective (e.injective h)
        rw [hp]
      · rcases h1 with ⟨p₁, rfl⟩
        rw [hF_on_range, hF_off_range t x₂ h2] at h
        exact (h2 ⟨H.toFun t p₁, h⟩).elim
      · rcases h2 with ⟨p₂, rfl⟩
        rw [hF_off_range t x₁ h1, hF_on_range] at h
        exact (h1 ⟨H.toFun t p₂, h.symm⟩).elim
      · rwa [hF_off_range t x₁ h1, hF_off_range t x₂ h2] at h
    · intro y
      by_cases hy : y ∈ T
      · rcases hy with ⟨p, rfl⟩
        refine ⟨e.toFun ((H.toFun t).symm p), ?_⟩
        rw [hF_on_range, (H.toFun t).apply_symm_apply]
      · exact ⟨y, hF_off_range t y hy⟩
  let toHomeo : Set.Icc (0 : ℝ) 1 → SolidTorus ≃ₜ SolidTorus := fun t =>
    (hF_cont.comp (continuous_const.prodMk continuous_id)).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (F t) (hF_bij t))
  refine ⟨toHomeo 1, ⟨toHomeo, hF_cont, ?_, rfl, ?_⟩, fun p => hF_on_range 1 p, fun x hx => hF_off_range 1 x hx⟩
  · apply Homeomorph.ext
    intro x
    change F 0 x = x
    by_cases hx : x ∈ T
    · rcases hx with ⟨p, rfl⟩
      rw [hF_on_range, H.at_zero]; rfl
    · exact hF_off_range 0 x hx
  · intro t
    refine ⟨fun x hx => hF_off_range t x (hx T (Finset.mem_singleton_self T)), ?_⟩
    intro S hS x hx
    rw [Finset.mem_singleton.mp hS] at hx ⊢
    rcases hx with ⟨p, rfl⟩
    change F t (e.toFun p) ∈ T
    rw [hF_on_range]
    exact ⟨H.toFun t p, rfl⟩

/-- Compose boundary-fixing isotopies extended through a finite pairwise disjoint family of
`SolidTorusEmb`s. -/
theorem exists_composeDisjointIsotopies {α : Type*} [DecidableEq α]
    (L : List α) (hL : L.Nodup) (E : α → SolidTorusEmb)
    (hdisj : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint (Set.range (E a).toFun) (Set.range (E b).toFun))
    (H : α → BoundaryFixingIsotopy) :
    ∃ h : SolidTorus ≃ₜ SolidTorus,
      IsotopicToIdPreserving (L.toFinset.image (fun a => Set.range (E a).toFun)) h ∧
      ∀ a ∈ L, ∀ p : SolidTorus, h ((E a).toFun p) = (E a).toFun ((H a).toFun 1 p) := by
  induction L with
  | nil =>
    exact ⟨Homeomorph.refl SolidTorus, IsotopicToIdPreserving.refl _, fun _ ha => nomatch ha⟩
  | cons a rest ih =>
    have hnodup_rest : rest.Nodup := (List.nodup_cons.mp hL).2
    have ha_not : a ∉ rest := (List.nodup_cons.mp hL).1
    obtain ⟨h_rest, hisot_rest, hact_rest⟩ := ih hnodup_rest
      (fun x hx y hy hxy => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)
    obtain ⟨h_a, hisot_a, hact_a, hfix_a⟩ := (E a).extendIsotopy (H a)
    let C : Finset (Set SolidTorus) := (a :: rest).toFinset.image (fun b => Set.range (E b).toFun)
    have hC_disj : (C : Set (Set SolidTorus)).PairwiseDisjoint _root_.id := by
      intro U₁ hU₁ U₂ hU₂ hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hU₁) with ⟨b₁, hb₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hU₂) with ⟨b₂, hb₂, rfl⟩
      have hb_ne : b₁ ≠ b₂ := fun hEq => hne (by rw [hEq])
      exact hdisj b₁ (List.mem_toFinset.mp hb₁) b₂ (List.mem_toFinset.mp hb₂) hb_ne
    have hisot_a' : IsotopicToIdPreserving C h_a := by
      refine hisot_a.subset ?_ hC_disj
      intro S hS
      rw [Finset.mem_singleton.mp hS]
      exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_cons_self))
    have hisot_rest' : IsotopicToIdPreserving C h_rest := by
      refine hisot_rest.subset ?_ hC_disj
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨b, hb, rfl⟩
      exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp hb)))
    refine ⟨h_rest.trans h_a, hisot_rest'.trans hisot_a', ?_⟩
    intro b hb p
    change h_a (h_rest ((E b).toFun p)) = (E b).toFun ((H b).toFun 1 p)
    rcases List.mem_cons.mp hb with rfl | hb_rest
    · have hfix_rest : h_rest ((E b).toFun p) = (E b).toFun p := by
        apply hisot_rest.preserves.1
        intro S hS hmem
        rcases Finset.mem_image.mp hS with ⟨c, hc, rfl⟩
        have hcb : b ≠ c := fun hEq => ha_not (hEq ▸ List.mem_toFinset.mp hc)
        exact Set.disjoint_left.mp
          (hdisj b List.mem_cons_self c (List.mem_cons_of_mem b (List.mem_toFinset.mp hc)) hcb)
          ⟨p, rfl⟩ hmem
      rw [hfix_rest, hact_a]
    · rw [hact_rest b hb_rest p]
      apply hfix_a
      intro hmem
      have hba : a ≠ b := fun hEq => ha_not (hEq ▸ hb_rest)
      exact Set.disjoint_left.mp
        (hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hb_rest) hba)
        hmem ⟨(H b).toFun 1 p, rfl⟩

end SolidTorusEmb

/-! ## Part 3 (Section 4): Explicit 3D Bing Double, Whitehead Double, and Ramified Parallel Copies -/

/-! ### Helper Lemmas for Periodic Maps on `D² × ℝ` and Open Strips in `D² × S¹` -/

private lemma continuous_fract_periodic {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (g : α × ℝ → β)
    (hg_cont : ContinuousOn g (Set.univ ×ˢ Set.Icc (0 : ℝ) 1))
    (hg_per : ∀ a, g (a, 1) = g (a, 0)) :
    Continuous (fun p : α × ℝ => g (p.1, Int.fract p.2)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, s⟩
  let n : ℤ := ⌊s⌋
  have hfl : ∀ t : ℝ, (n : ℝ) ≤ t → t < (n : ℝ) + 1 → ⌊t⌋ = n := fun t ht1 ht2 =>
    Int.floor_eq_iff.mpr ⟨ht1, ht2⟩
  by_cases hgt : (n : ℝ) < s
  · have hlt : s < (n : ℝ) + 1 := Int.lt_floor_add_one s
    have hnbhd : Set.univ ×ˢ Set.Ioo (n : ℝ) ((n : ℝ) + 1) ∈ nhds (a, s) :=
      IsOpen.mem_nhds (isOpen_univ.prod isOpen_Ioo) ⟨trivial, hgt, hlt⟩
    have hev : (fun p : α × ℝ => g (p.1, Int.fract p.2)) =ᶠ[nhds (a, s)]
        (fun p : α × ℝ => g (p.1, p.2 - (n : ℝ))) := by
      filter_upwards [hnbhd] with p hp
      simp only [Int.fract, hfl p.2 hp.2.1.le hp.2.2]
    refine ContinuousAt.congr ?_ hev.symm
    have hmem : (a, s - (n : ℝ)) ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1 :=
      ⟨trivial, by linarith, by linarith⟩
    have hcont_g : ContinuousAt g (a, s - (n : ℝ)) :=
      hg_cont.continuousAt (mem_nhds_iff.mpr ⟨Set.univ ×ˢ Set.Ioo (0 : ℝ) 1,
        Set.prod_mono Set.Subset.rfl Set.Ioo_subset_Icc_self,
        isOpen_univ.prod isOpen_Ioo, hmem⟩)
    have hlin : ContinuousAt (fun p : α × ℝ => (p.1, p.2 - (n : ℝ))) (a, s) :=
      (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousAt
    exact ContinuousAt.comp (f := fun p : α × ℝ => (p.1, p.2 - (n : ℝ))) (g := g) hcont_g hlin
  · have hsEq : s = (n : ℝ) := le_antisymm (le_of_not_gt hgt) (Int.floor_le s)
    have hleft : ContinuousOn (fun p : α × ℝ => g (p.1, Int.fract p.2))
        (Set.univ ×ˢ Set.Icc ((n : ℝ) - 1) (n : ℝ)) := by
      have heq : Set.EqOn (fun p : α × ℝ => g (p.1, Int.fract p.2))
          (fun p : α × ℝ => g (p.1, p.2 - ((n - 1 : ℤ) : ℝ)))
          (Set.univ ×ˢ Set.Icc ((n : ℝ) - 1) (n : ℝ)) := by
        rintro ⟨b, t⟩ ⟨_, ht1, ht2⟩
        dsimp only
        rcases eq_or_lt_of_le ht2 with rfl | hlt
        · have h1 : Int.fract (n : ℝ) = 0 := Int.fract_intCast n
          have h2 : (n : ℝ) - ((n - 1 : ℤ) : ℝ) = 1 := by push_cast; ring
          rw [h1, h2, hg_per]
        · have hfl1 : ⌊t⌋ = n - 1 :=
            Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
          simp [Int.fract, hfl1]
      refine ContinuousOn.congr ?_ heq
      have hlin : ContinuousOn (fun p : α × ℝ => (p.1, p.2 - ((n - 1 : ℤ) : ℝ)))
          (Set.univ ×ˢ Set.Icc ((n : ℝ) - 1) (n : ℝ)) :=
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
      refine hg_cont.comp hlin ?_
      rintro ⟨b, t⟩ ⟨_, ht1, ht2⟩
      exact ⟨trivial, by push_cast; linarith, by push_cast; linarith⟩
    have hright : ContinuousOn (fun p : α × ℝ => g (p.1, Int.fract p.2))
        (Set.univ ×ˢ Set.Icc (n : ℝ) ((n : ℝ) + 1)) := by
      have heq : Set.EqOn (fun p : α × ℝ => g (p.1, Int.fract p.2))
          (fun p : α × ℝ => g (p.1, p.2 - (n : ℝ)))
          (Set.univ ×ˢ Set.Icc (n : ℝ) ((n : ℝ) + 1)) := by
        rintro ⟨b, t⟩ ⟨_, ht1, ht2⟩
        dsimp only
        rcases eq_or_lt_of_le ht2 with rfl | hlt
        · have h1 : Int.fract ((n : ℝ) + 1) = 0 := by
            have : (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) := by push_cast; ring
            rw [this, Int.fract_intCast]
          have h2 : (n : ℝ) + 1 - (n : ℝ) = 1 := by ring
          rw [h1, h2, hg_per]
        · simp [Int.fract, hfl t ht1 hlt]
      refine ContinuousOn.congr ?_ heq
      have hlin : ContinuousOn (fun p : α × ℝ => (p.1, p.2 - (n : ℝ)))
          (Set.univ ×ˢ Set.Icc (n : ℝ) ((n : ℝ) + 1)) :=
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
      refine hg_cont.comp hlin ?_
      rintro ⟨b, t⟩ ⟨_, ht1, ht2⟩
      exact ⟨trivial, by linarith, by linarith⟩
    have hunion := hleft.union_of_isClosed hright
      (isClosed_univ.prod isClosed_Icc) (isClosed_univ.prod isClosed_Icc)
    have hsub : ((Set.univ : Set α) ×ˢ Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1)) ⊆
        ((Set.univ : Set α) ×ˢ Set.Icc ((n : ℝ) - 1) (n : ℝ)) ∪
          ((Set.univ : Set α) ×ˢ Set.Icc (n : ℝ) ((n : ℝ) + 1)) := by
      rintro ⟨b, t⟩ ⟨_, ht1, ht2⟩
      rcases le_total t (n : ℝ) with hle | hge
      · exact Or.inl ⟨trivial, ht1, hle⟩
      · exact Or.inr ⟨trivial, hge, ht2⟩
    have hnbhd : ((Set.univ : Set α) ×ˢ Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1)) ∈ nhds (a, s) := by
      rw [mem_nhds_iff]
      refine ⟨(Set.univ : Set α) ×ˢ Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 1),
        Set.prod_mono Set.Subset.rfl Set.Ioo_subset_Icc_self,
        isOpen_univ.prod isOpen_Ioo, ⟨trivial, by linarith, by linarith⟩⟩
    exact (hunion.mono hsub).continuousAt hnbhd

/-- Descend a 1-periodic continuous map `F : ClosedUnitBall 2 × ℝ → SolidTorus` to a continuous map
`SolidTorus → SolidTorus`. -/
private noncomputable def liftSolidTorusMap
    (F : ClosedUnitBall 2 × ℝ → SolidTorus)
    (hF_per : ∀ z s, F (z, s + 1) = F (z, s)) : SolidTorus → SolidTorus :=
  fun p =>
    letI : Setoid ℝ := QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ))
    Quotient.lift (fun s => F (p.1, s)) (fun s₁ s₂ (h : s₁ ≈ s₂) => by
      change (QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ))) s₁ s₂ at h
      rw [QuotientAddGroup.leftRel_apply] at h
      rcases AddSubgroup.mem_zmultiples_iff.mp h with ⟨k, hk⟩
      have hs : s₂ = s₁ + (k : ℝ) := by
        have : s₂ - s₁ = (k : ℝ) := by simpa [zsmul_eq_mul, sub_eq_neg_add] using hk.symm
        linarith
      have hper_int : ∀ (n : ℤ) (s : ℝ), F (p.1, s + n) = F (p.1, s) := by
        intro n
        induction n using Int.induction_on with
        | zero => intro s; simp
        | succ m ih =>
          intro s
          push_cast at ih ⊢
          rw [show s + ((m : ℝ) + 1) = (s + (m : ℝ)) + 1 by ring, hF_per, ih]
        | pred m ih =>
          intro s
          push_cast at ih ⊢
          have h1 := hF_per p.1 (s + (-(m : ℝ) - 1))
          have h2 : s + (-(m : ℝ) - 1) + 1 = s + -(m : ℝ) := by ring
          rw [h2] at h1
          exact h1.symm.trans (ih s)
      rw [hs, hper_int]) (eCircle.symm p.2)

private lemma liftSolidTorusMap_apply
    (F : ClosedUnitBall 2 × ℝ → SolidTorus)
    (hF_per : ∀ z s, F (z, s + 1) = F (z, s))
    (z : ClosedUnitBall 2) (s : ℝ) :
    liftSolidTorusMap F hF_per (z, circleOfPhase s) = F (z, s) := by
  change liftSolidTorusMap F hF_per (z, eCircle (s : AddCircle (1 : ℝ))) = F (z, s)
  unfold liftSolidTorusMap
  simp only [Homeomorph.symm_apply_apply]
  rfl

private lemma continuous_liftSolidTorusMap
    (F : ClosedUnitBall 2 × ℝ → SolidTorus)
    (hF_cont : Continuous F)
    (hF_per : ∀ z s, F (z, s + 1) = F (z, s)) :
    Continuous (liftSolidTorusMap F hF_per) := by
  let q : ClosedUnitBall 2 × ℝ → ClosedUnitBall 2 × AddCircle (1 : ℝ) :=
    Prod.map id QuotientAddGroup.mk
  have hq_quot : Topology.IsQuotientMap q :=
    (IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe).isQuotientMap
      (continuous_id.prodMap continuous_quot_mk)
      (Function.surjective_id.prodMap Quotient.exists_rep)
  let G : ClosedUnitBall 2 × AddCircle (1 : ℝ) → SolidTorus :=
    fun p => liftSolidTorusMap F hF_per (p.1, eCircle p.2)
  have hG_comp : Continuous (G ∘ q) := by
    have heq : G ∘ q = F := by
      funext ⟨z, s⟩
      exact liftSolidTorusMap_apply F hF_per z s
    rwa [heq]
  have hG_cont : Continuous G := hq_quot.continuous_iff.mpr hG_comp
  have heq2 : liftSolidTorusMap F hF_per = G ∘ Prod.map id eCircle.symm := by
    funext ⟨z, w⟩
    simp [G]
  rw [heq2]
  exact hG_cont.comp (continuous_id.prodMap eCircle.symm.continuous)

/-- Openness of angular strips `{p : SolidTorus | ∃ θ ∈ (a, b), circleOfPhase θ = p.2 ∧ P p.1 θ}`. -/
private lemma isOpen_circleStrip (a b : ℝ) {P : ClosedUnitBall 2 → ℝ → Prop}
    (hP : IsOpen {q : ClosedUnitBall 2 × ℝ | q.2 ∈ Set.Ioo a b ∧ P q.1 q.2}) :
    IsOpen {p : SolidTorus | ∃ θ ∈ Set.Ioo a b, circleOfPhase θ = p.2 ∧ P p.1 θ} := by
  let φ : ClosedUnitBall 2 × ℝ → SolidTorus :=
    Prod.map id (fun s => eCircle (s : AddCircle (1 : ℝ)))
  have hφ_open : IsOpenMap φ :=
    IsOpenMap.id.prodMap (eCircle.isOpenMap.comp QuotientAddGroup.isOpenMap_coe)
  have heq : φ '' {q : ClosedUnitBall 2 × ℝ | q.2 ∈ Set.Ioo a b ∧ P q.1 q.2} =
      {p : SolidTorus | ∃ θ ∈ Set.Ioo a b, circleOfPhase θ = p.2 ∧ P p.1 θ} := by
    ext ⟨z, w⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, φ, Prod.map_apply, id_eq, eCircle_coe]
    constructor
    · rintro ⟨z', θ, ⟨hθ, hP'⟩, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨θ, hθ, rfl, hP'⟩
    · rintro ⟨θ, hθ, rfl, hP'⟩
      exact ⟨z, θ, ⟨hθ, hP'⟩, rfl⟩
  rw [← heq]
  exact hφ_open _ hP

/-! ### Ramified Parallel Copies `parallelCopy` -/

private noncomputable def parallelCenter (n : ℕ) (i : Fin n) : ℝ :=
  (2 * (i.val : ℝ) + 1) / (2 * (n : ℝ)) - 1 / 2

private noncomputable def parallelRadius (n : ℕ) : ℝ :=
  1 / (4 * (n : ℝ))

private lemma parallelCopy_norm_lt_half {n : ℕ} (hn : 0 < n) (i : Fin n) (z : ClosedUnitBall 2) :
    ‖mkEuc2 (parallelCenter n i + parallelRadius n * (z : Euc 2) 0)
        (parallelRadius n * (z : Euc 2) 1)‖ < 1 / 2 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hi1 : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
  have hzsq : (z : Euc 2) 0 ^ 2 + (z : Euc 2) 1 ^ 2 ≤ 1 := by
    have hle := norm_closedUnitBall2 z
    rw [← norm_sq_euc2]
    nlinarith [norm_nonneg (z : Euc 2)]
  have hz0 : |(z : Euc 2) 0| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have hc_abs : |parallelCenter n i| ≤ 1 / 2 - 1 / (2 * (n : ℝ)) := by
    unfold parallelCenter
    rw [abs_le]
    have hlow : (1 : ℝ) / (2 * (n : ℝ)) ≤ (2 * (i.val : ℝ) + 1) / (2 * (n : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hhi : (2 * (i.val : ℝ) + 1) / (2 * (n : ℝ)) ≤ 1 - 1 / (2 * (n : ℝ)) := by
      have : 1 - 1 / (2 * (n : ℝ)) = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := by field_simp
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    constructor <;> linarith
  have hx_abs : |parallelCenter n i + parallelRadius n * (z : Euc 2) 0| ≤
      1 / 2 - 1 / (4 * (n : ℝ)) := by
    have hr : parallelRadius n = 1 / (4 * (n : ℝ)) := rfl
    have htri := abs_add_le (parallelCenter n i) (parallelRadius n * (z : Euc 2) 0)
    have hprod : |parallelRadius n * (z : Euc 2) 0| ≤ 1 / (4 * (n : ℝ)) := by
      rw [hr, abs_mul, abs_of_pos (by positivity)]
      have hpos : (0 : ℝ) < 1 / (4 * (n : ℝ)) := by positivity
      nlinarith
    have hhalf : 1 / (2 * (n : ℝ)) = 2 * (1 / (4 * (n : ℝ))) := by field_simp; ring
    linarith
  have hsq : ‖mkEuc2 (parallelCenter n i + parallelRadius n * (z : Euc 2) 0)
        (parallelRadius n * (z : Euc 2) 1)‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    rw [norm_sq_mkEuc2]
    have hxsq : (parallelCenter n i + parallelRadius n * (z : Euc 2) 0) ^ 2 ≤
        (1 / 2 - 1 / (4 * (n : ℝ))) ^ 2 := by
      rw [← sq_abs]
      have hnn : 0 ≤ 1 / 2 - 1 / (4 * (n : ℝ)) := by
        have : 1 / (4 * (n : ℝ)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
          linarith
        linarith
      exact pow_le_pow_left₀ (abs_nonneg _) hx_abs 2
    have hysq : (parallelRadius n * (z : Euc 2) 1) ^ 2 ≤ (1 / (4 * (n : ℝ))) ^ 2 := by
      have hy1 : (z : Euc 2) 1 ^ 2 ≤ 1 := by nlinarith
      have : (parallelRadius n * (z : Euc 2) 1) ^ 2 = (1 / (4 * (n : ℝ))) ^ 2 * (z : Euc 2) 1 ^ 2 := by
        unfold parallelRadius; ring
      rw [this]
      nlinarith [sq_nonneg (1 / (4 * (n : ℝ)))]
    have hpos : 0 < (2 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2) := div_pos (by linarith) (by positivity)
    have halg : (1 / 2 - 1 / (4 * (n : ℝ))) ^ 2 + (1 / (4 * (n : ℝ))) ^ 2 =
        (1 / 2 : ℝ) ^ 2 - (2 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2) := by
      field_simp; ring
    linarith
  nlinarith [norm_nonneg (mkEuc2 (parallelCenter n i + parallelRadius n * (z : Euc 2) 0)
    (parallelRadius n * (z : Euc 2) 1))]

private noncomputable def parallelCopyFun (n : ℕ) (hn : 0 < n) (i : Fin n) (p : SolidTorus) :
    SolidTorus :=
  (⟨mkEuc2 (parallelCenter n i + parallelRadius n * (p.1 : Euc 2) 0)
      (parallelRadius n * (p.1 : Euc 2) 1), by
    show mkEuc2 _ _ ∈ Metric.closedBall (0 : Euc 2) 1
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [parallelCopy_norm_lt_half hn i p.1]⟩, p.2)

/-- `n` pairwise disjoint parallel copies of `SolidTorus` embedded in `SolidTorus` preserving the
`S¹`-coordinate identically (used for ramification of Bing and Whitehead doubles). -/
noncomputable def parallelCopy (n : ℕ) (hn : 0 < n) (i : Fin n) : SolidTorusEmb where
  toFun := parallelCopyFun n hn i
  continuous_toFun := by
    refine (Continuous.subtype_mk ?_ _).prodMk continuous_snd
    have hc0 : Continuous (fun p : SolidTorus => (p.1 : Euc 2) 0) :=
      (continuous_euc2_coord 0).comp (continuous_subtype_val.comp continuous_fst)
    have hc1 : Continuous (fun p : SolidTorus => (p.1 : Euc 2) 1) :=
      (continuous_euc2_coord 1).comp (continuous_subtype_val.comp continuous_fst)
    exact continuous_mkEuc2.comp
      ((continuous_const.add (continuous_const.mul hc0)).prodMk (continuous_const.mul hc1))
  injective := by
    rintro ⟨z₁, w₁⟩ ⟨z₂, w₂⟩ h
    have hw : w₁ = w₂ := congrArg Prod.snd h
    subst hw
    have hrpos : 0 < parallelRadius n := by
      unfold parallelRadius; positivity
    have h0 : parallelCenter n i + parallelRadius n * (z₁ : Euc 2) 0 =
        parallelCenter n i + parallelRadius n * (z₂ : Euc 2) 0 :=
      congrArg (fun p : SolidTorus => (p.1 : Euc 2) 0) h
    have h1 : parallelRadius n * (z₁ : Euc 2) 1 = parallelRadius n * (z₂ : Euc 2) 1 :=
      congrArg (fun p : SolidTorus => (p.1 : Euc 2) 1) h
    have hz0 : (z₁ : Euc 2) 0 = (z₂ : Euc 2) 0 := mul_left_cancel₀ hrpos.ne' (by linarith)
    have hz1 : (z₁ : Euc 2) 1 = (z₂ : Euc 2) 1 := mul_left_cancel₀ hrpos.ne' h1
    refine Prod.ext (Subtype.ext ?_) rfl
    ext k
    fin_cases k
    · exact hz0
    · exact hz1
  isOpen_image_int := by
    have hrpos : 0 < parallelRadius n := by unfold parallelRadius; positivity
    have heq : parallelCopyFun n hn i '' intSolidTorus =
        {q : SolidTorus |
          ((q.1 : Euc 2) 0 - parallelCenter n i) ^ 2 + ((q.1 : Euc 2) 1) ^ 2 <
            (parallelRadius n) ^ 2} := by
      ext ⟨z, w⟩
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨z₀, w₀⟩, hz₀, hEq⟩
        have hlt : ‖(z₀ : Euc 2)‖ < 1 := by
          have h : (z₀ : Euc 2) ∈ Metric.ball (0 : Euc 2) 1 := hz₀
          rwa [Metric.mem_ball, dist_zero_right] at h
        have hz₀sq : (z₀ : Euc 2) 0 ^ 2 + (z₀ : Euc 2) 1 ^ 2 < 1 := by
          rw [← norm_sq_euc2]; nlinarith [norm_nonneg (z₀ : Euc 2)]
        have h0 : (z : Euc 2) 0 = parallelCenter n i + parallelRadius n * (z₀ : Euc 2) 0 :=
          (congrArg (fun p : SolidTorus => (p.1 : Euc 2) 0) hEq).symm
        have h1 : (z : Euc 2) 1 = parallelRadius n * (z₀ : Euc 2) 1 :=
          (congrArg (fun p : SolidTorus => (p.1 : Euc 2) 1) hEq).symm
        rw [h0, h1]
        have halg : (parallelCenter n i + parallelRadius n * (z₀ : Euc 2) 0 - parallelCenter n i) ^ 2 +
            (parallelRadius n * (z₀ : Euc 2) 1) ^ 2 =
            (parallelRadius n) ^ 2 * ((z₀ : Euc 2) 0 ^ 2 + (z₀ : Euc 2) 1 ^ 2) := by ring
        rw [halg]
        nlinarith [sq_pos_of_pos hrpos]
      · intro hlt
        let x₀ : ℝ := ((z : Euc 2) 0 - parallelCenter n i) / parallelRadius n
        let y₀ : ℝ := (z : Euc 2) 1 / parallelRadius n
        have hsq : x₀ ^ 2 + y₀ ^ 2 < 1 := by
          have : x₀ ^ 2 + y₀ ^ 2 =
              (((z : Euc 2) 0 - parallelCenter n i) ^ 2 + ((z : Euc 2) 1) ^ 2) /
                (parallelRadius n) ^ 2 := by
            dsimp [x₀, y₀]; ring
          rw [this, div_lt_one (sq_pos_of_pos hrpos)]
          exact hlt
        let z₀ : ClosedUnitBall 2 := ⟨mkEuc2 x₀ y₀, by
          show mkEuc2 x₀ y₀ ∈ Metric.closedBall (0 : Euc 2) 1
          rw [Metric.mem_closedBall, dist_zero_right]
          have h1 : ‖mkEuc2 x₀ y₀‖ ^ 2 < 1 := by rwa [norm_sq_mkEuc2]
          nlinarith [norm_nonneg (mkEuc2 x₀ y₀)]⟩
        refine ⟨(z₀, w), ?_, ?_⟩
        · rw [mem_intSolidTorus_iff]
          have h1 : ‖(z₀ : Euc 2)‖ ^ 2 < 1 := by
            change ‖mkEuc2 x₀ y₀‖ ^ 2 < 1
            rwa [norm_sq_mkEuc2]
          nlinarith [norm_nonneg (z₀ : Euc 2)]
        · refine Prod.ext (Subtype.ext ?_) rfl
          ext k
          fin_cases k
          · change parallelCenter n i + parallelRadius n * x₀ = (z : Euc 2) 0
            dsimp [x₀]; field_simp [hrpos.ne']; ring
          · change parallelRadius n * y₀ = (z : Euc 2) 1
            dsimp [y₀]; field_simp [hrpos.ne']
    rw [heq]
    have hc0 : Continuous (fun q : SolidTorus => (q.1 : Euc 2) 0) :=
      (continuous_euc2_coord 0).comp (continuous_subtype_val.comp continuous_fst)
    have hc1 : Continuous (fun q : SolidTorus => (q.1 : Euc 2) 1) :=
      (continuous_euc2_coord 1).comp (continuous_subtype_val.comp continuous_fst)
    exact isOpen_lt
      (((hc0.sub continuous_const).pow 2).add (hc1.pow 2)) continuous_const

@[simp] lemma parallelCopy_snd {n : ℕ} (hn : 0 < n) (i : Fin n) (p : SolidTorus) :
    ((parallelCopy n hn i).toFun p).2 = p.2 := rfl

lemma parallelCopy_range_subset_int {n : ℕ} (hn : 0 < n) (i : Fin n) :
    Set.range (parallelCopy n hn i).toFun ⊆ intSolidTorus := by
  rintro _ ⟨p, rfl⟩
  rw [mem_intSolidTorus_iff]
  change ‖mkEuc2 (parallelCenter n i + parallelRadius n * (p.1 : Euc 2) 0)
      (parallelRadius n * (p.1 : Euc 2) 1)‖ < 1
  linarith [parallelCopy_norm_lt_half hn i p.1]

lemma disjoint_range_parallelCopy {n : ℕ} (hn : 0 < n) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (Set.range (parallelCopy n hn i).toFun) (Set.range (parallelCopy n hn j).toFun) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
  have h0 : parallelCenter n i + parallelRadius n * (p₁.1 : Euc 2) 0 =
      parallelCenter n j + parallelRadius n * (p₂.1 : Euc 2) 0 :=
    (congrArg (fun p : SolidTorus => (p.1 : Euc 2) 0) hEq).symm
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiff : 1 / (n : ℝ) ≤ |parallelCenter n i - parallelCenter n j| := by
    have hc : parallelCenter n i - parallelCenter n j = ((i.val : ℝ) - (j.val : ℝ)) / (n : ℝ) := by
      unfold parallelCenter; field_simp; ring
    rw [hc, abs_div, abs_of_pos hnR]
    refine div_le_div_of_nonneg_right ?_ hnR.le
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hz1 : |(p₁.1 : Euc 2) 0| ≤ 1 := by
    have hle := norm_closedUnitBall2 p₁.1
    have hsq : (p₁.1 : Euc 2) 0 ^ 2 + (p₁.1 : Euc 2) 1 ^ 2 ≤ 1 := by
      rw [← norm_sq_euc2]; nlinarith [norm_nonneg (p₁.1 : Euc 2)]
    rw [abs_le]; constructor <;> nlinarith
  have hz2 : |(p₂.1 : Euc 2) 0| ≤ 1 := by
    have hle := norm_closedUnitBall2 p₂.1
    have hsq : (p₂.1 : Euc 2) 0 ^ 2 + (p₂.1 : Euc 2) 1 ^ 2 ≤ 1 := by
      rw [← norm_sq_euc2]; nlinarith [norm_nonneg (p₂.1 : Euc 2)]
    rw [abs_le]; constructor <;> nlinarith
  have h1 : |parallelCenter n i - parallelCenter n j| ≤ 2 * parallelRadius n := by
    have heq : parallelCenter n i - parallelCenter n j =
        parallelRadius n * ((p₂.1 : Euc 2) 0 - (p₁.1 : Euc 2) 0) := by linarith
    rw [heq, abs_mul, abs_of_pos (by unfold parallelRadius; positivity)]
    have htri : |(p₂.1 : Euc 2) 0 - (p₁.1 : Euc 2) 0| ≤ 2 := by
      calc
        |(p₂.1 : Euc 2) 0 - (p₁.1 : Euc 2) 0|
          ≤ |(p₂.1 : Euc 2) 0| + |(p₁.1 : Euc 2) 0| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hz2 hz1
        _ = 2 := by norm_num
    have hrpos : 0 ≤ parallelRadius n := by unfold parallelRadius; positivity
    nlinarith
  have hcontra : 1 / (n : ℝ) ≤ 2 * (1 / (4 * (n : ℝ))) := hdiff.trans h1
  have hhalf : 2 * (1 / (4 * (n : ℝ))) = 1 / (2 * (n : ℝ)) := by field_simp; ring
  rw [hhalf] at hcontra
  have hpos : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
  have h2 : 1 / (n : ℝ) = 2 * (1 / (2 * (n : ℝ))) := by field_simp
  linarith

/-! ### Explicit 3D Bing Double (`bingL`, `bingSwap`, `bingR`) -/

private noncomputable def bingLRho (z : ClosedUnitBall 2) : ℝ :=
  3 / 16 + (1 / 64) * (z : Euc 2) 1

private lemma bingLRho_bounds (z : ClosedUnitBall 2) :
    11 / 64 ≤ bingLRho z ∧ bingLRho z ≤ 13 / 64 := by
  have hle := norm_closedUnitBall2 z
  have hsq : (z : Euc 2) 0 ^ 2 + (z : Euc 2) 1 ^ 2 ≤ 1 := by
    rw [← norm_sq_euc2]; nlinarith [norm_nonneg (z : Euc 2)]
  have hy : -1 ≤ (z : Euc 2) 1 ∧ (z : Euc 2) 1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  unfold bingLRho
  constructor <;> linarith

private lemma norm_mkEuc2_le_half_of_bounds {x y : ℝ} (hx : |x| ≤ 1 / 64) (hy : |y| ≤ 13 / 64) :
    ‖mkEuc2 x y‖ ≤ 1 / 2 := by
  have hsq : ‖mkEuc2 x y‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [norm_sq_mkEuc2]
    have hx2 : x ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hy2 : y ^ 2 ≤ (13 / 64 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    linarith
  nlinarith [norm_nonneg (mkEuc2 x y)]

private noncomputable def bingLCoords (z : ClosedUnitBall 2) (u : ℝ) : ℝ × ℝ × ℝ :=
  let x := (1 / 64) * (z : Euc 2) 0
  let ρ := bingLRho z
  if u ≤ 1 / 4 then
    (x, ρ, 1 / 8 + u)
  else if u ≤ 1 / 2 then
    (x, ρ * Real.cos (4 * Real.pi * (u - 1 / 4)), 3 / 8 + ρ * Real.sin (4 * Real.pi * (u - 1 / 4)))
  else if u ≤ 3 / 4 then
    (x, -ρ, 3 / 8 - (u - 1 / 2))
  else
    (x, -ρ * Real.cos (4 * Real.pi * (u - 3 / 4)), 1 / 8 - ρ * Real.sin (4 * Real.pi * (u - 3 / 4)))

private lemma bingLCoords_seg0 (z : ClosedUnitBall 2) {u : ℝ} (h : u ≤ 1 / 4) :
    bingLCoords z u = ((1 / 64) * (z : Euc 2) 0, bingLRho z, 1 / 8 + u) := by
  unfold bingLCoords
  rw [ite_eq_left h]

private lemma bingLCoords_seg1 (z : ClosedUnitBall 2) {u : ℝ} (h1 : 1 / 4 ≤ u) (h2 : u ≤ 1 / 2) :
    bingLCoords z u =
      ((1 / 64) * (z : Euc 2) 0,
        bingLRho z * Real.cos (4 * Real.pi * (u - 1 / 4)),
        3 / 8 + bingLRho z * Real.sin (4 * Real.pi * (u - 1 / 4))) := by
  rcases eq_or_lt_of_le h1 with rfl | hgt
  · unfold bingLCoords
    simp only [le_refl, ↓reduceIte, sub_self, mul_zero, Real.cos_zero, mul_one, Real.sin_zero,
      add_zero]
    norm_num
  · unfold bingLCoords
    rw [ite_eq_right (not_le.mpr hgt), ite_eq_left h2]

private lemma bingLCoords_seg2 (z : ClosedUnitBall 2) {u : ℝ} (h1 : 1 / 2 ≤ u) (h2 : u ≤ 3 / 4) :
    bingLCoords z u = ((1 / 64) * (z : Euc 2) 0, -bingLRho z, 3 / 8 - (u - 1 / 2)) := by
  rcases eq_or_lt_of_le h1 with rfl | hgt
  · unfold bingLCoords
    rw [ite_eq_right (by norm_num : ¬ (1 / 2 : ℝ) ≤ 1 / 4), ite_eq_left le_rfl]
    have hpi : 4 * Real.pi * ((1 / 2 : ℝ) - 1 / 4) = Real.pi := by ring
    rw [hpi, Real.cos_pi, Real.sin_pi]
    ring_nf
  · unfold bingLCoords
    rw [ite_eq_right (by linarith : ¬ u ≤ 1 / 4), ite_eq_right (not_le.mpr hgt), ite_eq_left h2]

private lemma bingLCoords_seg3 (z : ClosedUnitBall 2) {u : ℝ} (h1 : 3 / 4 ≤ u) :
    bingLCoords z u =
      ((1 / 64) * (z : Euc 2) 0,
        -bingLRho z * Real.cos (4 * Real.pi * (u - 3 / 4)),
        1 / 8 - bingLRho z * Real.sin (4 * Real.pi * (u - 3 / 4))) := by
  rcases eq_or_lt_of_le h1 with rfl | hgt
  · unfold bingLCoords
    rw [ite_eq_right (by norm_num : ¬ (3 / 4 : ℝ) ≤ 1 / 4),
      ite_eq_right (by norm_num : ¬ (3 / 4 : ℝ) ≤ 1 / 2), ite_eq_left le_rfl]
    simp only [sub_self, mul_zero, Real.cos_zero, mul_one, Real.sin_zero, sub_zero]
    norm_num
  · unfold bingLCoords
    rw [ite_eq_right (by linarith : ¬ u ≤ 1 / 4),
      ite_eq_right (by linarith : ¬ u ≤ 1 / 2), ite_eq_right (not_le.mpr hgt)]

private lemma bingLCoords_norm_le_half (z : ClosedUnitBall 2) (u : ℝ) :
    ‖mkEuc2 (bingLCoords z u).1 (bingLCoords z u).2.1‖ ≤ 1 / 2 := by
  have hle := norm_closedUnitBall2 z
  have hsq : (z : Euc 2) 0 ^ 2 + (z : Euc 2) 1 ^ 2 ≤ 1 := by
    rw [← norm_sq_euc2]; nlinarith [norm_nonneg (z : Euc 2)]
  have hx : |(1 / 64) * (z : Euc 2) 0| ≤ 1 / 64 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]
    have : |(z : Euc 2) 0| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    nlinarith
  have hρ := bingLRho_bounds z
  refine norm_mkEuc2_le_half_of_bounds ?_ ?_
  · unfold bingLCoords; split_ifs <;> exact hx
  · unfold bingLCoords
    split_ifs
    · rw [abs_of_pos (by linarith)]; exact hρ.2
    · rw [abs_mul, abs_of_pos (by linarith)]
      have hc := Real.abs_cos_le_one (4 * Real.pi * (u - 1 / 4))
      nlinarith
    · rw [abs_neg, abs_of_pos (by linarith)]; exact hρ.2
    · rw [abs_mul, abs_neg, abs_of_pos (by linarith)]
      have hc := Real.abs_cos_le_one (4 * Real.pi * (u - 3 / 4))
      nlinarith

private noncomputable def bingLBase (p : ClosedUnitBall 2 × ℝ) : SolidTorus :=
  let c := bingLCoords p.1 p.2
  (⟨mkEuc2 c.1 c.2.1, by
    show mkEuc2 c.1 c.2.1 ∈ Metric.closedBall (0 : Euc 2) 1
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [bingLCoords_norm_le_half p.1 p.2]⟩, circleOfPhase c.2.2)

private lemma bingLBase_per (z : ClosedUnitBall 2) : bingLBase (z, 1) = bingLBase (z, 0) := by
  have h1 : bingLCoords z 1 = bingLCoords z 0 := by
    rw [bingLCoords_seg3 z (by norm_num), bingLCoords_seg0 z (by norm_num)]
    have hpi : 4 * Real.pi * ((1 : ℝ) - 3 / 4) = Real.pi := by ring
    rw [hpi, Real.cos_pi, Real.sin_pi]
    ring_nf
  simp [bingLBase, h1]

private lemma continuousOn_bingLBase :
    ContinuousOn bingLBase (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hc0 : Continuous (fun p : ClosedUnitBall 2 × ℝ => (p.1 : Euc 2) 0) :=
    (continuous_euc2_coord 0).comp (continuous_subtype_val.comp continuous_fst)
  have hc1 : Continuous (fun p : ClosedUnitBall 2 × ℝ => (p.1 : Euc 2) 1) :=
    (continuous_euc2_coord 1).comp (continuous_subtype_val.comp continuous_fst)
  have hρ : Continuous (fun p : ClosedUnitBall 2 × ℝ => bingLRho p.1) :=
    continuous_const.add (continuous_const.mul hc1)
  have hmk : ∀ (fx fy fθ : ClosedUnitBall 2 × ℝ → ℝ),
      Continuous fx → Continuous fy → Continuous fθ →
      ∀ (S : Set (ClosedUnitBall 2 × ℝ)),
      (∀ p ∈ S, bingLCoords p.1 p.2 = (fx p, fy p, fθ p)) →
      ContinuousOn bingLBase S := by
    intro fx fy fθ hfx hfy hfθ S hEq
    rw [continuousOn_iff_continuous_domRestrict]
    refine (Continuous.subtype_mk ?_ _).prodMk ?_
    · have heq1 : (fun q : S => mkEuc2 (bingLCoords q.1.1 q.1.2).1 (bingLCoords q.1.1 q.1.2).2.1) =
          fun q : S => mkEuc2 (fx q.1) (fy q.1) := by
        funext ⟨p, hp⟩
        simp only [hEq p hp]
      rw [heq1]
      exact (continuous_mkEuc2.comp (hfx.prodMk hfy)).comp continuous_subtype_val
    · have heq2 : (fun q : S => circleOfPhase (bingLCoords q.1.1 q.1.2).2.2) =
          fun q : S => circleOfPhase (fθ q.1) := by
        funext ⟨p, hp⟩
        simp only [hEq p hp]
      rw [heq2]
      exact (continuous_circleOfPhase.comp hfθ).comp continuous_subtype_val
  have hs0 : ContinuousOn bingLBase (Set.univ ×ˢ Set.Icc (0 : ℝ) (1 / 4)) :=
    hmk _ _ _ (continuous_const.mul hc0) hρ (continuous_const.add continuous_snd) _
      fun p hp => bingLCoords_seg0 p.1 hp.2.2
  have hs1 : ContinuousOn bingLBase (Set.univ ×ˢ Set.Icc (1 / 4 : ℝ) (1 / 2)) :=
    hmk _ _ _ (continuous_const.mul hc0)
      (hρ.mul (Real.continuous_cos.comp (continuous_const.mul (continuous_snd.sub continuous_const))))
      (continuous_const.add (hρ.mul
        (Real.continuous_sin.comp (continuous_const.mul (continuous_snd.sub continuous_const)))))
      _ fun p hp => bingLCoords_seg1 p.1 hp.2.1 hp.2.2
  have hs2 : ContinuousOn bingLBase (Set.univ ×ˢ Set.Icc (1 / 2 : ℝ) (3 / 4)) :=
    hmk _ _ _ (continuous_const.mul hc0) hρ.neg
      (continuous_const.sub (continuous_snd.sub continuous_const)) _
      fun p hp => bingLCoords_seg2 p.1 hp.2.1 hp.2.2
  have hs3 : ContinuousOn bingLBase (Set.univ ×ˢ Set.Icc (3 / 4 : ℝ) 1) :=
    hmk _ _ _ (continuous_const.mul hc0)
      (hρ.neg.mul (Real.continuous_cos.comp (continuous_const.mul (continuous_snd.sub continuous_const))))
      (continuous_const.sub (hρ.mul
        (Real.continuous_sin.comp (continuous_const.mul (continuous_snd.sub continuous_const)))))
      _ fun p hp => bingLCoords_seg3 p.1 hp.2.1
  have hcl : ∀ a b : ℝ, IsClosed (Set.univ ×ˢ Set.Icc a b : Set (ClosedUnitBall 2 × ℝ)) :=
    fun _ _ => isClosed_univ.prod isClosed_Icc
  have h01 := hs0.union_of_isClosed hs1 (hcl _ _) (hcl _ _)
  have h23 := hs2.union_of_isClosed hs3 (hcl _ _) (hcl _ _)
  have hall := h01.union_of_isClosed h23
    ((hcl _ _).union (hcl _ _)) ((hcl _ _).union (hcl _ _))
  refine hall.mono ?_
  rintro ⟨z, u⟩ ⟨_, hu0, hu1⟩
  by_cases h1 : u ≤ 1 / 4
  · exact Or.inl (Or.inl ⟨trivial, hu0, h1⟩)
  · by_cases h2 : u ≤ 1 / 2
    · exact Or.inl (Or.inr ⟨trivial, le_of_not_ge h1, h2⟩)
    · by_cases h3 : u ≤ 3 / 4
      · exact Or.inr (Or.inl ⟨trivial, le_of_not_ge h2, h3⟩)
      · exact Or.inr (Or.inr ⟨trivial, le_of_not_ge h3, hu1⟩)

private noncomputable def bingLFun : SolidTorus → SolidTorus :=
  liftSolidTorusMap (fun p => bingLBase (p.1, Int.fract p.2))
    (fun z s => by simp [Int.fract_add_one])

private lemma bingLFun_apply (z : ClosedUnitBall 2) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    bingLFun (z, circleOfPhase u) = bingLBase (z, u) := by
  unfold bingLFun
  rw [liftSolidTorusMap_apply, Int.fract_eq_self.mpr ⟨hu0, hu1⟩]

private lemma bingLFun_apply_Icc (z : ClosedUnitBall 2) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    bingLFun (z, circleOfPhase u) = bingLBase (z, u) := by
  rcases eq_or_lt_of_le hu1 with rfl | hlt
  · have h0 : circleOfPhase (1 : ℝ) = circleOfPhase 0 := by
      simpa using circleOfPhase_add_one 0
    rw [h0, bingLFun_apply z le_rfl zero_lt_one, bingLBase_per]
  · exact bingLFun_apply z hu0 hlt

private lemma bingLCoords_theta_bounds (z : ClosedUnitBall 2) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    -5 / 64 ≤ (bingLCoords z u).2.2 ∧ (bingLCoords z u).2.2 ≤ 37 / 64 := by
  have hρ := bingLRho_bounds z
  by_cases h1 : u ≤ 1 / 4
  · rw [bingLCoords_seg0 z h1]; dsimp only; constructor <;> linarith
  · by_cases h2 : u ≤ 1 / 2
    · rw [bingLCoords_seg1 z (le_of_not_ge h1) h2]; dsimp only
      have hsin0 : 0 ≤ Real.sin (4 * Real.pi * (u - 1 / 4)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      have hsin1 : Real.sin (4 * Real.pi * (u - 1 / 4)) ≤ 1 := Real.sin_le_one _
      constructor <;> nlinarith
    · by_cases h3 : u ≤ 3 / 4
      · rw [bingLCoords_seg2 z (le_of_not_ge h2) h3]; dsimp only; constructor <;> linarith
      · rw [bingLCoords_seg3 z (le_of_not_ge h3)]; dsimp only
        have hsin0 : 0 ≤ Real.sin (4 * Real.pi * (u - 3 / 4)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
        have hsin1 : Real.sin (4 * Real.pi * (u - 3 / 4)) ≤ 1 := Real.sin_le_one _
        constructor <;> nlinarith

private lemma bingLCoords_stadium_eq (z : ClosedUnitBall 2) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let c := bingLCoords z u
    Real.sqrt (c.2.1 ^ 2 + (max (c.2.2 - 3 / 8) 0) ^ 2 + (max (1 / 8 - c.2.2) 0) ^ 2) =
      bingLRho z := by
  have hρ := bingLRho_bounds z
  have hρpos : 0 < bingLRho z := by linarith
  by_cases h1 : u ≤ 1 / 4
  · simp only [bingLCoords_seg0 z h1]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    simp [Real.sqrt_sq hρpos.le]
  · by_cases h2 : u ≤ 1 / 2
    · simp only [bingLCoords_seg1 z (le_of_not_ge h1) h2]
      have hsin0 : 0 ≤ Real.sin (4 * Real.pi * (u - 1 / 4)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      have hsub1 : 3 / 8 + bingLRho z * Real.sin (4 * Real.pi * (u - 1 / 4)) - 3 / 8 =
          bingLRho z * Real.sin (4 * Real.pi * (u - 1 / 4)) := by ring
      rw [hsub1, max_eq_left (mul_nonneg hρpos.le hsin0),
        max_eq_right (by nlinarith : 1 / 8 - (3 / 8 + bingLRho z * Real.sin (4 * Real.pi * (u - 1 / 4))) ≤ 0)]
      have hsq : (bingLRho z * Real.cos (4 * Real.pi * (u - 1 / 4))) ^ 2 +
          (bingLRho z * Real.sin (4 * Real.pi * (u - 1 / 4))) ^ 2 + 0 ^ 2 = bingLRho z ^ 2 := by
        have hcs := Real.cos_sq_add_sin_sq (4 * Real.pi * (u - 1 / 4))
        nlinarith
      rw [hsq, Real.sqrt_sq hρpos.le]
    · by_cases h3 : u ≤ 3 / 4
      · simp only [bingLCoords_seg2 z (le_of_not_ge h2) h3]
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]
        simp [Real.sqrt_sq hρpos.le]
      · simp only [bingLCoords_seg3 z (le_of_not_ge h3)]
        have hsin0 : 0 ≤ Real.sin (4 * Real.pi * (u - 3 / 4)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
        have hsub2 : 1 / 8 - (1 / 8 - bingLRho z * Real.sin (4 * Real.pi * (u - 3 / 4))) =
            bingLRho z * Real.sin (4 * Real.pi * (u - 3 / 4)) := by ring
        rw [max_eq_right (by nlinarith : 1 / 8 - bingLRho z * Real.sin (4 * Real.pi * (u - 3 / 4)) - 3 / 8 ≤ 0),
          hsub2, max_eq_left (mul_nonneg hρpos.le hsin0)]
        have hsq : (-bingLRho z * Real.cos (4 * Real.pi * (u - 3 / 4))) ^ 2 + 0 ^ 2 +
            (bingLRho z * Real.sin (4 * Real.pi * (u - 3 / 4))) ^ 2 = bingLRho z ^ 2 := by
          have hcs := Real.cos_sq_add_sin_sq (4 * Real.pi * (u - 3 / 4))
          nlinarith
        rw [hsq, Real.sqrt_sq hρpos.le]

private lemma bingLCoords_injective {z₁ z₂ : ClosedUnitBall 2} {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Set.Ico (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Ico (0 : ℝ) 1)
    (hEq : bingLCoords z₁ u₁ = bingLCoords z₂ u₂) :
    z₁ = z₂ ∧ u₁ = u₂ := by
  have hx : (bingLCoords z₁ u₁).1 = (bingLCoords z₂ u₂).1 := congrArg Prod.fst hEq
  have hy : (bingLCoords z₁ u₁).2.1 = (bingLCoords z₂ u₂).2.1 := congrArg (fun c => c.2.1) hEq
  have hθ : (bingLCoords z₁ u₁).2.2 = (bingLCoords z₂ u₂).2.2 := congrArg (fun c => c.2.2) hEq
  have hx0 : (z₁ : Euc 2) 0 = (z₂ : Euc 2) 0 := by
    have h1 : (bingLCoords z₁ u₁).1 = (1 / 64) * (z₁ : Euc 2) 0 := by
      unfold bingLCoords; split_ifs <;> rfl
    have h2 : (bingLCoords z₂ u₂).1 = (1 / 64) * (z₂ : Euc 2) 0 := by
      unfold bingLCoords; split_ifs <;> rfl
    linarith
  have hρ_eq : bingLRho z₁ = bingLRho z₂ := by
    have hs1 := bingLCoords_stadium_eq z₁ hu₁.1 hu₁.2.le
    have hs2 := bingLCoords_stadium_eq z₂ hu₂.1 hu₂.2.le
    rw [← hs1, ← hs2, hy, hθ]
  have hy0 : (z₁ : Euc 2) 1 = (z₂ : Euc 2) 1 := by
    unfold bingLRho at hρ_eq; linarith
  have hz_eq : z₁ = z₂ := by
    apply Subtype.ext; ext i; fin_cases i
    · exact hx0
    · exact hy0
  subst hz_eq
  refine ⟨rfl, ?_⟩
  have hρpos : 0 < bingLRho z₁ := by linarith [(bingLRho_bounds z₁).1]
  have hθ_case : ∀ {u : ℝ}, u ∈ Set.Ico (0 : ℝ) 1 →
      ((3 / 8 < (bingLCoords z₁ u).2.2 ↔ 1 / 4 < u ∧ u < 1 / 2) ∧
       ((bingLCoords z₁ u).2.2 < 1 / 8 ↔ 3 / 4 < u ∧ u < 1) ∧
       (1 / 8 ≤ (bingLCoords z₁ u).2.2 ∧ (bingLCoords z₁ u).2.2 ≤ 3 / 8 ∧ 0 < (bingLCoords z₁ u).2.1 ↔
          0 ≤ u ∧ u ≤ 1 / 4) ∧
       (1 / 8 ≤ (bingLCoords z₁ u).2.2 ∧ (bingLCoords z₁ u).2.2 ≤ 3 / 8 ∧ (bingLCoords z₁ u).2.1 < 0 ↔
          1 / 2 ≤ u ∧ u ≤ 3 / 4)) := by
    intro u hu
    by_cases h1 : u ≤ 1 / 4
    · rw [bingLCoords_seg0 z₁ h1]; dsimp only
      refine ⟨⟨by intro; linarith, by rintro ⟨_, _⟩; linarith⟩,
        ⟨by intro; linarith [hu.1], by rintro ⟨_, _⟩; linarith⟩,
        ⟨fun _ => ⟨hu.1, h1⟩, fun _ => ⟨by linarith [hu.1], by linarith, hρpos⟩⟩,
        ⟨by rintro ⟨_, _, hneg⟩; linarith, by rintro ⟨_, _⟩; linarith⟩⟩
    · by_cases h2 : u < 1 / 2
      · rw [bingLCoords_seg1 z₁ (le_of_not_ge h1) h2.le]; dsimp only
        have hsin_pos : 0 < Real.sin (4 * Real.pi * (u - 1 / 4)) :=
          Real.sin_pos_of_pos_of_lt_pi (by nlinarith only [Real.pi_pos, h1]) (by nlinarith only [Real.pi_pos, h2])
        have hgt : 3 / 8 < 3 / 8 + bingLRho z₁ * Real.sin (4 * Real.pi * (u - 1 / 4)) := by
          nlinarith only [hρpos, hsin_pos]
        refine ⟨⟨fun _ => ⟨lt_of_not_ge h1, h2⟩, fun _ => hgt⟩,
          ⟨by intro; linarith, by rintro ⟨_, _⟩; linarith⟩,
          ⟨by rintro ⟨_, hle, _⟩; linarith, by rintro ⟨_, _⟩; linarith⟩,
          ⟨by rintro ⟨_, hle, _⟩; linarith, by rintro ⟨_, _⟩; linarith⟩⟩
      · by_cases h3 : u ≤ 3 / 4
        · rw [bingLCoords_seg2 z₁ (le_of_not_gt h2) h3]; dsimp only
          refine ⟨⟨by intro; linarith, by rintro ⟨_, _⟩; linarith⟩,
            ⟨by intro; linarith, by rintro ⟨_, _⟩; linarith⟩,
            ⟨by rintro ⟨_, _, hpos⟩; linarith, by rintro ⟨_, _⟩; linarith⟩,
            ⟨fun _ => ⟨le_of_not_gt h2, h3⟩, fun _ => ⟨by linarith, by linarith [le_of_not_gt h2], by linarith⟩⟩⟩
        · rw [bingLCoords_seg3 z₁ (le_of_not_ge h3)]; dsimp only
          have hsin_pos : 0 < Real.sin (4 * Real.pi * (u - 3 / 4)) :=
            Real.sin_pos_of_pos_of_lt_pi (by nlinarith only [Real.pi_pos, h3]) (by nlinarith only [Real.pi_pos, hu.2])
          have hlt : 1 / 8 - bingLRho z₁ * Real.sin (4 * Real.pi * (u - 3 / 4)) < 1 / 8 := by
            nlinarith only [hρpos, hsin_pos]
          refine ⟨⟨by intro; linarith, by rintro ⟨_, _⟩; linarith⟩,
            ⟨fun _ => ⟨lt_of_not_ge h3, hu.2⟩, fun _ => hlt⟩,
            ⟨by rintro ⟨hle, _, _⟩; linarith, by rintro ⟨_, _⟩; linarith⟩,
            ⟨by rintro ⟨hle, _, _⟩; linarith, by rintro ⟨_, _⟩; linarith⟩⟩
  by_cases ha : 3 / 8 < (bingLCoords z₁ u₁).2.2
  · have h1 := (hθ_case hu₁).1.mp ha
    have h2 := (hθ_case hu₂).1.mp (hθ ▸ ha)
    rw [bingLCoords_seg1 z₁ h1.1.le h1.2.le, bingLCoords_seg1 z₁ h2.1.le h2.2.le] at hy
    dsimp only at hy
    have hcos : Real.cos (4 * Real.pi * (u₁ - 1 / 4)) = Real.cos (4 * Real.pi * (u₂ - 1 / 4)) :=
      mul_left_cancel₀ hρpos.ne' hy
    have hangle : 4 * Real.pi * (u₁ - 1 / 4) = 4 * Real.pi * (u₂ - 1 / 4) :=
      Real.injOn_cos ⟨by nlinarith only [Real.pi_pos, h1.1], by nlinarith only [Real.pi_pos, h1.2]⟩
        ⟨by nlinarith only [Real.pi_pos, h2.1], by nlinarith only [Real.pi_pos, h2.2]⟩ hcos
    have h4pi : 4 * Real.pi ≠ 0 := by positivity
    have := mul_left_cancel₀ h4pi hangle
    linarith
  · by_cases hb : (bingLCoords z₁ u₁).2.2 < 1 / 8
    · have h1 := (hθ_case hu₁).2.1.mp hb
      have h2 := (hθ_case hu₂).2.1.mp (hθ ▸ hb)
      rw [bingLCoords_seg3 z₁ h1.1.le, bingLCoords_seg3 z₁ h2.1.le] at hy
      dsimp only at hy
      have hcos : Real.cos (4 * Real.pi * (u₁ - 3 / 4)) = Real.cos (4 * Real.pi * (u₂ - 3 / 4)) :=
        mul_left_cancel₀ (neg_ne_zero.mpr hρpos.ne') hy
      have hangle : 4 * Real.pi * (u₁ - 3 / 4) = 4 * Real.pi * (u₂ - 3 / 4) :=
        Real.injOn_cos ⟨by nlinarith only [Real.pi_pos, h1.1], by nlinarith only [Real.pi_pos, h1.2]⟩
          ⟨by nlinarith only [Real.pi_pos, h2.1], by nlinarith only [Real.pi_pos, h2.2]⟩ hcos
      have h4pi : 4 * Real.pi ≠ 0 := by positivity
      have := mul_left_cancel₀ h4pi hangle
      linarith
    · have hmid1 : 1 / 8 ≤ (bingLCoords z₁ u₁).2.2 := le_of_not_gt hb
      have hmid2 : (bingLCoords z₁ u₁).2.2 ≤ 3 / 8 := le_of_not_gt ha
      have hyne : (bingLCoords z₁ u₁).2.1 ≠ 0 := by
        intro hy0'
        have hs := bingLCoords_stadium_eq z₁ hu₁.1 hu₁.2.le
        dsimp only at hs
        rw [hy0', max_eq_right (by linarith), max_eq_right (by linarith)] at hs
        simp at hs
        linarith
      rcases lt_or_gt_of_ne hyne with hyneg | hypos
      · have h1 := (hθ_case hu₁).2.2.2.mp ⟨hmid1, hmid2, hyneg⟩
        have h2 := (hθ_case hu₂).2.2.2.mp ⟨hθ ▸ hmid1, hθ ▸ hmid2, hy ▸ hyneg⟩
        rw [bingLCoords_seg2 z₁ h1.1 h1.2, bingLCoords_seg2 z₁ h2.1 h2.2] at hθ
        dsimp only at hθ
        linarith
      · have h1 := (hθ_case hu₁).2.2.1.mp ⟨hmid1, hmid2, hypos⟩
        have h2 := (hθ_case hu₂).2.2.1.mp ⟨hθ ▸ hmid1, hθ ▸ hmid2, hy ▸ hypos⟩
        rw [bingLCoords_seg0 z₁ h1.2, bingLCoords_seg0 z₁ h2.2] at hθ
        dsimp only at hθ
        linarith

private lemma bingLFun_injective : Function.Injective bingLFun := by
  rintro ⟨z₁, w₁⟩ ⟨z₂, w₂⟩ h
  obtain ⟨s₁, rfl⟩ := circleOfPhase_surjective w₁
  obtain ⟨s₂, rfl⟩ := circleOfPhase_surjective w₂
  let u₁ := Int.fract s₁
  let u₂ := Int.fract s₂
  have hu₁ : u₁ ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg s₁, Int.fract_lt_one s₁⟩
  have hu₂ : u₂ ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg s₂, Int.fract_lt_one s₂⟩
  have hw₁ : circleOfPhase s₁ = circleOfPhase u₁ := by
    have : s₁ = u₁ + (⌊s₁⌋ : ℤ) := by dsimp [u₁]; linarith [Int.fract_add_floor s₁]
    rw [this]; exact circleOfPhase_add_int _ _
  have hw₂ : circleOfPhase s₂ = circleOfPhase u₂ := by
    have : s₂ = u₂ + (⌊s₂⌋ : ℤ) := by dsimp [u₂]; linarith [Int.fract_add_floor s₂]
    rw [this]; exact circleOfPhase_add_int _ _
  rw [hw₁, hw₂] at h ⊢
  rw [bingLFun_apply z₁ hu₁.1 hu₁.2, bingLFun_apply z₂ hu₂.1 hu₂.2] at h
  have hx : (bingLCoords z₁ u₁).1 = (bingLCoords z₂ u₂).1 :=
    congrArg (fun p : SolidTorus => (p.1 : Euc 2) 0) h
  have hy : (bingLCoords z₁ u₁).2.1 = (bingLCoords z₂ u₂).2.1 :=
    congrArg (fun p : SolidTorus => (p.1 : Euc 2) 1) h
  have hθc : circleOfPhase (bingLCoords z₁ u₁).2.2 = circleOfPhase (bingLCoords z₂ u₂).2.2 :=
    congrArg Prod.snd h
  obtain ⟨k, hk⟩ := (circleOfPhase_eq_iff _ _).mp hθc
  have hb₁ := bingLCoords_theta_bounds z₁ hu₁.1 hu₁.2.le
  have hb₂ := bingLCoords_theta_bounds z₂ hu₂.1 hu₂.2.le
  have hk0 : k = 0 := by
    have h1 : (-1 : ℝ) < (k : ℝ) := by linarith
    have h2 : (k : ℝ) < 1 := by linarith
    have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < (1 : ℤ) := by exact_mod_cast h2
    omega
  subst hk0
  have hθ : (bingLCoords z₁ u₁).2.2 = (bingLCoords z₂ u₂).2.2 := by simp at hk; linarith
  have hcoords : bingLCoords z₁ u₁ = bingLCoords z₂ u₂ := Prod.ext hx (Prod.ext hy hθ)
  obtain ⟨rfl, huEq⟩ := bingLCoords_injective hu₁ hu₂ hcoords
  rw [huEq]

private noncomputable def stadiumDist (y θ : ℝ) : ℝ :=
  Real.sqrt (y ^ 2 + (max (θ - 3 / 8) 0) ^ 2 + (max (1 / 8 - θ) 0) ^ 2)

private lemma bingLFun_image_int_subset :
    bingLFun '' intSolidTorus ⊆
      {p : SolidTorus | ∃ θ ∈ Set.Ioo (-1 / 8 : ℝ) (5 / 8), circleOfPhase θ = p.2 ∧
        (64 * (p.1 : Euc 2) 0) ^ 2 + (64 * (stadiumDist ((p.1 : Euc 2) 1) θ - 3 / 16)) ^ 2 < 1} := by
  rintro ⟨z, w⟩ ⟨⟨z₀, w₀⟩, hz₀, hEq⟩
  obtain ⟨s, rfl⟩ := circleOfPhase_surjective w₀
  let u := Int.fract s
  have hu0 : 0 ≤ u := Int.fract_nonneg s
  have hu1 : u < 1 := Int.fract_lt_one s
  have hw : circleOfPhase s = circleOfPhase u := by
    have : s = u + (⌊s⌋ : ℤ) := by dsimp [u]; linarith [Int.fract_add_floor s]
    rw [this]; exact circleOfPhase_add_int _ _
  rw [hw, bingLFun_apply z₀ hu0 hu1] at hEq
  have hθb := bingLCoords_theta_bounds z₀ hu0 hu1.le
  refine ⟨(bingLCoords z₀ u).2.2, ⟨by linarith, by linarith⟩, congrArg Prod.snd hEq, ?_⟩
  have hx : (z : Euc 2) 0 = (bingLCoords z₀ u).1 :=
    (congrArg (fun p : SolidTorus => (p.1 : Euc 2) 0) hEq).symm
  have hy : (z : Euc 2) 1 = (bingLCoords z₀ u).2.1 :=
    (congrArg (fun p : SolidTorus => (p.1 : Euc 2) 1) hEq).symm
  rw [hx, hy]
  have hst : stadiumDist (bingLCoords z₀ u).2.1 (bingLCoords z₀ u).2.2 = bingLRho z₀ :=
    bingLCoords_stadium_eq z₀ hu0 hu1.le
  rw [hst]
  have hx0 : 64 * (bingLCoords z₀ u).1 = (z₀ : Euc 2) 0 := by
    unfold bingLCoords; split_ifs <;> ring
  have hy0 : 64 * (bingLRho z₀ - 3 / 16) = (z₀ : Euc 2) 1 := by
    unfold bingLRho; ring
  rw [hx0, hy0, ← norm_sq_euc2]
  have hlt : ‖(z₀ : Euc 2)‖ < 1 := by
    have h : (z₀ : Euc 2) ∈ Metric.ball (0 : Euc 2) 1 := hz₀
    rwa [Metric.mem_ball, dist_zero_right] at h
  nlinarith only [hlt, norm_nonneg (z₀ : Euc 2)]

private lemma bingLFun_image_int_supset :
    {p : SolidTorus | ∃ θ ∈ Set.Ioo (-1 / 8 : ℝ) (5 / 8), circleOfPhase θ = p.2 ∧
      (64 * (p.1 : Euc 2) 0) ^ 2 + (64 * (stadiumDist ((p.1 : Euc 2) 1) θ - 3 / 16)) ^ 2 < 1} ⊆
      bingLFun '' intSolidTorus := by
  rintro ⟨z, w⟩ ⟨θ, _, rfl, hlt⟩
  let ρ := stadiumDist ((z : Euc 2) 1) θ
  let x₀ := 64 * (z : Euc 2) 0
  let y₀ := 64 * (ρ - 3 / 16)
  have hsq : x₀ ^ 2 + y₀ ^ 2 < 1 := hlt
  have hρ_lo : 11 / 64 < ρ := by
    have : y₀ ^ 2 < 1 := by nlinarith
    dsimp [y₀] at this
    nlinarith
  have hρpos : 0 < ρ := by linarith
  let z₀ : ClosedUnitBall 2 := ⟨mkEuc2 x₀ y₀, by
    show mkEuc2 x₀ y₀ ∈ Metric.closedBall (0 : Euc 2) 1
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖mkEuc2 x₀ y₀‖ ^ 2 < 1 := by rwa [norm_sq_mkEuc2]
    nlinarith [norm_nonneg (mkEuc2 x₀ y₀)]⟩
  have hz₀_int : ∀ w₀ : UnitSphere 2, (z₀, w₀) ∈ intSolidTorus := by
    intro w₀
    rw [mem_intSolidTorus_iff]
    have h1 : ‖(z₀ : Euc 2)‖ ^ 2 < 1 := by
      change ‖mkEuc2 x₀ y₀‖ ^ 2 < 1; rwa [norm_sq_mkEuc2]
    nlinarith [norm_nonneg (z₀ : Euc 2)]
  have hρ_eq : bingLRho z₀ = ρ := by
    change 3 / 16 + (1 / 64) * y₀ = ρ
    dsimp [y₀]; ring
  have hx_eq : (1 / 64) * (z₀ : Euc 2) 0 = (z : Euc 2) 0 := by
    change (1 / 64) * x₀ = (z : Euc 2) 0
    dsimp [x₀]; ring
  have hex_u : ∃ u ∈ Set.Icc (0 : ℝ) 1,
      bingLCoords z₀ u = ((z : Euc 2) 0, (z : Euc 2) 1, θ) := by
    by_cases hgt : 3 / 8 < θ
    · have hρsq : ρ ^ 2 = (z : Euc 2) 1 ^ 2 + (θ - 3 / 8) ^ 2 := by
        dsimp [ρ, stadiumDist]
        rw [max_eq_left (by linarith), max_eq_right (by linarith), zero_pow (by norm_num : 2 ≠ 0),
          add_zero, Real.sq_sqrt (by positivity)]
      have hy_le : |(z : Euc 2) 1 / ρ| ≤ 1 := by
        rw [abs_div, abs_of_pos hρpos, div_le_one hρpos]
        have h1 : (z : Euc 2) 1 ^ 2 ≤ ρ ^ 2 := by nlinarith
        rw [← sq_abs] at h1
        nlinarith [abs_nonneg ((z : Euc 2) 1)]
      let ψ := Real.arccos ((z : Euc 2) 1 / ρ)
      have hψ0 : 0 ≤ ψ := Real.arccos_nonneg _
      have hψpi : ψ ≤ Real.pi := Real.arccos_le_pi _
      let u := 1 / 4 + ψ / (4 * Real.pi)
      have hu1 : 1 / 4 ≤ u := by
        dsimp [u]; linarith [div_nonneg hψ0 (by positivity : (0 : ℝ) ≤ 4 * Real.pi)]
      have hu2 : u ≤ 1 / 2 := by
        dsimp [u]
        have : ψ / (4 * Real.pi) ≤ 1 / 4 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        linarith
      refine ⟨u, ⟨by linarith, by linarith⟩, ?_⟩
      rw [bingLCoords_seg1 z₀ hu1 hu2, hx_eq, hρ_eq]
      have h4pi : 4 * Real.pi * (u - 1 / 4) = ψ := by
        dsimp [u]; field_simp [Real.pi_ne_zero]; ring
      rw [h4pi]
      have hcos : ρ * Real.cos ψ = (z : Euc 2) 1 := by
        rw [Real.cos_arccos (abs_le.mp hy_le).1 (abs_le.mp hy_le).2, mul_div_cancel₀ _ hρpos.ne']
      have hsin : ρ * Real.sin ψ = θ - 3 / 8 := by
        rw [Real.sin_arccos]
        have h1 : 1 - ((z : Euc 2) 1 / ρ) ^ 2 = ((θ - 3 / 8) / ρ) ^ 2 := by
          field_simp [hρpos.ne']; linarith
        rw [h1, Real.sqrt_sq (div_nonneg (by linarith) hρpos.le), mul_div_cancel₀ _ hρpos.ne']
      rw [hcos, hsin]
      ext <;> ring
    · by_cases hlt' : θ < 1 / 8
      · have hρsq : ρ ^ 2 = (z : Euc 2) 1 ^ 2 + (1 / 8 - θ) ^ 2 := by
          dsimp [ρ, stadiumDist]
          rw [max_eq_right (by linarith), max_eq_left (by linarith), zero_pow (by norm_num : 2 ≠ 0),
            add_zero, Real.sq_sqrt (by positivity)]
        have hy_le : |-(z : Euc 2) 1 / ρ| ≤ 1 := by
          rw [abs_div, abs_neg, abs_of_pos hρpos, div_le_one hρpos]
          have h1 : (z : Euc 2) 1 ^ 2 ≤ ρ ^ 2 := by nlinarith
          rw [← sq_abs] at h1
          nlinarith [abs_nonneg ((z : Euc 2) 1)]
        let ψ := Real.arccos (-(z : Euc 2) 1 / ρ)
        have hψ0 : 0 ≤ ψ := Real.arccos_nonneg _
        have hψpi : ψ ≤ Real.pi := Real.arccos_le_pi _
        let u := 3 / 4 + ψ / (4 * Real.pi)
        have hu1 : 3 / 4 ≤ u := by
          dsimp [u]; linarith [div_nonneg hψ0 (by positivity : (0 : ℝ) ≤ 4 * Real.pi)]
        have hu2 : u ≤ 1 := by
          dsimp [u]
          have : ψ / (4 * Real.pi) ≤ 1 / 4 := by
            rw [div_le_iff₀ (by positivity)]; linarith
          linarith
        refine ⟨u, ⟨by linarith, hu2⟩, ?_⟩
        rw [bingLCoords_seg3 z₀ hu1, hx_eq, hρ_eq]
        have h4pi : 4 * Real.pi * (u - 3 / 4) = ψ := by
          dsimp [u]; field_simp [Real.pi_ne_zero]; ring
        rw [h4pi]
        have hcos : -ρ * Real.cos ψ = (z : Euc 2) 1 := by
          rw [Real.cos_arccos (abs_le.mp hy_le).1 (abs_le.mp hy_le).2]
          field_simp [hρpos.ne']
        have hsin : ρ * Real.sin ψ = 1 / 8 - θ := by
          rw [Real.sin_arccos]
          have h1 : 1 - (-(z : Euc 2) 1 / ρ) ^ 2 = ((1 / 8 - θ) / ρ) ^ 2 := by
            field_simp [hρpos.ne']; linarith
          rw [h1, Real.sqrt_sq (div_nonneg (by linarith) hρpos.le), mul_div_cancel₀ _ hρpos.ne']
        rw [hcos, hsin]
        ext <;> ring
      · have hρabs : ρ = |(z : Euc 2) 1| := by
          dsimp [ρ, stadiumDist]
          rw [max_eq_right (by linarith), max_eq_right (by linarith), zero_pow (by norm_num : 2 ≠ 0),
            add_zero, add_zero, Real.sqrt_sq_eq_abs]
        rcases le_total 0 ((z : Euc 2) 1) with hy0' | hy0'
        · refine ⟨θ - 1 / 8, ⟨by linarith, by linarith⟩, ?_⟩
          rw [bingLCoords_seg0 z₀ (by linarith), hx_eq, hρ_eq, hρabs, abs_of_nonneg hy0']
          ext <;> ring
        · refine ⟨1 / 2 + (3 / 8 - θ), ⟨by linarith, by linarith⟩, ?_⟩
          rw [bingLCoords_seg2 z₀ (by linarith) (by linarith), hx_eq, hρ_eq, hρabs,
            abs_of_nonpos hy0']
          ext <;> ring
  rcases hex_u with ⟨u, hu, hcu⟩
  refine ⟨(z₀, circleOfPhase u), hz₀_int _, ?_⟩
  rw [bingLFun_apply_Icc z₀ hu.1 hu.2]
  apply Prod.ext
  · apply Subtype.ext
    change mkEuc2 (bingLCoords z₀ u).1 (bingLCoords z₀ u).2.1 = (z : Euc 2)
    rw [hcu]
    exact mkEuc2_eta (z : Euc 2)
  · change circleOfPhase (bingLCoords z₀ u).2.2 = circleOfPhase θ
    rw [hcu]

private lemma isOpen_bingLFun_image_int : IsOpen (bingLFun '' intSolidTorus) := by
  rw [Set.Subset.antisymm bingLFun_image_int_subset bingLFun_image_int_supset]
  refine isOpen_circleStrip (-1 / 8) (5 / 8)
    (P := fun z θ => (64 * (z : Euc 2) 0) ^ 2 + (64 * (stadiumDist ((z : Euc 2) 1) θ - 3 / 16)) ^ 2 < 1) ?_
  have hc0 : Continuous (fun q : ClosedUnitBall 2 × ℝ => (q.1 : Euc 2) 0) :=
    (continuous_euc2_coord 0).comp (continuous_subtype_val.comp continuous_fst)
  have hc1 : Continuous (fun q : ClosedUnitBall 2 × ℝ => (q.1 : Euc 2) 1) :=
    (continuous_euc2_coord 1).comp (continuous_subtype_val.comp continuous_fst)
  have hst : Continuous (fun q : ClosedUnitBall 2 × ℝ => stadiumDist ((q.1 : Euc 2) 1) q.2) := by
    unfold stadiumDist
    fun_prop
  have hopen1 : IsOpen {q : ClosedUnitBall 2 × ℝ | q.2 ∈ Set.Ioo (-1 / 8 : ℝ) (5 / 8)} :=
    isOpen_Ioo.preimage continuous_snd
  have hopen2 : IsOpen {q : ClosedUnitBall 2 × ℝ |
      (64 * (q.1 : Euc 2) 0) ^ 2 + (64 * (stadiumDist ((q.1 : Euc 2) 1) q.2 - 3 / 16)) ^ 2 < 1} :=
    isOpen_lt
      (((continuous_const.mul hc0).pow 2).add
        ((continuous_const.mul (hst.sub continuous_const)).pow 2))
      continuous_const
  exact hopen1.inter hopen2

/-- Explicit 3D left component of the standard Bing double in `SolidTorus = D² × S¹`. -/
noncomputable def bingL : SolidTorusEmb where
  toFun := bingLFun
  continuous_toFun :=
    continuous_liftSolidTorusMap (fun p => bingLBase (p.1, Int.fract p.2))
      (continuous_fract_periodic bingLBase continuousOn_bingLBase bingLBase_per)
      (fun z s => by simp [Int.fract_add_one])
  injective := bingLFun_injective
  isOpen_image_int := isOpen_bingLFun_image_int

lemma bingL_norm_le_half (p : SolidTorus) : ‖((bingL.toFun p).1 : Euc 2)‖ ≤ 1 / 2 := by
  rcases p with ⟨z, w⟩
  obtain ⟨s, rfl⟩ := circleOfPhase_surjective w
  let u := Int.fract s
  have hw : circleOfPhase s = circleOfPhase u := by
    have : s = u + (⌊s⌋ : ℤ) := by dsimp [u]; linarith [Int.fract_add_floor s]
    rw [this]; exact circleOfPhase_add_int _ _
  change ‖((bingLFun (z, circleOfPhase s)).1 : Euc 2)‖ ≤ 1 / 2
  rw [hw, bingLFun_apply z (Int.fract_nonneg s) (Int.fract_lt_one s)]
  exact bingLCoords_norm_le_half z u

lemma bingL_range_subset_int : Set.range bingL.toFun ⊆ intSolidTorus := by
  rintro _ ⟨p, rfl⟩
  rw [mem_intSolidTorus_iff]
  linarith [bingL_norm_le_half p]

/-- 90°-rotation + half-turn ambient symmetry `((x, y), θ) ↦ ((y, -x), θ + 1/2)` on `SolidTorus`
exchanging the two components of the Bing double. -/
private noncomputable def bingSwapFun (p : SolidTorus) : SolidTorus :=
  (⟨mkEuc2 ((p.1 : Euc 2) 1) (-((p.1 : Euc 2) 0)), by
    show mkEuc2 _ _ ∈ Metric.closedBall (0 : Euc 2) 1
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖mkEuc2 ((p.1 : Euc 2) 1) (-((p.1 : Euc 2) 0))‖ ^ 2 = ‖(p.1 : Euc 2)‖ ^ 2 := by
      rw [norm_sq_mkEuc2, norm_sq_euc2]; ring
    have hle := norm_closedUnitBall2 p.1
    nlinarith [norm_nonneg (mkEuc2 ((p.1 : Euc 2) 1) (-((p.1 : Euc 2) 0))), norm_nonneg (p.1 : Euc 2)]⟩,
    (CircleLift.ofIcc 0 (fun u => u + 1 / 2) (by fun_prop) (fun _ _ _ _ h => by linarith) (by ring)).toCircleHomeo p.2)

private lemma bingSwapFun_apply (z : ClosedUnitBall 2) (s : ℝ) :
    bingSwapFun (z, circleOfPhase s) =
      (⟨mkEuc2 ((z : Euc 2) 1) (-((z : Euc 2) 0)), by
        show mkEuc2 _ _ ∈ Metric.closedBall (0 : Euc 2) 1
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖mkEuc2 ((z : Euc 2) 1) (-((z : Euc 2) 0))‖ ^ 2 = ‖(z : Euc 2)‖ ^ 2 := by
          rw [norm_sq_mkEuc2, norm_sq_euc2]; ring
        have hle := norm_closedUnitBall2 z
        nlinarith [norm_nonneg (mkEuc2 ((z : Euc 2) 1) (-((z : Euc 2) 0))), norm_nonneg (z : Euc 2)]⟩,
        circleOfPhase (s + 1 / 2)) := by
  unfold bingSwapFun
  rw [CircleLift.toCircleHomeo_circleOfPhase]
  congr 1
  change circleOfPhase ((s - 0 - ⌊s - 0⌋) + 1 / 2 + ⌊s - 0⌋) = circleOfPhase (s + 1 / 2)
  congr 1; ring

/-- Ambient homeomorphism `((x, y), θ) ↦ ((y, -x), θ + 1/2)` mapping `bingL` onto `bingR`. -/
noncomputable def bingSwap : SolidTorus ≃ₜ SolidTorus := by
  let shiftLift : CircleLift :=
    CircleLift.ofIcc 0 (fun u => u + 1 / 2) (by fun_prop) (fun _ _ _ _ h => by linarith) (by ring)
  have hcont : Continuous bingSwapFun := by
    refine (Continuous.subtype_mk ?_ _).prodMk (shiftLift.toCircleHomeo.continuous.comp continuous_snd)
    have hc0 : Continuous (fun p : SolidTorus => (p.1 : Euc 2) 0) :=
      (continuous_euc2_coord 0).comp (continuous_subtype_val.comp continuous_fst)
    have hc1 : Continuous (fun p : SolidTorus => (p.1 : Euc 2) 1) :=
      (continuous_euc2_coord 1).comp (continuous_subtype_val.comp continuous_fst)
    exact continuous_mkEuc2.comp (hc1.prodMk hc0.neg)
  have hbij : Function.Bijective bingSwapFun := by
    constructor
    · rintro ⟨z₁, w₁⟩ ⟨z₂, w₂⟩ h
      have hw : w₁ = w₂ := shiftLift.toCircleHomeo.injective (congrArg Prod.snd h)
      have h0 : (z₁ : Euc 2) 1 = (z₂ : Euc 2) 1 :=
        congrArg (fun p : SolidTorus => (p.1 : Euc 2) 0) h
      have h1 : -((z₁ : Euc 2) 0) = -((z₂ : Euc 2) 0) :=
        congrArg (fun p : SolidTorus => (p.1 : Euc 2) 1) h
      refine Prod.ext (Subtype.ext ?_) hw
      ext i; fin_cases i
      · change (z₁ : Euc 2) 0 = (z₂ : Euc 2) 0; linarith
      · exact h0
    · rintro ⟨z, w⟩
      let z' : ClosedUnitBall 2 := ⟨mkEuc2 (-((z : Euc 2) 1)) ((z : Euc 2) 0), by
        show mkEuc2 _ _ ∈ Metric.closedBall (0 : Euc 2) 1
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖mkEuc2 (-((z : Euc 2) 1)) ((z : Euc 2) 0)‖ ^ 2 = ‖(z : Euc 2)‖ ^ 2 := by
          rw [norm_sq_mkEuc2, norm_sq_euc2]; ring
        have hle := norm_closedUnitBall2 z
        nlinarith [norm_nonneg (mkEuc2 (-((z : Euc 2) 1)) ((z : Euc 2) 0)), norm_nonneg (z : Euc 2)]⟩
      refine ⟨(z', shiftLift.toCircleHomeo.symm w), ?_⟩
      apply Prod.ext
      · apply Subtype.ext; ext i; fin_cases i <;> simp [bingSwapFun, z']
      · exact shiftLift.toCircleHomeo.apply_symm_apply w
  exact hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective bingSwapFun hbij)

/-- Explicit 3D right component of the standard Bing double in `SolidTorus = D² × S¹`. -/
noncomputable def bingR : SolidTorusEmb := bingL.homeoComp bingSwap

lemma bingR_norm_le_half (p : SolidTorus) : ‖((bingR.toFun p).1 : Euc 2)‖ ≤ 1 / 2 := by
  have hsq : ‖((bingR.toFun p).1 : Euc 2)‖ ^ 2 = ‖((bingL.toFun p).1 : Euc 2)‖ ^ 2 := by
    change ‖(bingSwapFun (bingL.toFun p)).1.1‖ ^ 2 = _
    dsimp [bingSwapFun]
    rw [norm_sq_mkEuc2, norm_sq_euc2]; ring
  have hL := bingL_norm_le_half p
  nlinarith [norm_nonneg ((bingR.toFun p).1 : Euc 2), norm_nonneg ((bingL.toFun p).1 : Euc 2)]

lemma bingR_range_subset_int : Set.range bingR.toFun ⊆ intSolidTorus := by
  rintro _ ⟨p, rfl⟩
  rw [mem_intSolidTorus_iff]
  linarith [bingR_norm_le_half p]

/-- Core 6-line geometric disjointness of two interlocked semicircles in the clasp zone. -/
private lemma clasp_semicircles_disjoint
    {ρ₁ ρ₂ ψ₁ ψ₂ x₁ y₂ : ℝ}
    (hρ₁ : 11 / 64 ≤ ρ₁) (hρ₂ : 11 / 64 ≤ ρ₂)
    (hx₁ : |x₁| ≤ 1 / 64) (hy₂ : |y₂| ≤ 1 / 64)
    (hψ₁ : ψ₁ ∈ Set.Icc (0 : ℝ) Real.pi) (hψ₂ : ψ₂ ∈ Set.Icc (0 : ℝ) Real.pi)
    (hEqX : x₁ = ρ₂ * Real.cos ψ₂) (hEqY : -ρ₁ * Real.cos ψ₁ = y₂)
    (hEqθ : 1 / 8 - ρ₁ * Real.sin ψ₁ = -1 / 8 + ρ₂ * Real.sin ψ₂) : False := by
  have hcos₂ : |Real.cos ψ₂| ≤ 1 / 11 := by
    have h1 : ρ₂ * |Real.cos ψ₂| ≤ 1 / 64 := by
      have : |ρ₂ * Real.cos ψ₂| = ρ₂ * |Real.cos ψ₂| := by
        rw [abs_mul, abs_of_pos (by linarith)]
      rw [← this, ← hEqX]; exact hx₁
    nlinarith
  have hcos₁ : |Real.cos ψ₁| ≤ 1 / 11 := by
    have h1 : ρ₁ * |Real.cos ψ₁| ≤ 1 / 64 := by
      have : |-ρ₁ * Real.cos ψ₁| = ρ₁ * |Real.cos ψ₁| := by
        rw [abs_mul, abs_neg, abs_of_pos (by linarith)]
      rw [← this, hEqY]; exact hy₂
    nlinarith
  have hsin₁_nn : 0 ≤ Real.sin ψ₁ := Real.sin_nonneg_of_nonneg_of_le_pi hψ₁.1 hψ₁.2
  have hsin₂_nn : 0 ≤ Real.sin ψ₂ := Real.sin_nonneg_of_nonneg_of_le_pi hψ₂.1 hψ₂.2
  have hsin₁ : 10 / 11 < Real.sin ψ₁ := by
    have hc2 : Real.cos ψ₁ ^ 2 ≤ (1 / 11 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcos₁ 2
    have hcs := Real.cos_sq_add_sin_sq ψ₁
    nlinarith
  have hsin₂ : 10 / 11 < Real.sin ψ₂ := by
    have hc2 : Real.cos ψ₂ ^ 2 ≤ (1 / 11 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcos₂ 2
    have hcs := Real.cos_sq_add_sin_sq ψ₂
    nlinarith
  have hL : 1 / 8 - ρ₁ * Real.sin ψ₁ < -1 / 32 := by nlinarith
  have hR : 1 / 32 < -1 / 8 + ρ₂ * Real.sin ψ₂ := by nlinarith
  linarith

private lemma bingL_seg1_of_theta_gt (z : ClosedUnitBall 2) {u : ℝ}
    (hu : u ∈ Set.Ico (0 : ℝ) 1) (hgt : 3 / 8 < (bingLCoords z u).2.2) :
    1 / 4 < u ∧ u < 1 / 2 := by
  by_contra hnot
  by_cases h1 : u ≤ 1 / 4
  · rw [bingLCoords_seg0 z h1] at hgt; dsimp only at hgt; linarith
  · by_cases h2 : u ≤ 1 / 2
    · have hu_eq : u = 1 / 2 :=
        le_antisymm h2 (by by_contra hlt; exact hnot ⟨lt_of_not_ge h1, lt_of_not_ge hlt⟩)
      rw [hu_eq, bingLCoords_seg2 z le_rfl (by norm_num)] at hgt; dsimp only at hgt; linarith
    · by_cases h3 : u ≤ 3 / 4
      · rw [bingLCoords_seg2 z (le_of_not_ge h2) h3] at hgt; dsimp only at hgt; linarith
      · rw [bingLCoords_seg3 z (le_of_not_ge h3)] at hgt; dsimp only at hgt
        have hsin0 : 0 ≤ Real.sin (4 * Real.pi * (u - 3 / 4)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hu.2])
        have hρ := bingLRho_bounds z
        nlinarith

private lemma bingL_seg3_of_theta_lt (z : ClosedUnitBall 2) {u : ℝ}
    (hu : u ∈ Set.Ico (0 : ℝ) 1) (hlt : (bingLCoords z u).2.2 < 1 / 8) :
    3 / 4 < u ∧ u < 1 := by
  by_contra hnot
  by_cases h1 : u ≤ 1 / 4
  · rw [bingLCoords_seg0 z h1] at hlt; dsimp only at hlt; linarith [hu.1]
  · by_cases h2 : u ≤ 1 / 2
    · rw [bingLCoords_seg1 z (le_of_not_ge h1) h2] at hlt; dsimp only at hlt
      have hsin0 : 0 ≤ Real.sin (4 * Real.pi * (u - 1 / 4)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      have hρ := bingLRho_bounds z
      nlinarith
    · by_cases h3 : u ≤ 3 / 4
      · rw [bingLCoords_seg2 z (le_of_not_ge h2) h3] at hlt; dsimp only at hlt; linarith
      · exact hnot ⟨lt_of_not_ge h3, hu.2⟩

/-- The two components `bingL` and `bingR` of our explicit 3D Bing double are disjoint. -/
theorem disjoint_range_bingL_bingR :
    Disjoint (Set.range bingL.toFun) (Set.range bingR.toFun) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨z₁, w₁⟩, rfl⟩ ⟨⟨z₂, w₂⟩, hEq⟩
  obtain ⟨s₁, rfl⟩ := circleOfPhase_surjective w₁
  obtain ⟨s₂, rfl⟩ := circleOfPhase_surjective w₂
  let u₁ := Int.fract s₁
  let u₂ := Int.fract s₂
  have hu₁ : u₁ ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg s₁, Int.fract_lt_one s₁⟩
  have hu₂ : u₂ ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg s₂, Int.fract_lt_one s₂⟩
  have hw₁ : circleOfPhase s₁ = circleOfPhase u₁ := by
    have : s₁ = u₁ + (⌊s₁⌋ : ℤ) := by dsimp [u₁]; linarith [Int.fract_add_floor s₁]
    rw [this]; exact circleOfPhase_add_int _ _
  have hw₂ : circleOfPhase s₂ = circleOfPhase u₂ := by
    have : s₂ = u₂ + (⌊s₂⌋ : ℤ) := by dsimp [u₂]; linarith [Int.fract_add_floor s₂]
    rw [this]; exact circleOfPhase_add_int _ _
  change bingSwap (bingL.toFun (z₂, circleOfPhase s₂)) = bingL.toFun (z₁, circleOfPhase s₁) at hEq
  rw [hw₁, hw₂] at hEq
  change bingSwapFun (bingLFun (z₂, circleOfPhase u₂)) = bingLFun (z₁, circleOfPhase u₁) at hEq
  rw [bingLFun_apply z₁ hu₁.1 hu₁.2, bingLFun_apply z₂ hu₂.1 hu₂.2] at hEq
  simp only [bingLBase] at hEq
  rw [bingSwapFun_apply] at hEq
  have hEqX : (bingLCoords z₁ u₁).1 = (bingLCoords z₂ u₂).2.1 :=
    (congrArg (fun p : SolidTorus => (p.1 : Euc 2) 0) hEq).symm
  have hEqY : (bingLCoords z₁ u₁).2.1 = -(bingLCoords z₂ u₂).1 :=
    (congrArg (fun p : SolidTorus => (p.1 : Euc 2) 1) hEq).symm
  have hθc : circleOfPhase ((bingLCoords z₂ u₂).2.2 + 1 / 2) =
      circleOfPhase (bingLCoords z₁ u₁).2.2 := congrArg Prod.snd hEq
  obtain ⟨k, hk⟩ := (circleOfPhase_eq_iff _ _).mp hθc
  have hb₁ := bingLCoords_theta_bounds z₁ hu₁.1 hu₁.2.le
  have hb₂ := bingLCoords_theta_bounds z₂ hu₂.1 hu₂.2.le
  have hk01 : k = 0 ∨ k = 1 := by
    have h1' : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
    have h2' : k < (2 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 2)
    omega
  have hx1_abs : |(1 / 64) * (z₁ : Euc 2) 0| ≤ 1 / 64 := by
    have hle := norm_closedUnitBall2 z₁
    have hsq : (z₁ : Euc 2) 0 ^ 2 + (z₁ : Euc 2) 1 ^ 2 ≤ 1 := by
      rw [← norm_sq_euc2]; nlinarith [norm_nonneg (z₁ : Euc 2)]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]
    have : |(z₁ : Euc 2) 0| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    nlinarith
  have hx2_abs : |(1 / 64) * (z₂ : Euc 2) 0| ≤ 1 / 64 := by
    have hle := norm_closedUnitBall2 z₂
    have hsq : (z₂ : Euc 2) 0 ^ 2 + (z₂ : Euc 2) 1 ^ 2 ≤ 1 := by
      rw [← norm_sq_euc2]; nlinarith [norm_nonneg (z₂ : Euc 2)]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]
    have : |(z₂ : Euc 2) 0| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    nlinarith
  have hρ₁ := bingLRho_bounds z₁
  have hρ₂ := bingLRho_bounds z₂
  rcases hk01 with rfl | rfl
  · have hθ : (bingLCoords z₁ u₁).2.2 = (bingLCoords z₂ u₂).2.2 + 1 / 2 := by simp at hk; linarith
    have hu₁_seg := bingL_seg1_of_theta_gt z₁ hu₁ (by linarith)
    have hu₂_seg := bingL_seg3_of_theta_lt z₂ hu₂ (by linarith)
    rw [bingLCoords_seg1 z₁ hu₁_seg.1.le hu₁_seg.2.le, bingLCoords_seg3 z₂ hu₂_seg.1.le] at hEqX hEqY hθ
    dsimp only at hEqX hEqY hθ
    exact clasp_semicircles_disjoint hρ₂.1 hρ₁.1
      (by simpa [abs_neg] using hx2_abs) hx1_abs
      ⟨by nlinarith only [Real.pi_pos, hu₂_seg.1], by nlinarith only [Real.pi_pos, hu₂_seg.2]⟩
      ⟨by nlinarith only [Real.pi_pos, hu₁_seg.1], by nlinarith only [Real.pi_pos, hu₁_seg.2]⟩
      hEqY.symm hEqX.symm (by linarith)
  · have hθ : (bingLCoords z₁ u₁).2.2 = (bingLCoords z₂ u₂).2.2 - 1 / 2 := by simp at hk; linarith
    have hu₁_seg := bingL_seg3_of_theta_lt z₁ hu₁ (by linarith)
    have hu₂_seg := bingL_seg1_of_theta_gt z₂ hu₂ (by linarith)
    rw [bingLCoords_seg3 z₁ hu₁_seg.1.le, bingLCoords_seg1 z₂ hu₂_seg.1.le hu₂_seg.2.le] at hEqX hEqY hθ
    dsimp only at hEqX hEqY hθ
    exact clasp_semicircles_disjoint hρ₁.1 hρ₂.1
      hx1_abs (by simpa [abs_neg] using hx2_abs)
      ⟨by nlinarith only [Real.pi_pos, hu₁_seg.1], by nlinarith only [Real.pi_pos, hu₁_seg.2]⟩
      ⟨by nlinarith only [Real.pi_pos, hu₂_seg.1], by nlinarith only [Real.pi_pos, hu₂_seg.2]⟩
      hEqX hEqY (by linarith)

/-! ### Explicit 3D Whitehead Double (`whiteheadEmb`) -/

private noncomputable def rot2 (α x y : ℝ) : ℝ × ℝ :=
  (x * Real.cos α + y * Real.sin α, -x * Real.sin α + y * Real.cos α)

private noncomputable def rot2Inv (α x y : ℝ) : ℝ × ℝ :=
  (x * Real.cos α - y * Real.sin α, x * Real.sin α + y * Real.cos α)

private lemma rot2_norm_sq (α x y : ℝ) :
    (rot2 α x y).1 ^ 2 + (rot2 α x y).2 ^ 2 = x ^ 2 + y ^ 2 := by
  unfold rot2
  calc
    (x * Real.cos α + y * Real.sin α) ^ 2 + (-x * Real.sin α + y * Real.cos α) ^ 2
      = (x ^ 2 + y ^ 2) * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
    _ = x ^ 2 + y ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

private lemma rot2Inv_rot2 (α x y : ℝ) :
    rot2Inv α (rot2 α x y).1 (rot2 α x y).2 = (x, y) := by
  unfold rot2 rot2Inv
  apply Prod.ext <;> dsimp only
  · calc
      (x * Real.cos α + y * Real.sin α) * Real.cos α -
          (-x * Real.sin α + y * Real.cos α) * Real.sin α
        = x * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
      _ = x := by rw [Real.cos_sq_add_sin_sq, mul_one]
  · calc
      (x * Real.cos α + y * Real.sin α) * Real.sin α +
          (-x * Real.sin α + y * Real.cos α) * Real.cos α
        = y * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
      _ = y := by rw [Real.cos_sq_add_sin_sq, mul_one]

private lemma rot2_rot2Inv (α x y : ℝ) :
    rot2 α (rot2Inv α x y).1 (rot2Inv α x y).2 = (x, y) := by
  unfold rot2 rot2Inv
  apply Prod.ext <;> dsimp only
  · calc
      (x * Real.cos α - y * Real.sin α) * Real.cos α +
          (x * Real.sin α + y * Real.cos α) * Real.sin α
        = x * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
      _ = x := by rw [Real.cos_sq_add_sin_sq, mul_one]
  · calc
      -(x * Real.cos α - y * Real.sin α) * Real.sin α +
          (x * Real.sin α + y * Real.cos α) * Real.cos α
        = y * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
      _ = y := by rw [Real.cos_sq_add_sin_sq, mul_one]

private noncomputable def whCoords (z : ClosedUnitBall 2) (u : ℝ) : ℝ × ℝ × ℝ :=
  let x := (1 / 64) * (z : Euc 2) 0
  let ρ := bingLRho z
  if u ≤ 1 / 4 then
    let r := rot2 (2 * Real.pi * u) x ρ
    (r.1, r.2, 1 / 8 + 3 * u)
  else if u ≤ 1 / 2 then
    (ρ * Real.cos (4 * Real.pi * (u - 1 / 4)), -x, 7 / 8 + ρ * Real.sin (4 * Real.pi * (u - 1 / 4)))
  else if u ≤ 3 / 4 then
    let r := rot2 (Real.pi / 2 - 2 * Real.pi * (u - 1 / 2)) x (-ρ)
    (r.1, r.2, 7 / 8 - 3 * (u - 1 / 2))
  else
    (x, -ρ * Real.cos (4 * Real.pi * (u - 3 / 4)), 1 / 8 - ρ * Real.sin (4 * Real.pi * (u - 3 / 4)))

private lemma whCoords_seg0 (z : ClosedUnitBall 2) {u : ℝ} (h : u ≤ 1 / 4) :
    whCoords z u =
      ((rot2 (2 * Real.pi * u) ((1 / 64) * (z : Euc 2) 0) (bingLRho z)).1,
       (rot2 (2 * Real.pi * u) ((1 / 64) * (z : Euc 2) 0) (bingLRho z)).2,
       1 / 8 + 3 * u) := by
  unfold whCoords; rw [ite_eq_left h]

private lemma whCoords_seg1 (z : ClosedUnitBall 2) {u : ℝ} (h1 : 1 / 4 ≤ u) (h2 : u ≤ 1 / 2) :
    whCoords z u =
      (bingLRho z * Real.cos (4 * Real.pi * (u - 1 / 4)),
       -((1 / 64) * (z : Euc 2) 0),
       7 / 8 + bingLRho z * Real.sin (4 * Real.pi * (u - 1 / 4))) := by
  rcases eq_or_lt_of_le h1 with rfl | hgt
  · unfold whCoords
    simp only [le_refl, ↓reduceIte, sub_self, mul_zero, Real.cos_zero, mul_one, Real.sin_zero,
      add_zero]
    have hpi : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
    unfold rot2
    rw [hpi, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ext <;> ring
  · unfold whCoords
    rw [ite_eq_right (not_le.mpr hgt), ite_eq_left h2]

private lemma whCoords_seg2 (z : ClosedUnitBall 2) {u : ℝ} (h1 : 1 / 2 ≤ u) (h2 : u ≤ 3 / 4) :
    whCoords z u =
      ((rot2 (Real.pi / 2 - 2 * Real.pi * (u - 1 / 2)) ((1 / 64) * (z : Euc 2) 0) (-bingLRho z)).1,
       (rot2 (Real.pi / 2 - 2 * Real.pi * (u - 1 / 2)) ((1 / 64) * (z : Euc 2) 0) (-bingLRho z)).2,
       7 / 8 - 3 * (u - 1 / 2)) := by
  rcases eq_or_lt_of_le h1 with rfl | hgt
  · unfold whCoords
    rw [ite_eq_right (by norm_num : ¬ (1 / 2 : ℝ) ≤ 1 / 4), ite_eq_left le_rfl]
    have hpi : 4 * Real.pi * ((1 / 2 : ℝ) - 1 / 4) = Real.pi := by ring
    unfold rot2
    simp only [sub_self, mul_zero, sub_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
    rw [hpi, Real.cos_pi, Real.sin_pi]
    ext <;> ring
  · unfold whCoords
    rw [ite_eq_right (by linarith : ¬ u ≤ 1 / 4), ite_eq_right (not_le.mpr hgt), ite_eq_left h2]

private lemma whCoords_seg3 (z : ClosedUnitBall 2) {u : ℝ} (h1 : 3 / 4 ≤ u) :
    whCoords z u =
      ((1 / 64) * (z : Euc 2) 0,
       -bingLRho z * Real.cos (4 * Real.pi * (u - 3 / 4)),
       1 / 8 - bingLRho z * Real.sin (4 * Real.pi * (u - 3 / 4))) := by
  rcases eq_or_lt_of_le h1 with rfl | hgt
  · unfold whCoords
    rw [ite_eq_right (by norm_num : ¬ (3 / 4 : ℝ) ≤ 1 / 4),
      ite_eq_right (by norm_num : ¬ (3 / 4 : ℝ) ≤ 1 / 2), ite_eq_left le_rfl]
    have h0 : Real.pi / 2 - 2 * Real.pi * ((3 / 4 : ℝ) - 1 / 2) = 0 := by ring
    unfold rot2
    rw [h0, Real.cos_zero, Real.sin_zero]
    simp only [sub_self, mul_zero, Real.cos_zero, mul_one, Real.sin_zero, sub_zero]
    ext <;> ring
  · unfold whCoords
    rw [ite_eq_right (by linarith : ¬ u ≤ 1 / 4),
      ite_eq_right (by linarith : ¬ u ≤ 1 / 2), ite_eq_right (not_le.mpr hgt)]

private lemma whCoords_norm_le_half (z : ClosedUnitBall 2) (u : ℝ) :
    ‖mkEuc2 (whCoords z u).1 (whCoords z u).2.1‖ ≤ 1 / 2 := by
  have hle := norm_closedUnitBall2 z
  have hsq : (z : Euc 2) 0 ^ 2 + (z : Euc 2) 1 ^ 2 ≤ 1 := by
    rw [← norm_sq_euc2]; nlinarith [norm_nonneg (z : Euc 2)]
  have hx : ((1 / 64) * (z : Euc 2) 0) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by nlinarith
  have hρ := bingLRho_bounds z
  have hρ2 : bingLRho z ^ 2 ≤ (13 / 64 : ℝ) ^ 2 := by nlinarith
  have hnorm_sq : ‖mkEuc2 (whCoords z u).1 (whCoords z u).2.1‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [norm_sq_mkEuc2]
    unfold whCoords
    split_ifs
    · dsimp only; rw [rot2_norm_sq]; linarith
    · dsimp only
      have hc2 : Real.cos (4 * Real.pi * (u - 1 / 4)) ^ 2 ≤ 1 := Real.cos_sq_le_one _
      nlinarith
    · dsimp only; rw [rot2_norm_sq]; nlinarith
    · dsimp only
      have hc2 : Real.cos (4 * Real.pi * (u - 3 / 4)) ^ 2 ≤ 1 := Real.cos_sq_le_one _
      nlinarith
  nlinarith [norm_nonneg (mkEuc2 (whCoords z u).1 (whCoords z u).2.1)]

private noncomputable def whBase (p : ClosedUnitBall 2 × ℝ) : SolidTorus :=
  let c := whCoords p.1 p.2
  (⟨mkEuc2 c.1 c.2.1, by
    show mkEuc2 c.1 c.2.1 ∈ Metric.closedBall (0 : Euc 2) 1
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [whCoords_norm_le_half p.1 p.2]⟩, circleOfPhase c.2.2)

private lemma whBase_per (z : ClosedUnitBall 2) : whBase (z, 1) = whBase (z, 0) := by
  have h1 : whCoords z 1 = whCoords z 0 := by
    rw [whCoords_seg3 z (by norm_num), whCoords_seg0 z (by norm_num)]
    have hpi : 4 * Real.pi * ((1 : ℝ) - 3 / 4) = Real.pi := by ring
    unfold rot2
    rw [hpi, Real.cos_pi, Real.sin_pi]
    simp only [mul_zero, Real.cos_zero, Real.sin_zero]
    ext <;> ring
  simp [whBase, h1]

private lemma continuousOn_whBase :
    ContinuousOn whBase (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hc0 : Continuous (fun p : ClosedUnitBall 2 × ℝ => (p.1 : Euc 2) 0) :=
    (continuous_euc2_coord 0).comp (continuous_subtype_val.comp continuous_fst)
  have hc1 : Continuous (fun p : ClosedUnitBall 2 × ℝ => (p.1 : Euc 2) 1) :=
    (continuous_euc2_coord 1).comp (continuous_subtype_val.comp continuous_fst)
  have hρ : Continuous (fun p : ClosedUnitBall 2 × ℝ => bingLRho p.1) :=
    continuous_const.add (continuous_const.mul hc1)
  have hmk : ∀ (fx fy fθ : ClosedUnitBall 2 × ℝ → ℝ),
      Continuous fx → Continuous fy → Continuous fθ →
      ∀ (S : Set (ClosedUnitBall 2 × ℝ)),
      (∀ p ∈ S, whCoords p.1 p.2 = (fx p, fy p, fθ p)) →
      ContinuousOn whBase S := by
    intro fx fy fθ hfx hfy hfθ S hEq
    rw [continuousOn_iff_continuous_domRestrict]
    refine (Continuous.subtype_mk ?_ _).prodMk ?_
    · have heq1 : (fun q : S => mkEuc2 (whCoords q.1.1 q.1.2).1 (whCoords q.1.1 q.1.2).2.1) =
          fun q : S => mkEuc2 (fx q.1) (fy q.1) := by
        funext ⟨p, hp⟩
        simp only [hEq p hp]
      rw [heq1]
      exact (continuous_mkEuc2.comp (hfx.prodMk hfy)).comp continuous_subtype_val
    · have heq2 : (fun q : S => circleOfPhase (whCoords q.1.1 q.1.2).2.2) =
          fun q : S => circleOfPhase (fθ q.1) := by
        funext ⟨p, hp⟩
        simp only [hEq p hp]
      rw [heq2]
      exact (continuous_circleOfPhase.comp hfθ).comp continuous_subtype_val
  have hrot_cont : ∀ (fα fx fy : ClosedUnitBall 2 × ℝ → ℝ),
      Continuous fα → Continuous fx → Continuous fy →
      Continuous (fun p => (rot2 (fα p) (fx p) (fy p)).1) ∧
      Continuous (fun p => (rot2 (fα p) (fx p) (fy p)).2) := by
    intro fα fx fy hfα hfx hfy
    unfold rot2
    exact ⟨(hfx.mul (Real.continuous_cos.comp hfα)).add (hfy.mul (Real.continuous_sin.comp hfα)),
      (hfx.neg.mul (Real.continuous_sin.comp hfα)).add (hfy.mul (Real.continuous_cos.comp hfα))⟩
  have hr0 := hrot_cont (fun p => 2 * Real.pi * p.2) (fun p => (1 / 64) * (p.1 : Euc 2) 0)
    (fun p => bingLRho p.1) (continuous_const.mul continuous_snd) (continuous_const.mul hc0) hρ
  have hs0 : ContinuousOn whBase (Set.univ ×ˢ Set.Icc (0 : ℝ) (1 / 4)) :=
    hmk _ _ _ hr0.1 hr0.2 (continuous_const.add (continuous_const.mul continuous_snd)) _
      fun p hp => whCoords_seg0 p.1 hp.2.2
  have hs1 : ContinuousOn whBase (Set.univ ×ˢ Set.Icc (1 / 4 : ℝ) (1 / 2)) :=
    hmk _ _ _
      (hρ.mul (Real.continuous_cos.comp (continuous_const.mul (continuous_snd.sub continuous_const))))
      (continuous_const.mul hc0).neg
      (continuous_const.add (hρ.mul
        (Real.continuous_sin.comp (continuous_const.mul (continuous_snd.sub continuous_const)))))
      _ fun p hp => whCoords_seg1 p.1 hp.2.1 hp.2.2
  have hr2 := hrot_cont (fun p => Real.pi / 2 - 2 * Real.pi * (p.2 - 1 / 2))
    (fun p => (1 / 64) * (p.1 : Euc 2) 0) (fun p => -bingLRho p.1)
    (continuous_const.sub (continuous_const.mul (continuous_snd.sub continuous_const)))
    (continuous_const.mul hc0) hρ.neg
  have hs2 : ContinuousOn whBase (Set.univ ×ˢ Set.Icc (1 / 2 : ℝ) (3 / 4)) :=
    hmk _ _ _ hr2.1 hr2.2
      (continuous_const.sub (continuous_const.mul (continuous_snd.sub continuous_const))) _
      fun p hp => whCoords_seg2 p.1 hp.2.1 hp.2.2
  have hs3 : ContinuousOn whBase (Set.univ ×ˢ Set.Icc (3 / 4 : ℝ) 1) :=
    hmk _ _ _ (continuous_const.mul hc0)
      (hρ.neg.mul (Real.continuous_cos.comp (continuous_const.mul (continuous_snd.sub continuous_const))))
      (continuous_const.sub (hρ.mul
        (Real.continuous_sin.comp (continuous_const.mul (continuous_snd.sub continuous_const)))))
      _ fun p hp => whCoords_seg3 p.1 hp.2.1
  have hcl : ∀ a b : ℝ, IsClosed (Set.univ ×ˢ Set.Icc a b : Set (ClosedUnitBall 2 × ℝ)) :=
    fun _ _ => isClosed_univ.prod isClosed_Icc
  have h01 := hs0.union_of_isClosed hs1 (hcl _ _) (hcl _ _)
  have h23 := hs2.union_of_isClosed hs3 (hcl _ _) (hcl _ _)
  have hall := h01.union_of_isClosed h23
    ((hcl _ _).union (hcl _ _)) ((hcl _ _).union (hcl _ _))
  refine hall.mono ?_
  rintro ⟨z, u⟩ ⟨_, hu0, hu1⟩
  by_cases h1 : u ≤ 1 / 4
  · exact Or.inl (Or.inl ⟨trivial, hu0, h1⟩)
  · by_cases h2 : u ≤ 1 / 2
    · exact Or.inl (Or.inr ⟨trivial, le_of_not_ge h1, h2⟩)
    · by_cases h3 : u ≤ 3 / 4
      · exact Or.inr (Or.inl ⟨trivial, le_of_not_ge h2, h3⟩)
      · exact Or.inr (Or.inr ⟨trivial, le_of_not_ge h3, hu1⟩)

private noncomputable def whFun : SolidTorus → SolidTorus :=
  liftSolidTorusMap (fun p => whBase (p.1, Int.fract p.2))
    (fun z s => by simp [Int.fract_add_one])

private lemma whFun_apply (z : ClosedUnitBall 2) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    whFun (z, circleOfPhase u) = whBase (z, u) := by
  unfold whFun
  rw [liftSolidTorusMap_apply, Int.fract_eq_self.mpr ⟨hu0, hu1⟩]

private lemma whFun_apply_Icc (z : ClosedUnitBall 2) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    whFun (z, circleOfPhase u) = whBase (z, u) := by
  rcases eq_or_lt_of_le hu1 with rfl | hlt
  · have h0 : circleOfPhase (1 : ℝ) = circleOfPhase 0 := by
      simpa using circleOfPhase_add_one 0
    rw [h0, whFun_apply z le_rfl zero_lt_one, whBase_per]
  · exact whFun_apply z hu0 hlt

/-- Classify the phase `θ` of `whCoords z u` (`u ∈ [0, 1)`) modulo 1:
- Straight segments (`u ∈ [0, 1/4]` or `u ∈ [1/2, 3/4]`): `θ ∈ [1/8, 7/8]`
- Right clasp semicircle (`u ∈ (1/4, 1/2)`): `θ ∈ (7/8, 69/64]` (so `θ - 1 ∈ (-1/8, 5/64]`)
- Left clasp semicircle (`u ∈ (3/4, 1)`): `θ ∈ [-5/64, 1/8)` -/
private lemma whCoords_theta_region (z : ClosedUnitBall 2) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    (u ≤ 1 / 4 → (whCoords z u).2.2 ∈ Set.Icc (1 / 8 : ℝ) (7 / 8)) ∧
    (1 / 4 < u ∧ u < 1 / 2 → (whCoords z u).2.2 ∈ Set.Ioc (7 / 8 : ℝ) (69 / 64)) ∧
    (1 / 2 ≤ u ∧ u ≤ 3 / 4 → (whCoords z u).2.2 ∈ Set.Icc (1 / 8 : ℝ) (7 / 8)) ∧
    (3 / 4 < u → (whCoords z u).2.2 ∈ Set.Ico (-5 / 64 : ℝ) (1 / 8)) := by
  have hρ := bingLRho_bounds z
  refine ⟨fun h1 => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_, fun h1 => ?_⟩
  · rw [whCoords_seg0 z h1]; dsimp only; exact ⟨by linarith [hu.1], by linarith⟩
  · rw [whCoords_seg1 z h1.le h2.le]; dsimp only
    have hsin0 : 0 < Real.sin (4 * Real.pi * (u - 1 / 4)) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith only [Real.pi_pos, h1]) (by nlinarith only [Real.pi_pos, h2])
    have hsin1 : Real.sin (4 * Real.pi * (u - 1 / 4)) ≤ 1 := Real.sin_le_one _
    exact ⟨by nlinarith only [hρ.1, hsin0], by nlinarith only [hρ.1, hρ.2, hsin0, hsin1]⟩
  · rw [whCoords_seg2 z h1 h2]; dsimp only; exact ⟨by linarith, by linarith⟩
  · rw [whCoords_seg3 z h1.le]; dsimp only
    have hsin0 : 0 < Real.sin (4 * Real.pi * (u - 3 / 4)) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith only [Real.pi_pos, h1]) (by nlinarith only [Real.pi_pos, hu.2])
    have hsin1 : Real.sin (4 * Real.pi * (u - 3 / 4)) ≤ 1 := Real.sin_le_one _
    exact ⟨by nlinarith only [hρ.1, hρ.2, hsin0, hsin1], by nlinarith only [hρ.1, hsin0]⟩

private lemma whFun_injective_straight {z₁ z₂ : ClosedUnitBall 2} {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Set.Ico (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Ico (0 : ℝ) 1)
    (hS₁ : u₁ ≤ 1 / 4 ∨ (1 / 2 ≤ u₁ ∧ u₁ ≤ 3 / 4))
    (hS₂ : u₂ ≤ 1 / 4 ∨ (1 / 2 ≤ u₂ ∧ u₂ ≤ 3 / 4))
    (hEqX : (whCoords z₁ u₁).1 = (whCoords z₂ u₂).1)
    (hEqY : (whCoords z₁ u₁).2.1 = (whCoords z₂ u₂).2.1)
    (hθc : circleOfPhase (whCoords z₁ u₁).2.2 = circleOfPhase (whCoords z₂ u₂).2.2) :
    (z₁, circleOfPhase u₁) = (z₂, circleOfPhase u₂) := by
  have hreg₁ := whCoords_theta_region z₁ hu₁
  have hreg₂ := whCoords_theta_region z₂ hu₂
  have hb₁ : (whCoords z₁ u₁).2.2 ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) :=
    hS₁.elim hreg₁.1 hreg₁.2.2.1
  have hb₂ : (whCoords z₂ u₂).2.2 ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) :=
    hS₂.elim hreg₂.1 hreg₂.2.2.1
  obtain ⟨k, hk⟩ := (circleOfPhase_eq_iff _ _).mp hθc
  have hk0 : k = 0 := by
    have h1' : (-1 : ℤ) < k := by exact_mod_cast (by linarith [hb₁.1, hb₂.2] : (-1 : ℝ) < k)
    have h2' : k < (1 : ℤ) := by exact_mod_cast (by linarith [hb₁.2, hb₂.1] : (k : ℝ) < 1)
    omega
  subst hk0
  have hθ : (whCoords z₁ u₁).2.2 = (whCoords z₂ u₂).2.2 := by simp at hk; linarith
  let α := (2 * Real.pi / 3) * ((whCoords z₁ u₁).2.2 - 1 / 8)
  have hinv₁ : rot2Inv α (whCoords z₁ u₁).1 (whCoords z₁ u₁).2.1 =
      ((1 / 64) * (z₁ : Euc 2) 0, if u₁ ≤ 1 / 4 then bingLRho z₁ else -bingLRho z₁) := by
    dsimp only [α]
    rcases hS₁ with h1 | ⟨h1, h2⟩
    · rw [whCoords_seg0 z₁ h1]; dsimp only
      have hα : 2 * Real.pi / 3 * (1 / 8 + 3 * u₁ - 1 / 8) = 2 * Real.pi * u₁ := by ring
      rw [hα, rot2Inv_rot2, ite_eq_left h1]
    · rw [whCoords_seg2 z₁ h1 h2]; dsimp only
      have hα : 2 * Real.pi / 3 * (7 / 8 - 3 * (u₁ - 1 / 2) - 1 / 8) =
          Real.pi / 2 - 2 * Real.pi * (u₁ - 1 / 2) := by ring
      rw [hα, rot2Inv_rot2, ite_eq_right (by linarith : ¬ u₁ ≤ 1 / 4)]
  have hinv₂ : rot2Inv α (whCoords z₂ u₂).1 (whCoords z₂ u₂).2.1 =
      ((1 / 64) * (z₂ : Euc 2) 0, if u₂ ≤ 1 / 4 then bingLRho z₂ else -bingLRho z₂) := by
    dsimp only [α]
    rw [hθ]
    rcases hS₂ with h1 | ⟨h1, h2⟩
    · rw [whCoords_seg0 z₂ h1]; dsimp only
      have hα : 2 * Real.pi / 3 * (1 / 8 + 3 * u₂ - 1 / 8) = 2 * Real.pi * u₂ := by ring
      rw [hα, rot2Inv_rot2, ite_eq_left h1]
    · rw [whCoords_seg2 z₂ h1 h2]; dsimp only
      have hα : 2 * Real.pi / 3 * (7 / 8 - 3 * (u₂ - 1 / 2) - 1 / 8) =
          Real.pi / 2 - 2 * Real.pi * (u₂ - 1 / 2) := by ring
      rw [hα, rot2Inv_rot2, ite_eq_right (by linarith : ¬ u₂ ≤ 1 / 4)]
  have hpair : ((1 / 64) * (z₁ : Euc 2) 0, if u₁ ≤ 1 / 4 then bingLRho z₁ else -bingLRho z₁) =
      ((1 / 64) * (z₂ : Euc 2) 0, if u₂ ≤ 1 / 4 then bingLRho z₂ else -bingLRho z₂) := by
    rw [← hinv₁, ← hinv₂, hEqX, hEqY]
  have hx0 : (z₁ : Euc 2) 0 = (z₂ : Euc 2) 0 := by
    have := congrArg Prod.fst hpair; linarith
  have hy0_eq := congrArg Prod.snd hpair
  dsimp only at hy0_eq
  have hρ₁ := bingLRho_bounds z₁
  have hρ₂ := bingLRho_bounds z₂
  rcases hS₁ with h1 | ⟨h1a, h1b⟩ <;> rcases hS₂ with h2 | ⟨h2a, h2b⟩
  · rw [ite_eq_left h1, ite_eq_left h2] at hy0_eq
    have hy0 : (z₁ : Euc 2) 1 = (z₂ : Euc 2) 1 := by unfold bingLRho at hy0_eq; linarith
    rw [whCoords_seg0 z₁ h1, whCoords_seg0 z₂ h2] at hθ; dsimp only at hθ
    have hu : u₁ = u₂ := by linarith
    refine Prod.ext (Subtype.ext ?_) (by rw [hu])
    ext i; fin_cases i <;> assumption
  · rw [ite_eq_left h1, ite_eq_right (by linarith : ¬ u₂ ≤ 1 / 4)] at hy0_eq
    linarith [hρ₁.1, hρ₂.1]
  · rw [ite_eq_right (by linarith : ¬ u₁ ≤ 1 / 4), ite_eq_left h2] at hy0_eq
    linarith [hρ₁.1, hρ₂.1]
  · rw [ite_eq_right (by linarith : ¬ u₁ ≤ 1 / 4), ite_eq_right (by linarith : ¬ u₂ ≤ 1 / 4)] at hy0_eq
    have hy0 : (z₁ : Euc 2) 1 = (z₂ : Euc 2) 1 := by unfold bingLRho at hy0_eq; linarith
    rw [whCoords_seg2 z₁ h1a h1b, whCoords_seg2 z₂ h2a h2b] at hθ; dsimp only at hθ
    have hu : u₁ = u₂ := by linarith
    refine Prod.ext (Subtype.ext ?_) (by rw [hu])
    ext i; fin_cases i <;> assumption

private lemma whFun_injective_clasp {z₁ z₂ : ClosedUnitBall 2} {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Set.Ico (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Ico (0 : ℝ) 1)
    (hc₁ : (1 / 4 < u₁ ∧ u₁ < 1 / 2) ∨ (3 / 4 < u₁ ∧ u₁ < 1))
    (hc₂ : (1 / 4 < u₂ ∧ u₂ < 1 / 2) ∨ (3 / 4 < u₂ ∧ u₂ < 1))
    (hEqX : (whCoords z₁ u₁).1 = (whCoords z₂ u₂).1)
    (hEqY : (whCoords z₁ u₁).2.1 = (whCoords z₂ u₂).2.1)
    (hθc : circleOfPhase (whCoords z₁ u₁).2.2 = circleOfPhase (whCoords z₂ u₂).2.2) :
    (z₁, circleOfPhase u₁) = (z₂, circleOfPhase u₂) := by
  obtain ⟨k, hk⟩ := (circleOfPhase_eq_iff _ _).mp hθc
  have hreg₁ := whCoords_theta_region z₁ hu₁
  have hreg₂ := whCoords_theta_region z₂ hu₂
  have hρ₁ := bingLRho_bounds z₁
  have hρ₂ := bingLRho_bounds z₂
  have hx1_abs : |(1 / 64) * (z₁ : Euc 2) 0| ≤ 1 / 64 := by
    have hle := norm_closedUnitBall2 z₁
    have hsq : (z₁ : Euc 2) 0 ^ 2 + (z₁ : Euc 2) 1 ^ 2 ≤ 1 := by
      rw [← norm_sq_euc2]; nlinarith [norm_nonneg (z₁ : Euc 2)]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]
    have : |(z₁ : Euc 2) 0| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    nlinarith
  have hx2_abs : |(1 / 64) * (z₂ : Euc 2) 0| ≤ 1 / 64 := by
    have hle := norm_closedUnitBall2 z₂
    have hsq : (z₂ : Euc 2) 0 ^ 2 + (z₂ : Euc 2) 1 ^ 2 ≤ 1 := by
      rw [← norm_sq_euc2]; nlinarith [norm_nonneg (z₂ : Euc 2)]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]
    have : |(z₂ : Euc 2) 0| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    nlinarith
  rcases hc₁ with h1 | h1 <;> rcases hc₂ with h2 | h2
  · have hb₁ := hreg₁.2.1 h1
    have hb₂ := hreg₂.2.1 h2
    have hk0 : k = 0 := by
      have h1' : (-1 : ℤ) < k := by exact_mod_cast (by linarith [hb₁.1, hb₂.2] : (-1 : ℝ) < k)
      have h2' : k < (1 : ℤ) := by exact_mod_cast (by linarith [hb₁.2, hb₂.1] : (k : ℝ) < 1)
      omega
    subst hk0
    have hθ : (whCoords z₁ u₁).2.2 = (whCoords z₂ u₂).2.2 := by simp at hk; linarith
    rw [whCoords_seg1 z₁ h1.1.le h1.2.le, whCoords_seg1 z₂ h2.1.le h2.2.le] at hEqX hEqY hθ
    dsimp only at hEqX hEqY hθ
    have hx0 : (z₁ : Euc 2) 0 = (z₂ : Euc 2) 0 := by linarith
    have hs1 : (bingLRho z₁ * Real.cos (4 * Real.pi * (u₁ - 1 / 4))) ^ 2 +
        (bingLRho z₁ * Real.sin (4 * Real.pi * (u₁ - 1 / 4))) ^ 2 = bingLRho z₁ ^ 2 := by
      calc _ = bingLRho z₁ ^ 2 * (Real.cos (4 * Real.pi * (u₁ - 1 / 4)) ^ 2 +
            Real.sin (4 * Real.pi * (u₁ - 1 / 4)) ^ 2) := by ring
        _ = bingLRho z₁ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hs2 : (bingLRho z₂ * Real.cos (4 * Real.pi * (u₂ - 1 / 4))) ^ 2 +
        (bingLRho z₂ * Real.sin (4 * Real.pi * (u₂ - 1 / 4))) ^ 2 = bingLRho z₂ ^ 2 := by
      calc _ = bingLRho z₂ ^ 2 * (Real.cos (4 * Real.pi * (u₂ - 1 / 4)) ^ 2 +
            Real.sin (4 * Real.pi * (u₂ - 1 / 4)) ^ 2) := by ring
        _ = bingLRho z₂ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hsinEq : bingLRho z₁ * Real.sin (4 * Real.pi * (u₁ - 1 / 4)) =
        bingLRho z₂ * Real.sin (4 * Real.pi * (u₂ - 1 / 4)) := by linarith
    have hsq_eq : bingLRho z₁ ^ 2 = bingLRho z₂ ^ 2 := by rw [← hs1, ← hs2, hEqX, hsinEq]
    have hρ_eq : bingLRho z₁ = bingLRho z₂ := by nlinarith only [hsq_eq, hρ₁.1, hρ₂.1]
    have hy0 : (z₁ : Euc 2) 1 = (z₂ : Euc 2) 1 := by unfold bingLRho at hρ_eq; linarith
    rw [hρ_eq] at hEqX
    have hcos : Real.cos (4 * Real.pi * (u₁ - 1 / 4)) = Real.cos (4 * Real.pi * (u₂ - 1 / 4)) :=
      mul_left_cancel₀ (by linarith [hρ₂.1] : bingLRho z₂ ≠ 0) hEqX
    have hangle : 4 * Real.pi * (u₁ - 1 / 4) = 4 * Real.pi * (u₂ - 1 / 4) :=
      Real.injOn_cos ⟨by nlinarith only [Real.pi_pos, h1.1], by nlinarith only [Real.pi_pos, h1.2]⟩
        ⟨by nlinarith only [Real.pi_pos, h2.1], by nlinarith only [Real.pi_pos, h2.2]⟩ hcos
    have hu : u₁ = u₂ := by
      have := mul_left_cancel₀ (by positivity : 4 * Real.pi ≠ 0) hangle; linarith
    refine Prod.ext (Subtype.ext ?_) (by rw [hu])
    ext i; fin_cases i <;> assumption
  · exfalso
    have hb₁ := hreg₁.2.1 h1
    have hb₂ := hreg₂.2.2.2 h2.1
    have hk1 : k = 1 := by
      have h1' : (0 : ℤ) < k := by exact_mod_cast (by linarith [hb₁.1, hb₂.2] : (0 : ℝ) < k)
      have h2' : k < (2 : ℤ) := by exact_mod_cast (by linarith [hb₁.2, hb₂.1] : (k : ℝ) < 2)
      omega
    subst hk1
    have hθ : (whCoords z₁ u₁).2.2 - 1 = (whCoords z₂ u₂).2.2 := by simp at hk; linarith
    rw [whCoords_seg1 z₁ h1.1.le h1.2.le, whCoords_seg3 z₂ h2.1.le] at hEqX hEqY hθ
    dsimp only at hEqX hEqY hθ
    exact clasp_semicircles_disjoint hρ₂.1 hρ₁.1
      hx2_abs (by simpa [abs_neg] using hx1_abs)
      ⟨by nlinarith only [Real.pi_pos, h2.1], by nlinarith only [Real.pi_pos, h2.2]⟩
      ⟨by nlinarith only [Real.pi_pos, h1.1], by nlinarith only [Real.pi_pos, h1.2]⟩
      hEqX.symm hEqY.symm (by linarith)
  · exfalso
    have hb₁ := hreg₁.2.2.2 h1.1
    have hb₂ := hreg₂.2.1 h2
    have hk1 : k = -1 := by
      have h1' : (-2 : ℤ) < k := by exact_mod_cast (by linarith [hb₁.1, hb₂.2] : (-2 : ℝ) < k)
      have h2' : k < (0 : ℤ) := by exact_mod_cast (by linarith [hb₁.2, hb₂.1] : (k : ℝ) < 0)
      omega
    subst hk1
    have hθ : (whCoords z₁ u₁).2.2 = (whCoords z₂ u₂).2.2 - 1 := by simp at hk; linarith
    rw [whCoords_seg3 z₁ h1.1.le, whCoords_seg1 z₂ h2.1.le h2.2.le] at hEqX hEqY hθ
    dsimp only at hEqX hEqY hθ
    exact clasp_semicircles_disjoint hρ₁.1 hρ₂.1
      hx1_abs (by simpa [abs_neg] using hx2_abs)
      ⟨by nlinarith only [Real.pi_pos, h1.1], by nlinarith only [Real.pi_pos, h1.2]⟩
      ⟨by nlinarith only [Real.pi_pos, h2.1], by nlinarith only [Real.pi_pos, h2.2]⟩
      hEqX hEqY (by linarith)
  · have hb₁ := hreg₁.2.2.2 h1.1
    have hb₂ := hreg₂.2.2.2 h2.1
    have hk0 : k = 0 := by
      have h1' : (-1 : ℤ) < k := by exact_mod_cast (by linarith [hb₁.1, hb₂.2] : (-1 : ℝ) < k)
      have h2' : k < (1 : ℤ) := by exact_mod_cast (by linarith [hb₁.2, hb₂.1] : (k : ℝ) < 1)
      omega
    subst hk0
    have hθ : (whCoords z₁ u₁).2.2 = (whCoords z₂ u₂).2.2 := by simp at hk; linarith
    rw [whCoords_seg3 z₁ h1.1.le, whCoords_seg3 z₂ h2.1.le] at hEqX hEqY hθ
    dsimp only at hEqX hEqY hθ
    have hx0 : (z₁ : Euc 2) 0 = (z₂ : Euc 2) 0 := by linarith
    have hs1 : (-bingLRho z₁ * Real.cos (4 * Real.pi * (u₁ - 3 / 4))) ^ 2 +
        (bingLRho z₁ * Real.sin (4 * Real.pi * (u₁ - 3 / 4))) ^ 2 = bingLRho z₁ ^ 2 := by
      calc _ = bingLRho z₁ ^ 2 * (Real.cos (4 * Real.pi * (u₁ - 3 / 4)) ^ 2 +
            Real.sin (4 * Real.pi * (u₁ - 3 / 4)) ^ 2) := by ring
        _ = bingLRho z₁ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hs2 : (-bingLRho z₂ * Real.cos (4 * Real.pi * (u₂ - 3 / 4))) ^ 2 +
        (bingLRho z₂ * Real.sin (4 * Real.pi * (u₂ - 3 / 4))) ^ 2 = bingLRho z₂ ^ 2 := by
      calc _ = bingLRho z₂ ^ 2 * (Real.cos (4 * Real.pi * (u₂ - 3 / 4)) ^ 2 +
            Real.sin (4 * Real.pi * (u₂ - 3 / 4)) ^ 2) := by ring
        _ = bingLRho z₂ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hsinEq : bingLRho z₁ * Real.sin (4 * Real.pi * (u₁ - 3 / 4)) =
        bingLRho z₂ * Real.sin (4 * Real.pi * (u₂ - 3 / 4)) := by linarith
    have hsq_eq : bingLRho z₁ ^ 2 = bingLRho z₂ ^ 2 := by rw [← hs1, ← hs2, hEqY, hsinEq]
    have hρ_eq : bingLRho z₁ = bingLRho z₂ := by nlinarith only [hsq_eq, hρ₁.1, hρ₂.1]
    have hy0 : (z₁ : Euc 2) 1 = (z₂ : Euc 2) 1 := by unfold bingLRho at hρ_eq; linarith
    rw [hρ_eq] at hEqY
    have hcos : Real.cos (4 * Real.pi * (u₁ - 3 / 4)) = Real.cos (4 * Real.pi * (u₂ - 3 / 4)) :=
      mul_left_cancel₀ (neg_ne_zero.mpr (by linarith [hρ₂.1] : bingLRho z₂ ≠ 0)) hEqY
    have hangle : 4 * Real.pi * (u₁ - 3 / 4) = 4 * Real.pi * (u₂ - 3 / 4) :=
      Real.injOn_cos ⟨by nlinarith only [Real.pi_pos, h1.1], by nlinarith only [Real.pi_pos, h1.2]⟩
        ⟨by nlinarith only [Real.pi_pos, h2.1], by nlinarith only [Real.pi_pos, h2.2]⟩ hcos
    have hu : u₁ = u₂ := by
      have := mul_left_cancel₀ (by positivity : 4 * Real.pi ≠ 0) hangle; linarith
    refine Prod.ext (Subtype.ext ?_) (by rw [hu])
    ext i; fin_cases i <;> assumption

private lemma whFun_injective : Function.Injective whFun := by
  rintro ⟨z₁, w₁⟩ ⟨z₂, w₂⟩ h
  obtain ⟨s₁, rfl⟩ := circleOfPhase_surjective w₁
  obtain ⟨s₂, rfl⟩ := circleOfPhase_surjective w₂
  let u₁ := Int.fract s₁
  let u₂ := Int.fract s₂
  have hu₁ : u₁ ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg s₁, Int.fract_lt_one s₁⟩
  have hu₂ : u₂ ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg s₂, Int.fract_lt_one s₂⟩
  have hw₁ : circleOfPhase s₁ = circleOfPhase u₁ := by
    have : s₁ = u₁ + (⌊s₁⌋ : ℤ) := by dsimp [u₁]; linarith [Int.fract_add_floor s₁]
    rw [this]; exact circleOfPhase_add_int _ _
  have hw₂ : circleOfPhase s₂ = circleOfPhase u₂ := by
    have : s₂ = u₂ + (⌊s₂⌋ : ℤ) := by dsimp [u₂]; linarith [Int.fract_add_floor s₂]
    rw [this]; exact circleOfPhase_add_int _ _
  rw [hw₁, hw₂] at h ⊢
  rw [whFun_apply z₁ hu₁.1 hu₁.2, whFun_apply z₂ hu₂.1 hu₂.2] at h
  have hEqX : (whCoords z₁ u₁).1 = (whCoords z₂ u₂).1 :=
    congrArg (fun p : SolidTorus => (p.1 : Euc 2) 0) h
  have hEqY : (whCoords z₁ u₁).2.1 = (whCoords z₂ u₂).2.1 :=
    congrArg (fun p : SolidTorus => (p.1 : Euc 2) 1) h
  have hθc : circleOfPhase (whCoords z₁ u₁).2.2 = circleOfPhase (whCoords z₂ u₂).2.2 :=
    congrArg Prod.snd h
  have hreg₁ := whCoords_theta_region z₁ hu₁
  have hreg₂ := whCoords_theta_region z₂ hu₂
  have hno_cross : ∀ {a b : ℝ}, a ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) →
      (b ∈ Set.Ioc (7 / 8 : ℝ) (69 / 64) ∨ b ∈ Set.Ico (-5 / 64 : ℝ) (1 / 8)) →
      circleOfPhase a ≠ circleOfPhase b := by
    intro a b ha hb hce
    obtain ⟨m, hm⟩ := (circleOfPhase_eq_iff a b).mp hce
    rcases hb with hb | hb
    · have h1' : (-1 : ℤ) < m := by exact_mod_cast (by linarith [ha.1, hb.2] : (-1 : ℝ) < m)
      have h2' : m < (0 : ℤ) := by exact_mod_cast (by linarith [ha.2, hb.1] : (m : ℝ) < 0)
      omega
    · have h1' : (0 : ℤ) < m := by exact_mod_cast (by linarith [ha.1, hb.2] : (0 : ℝ) < m)
      have h2' : m < (1 : ℤ) := by exact_mod_cast (by linarith [ha.2, hb.1] : (m : ℝ) < 1)
      omega
  by_cases hS₁ : u₁ ≤ 1 / 4 ∨ (1 / 2 ≤ u₁ ∧ u₁ ≤ 3 / 4)
  · by_cases hS₂ : u₂ ≤ 1 / 4 ∨ (1 / 2 ≤ u₂ ∧ u₂ ≤ 3 / 4)
    · exact whFun_injective_straight hu₁ hu₂ hS₁ hS₂ hEqX hEqY hθc
    · exfalso
      have hb₁ : (whCoords z₁ u₁).2.2 ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) :=
        hS₁.elim hreg₁.1 hreg₁.2.2.1
      have hb₂ : (whCoords z₂ u₂).2.2 ∈ Set.Ioc (7 / 8 : ℝ) (69 / 64) ∨
          (whCoords z₂ u₂).2.2 ∈ Set.Ico (-5 / 64 : ℝ) (1 / 8) := by
        by_cases h2 : u₂ < 1 / 2
        · exact Or.inl (hreg₂.2.1 ⟨by by_contra hn; exact hS₂ (Or.inl (le_of_not_gt hn)), h2⟩)
        · exact Or.inr (hreg₂.2.2.2 (by by_contra hn; exact hS₂ (Or.inr ⟨le_of_not_gt h2, le_of_not_gt hn⟩)))
      exact hno_cross hb₁ hb₂ hθc
  · by_cases hS₂ : u₂ ≤ 1 / 4 ∨ (1 / 2 ≤ u₂ ∧ u₂ ≤ 3 / 4)
    · exfalso
      have hb₂ : (whCoords z₂ u₂).2.2 ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) :=
        hS₂.elim hreg₂.1 hreg₂.2.2.1
      have hb₁ : (whCoords z₁ u₁).2.2 ∈ Set.Ioc (7 / 8 : ℝ) (69 / 64) ∨
          (whCoords z₁ u₁).2.2 ∈ Set.Ico (-5 / 64 : ℝ) (1 / 8) := by
        by_cases h1 : u₁ < 1 / 2
        · exact Or.inl (hreg₁.2.1 ⟨by by_contra hn; exact hS₁ (Or.inl (le_of_not_gt hn)), h1⟩)
        · exact Or.inr (hreg₁.2.2.2 (by by_contra hn; exact hS₁ (Or.inr ⟨le_of_not_gt h1, le_of_not_gt hn⟩)))
      exact hno_cross hb₂ hb₁ hθc.symm
    · have hc₁ : (1 / 4 < u₁ ∧ u₁ < 1 / 2) ∨ (3 / 4 < u₁ ∧ u₁ < 1) := by
        by_cases h1 : u₁ < 1 / 2
        · exact Or.inl ⟨by by_contra hn; exact hS₁ (Or.inl (le_of_not_gt hn)), h1⟩
        · exact Or.inr ⟨by by_contra hn; exact hS₁ (Or.inr ⟨le_of_not_gt h1, le_of_not_gt hn⟩), hu₁.2⟩
      have hc₂ : (1 / 4 < u₂ ∧ u₂ < 1 / 2) ∨ (3 / 4 < u₂ ∧ u₂ < 1) := by
        by_cases h2 : u₂ < 1 / 2
        · exact Or.inl ⟨by by_contra hn; exact hS₂ (Or.inl (le_of_not_gt hn)), h2⟩
        · exact Or.inr ⟨by by_contra hn; exact hS₂ (Or.inr ⟨le_of_not_gt h2, le_of_not_gt hn⟩), hu₂.2⟩
      exact whFun_injective_clasp hu₁ hu₂ hc₁ hc₂ hEqX hEqY hθc

private noncomputable def whAlphaMid (θ : ℝ) : ℝ := (2 * Real.pi / 3) * (θ - 1 / 8)
private noncomputable def whAlphaL (θ : ℝ) : ℝ := max 0 (whAlphaMid θ)
private noncomputable def whAlphaR (θ : ℝ) : ℝ := min (Real.pi / 2) (whAlphaMid θ)

private def whUMid : Set SolidTorus :=
  {p | ∃ θ ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8), circleOfPhase θ = p.2 ∧
    (64 * (rot2Inv (whAlphaMid θ) ((p.1 : Euc 2) 0) ((p.1 : Euc 2) 1)).1) ^ 2 +
      (64 * (|(rot2Inv (whAlphaMid θ) ((p.1 : Euc 2) 0) ((p.1 : Euc 2) 1)).2| - 3 / 16)) ^ 2 < 1}

private def whUL : Set SolidTorus :=
  {p | ∃ θ ∈ Set.Ioo (-1 / 8 : ℝ) (1 / 4), circleOfPhase θ = p.2 ∧
    (64 * (rot2Inv (whAlphaL θ) ((p.1 : Euc 2) 0) ((p.1 : Euc 2) 1)).1) ^ 2 +
      (64 * (Real.sqrt ((rot2Inv (whAlphaL θ) ((p.1 : Euc 2) 0) ((p.1 : Euc 2) 1)).2 ^ 2 +
        (max (1 / 8 - θ) 0) ^ 2) - 3 / 16)) ^ 2 < 1}

private def whUR : Set SolidTorus :=
  {p | ∃ θ ∈ Set.Ioo (3 / 4 : ℝ) (9 / 8), circleOfPhase θ = p.2 ∧
    (64 * (rot2Inv (whAlphaR θ) ((p.1 : Euc 2) 0) ((p.1 : Euc 2) 1)).1) ^ 2 +
      (64 * (Real.sqrt ((rot2Inv (whAlphaR θ) ((p.1 : Euc 2) 0) ((p.1 : Euc 2) 1)).2 ^ 2 +
        (max (θ - 7 / 8) 0) ^ 2) - 3 / 16)) ^ 2 < 1}

private lemma whFun_image_int_subset : whFun '' intSolidTorus ⊆ whUMid ∪ (whUL ∪ whUR) := by
  rintro ⟨z, w⟩ ⟨⟨z₀, w₀⟩, hz₀, hEq⟩
  obtain ⟨s, rfl⟩ := circleOfPhase_surjective w₀
  let u := Int.fract s
  have hu0 : 0 ≤ u := Int.fract_nonneg s
  have hu1 : u < 1 := Int.fract_lt_one s
  have hw : circleOfPhase s = circleOfPhase u := by
    have : s = u + (⌊s⌋ : ℤ) := by dsimp [u]; linarith [Int.fract_add_floor s]
    rw [this]; exact circleOfPhase_add_int _ _
  rw [hw, whFun_apply z₀ hu0 hu1] at hEq
  have hz₀sq : (z₀ : Euc 2) 0 ^ 2 + (z₀ : Euc 2) 1 ^ 2 < 1 := by
    rw [← norm_sq_euc2]
    have hz₀lt : ‖(z₀ : Euc 2)‖ < 1 := by
      have h : (z₀ : Euc 2) ∈ Metric.ball (0 : Euc 2) 1 := hz₀
      rwa [Metric.mem_ball, dist_zero_right] at h
    nlinarith only [hz₀lt, norm_nonneg (z₀ : Euc 2)]
  have hρ := bingLRho_bounds z₀
  have hρpos : 0 < bingLRho z₀ := by linarith
  have hx : (z : Euc 2) 0 = (whCoords z₀ u).1 :=
    (congrArg (fun p : SolidTorus => (p.1 : Euc 2) 0) hEq).symm
  have hy : (z : Euc 2) 1 = (whCoords z₀ u).2.1 :=
    (congrArg (fun p : SolidTorus => (p.1 : Euc 2) 1) hEq).symm
  have hθw : circleOfPhase (whCoords z₀ u).2.2 = w := congrArg Prod.snd hEq
  by_cases h1 : u < 1 / 4
  · by_cases h10 : u = 0
    · right; left
      refine ⟨1 / 8, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
      · rw [h10, whCoords_seg0 z₀ (by norm_num)] at hθw; simpa using hθw
      · rw [h10, whCoords_seg0 z₀ (by norm_num)] at hx hy
        have hα0 : whAlphaL (1 / 8) = 0 := by unfold whAlphaL whAlphaMid; norm_num
        rw [hα0, hx, hy]; dsimp only
        have hrot0 : rot2 0 ((1 / 64) * (z₀ : Euc 2) 0) (bingLRho z₀) =
            ((1 / 64) * (z₀ : Euc 2) 0, bingLRho z₀) := by simp [rot2]
        have hinv0 : rot2Inv 0 ((1 / 64) * (z₀ : Euc 2) 0) (bingLRho z₀) =
            ((1 / 64) * (z₀ : Euc 2) 0, bingLRho z₀) := by simp [rot2Inv]
        rw [mul_zero, hrot0, hinv0]
        dsimp only
        rw [sub_self, max_self, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq hρpos.le]
        have h1' : 64 * ((1 / 64) * (z₀ : Euc 2) 0) = (z₀ : Euc 2) 0 := by ring
        have h2' : 64 * (bingLRho z₀ - 3 / 16) = (z₀ : Euc 2) 1 := by unfold bingLRho; ring
        rwa [h1', h2']
    · left
      have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm h10)
      refine ⟨1 / 8 + 3 * u, ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [whCoords_seg0 z₀ h1.le] at hθw; exact hθw
      · rw [whCoords_seg0 z₀ h1.le] at hx hy
        have hα : whAlphaMid (1 / 8 + 3 * u) = 2 * Real.pi * u := by unfold whAlphaMid; ring
        rw [hx, hy, hα, rot2Inv_rot2]
        dsimp only
        rw [abs_of_pos hρpos]
        have h1' : 64 * ((1 / 64) * (z₀ : Euc 2) 0) = (z₀ : Euc 2) 0 := by ring
        have h2' : 64 * (bingLRho z₀ - 3 / 16) = (z₀ : Euc 2) 1 := by unfold bingLRho; ring
        rwa [h1', h2']
  · by_cases h2 : u ≤ 1 / 2
    · right; right
      have hθ_eq : (whCoords z₀ u).2.2 = 7 / 8 + bingLRho z₀ * Real.sin (4 * Real.pi * (u - 1 / 4)) := by
        rw [whCoords_seg1 z₀ (le_of_not_gt h1) h2]
      have hsin0 : 0 ≤ Real.sin (4 * Real.pi * (u - 1 / 4)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith only [Real.pi_pos, h1])
          (by nlinarith only [Real.pi_pos, h2])
      have hsin1 : Real.sin (4 * Real.pi * (u - 1 / 4)) ≤ 1 := Real.sin_le_one _
      have hθ_ge : 7 / 8 ≤ (whCoords z₀ u).2.2 := by nlinarith only [hρ.1, hsin0, hθ_eq]
      refine ⟨(whCoords z₀ u).2.2, ⟨by linarith, by nlinarith only [hρ.1, hρ.2, hsin0, hsin1, hθ_eq]⟩, hθw, ?_⟩
      have hα : whAlphaR (whCoords z₀ u).2.2 = Real.pi / 2 := by
        unfold whAlphaR whAlphaMid
        exact min_eq_left (by nlinarith only [Real.pi_pos, hθ_ge])
      rw [hα, hx, hy, whCoords_seg1 z₀ (le_of_not_gt h1) h2]
      dsimp only [rot2Inv]
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
      have hsub : 7 / 8 + bingLRho z₀ * Real.sin (4 * Real.pi * (u - 1 / 4)) - 7 / 8 =
          bingLRho z₀ * Real.sin (4 * Real.pi * (u - 1 / 4)) := by ring
      rw [hsub, max_eq_left (mul_nonneg hρpos.le hsin0)]
      have hsq : (bingLRho z₀ * Real.cos (4 * Real.pi * (u - 1 / 4)) * 1 +
          -(1 / 64 * (z₀ : Euc 2) 0) * 0) ^ 2 +
          (bingLRho z₀ * Real.sin (4 * Real.pi * (u - 1 / 4))) ^ 2 = bingLRho z₀ ^ 2 := by
        calc _ = bingLRho z₀ ^ 2 * (Real.cos (4 * Real.pi * (u - 1 / 4)) ^ 2 +
              Real.sin (4 * Real.pi * (u - 1 / 4)) ^ 2) := by ring
          _ = bingLRho z₀ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [hsq, Real.sqrt_sq hρpos.le]
      have h1' : 64 * (bingLRho z₀ * Real.cos (4 * Real.pi * (u - 1 / 4)) * 0 -
          -(1 / 64 * (z₀ : Euc 2) 0) * 1) = (z₀ : Euc 2) 0 := by ring
      have h2' : 64 * (bingLRho z₀ - 3 / 16) = (z₀ : Euc 2) 1 := by unfold bingLRho; ring
      rwa [h1', h2']
    · by_cases h3 : u < 3 / 4
      · left
        refine ⟨7 / 8 - 3 * (u - 1 / 2), ⟨by linarith, by linarith⟩, ?_, ?_⟩
        · rw [whCoords_seg2 z₀ (le_of_not_ge h2) h3.le] at hθw; exact hθw
        · rw [whCoords_seg2 z₀ (le_of_not_ge h2) h3.le] at hx hy
          have hα : whAlphaMid (7 / 8 - 3 * (u - 1 / 2)) =
              Real.pi / 2 - 2 * Real.pi * (u - 1 / 2) := by unfold whAlphaMid; ring
          rw [hx, hy, hα, rot2Inv_rot2]
          dsimp only
          rw [abs_neg, abs_of_pos hρpos]
          have h1' : 64 * ((1 / 64) * (z₀ : Euc 2) 0) = (z₀ : Euc 2) 0 := by ring
          have h2' : 64 * (bingLRho z₀ - 3 / 16) = (z₀ : Euc 2) 1 := by unfold bingLRho; ring
          rwa [h1', h2']
      · right; left
        have hθ_eq : (whCoords z₀ u).2.2 = 1 / 8 - bingLRho z₀ * Real.sin (4 * Real.pi * (u - 3 / 4)) := by
          rw [whCoords_seg3 z₀ (le_of_not_gt h3)]
        have hsin0 : 0 ≤ Real.sin (4 * Real.pi * (u - 3 / 4)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith only [Real.pi_pos, h3])
            (by nlinarith only [Real.pi_pos, hu1])
        have hsin1 : Real.sin (4 * Real.pi * (u - 3 / 4)) ≤ 1 := Real.sin_le_one _
        have hθ_le : (whCoords z₀ u).2.2 ≤ 1 / 8 := by nlinarith only [hρ.1, hsin0, hθ_eq]
        refine ⟨(whCoords z₀ u).2.2, ⟨by nlinarith only [hρ.1, hρ.2, hsin0, hsin1, hθ_eq], by linarith⟩, hθw, ?_⟩
        have hα : whAlphaL (whCoords z₀ u).2.2 = 0 := by
          unfold whAlphaL whAlphaMid
          exact max_eq_left (by nlinarith only [Real.pi_pos, hθ_le])
        rw [hα, hx, hy, whCoords_seg3 z₀ (le_of_not_gt h3)]
        dsimp only [rot2Inv]
        rw [Real.cos_zero, Real.sin_zero]
        have hsub : 1 / 8 - (1 / 8 - bingLRho z₀ * Real.sin (4 * Real.pi * (u - 3 / 4))) =
            bingLRho z₀ * Real.sin (4 * Real.pi * (u - 3 / 4)) := by ring
        rw [hsub, max_eq_left (mul_nonneg hρpos.le hsin0)]
        have hsq : (1 / 64 * (z₀ : Euc 2) 0 * 0 +
            -bingLRho z₀ * Real.cos (4 * Real.pi * (u - 3 / 4)) * 1) ^ 2 +
            (bingLRho z₀ * Real.sin (4 * Real.pi * (u - 3 / 4))) ^ 2 = bingLRho z₀ ^ 2 := by
          calc _ = bingLRho z₀ ^ 2 * (Real.cos (4 * Real.pi * (u - 3 / 4)) ^ 2 +
                Real.sin (4 * Real.pi * (u - 3 / 4)) ^ 2) := by ring
            _ = bingLRho z₀ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        rw [hsq, Real.sqrt_sq hρpos.le]
        have h1' : 64 * (1 / 64 * (z₀ : Euc 2) 0 * 1 -
            -bingLRho z₀ * Real.cos (4 * Real.pi * (u - 3 / 4)) * 0) = (z₀ : Euc 2) 0 := by ring
        have h2' : 64 * (bingLRho z₀ - 3 / 16) = (z₀ : Euc 2) 1 := by unfold bingLRho; ring
        rwa [h1', h2']

private lemma whFun_fromMid {z : ClosedUnitBall 2} {θ : ℝ}
    (hθ : θ ∈ Set.Icc (1 / 8 : ℝ) (7 / 8))
    (hlt : (64 * (rot2Inv (whAlphaMid θ) ((z : Euc 2) 0) ((z : Euc 2) 1)).1) ^ 2 +
      (64 * (|(rot2Inv (whAlphaMid θ) ((z : Euc 2) 0) ((z : Euc 2) 1)).2| - 3 / 16)) ^ 2 < 1) :
    (z, circleOfPhase θ) ∈ whFun '' intSolidTorus := by
  set r := rot2Inv (whAlphaMid θ) ((z : Euc 2) 0) ((z : Euc 2) 1)
  let x₀ := 64 * r.1
  let y₀ := 64 * (|r.2| - 3 / 16)
  have hsq : x₀ ^ 2 + y₀ ^ 2 < 1 := hlt
  let z₀ : ClosedUnitBall 2 := ⟨mkEuc2 x₀ y₀, by
    show mkEuc2 x₀ y₀ ∈ Metric.closedBall (0 : Euc 2) 1
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖mkEuc2 x₀ y₀‖ ^ 2 < 1 := by rwa [norm_sq_mkEuc2]
    nlinarith [norm_nonneg (mkEuc2 x₀ y₀)]⟩
  have hz₀_int : ∀ w₀, (z₀, w₀) ∈ intSolidTorus := fun _ => by
    rw [mem_intSolidTorus_iff]
    have h1 : ‖(z₀ : Euc 2)‖ ^ 2 < 1 := by change ‖mkEuc2 x₀ y₀‖ ^ 2 < 1; rwa [norm_sq_mkEuc2]
    nlinarith [norm_nonneg (z₀ : Euc 2)]
  have hρ_eq : bingLRho z₀ = |r.2| := by change 3 / 16 + (1 / 64) * y₀ = |r.2|; dsimp [y₀]; ring
  have hx_eq : (1 / 64) * (z₀ : Euc 2) 0 = r.1 := by change (1 / 64) * x₀ = r.1; dsimp [x₀]; ring
  rcases le_total 0 r.2 with hr2 | hr2
  · let u := (θ - 1 / 8) / 3
    have hu1 : 0 ≤ u := by dsimp [u]; linarith [hθ.1]
    have hu2 : u ≤ 1 / 4 := by dsimp [u]; linarith [hθ.2]
    refine ⟨(z₀, circleOfPhase u), hz₀_int _, ?_⟩
    rw [whFun_apply_Icc z₀ hu1 (by linarith)]
    have hc : whCoords z₀ u = ((z : Euc 2) 0, (z : Euc 2) 1, θ) := by
      rw [whCoords_seg0 z₀ hu2, hx_eq, hρ_eq, abs_of_nonneg hr2]
      have hα : 2 * Real.pi * u = whAlphaMid θ := by dsimp [u, whAlphaMid]; ring
      have hθ' : 1 / 8 + 3 * u = θ := by dsimp [u]; ring
      rw [hα, hθ']
      have hrr := rot2_rot2Inv (whAlphaMid θ) ((z : Euc 2) 0) ((z : Euc 2) 1)
      dsimp only [r]
      rw [congrArg Prod.fst hrr, congrArg Prod.snd hrr]
    apply Prod.ext
    · apply Subtype.ext; change mkEuc2 (whCoords z₀ u).1 (whCoords z₀ u).2.1 = (z : Euc 2)
      rw [hc]; exact mkEuc2_eta (z : Euc 2)
    · change circleOfPhase (whCoords z₀ u).2.2 = circleOfPhase θ; rw [hc]
  · let u := 1 / 2 + (7 / 8 - θ) / 3
    have hu1 : 1 / 2 ≤ u := by dsimp [u]; linarith [hθ.2]
    have hu2 : u ≤ 3 / 4 := by dsimp [u]; linarith [hθ.1]
    refine ⟨(z₀, circleOfPhase u), hz₀_int _, ?_⟩
    rw [whFun_apply_Icc z₀ (by linarith) (by linarith)]
    have hc : whCoords z₀ u = ((z : Euc 2) 0, (z : Euc 2) 1, θ) := by
      rw [whCoords_seg2 z₀ hu1 hu2, hx_eq, hρ_eq, abs_of_nonpos hr2, neg_neg]
      have hα : Real.pi / 2 - 2 * Real.pi * (u - 1 / 2) = whAlphaMid θ := by
        dsimp [u, whAlphaMid]; ring
      have hθ' : 7 / 8 - 3 * (u - 1 / 2) = θ := by dsimp [u]; ring
      rw [hα, hθ']
      have hrr := rot2_rot2Inv (whAlphaMid θ) ((z : Euc 2) 0) ((z : Euc 2) 1)
      dsimp only [r]
      rw [congrArg Prod.fst hrr, congrArg Prod.snd hrr]
    apply Prod.ext
    · apply Subtype.ext; change mkEuc2 (whCoords z₀ u).1 (whCoords z₀ u).2.1 = (z : Euc 2)
      rw [hc]; exact mkEuc2_eta (z : Euc 2)
    · change circleOfPhase (whCoords z₀ u).2.2 = circleOfPhase θ; rw [hc]

private lemma whUL_subset : whUL ⊆ whFun '' intSolidTorus := by
  rintro ⟨z, w⟩ ⟨θ, hθ, rfl, hlt⟩
  by_cases hgt : 1 / 8 ≤ θ
  · apply whFun_fromMid ⟨hgt, by linarith [hθ.2]⟩
    have hα : whAlphaL θ = whAlphaMid θ :=
      max_eq_right (by unfold whAlphaMid; nlinarith only [Real.pi_pos, hgt])
    have hmax : max (1 / 8 - θ) 0 = 0 := max_eq_right (by linarith)
    rw [hα, hmax, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs] at hlt
    exact hlt
  · have hα : whAlphaL θ = 0 := max_eq_left (by unfold whAlphaMid; nlinarith only [Real.pi_pos, hgt])
    rw [hα] at hlt
    dsimp only [rot2Inv] at hlt
    simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero, zero_add] at hlt
    let ρ := Real.sqrt ((z : Euc 2) 1 ^ 2 + (max (1 / 8 - θ) 0) ^ 2)
    have hρsq : ρ ^ 2 = (z : Euc 2) 1 ^ 2 + (1 / 8 - θ) ^ 2 := by
      dsimp [ρ]; rw [max_eq_left (by linarith), Real.sq_sqrt (by positivity)]
    have hρ_lo : 11 / 64 < ρ := by
      have : (64 * (ρ - 3 / 16)) ^ 2 < 1 := by nlinarith only [hlt]
      nlinarith only [this]
    have hρpos : 0 < ρ := by linarith
    let z₀ : ClosedUnitBall 2 := ⟨mkEuc2 (64 * (z : Euc 2) 0) (64 * (ρ - 3 / 16)), by
      show mkEuc2 _ _ ∈ Metric.closedBall (0 : Euc 2) 1
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖mkEuc2 (64 * (z : Euc 2) 0) (64 * (ρ - 3 / 16))‖ ^ 2 < 1 := by
        rwa [norm_sq_mkEuc2]
      nlinarith only [h1, norm_nonneg (mkEuc2 (64 * (z : Euc 2) 0) (64 * (ρ - 3 / 16)))]⟩
    have hy_le : |-(z : Euc 2) 1 / ρ| ≤ 1 := by
      rw [abs_div, abs_neg, abs_of_pos hρpos, div_le_one hρpos]
      have h1 : (z : Euc 2) 1 ^ 2 ≤ ρ ^ 2 := by nlinarith only [hρsq]
      rw [← sq_abs] at h1; nlinarith only [h1, abs_nonneg ((z : Euc 2) 1), hρpos]
    let ψ := Real.arccos (-(z : Euc 2) 1 / ρ)
    let u := 3 / 4 + ψ / (4 * Real.pi)
    have hu1 : 3 / 4 ≤ u := by
      dsimp [u]; linarith [div_nonneg (Real.arccos_nonneg (-(z : Euc 2) 1 / ρ)) (by positivity : (0 : ℝ) ≤ 4 * Real.pi)]
    have hu2 : u ≤ 1 := by
      dsimp [u]
      have : ψ / (4 * Real.pi) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]; linarith [Real.arccos_le_pi (-(z : Euc 2) 1 / ρ)]
      linarith
    refine ⟨(z₀, circleOfPhase u), ?_, ?_⟩
    · rw [mem_intSolidTorus_iff]
      have h1 : ‖(z₀ : Euc 2)‖ ^ 2 < 1 := by
        change ‖mkEuc2 (64 * (z : Euc 2) 0) (64 * (ρ - 3 / 16))‖ ^ 2 < 1
        rwa [norm_sq_mkEuc2]
      nlinarith [norm_nonneg (z₀ : Euc 2)]
    · rw [whFun_apply_Icc z₀ (by linarith) hu2]
      have hc : whCoords z₀ u = ((z : Euc 2) 0, (z : Euc 2) 1, θ) := by
        rw [whCoords_seg3 z₀ hu1]
        have hρz : bingLRho z₀ = ρ := by change 3 / 16 + (1 / 64) * (64 * (ρ - 3 / 16)) = ρ; ring
        have hxz : (1 / 64) * (z₀ : Euc 2) 0 = (z : Euc 2) 0 := by
          change (1 / 64) * (64 * (z : Euc 2) 0) = (z : Euc 2) 0; ring
        have h4pi : 4 * Real.pi * (u - 3 / 4) = ψ := by dsimp [u]; field_simp [Real.pi_ne_zero]; ring
        rw [hρz, hxz, h4pi]
        have hcos : -ρ * Real.cos ψ = (z : Euc 2) 1 := by
          rw [Real.cos_arccos (abs_le.mp hy_le).1 (abs_le.mp hy_le).2]; field_simp [hρpos.ne']
        have hsin : ρ * Real.sin ψ = 1 / 8 - θ := by
          rw [Real.sin_arccos]
          have h1 : 1 - (-(z : Euc 2) 1 / ρ) ^ 2 = ((1 / 8 - θ) / ρ) ^ 2 := by
            field_simp [hρpos.ne']; linarith
          rw [h1, Real.sqrt_sq (div_nonneg (by linarith) hρpos.le), mul_div_cancel₀ _ hρpos.ne']
        rw [hcos, hsin]; ext <;> ring
      apply Prod.ext
      · apply Subtype.ext; change mkEuc2 (whCoords z₀ u).1 (whCoords z₀ u).2.1 = (z : Euc 2)
        rw [hc]; exact mkEuc2_eta (z : Euc 2)
      · change circleOfPhase (whCoords z₀ u).2.2 = circleOfPhase θ; rw [hc]

private lemma whUR_subset : whUR ⊆ whFun '' intSolidTorus := by
  rintro ⟨z, w⟩ ⟨θ, hθ, rfl, hlt⟩
  by_cases hle : θ ≤ 7 / 8
  · apply whFun_fromMid ⟨by linarith [hθ.1], hle⟩
    have hα : whAlphaR θ = whAlphaMid θ :=
      min_eq_right (by unfold whAlphaMid; nlinarith only [Real.pi_pos, hle])
    have hmax : max (θ - 7 / 8) 0 = 0 := max_eq_right (by linarith)
    rw [hα, hmax, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs] at hlt
    exact hlt
  · have hα : whAlphaR θ = Real.pi / 2 := min_eq_left (by unfold whAlphaMid; nlinarith only [Real.pi_pos, hle])
    rw [hα] at hlt
    dsimp only [rot2Inv] at hlt
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one, zero_sub, add_zero] at hlt
    let ρ := Real.sqrt ((z : Euc 2) 0 ^ 2 + (max (θ - 7 / 8) 0) ^ 2)
    have hρsq : ρ ^ 2 = (z : Euc 2) 0 ^ 2 + (θ - 7 / 8) ^ 2 := by
      dsimp [ρ]; rw [max_eq_left (by linarith), Real.sq_sqrt (by positivity)]
    have hρ_lo : 11 / 64 < ρ := by
      have : (64 * (ρ - 3 / 16)) ^ 2 < 1 := by nlinarith only [hlt]
      nlinarith only [this]
    have hρpos : 0 < ρ := by linarith
    let z₀ : ClosedUnitBall 2 := ⟨mkEuc2 (64 * -((z : Euc 2) 1)) (64 * (ρ - 3 / 16)), by
      show mkEuc2 _ _ ∈ Metric.closedBall (0 : Euc 2) 1
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖mkEuc2 (64 * -((z : Euc 2) 1)) (64 * (ρ - 3 / 16))‖ ^ 2 < 1 := by
        rwa [norm_sq_mkEuc2]
      nlinarith only [h1, norm_nonneg (mkEuc2 (64 * -((z : Euc 2) 1)) (64 * (ρ - 3 / 16)))]⟩
    have hx_le : |(z : Euc 2) 0 / ρ| ≤ 1 := by
      rw [abs_div, abs_of_pos hρpos, div_le_one hρpos]
      have h1 : (z : Euc 2) 0 ^ 2 ≤ ρ ^ 2 := by nlinarith only [hρsq]
      rw [← sq_abs] at h1; nlinarith only [h1, abs_nonneg ((z : Euc 2) 0), hρpos]
    let ψ := Real.arccos ((z : Euc 2) 0 / ρ)
    let u := 1 / 4 + ψ / (4 * Real.pi)
    have hu1 : 1 / 4 ≤ u := by
      dsimp [u]; linarith [div_nonneg (Real.arccos_nonneg ((z : Euc 2) 0 / ρ)) (by positivity : (0 : ℝ) ≤ 4 * Real.pi)]
    have hu2 : u ≤ 1 / 2 := by
      dsimp [u]
      have : ψ / (4 * Real.pi) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]; linarith [Real.arccos_le_pi ((z : Euc 2) 0 / ρ)]
      linarith
    refine ⟨(z₀, circleOfPhase u), ?_, ?_⟩
    · rw [mem_intSolidTorus_iff]
      have h1 : ‖(z₀ : Euc 2)‖ ^ 2 < 1 := by
        change ‖mkEuc2 (64 * -((z : Euc 2) 1)) (64 * (ρ - 3 / 16))‖ ^ 2 < 1
        rwa [norm_sq_mkEuc2]
      nlinarith [norm_nonneg (z₀ : Euc 2)]
    · rw [whFun_apply_Icc z₀ (by linarith) (by linarith)]
      have hc : whCoords z₀ u = ((z : Euc 2) 0, (z : Euc 2) 1, θ) := by
        rw [whCoords_seg1 z₀ hu1 hu2]
        have hρz : bingLRho z₀ = ρ := by change 3 / 16 + (1 / 64) * (64 * (ρ - 3 / 16)) = ρ; ring
        have hxz : -((1 / 64) * (z₀ : Euc 2) 0) = (z : Euc 2) 1 := by
          change -((1 / 64) * (64 * -((z : Euc 2) 1))) = (z : Euc 2) 1; ring
        have h4pi : 4 * Real.pi * (u - 1 / 4) = ψ := by dsimp [u]; field_simp [Real.pi_ne_zero]; ring
        rw [hρz, hxz, h4pi]
        have hcos : ρ * Real.cos ψ = (z : Euc 2) 0 := by
          rw [Real.cos_arccos (abs_le.mp hx_le).1 (abs_le.mp hx_le).2]; field_simp [hρpos.ne']
        have hsin : ρ * Real.sin ψ = θ - 7 / 8 := by
          rw [Real.sin_arccos]
          have h1 : 1 - ((z : Euc 2) 0 / ρ) ^ 2 = ((θ - 7 / 8) / ρ) ^ 2 := by
            field_simp [hρpos.ne']; linarith
          rw [h1, Real.sqrt_sq (div_nonneg (by linarith) hρpos.le), mul_div_cancel₀ _ hρpos.ne']
        rw [hcos, hsin]; ext <;> ring
      apply Prod.ext
      · apply Subtype.ext; change mkEuc2 (whCoords z₀ u).1 (whCoords z₀ u).2.1 = (z : Euc 2)
        rw [hc]; exact mkEuc2_eta (z : Euc 2)
      · change circleOfPhase (whCoords z₀ u).2.2 = circleOfPhase θ; rw [hc]

private lemma isOpen_whFun_image_int : IsOpen (whFun '' intSolidTorus) := by
  have hcont_rotInv : ∀ (fα : ℝ → ℝ), Continuous fα →
      Continuous (fun q : ClosedUnitBall 2 × ℝ => (rot2Inv (fα q.2) ((q.1 : Euc 2) 0) ((q.1 : Euc 2) 1)).1) ∧
      Continuous (fun q : ClosedUnitBall 2 × ℝ => (rot2Inv (fα q.2) ((q.1 : Euc 2) 0) ((q.1 : Euc 2) 1)).2) := by
    intro fα hfα
    have hc0 : Continuous (fun q : ClosedUnitBall 2 × ℝ => (q.1 : Euc 2) 0) :=
      (continuous_euc2_coord 0).comp (continuous_subtype_val.comp continuous_fst)
    have hc1 : Continuous (fun q : ClosedUnitBall 2 × ℝ => (q.1 : Euc 2) 1) :=
      (continuous_euc2_coord 1).comp (continuous_subtype_val.comp continuous_fst)
    unfold rot2Inv
    have hα' : Continuous (fun q : ClosedUnitBall 2 × ℝ => fα q.2) := hfα.comp continuous_snd
    exact ⟨(hc0.mul (Real.continuous_cos.comp hα')).sub (hc1.mul (Real.continuous_sin.comp hα')),
      (hc0.mul (Real.continuous_sin.comp hα')).add (hc1.mul (Real.continuous_cos.comp hα'))⟩
  have hUMid_open : IsOpen whUMid := by
    refine isOpen_circleStrip (1 / 8) (7 / 8)
      (P := fun z θ =>
        (64 * (rot2Inv (whAlphaMid θ) ((z : Euc 2) 0) ((z : Euc 2) 1)).1) ^ 2 +
          (64 * (|(rot2Inv (whAlphaMid θ) ((z : Euc 2) 0) ((z : Euc 2) 1)).2| - 3 / 16)) ^ 2 < 1) ?_
    have hr := hcont_rotInv whAlphaMid (by unfold whAlphaMid; fun_prop)
    exact (isOpen_Ioo.preimage continuous_snd).inter
      (isOpen_lt (((continuous_const.mul hr.1).pow 2).add
        ((continuous_const.mul (hr.2.abs.sub continuous_const)).pow 2)) continuous_const)
  have hUL_open : IsOpen whUL := by
    refine isOpen_circleStrip (-1 / 8) (1 / 4)
      (P := fun z θ =>
        (64 * (rot2Inv (whAlphaL θ) ((z : Euc 2) 0) ((z : Euc 2) 1)).1) ^ 2 +
          (64 * (Real.sqrt ((rot2Inv (whAlphaL θ) ((z : Euc 2) 0) ((z : Euc 2) 1)).2 ^ 2 +
            (max (1 / 8 - θ) 0) ^ 2) - 3 / 16)) ^ 2 < 1) ?_
    have hr := hcont_rotInv whAlphaL (by unfold whAlphaL whAlphaMid; fun_prop)
    have hρ : Continuous (fun q : ClosedUnitBall 2 × ℝ =>
        Real.sqrt ((rot2Inv (whAlphaL q.2) ((q.1 : Euc 2) 0) ((q.1 : Euc 2) 1)).2 ^ 2 +
          (max (1 / 8 - q.2) 0) ^ 2)) :=
      Real.continuous_sqrt.comp ((hr.2.pow 2).add (((continuous_const.sub continuous_snd).max continuous_const).pow 2))
    exact (isOpen_Ioo.preimage continuous_snd).inter
      (isOpen_lt (((continuous_const.mul hr.1).pow 2).add
        ((continuous_const.mul (hρ.sub continuous_const)).pow 2)) continuous_const)
  have hUR_open : IsOpen whUR := by
    refine isOpen_circleStrip (3 / 4) (9 / 8)
      (P := fun z θ =>
        (64 * (rot2Inv (whAlphaR θ) ((z : Euc 2) 0) ((z : Euc 2) 1)).1) ^ 2 +
          (64 * (Real.sqrt ((rot2Inv (whAlphaR θ) ((z : Euc 2) 0) ((z : Euc 2) 1)).2 ^ 2 +
            (max (θ - 7 / 8) 0) ^ 2) - 3 / 16)) ^ 2 < 1) ?_
    have hr := hcont_rotInv whAlphaR (by unfold whAlphaR whAlphaMid; fun_prop)
    have hρ : Continuous (fun q : ClosedUnitBall 2 × ℝ =>
        Real.sqrt ((rot2Inv (whAlphaR q.2) ((q.1 : Euc 2) 0) ((q.1 : Euc 2) 1)).2 ^ 2 +
          (max (q.2 - 7 / 8) 0) ^ 2)) :=
      Real.continuous_sqrt.comp ((hr.2.pow 2).add (((continuous_snd.sub continuous_const).max continuous_const).pow 2))
    exact (isOpen_Ioo.preimage continuous_snd).inter
      (isOpen_lt (((continuous_const.mul hr.1).pow 2).add
        ((continuous_const.mul (hρ.sub continuous_const)).pow 2)) continuous_const)
  have hsupset : whUMid ∪ (whUL ∪ whUR) ⊆ whFun '' intSolidTorus := by
    rintro ⟨z, w⟩ (hp | hp | hp)
    · rcases hp with ⟨θ, hθ, rfl, hlt⟩
      exact whFun_fromMid ⟨hθ.1.le, hθ.2.le⟩ hlt
    · exact whUL_subset hp
    · exact whUR_subset hp
  rw [Set.Subset.antisymm whFun_image_int_subset hsupset]
  exact hUMid_open.union (hUL_open.union hUR_open)

/-- Explicit 3D Whitehead double in `SolidTorus = D² × S¹`. -/
noncomputable def whiteheadEmb : SolidTorusEmb where
  toFun := whFun
  continuous_toFun :=
    continuous_liftSolidTorusMap (fun p => whBase (p.1, Int.fract p.2))
      (continuous_fract_periodic whBase continuousOn_whBase whBase_per)
      (fun z s => by simp [Int.fract_add_one])
  injective := whFun_injective
  isOpen_image_int := isOpen_whFun_image_int

lemma whiteheadEmb_norm_le_half (p : SolidTorus) :
    ‖((whiteheadEmb.toFun p).1 : Euc 2)‖ ≤ 1 / 2 := by
  rcases p with ⟨z, w⟩
  obtain ⟨s, rfl⟩ := circleOfPhase_surjective w
  let u := Int.fract s
  have hw : circleOfPhase s = circleOfPhase u := by
    have : s = u + (⌊s⌋ : ℤ) := by dsimp [u]; linarith [Int.fract_add_floor s]
    rw [this]; exact circleOfPhase_add_int _ _
  change ‖((whFun (z, circleOfPhase s)).1 : Euc 2)‖ ≤ 1 / 2
  rw [hw, whFun_apply z (Int.fract_nonneg s) (Int.fract_lt_one s)]
  exact whCoords_norm_le_half z u

lemma whiteheadEmb_range_subset_int : Set.range whiteheadEmb.toFun ⊆ intSolidTorus := by
  rintro _ ⟨p, rfl⟩
  rw [mem_intSolidTorus_iff]
  linarith [whiteheadEmb_norm_le_half p]

/-! ## Part 3 (Section 5): Meridional Interlacing, Bing Rotation Trick, Whitehead Bound, and Main Theorems -/

/-! ### Helper Evaluation Lemmas for `dampedTwist` and Piecewise-Linear Circle Lifts -/

lemma dampedTwist_fst (r : ℝ) (hr1 : r < 1) (f : CircleLift)
    (t : Set.Icc (0 : ℝ) 1) (p : SolidTorus) :
    ((dampedTwist r hr1 f).toFun t p).1 = p.1 := rfl

private lemma pwlCircleLift2_apply_Icc {y₀ y₁ s : ℝ} (h01 : y₀ < y₁) (h12 : y₁ < y₀ + 1)
    (hs1 : -1 / 8 ≤ s) (hs2 : s ≤ 7 / 8) :
    (CircleLift.pwlCircleLift2 y₀ y₁ h01 h12).toFun s = CircleLift.pwlBase2 y₀ y₁ (s + 1 / 8) := by
  have h : (CircleLift.pwlCircleLift2 y₀ y₁ h01 h12).toFun s =
      CircleLift.pwlBase2 y₀ y₁ (s - (-1 / 8)) :=
    CircleLift.ofIcc_apply_of_mem _ _ _ hs1 (by linarith)
  rw [h]; congr 1; ring

private lemma pwlCircleLift2_at_m18 {y₀ y₁ : ℝ} (h01 : y₀ < y₁) (h12 : y₁ < y₀ + 1) :
    (CircleLift.pwlCircleLift2 y₀ y₁ h01 h12).toFun (-1 / 8) = y₀ := by
  rw [pwlCircleLift2_apply_Icc h01 h12 le_rfl (by norm_num)]
  have : (-1 / 8 : ℝ) + 1 / 8 = 0 := by ring
  rw [this, CircleLift.pwlBase2_on_left le_rfl (by norm_num)]
  ring

private lemma pwlCircleLift2_at_18 {y₀ y₁ : ℝ} (h01 : y₀ < y₁) (h12 : y₁ < y₀ + 1) :
    (CircleLift.pwlCircleLift2 y₀ y₁ h01 h12).toFun (1 / 8) = y₁ := by
  rw [pwlCircleLift2_apply_Icc h01 h12 (by norm_num) (by norm_num)]
  have : (1 / 8 : ℝ) + 1 / 8 = 1 / 4 := by ring
  rw [this, CircleLift.pwlBase2_on_left (by norm_num) le_rfl]
  ring

private lemma pwlCircleLift2_at_78 {y₀ y₁ : ℝ} (h01 : y₀ < y₁) (h12 : y₁ < y₀ + 1) :
    (CircleLift.pwlCircleLift2 y₀ y₁ h01 h12).toFun (7 / 8) = y₀ + 1 := by
  have hper := (CircleLift.pwlCircleLift2 y₀ y₁ h01 h12).periodic (-1 / 8)
  have h1 : (-1 / 8 : ℝ) + 1 = 7 / 8 := by norm_num
  rw [h1, pwlCircleLift2_at_m18] at hper
  exact hper

private lemma pwlCircleLift2_at_98 {y₀ y₁ : ℝ} (h01 : y₀ < y₁) (h12 : y₁ < y₀ + 1) :
    (CircleLift.pwlCircleLift2 y₀ y₁ h01 h12).toFun (9 / 8) = y₁ + 1 := by
  have hper := (CircleLift.pwlCircleLift2 y₀ y₁ h01 h12).periodic (1 / 8)
  have h1 : (1 / 8 : ℝ) + 1 = 9 / 8 := by norm_num
  rw [h1, pwlCircleLift2_at_18] at hper
  exact hper

private lemma pwlCircleLift2_on_18_78 {y₀ y₁ s : ℝ} (h01 : y₀ < y₁) (h12 : y₁ < y₀ + 1)
    (hs1 : 1 / 8 ≤ s) (hs2 : s ≤ 7 / 8) :
    (CircleLift.pwlCircleLift2 y₀ y₁ h01 h12).toFun s =
      y₁ + (4 / 3) * (y₀ + 1 - y₁) * (s - 1 / 8) := by
  rw [pwlCircleLift2_apply_Icc h01 h12 (by linarith) hs2,
    CircleLift.pwlBase2_on_right (by linarith) (by linarith)]
  ring

private lemma pwlCircleLift4_apply_Icc {y₀ y₁ y₂ y₃ s : ℝ}
    (h01 : y₀ < y₁) (h12 : y₁ < y₂) (h23 : y₂ < y₃) (h34 : y₃ < y₀ + 1)
    (hs1 : -1 / 8 ≤ s) (hs2 : s ≤ 7 / 8) :
    (CircleLift.pwlCircleLift4 y₀ y₁ y₂ y₃ h01 h12 h23 h34).toFun s =
      CircleLift.pwlBase4 y₀ y₁ y₂ y₃ (s + 1 / 8) := by
  have h : (CircleLift.pwlCircleLift4 y₀ y₁ y₂ y₃ h01 h12 h23 h34).toFun s =
      CircleLift.pwlBase4 y₀ y₁ y₂ y₃ (s - (-1 / 8)) :=
    CircleLift.ofIcc_apply_of_mem _ _ _ hs1 (by linarith)
  rw [h]; congr 1; ring

private lemma pwlCircleLift4_at_m18 {y₀ y₁ y₂ y₃ : ℝ}
    (h01 : y₀ < y₁) (h12 : y₁ < y₂) (h23 : y₂ < y₃) (h34 : y₃ < y₀ + 1) :
    (CircleLift.pwlCircleLift4 y₀ y₁ y₂ y₃ h01 h12 h23 h34).toFun (-1 / 8) = y₀ := by
  rw [pwlCircleLift4_apply_Icc h01 h12 h23 h34 le_rfl (by norm_num)]
  have : (-1 / 8 : ℝ) + 1 / 8 = 0 := by ring
  rw [this, CircleLift.pwlBase4_seg0 le_rfl (by norm_num)]
  ring

private lemma pwlCircleLift4_at_18 {y₀ y₁ y₂ y₃ : ℝ}
    (h01 : y₀ < y₁) (h12 : y₁ < y₂) (h23 : y₂ < y₃) (h34 : y₃ < y₀ + 1) :
    (CircleLift.pwlCircleLift4 y₀ y₁ y₂ y₃ h01 h12 h23 h34).toFun (1 / 8) = y₁ := by
  rw [pwlCircleLift4_apply_Icc h01 h12 h23 h34 (by norm_num) (by norm_num)]
  have : (1 / 8 : ℝ) + 1 / 8 = 1 / 4 := by ring
  rw [this, CircleLift.pwlBase4_seg0 (by norm_num) le_rfl]
  ring

private lemma pwlCircleLift4_at_38 {y₀ y₁ y₂ y₃ : ℝ}
    (h01 : y₀ < y₁) (h12 : y₁ < y₂) (h23 : y₂ < y₃) (h34 : y₃ < y₀ + 1) :
    (CircleLift.pwlCircleLift4 y₀ y₁ y₂ y₃ h01 h12 h23 h34).toFun (3 / 8) = y₂ := by
  rw [pwlCircleLift4_apply_Icc h01 h12 h23 h34 (by norm_num) (by norm_num)]
  have : (3 / 8 : ℝ) + 1 / 8 = 1 / 2 := by ring
  rw [this, CircleLift.pwlBase4_seg1 (by norm_num) le_rfl]
  ring

private lemma pwlCircleLift4_at_58 {y₀ y₁ y₂ y₃ : ℝ}
    (h01 : y₀ < y₁) (h12 : y₁ < y₂) (h23 : y₂ < y₃) (h34 : y₃ < y₀ + 1) :
    (CircleLift.pwlCircleLift4 y₀ y₁ y₂ y₃ h01 h12 h23 h34).toFun (5 / 8) = y₃ := by
  rw [pwlCircleLift4_apply_Icc h01 h12 h23 h34 (by norm_num) (by norm_num)]
  have : (5 / 8 : ℝ) + 1 / 8 = 3 / 4 := by ring
  rw [this, CircleLift.pwlBase4_seg2 (by norm_num) le_rfl]
  ring

private lemma pwlCircleLift4_at_78 {y₀ y₁ y₂ y₃ : ℝ}
    (h01 : y₀ < y₁) (h12 : y₁ < y₂) (h23 : y₂ < y₃) (h34 : y₃ < y₀ + 1) :
    (CircleLift.pwlCircleLift4 y₀ y₁ y₂ y₃ h01 h12 h23 h34).toFun (7 / 8) = y₀ + 1 := by
  have hper := (CircleLift.pwlCircleLift4 y₀ y₁ y₂ y₃ h01 h12 h23 h34).periodic (-1 / 8)
  have h1 : (-1 / 8 : ℝ) + 1 = 7 / 8 := by norm_num
  rw [h1, pwlCircleLift4_at_m18] at hper
  exact hper

private lemma pwlCircleLift4_at_98 {y₀ y₁ y₂ y₃ : ℝ}
    (h01 : y₀ < y₁) (h12 : y₁ < y₂) (h23 : y₂ < y₃) (h34 : y₃ < y₀ + 1) :
    (CircleLift.pwlCircleLift4 y₀ y₁ y₂ y₃ h01 h12 h23 h34).toFun (9 / 8) = y₁ + 1 := by
  have hper := (CircleLift.pwlCircleLift4 y₀ y₁ y₂ y₃ h01 h12 h23 h34).periodic (1 / 8)
  have h1 : (1 / 8 : ℝ) + 1 = 9 / 8 := by norm_num
  rw [h1, pwlCircleLift4_at_18] at hper
  exact hper

private lemma pwlCircleLift4_on_18_38 {y₀ y₁ y₂ y₃ s : ℝ}
    (h01 : y₀ < y₁) (h12 : y₁ < y₂) (h23 : y₂ < y₃) (h34 : y₃ < y₀ + 1)
    (hs1 : 1 / 8 ≤ s) (hs2 : s ≤ 3 / 8) :
    (CircleLift.pwlCircleLift4 y₀ y₁ y₂ y₃ h01 h12 h23 h34).toFun s =
      y₁ + 4 * (y₂ - y₁) * (s - 1 / 8) := by
  rw [pwlCircleLift4_apply_Icc h01 h12 h23 h34 (by linarith) (by linarith),
    CircleLift.pwlBase4_seg1 (by linarith) (by linarith)]
  ring

private lemma pwlCircleLift4_on_58_78 {y₀ y₁ y₂ y₃ s : ℝ}
    (h01 : y₀ < y₁) (h12 : y₁ < y₂) (h23 : y₂ < y₃) (h34 : y₃ < y₀ + 1)
    (hs1 : 5 / 8 ≤ s) (hs2 : s ≤ 7 / 8) :
    (CircleLift.pwlCircleLift4 y₀ y₁ y₂ y₃ h01 h12 h23 h34).toFun s =
      y₃ + 4 * (y₀ + 1 - y₃) * (s - 5 / 8) := by
  rw [pwlCircleLift4_apply_Icc h01 h12 h23 h34 (by linarith) hs2,
    CircleLift.pwlBase4_seg3 (by linarith) (by linarith)]
  ring

/-! ### Meridional `k`-Interlacing and Unified Two-Clasp Pullback Lemma -/

/-- `HasInterlacing e A B k` expresses that the embedded solid torus `e : SolidTorus → SolidTorus`
meets the two closed sets `A` and `B` with meridional interlacing number at most `k`:
- For `k = 0`, `Set.range e` is disjoint from `A` or disjoint from `B`.
- For `k ≥ 1`, there are `2k` cyclic breakpoints `τ 0 < τ 1 < ⋯ < τ (2k) = τ 0 + 1` partitioning
  `S¹` into `2k` closed arcs `[τ j, τ (j + 1)]` whose meridional preimages alternately avoid `B'`
  and `A'` (where `(A', B')` is either `(A, B)` or `(B, A)`). -/
def HasInterlacing (e : SolidTorus → SolidTorus) (A B : Set SolidTorus) : ℕ → Prop
  | 0 => Disjoint (Set.range e) A ∨ Disjoint (Set.range e) B
  | k + 1 =>
    ∃ (A' B' : Set SolidTorus) (τ : Fin (2 * (k + 1) + 1) → ℝ),
      ((A' = A ∧ B' = B) ∨ (A' = B ∧ B' = A)) ∧
      StrictMono τ ∧
      τ (Fin.last (2 * (k + 1))) = τ 0 + 1 ∧
      ∀ (j : Fin (2 * (k + 1))) (s : ℝ),
        s ∈ Set.Icc (τ j.castSucc) (τ j.succ) →
        ∀ z : ClosedUnitBall 2,
          if j.val % 2 = 0 then e (z, circleOfPhase s) ∉ B'
          else e (z, circleOfPhase s) ∉ A'

lemma HasInterlacing.of_comp_snd_eq {e φ : SolidTorus → SolidTorus} {A B : Set SolidTorus} {k : ℕ}
    (h : HasInterlacing e A B k) (hφ : ∀ p : SolidTorus, (φ p).2 = p.2) :
    HasInterlacing (e ∘ φ) A B k := by
  cases k with
  | zero =>
    exact h.imp (Disjoint.mono_left (Set.range_comp_subset_range φ e))
      (Disjoint.mono_left (Set.range_comp_subset_range φ e))
  | succ k =>
    rcases h with ⟨A', B', τ, hAB, hmono, hlast, havoid⟩
    refine ⟨A', B', τ, hAB, hmono, hlast, fun j s hs z => ?_⟩
    have hpair : φ (z, circleOfPhase s) = ((φ (z, circleOfPhase s)).1, circleOfPhase s) :=
      Prod.ext rfl (hφ (z, circleOfPhase s))
    change if j.val % 2 = 0 then e (φ (z, circleOfPhase s)) ∉ B'
      else e (φ (z, circleOfPhase s)) ∉ A'
    rw [hpair]
    exact havoid j s hs (φ (z, circleOfPhase s)).1

/-- Compactness / tube-lemma gap: if a closed set `A ∪ B` misses the entire meridional disc
`e '' (D² × {circleOfPhase t})`, then it misses a thickened meridional slab `[t - η, t + η]`. -/
private lemma exists_phase_gap_avoiding {e : SolidTorus → SolidTorus} (he : Continuous e)
    {A B : Set SolidTorus} (hA : IsClosed A) (hB : IsClosed B) {t : ℝ}
    (ht : ∀ z : ClosedUnitBall 2, e (z, circleOfPhase t) ∉ A ∧ e (z, circleOfPhase t) ∉ B) :
    ∃ η > 0, ∀ s ∈ Set.Icc (t - η) (t + η),
      ∀ z : ClosedUnitBall 2, e (z, circleOfPhase s) ∉ A ∧ e (z, circleOfPhase s) ∉ B := by
  by_contra hnot
  push Not at hnot
  have hseq : ∀ n : ℕ, ∃ (s : ℝ) (z : ClosedUnitBall 2),
      s ∈ Set.Icc (t - 1 / ((n : ℝ) + 1)) (t + 1 / ((n : ℝ) + 1)) ∧
      e (z, circleOfPhase s) ∈ A ∪ B := by
    intro n
    obtain ⟨s, hs, z, hz⟩ := hnot (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨s, z, hs, ?_⟩
    by_cases h1 : e (z, circleOfPhase s) ∈ A
    · exact Or.inl h1
    · exact Or.inr (hz h1)
  choose s z hs hz using hseq
  obtain ⟨z₀, -, φ, hφ_mono, hz_tend⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (ClosedUnitBall 2))).tendsto_subseq
      (fun n => Set.mem_univ (z n))
  have hs_tend : Filter.Tendsto s Filter.atTop (nhds t) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact ⟨by linarith [(hs n).1], by linarith [(hs n).2]⟩
  have hpair_tend : Filter.Tendsto (fun n => (z (φ n), circleOfPhase (s (φ n))))
      Filter.atTop (nhds (z₀, circleOfPhase t)) :=
    hz_tend.prodMk_nhds (continuous_circleOfPhase.continuousAt.tendsto.comp
      (hs_tend.comp hφ_mono.tendsto_atTop))
  have he_tend : Filter.Tendsto (fun n => e (z (φ n), circleOfPhase (s (φ n))))
      Filter.atTop (nhds (e (z₀, circleOfPhase t))) :=
    he.continuousAt.tendsto.comp hpair_tend
  have hmem : e (z₀, circleOfPhase t) ∈ A ∪ B :=
    (hA.union hB).mem_of_tendsto he_tend (Filter.Eventually.of_forall fun n => hz (φ n))
  rcases hmem with h1 | h2
  · exact (ht z₀).1 h1
  · exact (ht z₀).2 h2

/-- Every breakpoint `τ i` of a `HasInterlacing` decomposition avoids both `A'` and `B'`. -/
private lemma hasInterlacing_breakpoint_avoids {e : SolidTorus → SolidTorus}
    {A' B' : Set SolidTorus} {k : ℕ} {τ : Fin (2 * (k + 1) + 1) → ℝ}
    (hmono : StrictMono τ)
    (hlast : τ (Fin.last (2 * (k + 1))) = τ 0 + 1)
    (havoid : ∀ (j : Fin (2 * (k + 1))) (s : ℝ),
      s ∈ Set.Icc (τ j.castSucc) (τ j.succ) →
      ∀ z : ClosedUnitBall 2,
        if j.val % 2 = 0 then e (z, circleOfPhase s) ∉ B'
        else e (z, circleOfPhase s) ∉ A')
    (i : Fin (2 * (k + 1) + 1)) (z : ClosedUnitBall 2) :
    e (z, circleOfPhase (τ i)) ∉ A' ∧ e (z, circleOfPhase (τ i)) ∉ B' := by
  have h0 : e (z, circleOfPhase (τ 0)) ∉ A' ∧ e (z, circleOfPhase (τ 0)) ∉ B' := by
    have hB0 : e (z, circleOfPhase (τ 0)) ∉ B' := by
      let j0 : Fin (2 * (k + 1)) := ⟨0, by omega⟩
      have h := havoid j0 (τ 0) ⟨le_rfl, (hmono (show j0.castSucc < j0.succ from Fin.castSucc_lt_succ)).le⟩ z
      simpa [j0] using h
    have hA0 : e (z, circleOfPhase (τ 0)) ∉ A' := by
      let jL : Fin (2 * (k + 1)) := ⟨2 * k + 1, by omega⟩
      have hsucc : jL.succ = Fin.last (2 * (k + 1)) := Fin.ext (by simp [jL]; omega)
      have h := havoid jL (τ (Fin.last (2 * (k + 1))))
        ⟨(hmono (show jL.castSucc < Fin.last (2 * (k + 1)) by rw [← hsucc]; exact Fin.castSucc_lt_succ)).le,
          le_of_eq (congrArg τ hsucc.symm)⟩ z
      have hodd : ¬ (jL.val % 2 = 0) := by simp [jL]
      rw [ite_eq_right hodd, hlast, circleOfPhase_add_one] at h
      exact h
    exact ⟨hA0, hB0⟩
  by_cases hi0 : i.val = 0
  · have : i = 0 := Fin.ext hi0
    rwa [this]
  · by_cases hiL : i.val = 2 * (k + 1)
    · have : i = Fin.last (2 * (k + 1)) := Fin.ext hiL
      rw [this, hlast, circleOfPhase_add_one]
      exact h0
    · let jL : Fin (2 * (k + 1)) := ⟨i.val - 1, by omega⟩
      let jR : Fin (2 * (k + 1)) := ⟨i.val, by omega⟩
      have hjL_succ : jL.succ = i := Fin.ext (by simp [jL]; omega)
      have hjR_cast : jR.castSucc = i := Fin.ext rfl
      have hL := havoid jL (τ i)
        ⟨(hmono (show jL.castSucc < i by rw [← hjL_succ]; exact Fin.castSucc_lt_succ)).le,
          le_of_eq (congrArg τ hjL_succ.symm)⟩ z
      have hR := havoid jR (τ i)
        ⟨le_of_eq (congrArg τ hjR_cast),
          (hmono (show i < jR.succ by rw [← hjR_cast]; exact Fin.castSucc_lt_succ)).le⟩ z
      by_cases heven : i.val % 2 = 0
      · have hLodd : ¬ (jL.val % 2 = 0) := by simp [jL]; omega
        rw [ite_eq_right hLodd] at hL
        rw [ite_eq_left heven] at hR
        exact ⟨hL, hR⟩
      · have hLeven : jL.val % 2 = 0 := by simp [jL]; omega
        rw [ite_eq_left hLeven] at hL
        rw [ite_eq_right heven] at hR
        exact ⟨hR, hL⟩

/-- Unified two-clasp pullback lemma for meridional interlacing:
Given `e` with `k + 1` interlacing breakpoints `τ` and two indices `a < b ≤ 2(k + 1)` with
`η`-buffers around `τ a` and `τ b` avoiding both `A'` and `B'`, any solid torus embedding `γ`
whose `S¹`-phase traverses `[τ a + η, τ b - η]` affinely on `[0, 1/4]` and `[1/2, 3/4]` and stays
within the `η`-clasp buffers on `[1/4, 1/2]` and `[3/4, 1]` pulls back to a `(b - a - 1)`-interlacing
of `e ∘ γ` with `A` and `B`. -/
private lemma hasInterlacing_of_twoClaspLoop
    {e γ : SolidTorus → SolidTorus} {A B A' B' : Set SolidTorus} {k : ℕ}
    (hAB : (A' = A ∧ B' = B) ∨ (A' = B ∧ B' = A))
    (τ : Fin (2 * (k + 1) + 1) → ℝ)
    (hτ_mono : StrictMono τ)
    (havoid : ∀ (j : Fin (2 * (k + 1))) (s : ℝ),
      s ∈ Set.Icc (τ j.castSucc) (τ j.succ) →
      ∀ z : ClosedUnitBall 2,
        if j.val % 2 = 0 then e (z, circleOfPhase s) ∉ B'
        else e (z, circleOfPhase s) ∉ A')
    {a b : ℕ} (hab : a < b) (hb : b ≤ 2 * (k + 1))
    {η : ℝ} (hη_pos : 0 < η)
    (hη_ab : τ ⟨a, by omega⟩ + η < τ ⟨b, by omega⟩ - η)
    (hη_left : ∀ _ : a + 1 < b, τ ⟨a, by omega⟩ + η < τ ⟨a + 1, by omega⟩)
    (hη_right : ∀ _ : a + 1 < b, τ ⟨b - 1, by omega⟩ < τ ⟨b, by omega⟩ - η)
    (hgap_a : ∀ s ∈ Set.Icc (τ ⟨a, by omega⟩ - η) (τ ⟨a, by omega⟩ + η),
      ∀ z : ClosedUnitBall 2, e (z, circleOfPhase s) ∉ A' ∧ e (z, circleOfPhase s) ∉ B')
    (hgap_b : ∀ s ∈ Set.Icc (τ ⟨b, by omega⟩ - η) (τ ⟨b, by omega⟩ + η),
      ∀ z : ClosedUnitBall 2, e (z, circleOfPhase s) ∉ A' ∧ e (z, circleOfPhase s) ∉ B')
    (hγ : ∀ (z : ClosedUnitBall 2) (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
      ∃ θ : ℝ, (γ (z, circleOfPhase u)).2 = circleOfPhase θ ∧
        (u ≤ 1 / 4 → θ = (τ ⟨a, by omega⟩ + η) +
          4 * ((τ ⟨b, by omega⟩ - η) - (τ ⟨a, by omega⟩ + η)) * u) ∧
        (1 / 4 ≤ u ∧ u ≤ 1 / 2 → θ ∈ Set.Icc (τ ⟨b, by omega⟩ - η) (τ ⟨b, by omega⟩ + η)) ∧
        (1 / 2 ≤ u ∧ u ≤ 3 / 4 → θ = (τ ⟨b, by omega⟩ - η) -
          4 * ((τ ⟨b, by omega⟩ - η) - (τ ⟨a, by omega⟩ + η)) * (u - 1 / 2)) ∧
        (3 / 4 ≤ u → θ ∈ Set.Icc (τ ⟨a, by omega⟩ - η) (τ ⟨a, by omega⟩ + η))) :
    HasInterlacing (e ∘ γ) A B (b - a - 1) := by
  let y₁ : ℝ := τ ⟨a, by omega⟩ + η
  let y₂ : ℝ := τ ⟨b, by omega⟩ - η
  have hΔ : 0 < y₂ - y₁ := sub_pos.mpr hη_ab
  -- Helper: avoid either B' (when `idx` is even) or A' (when `idx` is odd) on `[τ idx, τ (idx+1)]`.
  have hmem_avoid : ∀ (idx : ℕ) (hidx : idx < 2 * (k + 1)) (θ : ℝ)
      (_hlo : τ ⟨idx, by omega⟩ ≤ θ) (_hhi : θ ≤ τ ⟨idx + 1, by omega⟩) (p : SolidTorus),
      p.2 = circleOfPhase θ →
      (idx % 2 = 0 → e p ∉ B') ∧ (idx % 2 ≠ 0 → e p ∉ A') := by
    intro idx hidx θ hlo hhi p hp2
    have hpeq : p = (p.1, circleOfPhase θ) := Prod.ext rfl hp2
    have h := havoid ⟨idx, hidx⟩ θ ⟨hlo, hhi⟩ p.1
    rw [hpeq]
    constructor
    · intro hev; simpa [hev] using h
    · intro hodd; simpa [hodd] using h
  -- Case split on `m = b - a - 1 = 0` vs `m ≥ 1`.
  cases hm : b - a - 1 with
  | zero =>
    have hb_eq : b = a + 1 := by omega
    have hpoint : ∀ p : SolidTorus,
        (a % 2 = 0 → e (γ p) ∉ B') ∧ (a % 2 ≠ 0 → e (γ p) ∉ A') := by
      rintro ⟨z, w⟩
      obtain ⟨s, rfl⟩ := circleOfPhase_surjective w
      let u := Int.fract s
      have hu0 : 0 ≤ u := Int.fract_nonneg s
      have hu1 : u < 1 := Int.fract_lt_one s
      have hw : circleOfPhase s = circleOfPhase u := by
        have : s = u + (⌊s⌋ : ℤ) := by dsimp [u]; linarith [Int.fract_add_floor s]
        rw [this]; exact circleOfPhase_add_int _ _
      rw [hw]
      obtain ⟨θ, hθ2, h0, h1, h2, h3⟩ := hγ z u ⟨hu0, hu1.le⟩
      have hpeq : γ (z, circleOfPhase u) = ((γ (z, circleOfPhase u)).1, circleOfPhase θ) :=
        Prod.ext rfl hθ2
      by_cases hc1 : u ≤ 1 / 4
      · have hθeq := h0 hc1
        have hlo : τ ⟨a, by omega⟩ ≤ θ := by nlinarith only [hθeq, hη_pos, hΔ, hu0]
        have hhi : θ ≤ τ ⟨a + 1, by omega⟩ := by
          have : τ ⟨b, by omega⟩ = τ ⟨a + 1, by omega⟩ := by congr 1; exact Fin.ext hb_eq
          nlinarith only [hθeq, hη_pos, hΔ, hc1, this]
        exact hmem_avoid a (by omega) θ hlo hhi _ hθ2
      · by_cases hc2 : u ≤ 1 / 2
        · have hθin := h1 ⟨le_of_not_ge hc1, hc2⟩
          rw [hpeq]
          have hg := hgap_b θ hθin (γ (z, circleOfPhase u)).1
          exact ⟨fun _ => hg.2, fun _ => hg.1⟩
        · by_cases hc3 : u ≤ 3 / 4
          · have hθeq := h2 ⟨le_of_not_ge hc2, hc3⟩
            have hlo : τ ⟨a, by omega⟩ ≤ θ := by nlinarith only [hθeq, hη_pos, hΔ, hc3]
            have hhi : θ ≤ τ ⟨a + 1, by omega⟩ := by
              have : τ ⟨b, by omega⟩ = τ ⟨a + 1, by omega⟩ := by congr 1; exact Fin.ext hb_eq
              nlinarith only [hθeq, hη_pos, hΔ, hc2, this]
            exact hmem_avoid a (by omega) θ hlo hhi _ hθ2
          · have hθin := h3 (le_of_not_ge hc3)
            rw [hpeq]
            have hg := hgap_a θ hθin (γ (z, circleOfPhase u)).1
            exact ⟨fun _ => hg.2, fun _ => hg.1⟩
    by_cases haev : a % 2 = 0
    · have hdisjB' : Disjoint (Set.range (e ∘ γ)) B' := by
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩; exact (hpoint p).1 haev
      rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr hdisjB'
      · exact Or.inl hdisjB'
    · have hdisjA' : Disjoint (Set.range (e ∘ γ)) A' := by
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩; exact (hpoint p).2 haev
      rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hdisjA'
      · exact Or.inr hdisjA'
  | succ m' =>
    let m : ℕ := m' + 1
    have hm_eq : b = a + m + 1 := by omega
    have ha1_lt : a + 1 < b := by omega
    have hleft := hη_left ha1_lt
    have hright := hη_right ha1_lt
    let uval : (r : ℕ) → r < m → ℝ := fun r hr =>
      (τ ⟨a + 1 + r, by omega⟩ - y₁) / (4 * (y₂ - y₁))
    have huval_pos : ∀ (r : ℕ) (hr : r < m), 0 < uval r hr := by
      intro r hr
      refine div_pos ?_ (by positivity)
      have hle : τ ⟨a + 1, by omega⟩ ≤ τ ⟨a + 1 + r, by omega⟩ :=
        hτ_mono.monotone (show (⟨a + 1, by omega⟩ : Fin _) ≤ ⟨a + 1 + r, by omega⟩ by
          simp [Fin.le_def])
      linarith
    have huval_lt_quarter : ∀ (r : ℕ) (hr : r < m), uval r hr < 1 / 4 := by
      intro r hr
      dsimp only [uval]
      rw [div_lt_iff₀ (by positivity)]
      have hle : τ ⟨a + 1 + r, by omega⟩ ≤ τ ⟨b - 1, by omega⟩ :=
        hτ_mono.monotone (show (⟨a + 1 + r, by omega⟩ : Fin _) ≤ ⟨b - 1, by omega⟩ by
          simp [Fin.le_def]; omega)
      linarith
    have huval_mono : ∀ {r₁ r₂ : ℕ} (h₁ : r₁ < m) (h₂ : r₂ < m), r₁ < r₂ →
        uval r₁ h₁ < uval r₂ h₂ := by
      intro r₁ r₂ h₁ h₂ hr12
      refine div_lt_div_of_pos_right ?_ (by positivity)
      have hlt : τ ⟨a + 1 + r₁, by omega⟩ < τ ⟨a + 1 + r₂, by omega⟩ :=
        hτ_mono (show (⟨a + 1 + r₁, by omega⟩ : Fin _) < ⟨a + 1 + r₂, by omega⟩ by
          simp [Fin.lt_def]; omega)
      linarith
    have hL_uval : ∀ (r : ℕ) (hr : r < m),
        y₁ + 4 * (y₂ - y₁) * uval r hr = τ ⟨a + 1 + r, by omega⟩ := by
      intro r hr
      dsimp only [uval]
      have hne : 4 * (y₂ - y₁) ≠ 0 := by positivity
      rw [mul_div_cancel₀ _ hne]
      ring
    have hR_uval : ∀ (r : ℕ) (hr : r < m),
        y₂ - 4 * (y₂ - y₁) * ((3 / 4 - uval r hr) - 1 / 2) = τ ⟨a + 1 + r, by omega⟩ := by
      intro r hr
      have h1 : y₂ - 4 * (y₂ - y₁) * ((3 / 4 - uval r hr) - 1 / 2) =
          y₁ + 4 * (y₂ - y₁) * uval r hr := by ring
      rw [h1, hL_uval r hr]
    let σ : Fin (2 * m + 1) → ℝ := fun j =>
      if hj1 : j.val < m then uval j.val hj1
      else if hj2 : j.val < 2 * m then 3 / 4 - uval (2 * m - 1 - j.val) (by omega)
      else uval 0 (by omega) + 1
    have hσ_mono : StrictMono σ := by
      intro i j hij
      have hij_val : i.val < j.val := hij
      dsimp only [σ]
      split_ifs with hi1 hj1 hj2 hi2 hj2' hj2''
      · exact huval_mono hi1 hj1 hij_val
      · have h1 := huval_lt_quarter i.val hi1
        have h2 := huval_lt_quarter (2 * m - 1 - j.val) (by omega)
        linarith
      · have h1 := huval_lt_quarter i.val hi1
        have h2 := huval_pos 0 (by omega)
        linarith
      · omega
      · have h1 : 2 * m - 1 - j.val < 2 * m - 1 - i.val := by omega
        have := huval_mono (by omega : 2 * m - 1 - j.val < m) (by omega : 2 * m - 1 - i.val < m) h1
        linarith
      · have h1 := huval_pos (2 * m - 1 - i.val) (by omega)
        have h2 := huval_pos 0 (by omega)
        linarith
      · omega
      · omega
      · omega
    have hσ_last : σ (Fin.last (2 * m)) = σ 0 + 1 := by
      have hm_pos : 0 < m := by omega
      have h1 : ¬ (2 * m < m) := by omega
      simp [σ, hm_pos, h1]
    -- Parity of `j`-th interval is `(a + 1 + j.val) % 2`.
    have hinterval : ∀ (j : Fin (2 * m)) (s : ℝ),
        s ∈ Set.Icc (σ j.castSucc) (σ j.succ) →
        ∀ z : ClosedUnitBall 2,
          ((a + 1 + j.val) % 2 = 0 → e (γ (z, circleOfPhase s)) ∉ B') ∧
          ((a + 1 + j.val) % 2 ≠ 0 → e (γ (z, circleOfPhase s)) ∉ A') := by
      intro j s hs z
      by_cases hj1 : j.val + 1 < m
      · -- Forward interior interval `[u_j, u_{j+1}] ⊆ (0, 1/4)`
        have hs_lo : uval j.val (by omega) ≤ s := by
          have : σ j.castSucc = uval j.val (by omega) := by simp [σ, show j.val < m by omega]
          linarith [hs.1]
        have hs_hi : s ≤ uval (j.val + 1) hj1 := by
          have : σ j.succ = uval (j.val + 1) hj1 := by simp [σ, hj1]
          linarith [hs.2]
        have hs0 : 0 ≤ s := le_trans (huval_pos j.val (by omega)).le hs_lo
        have hs14 : s ≤ 1 / 4 := le_trans hs_hi (huval_lt_quarter (j.val + 1) hj1).le
        obtain ⟨θ, hθ2, h0, -, -, -⟩ := hγ z s ⟨hs0, by linarith⟩
        have hθeq : θ = y₁ + 4 * (y₂ - y₁) * s := h0 hs14
        have hlo : τ ⟨a + 1 + j.val, by omega⟩ ≤ θ := by
          rw [← hL_uval j.val (by omega), hθeq]; nlinarith only [hΔ, hs_lo]
        have hhi : θ ≤ τ ⟨a + 1 + j.val + 1, by omega⟩ := by
          have hidx : (⟨a + 1 + (j.val + 1), by omega⟩ : Fin (2 * (k + 1) + 1)) =
              ⟨a + 1 + j.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [← hidx, ← hL_uval (j.val + 1) hj1, hθeq]; nlinarith only [hΔ, hs_hi]
        exact hmem_avoid (a + 1 + j.val) (by omega) θ hlo hhi _ hθ2
      · by_cases hj2 : j.val + 1 = m
        · -- Right clasp interval `[u_{m-1}, 3/4 - u_{m-1}]`
          have hs_lo : uval (m - 1) (by omega) ≤ s := by
            have : σ j.castSucc = uval (m - 1) (by omega) := by
              have hjeq : j.val = m - 1 := by omega
              have hm_pos : 0 < m := by omega
              simp [σ, hjeq, hm_pos]
            linarith [hs.1]
          have hs_hi : s ≤ 3 / 4 - uval (m - 1) (by omega) := by
            have : σ j.succ = 3 / 4 - uval (m - 1) (by omega) := by
              have h1 : ¬ (j.val + 1 < m) := by omega
              have h2 : j.val + 1 < 2 * m := by omega
              have h3 : 2 * m - 1 - (j.val + 1) = m - 1 := by omega
              simp [σ, h1, h2, h3]
            linarith [hs.2]
          have hs0 : 0 ≤ s := le_trans (huval_pos (m - 1) (by omega)).le hs_lo
          have hs34 : s ≤ 3 / 4 := by linarith [huval_pos (m - 1) (by omega)]
          obtain ⟨θ, hθ2, h0, h1, h2, -⟩ := hγ z s ⟨hs0, by linarith⟩
          have hpeq : γ (z, circleOfPhase s) = ((γ (z, circleOfPhase s)).1, circleOfPhase θ) :=
            Prod.ext rfl hθ2
          by_cases hc1 : s ≤ 1 / 4
          · have hθeq : θ = y₁ + 4 * (y₂ - y₁) * s := h0 hc1
            have hlo : τ ⟨a + 1 + j.val, by omega⟩ ≤ θ := by
              have hidx : (⟨a + 1 + (m - 1), by omega⟩ : Fin (2 * (k + 1) + 1)) =
                  ⟨a + 1 + j.val, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [← hidx, ← hL_uval (m - 1) (by omega), hθeq]; nlinarith only [hΔ, hs_lo]
            have hhi : θ ≤ τ ⟨a + 1 + j.val + 1, by omega⟩ := by
              have hidx : (⟨b, by omega⟩ : Fin (2 * (k + 1) + 1)) =
                  ⟨a + 1 + j.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [← hidx]
              have : θ ≤ y₂ := by nlinarith only [hθeq, hΔ, hc1]
              dsimp only [y₂] at this; linarith [hη_pos]
            exact hmem_avoid (a + 1 + j.val) (by omega) θ hlo hhi _ hθ2
          · by_cases hc2 : s ≤ 1 / 2
            · have hθin := h1 ⟨le_of_not_ge hc1, hc2⟩
              rw [hpeq]
              have hg := hgap_b θ hθin (γ (z, circleOfPhase s)).1
              exact ⟨fun _ => hg.2, fun _ => hg.1⟩
            · have hθeq : θ = y₂ - 4 * (y₂ - y₁) * (s - 1 / 2) := h2 ⟨le_of_not_ge hc2, hs34⟩
              have hlo : τ ⟨a + 1 + j.val, by omega⟩ ≤ θ := by
                have hidx : (⟨a + 1 + (m - 1), by omega⟩ : Fin (2 * (k + 1) + 1)) =
                    ⟨a + 1 + j.val, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [← hidx, ← hR_uval (m - 1) (by omega), hθeq]; nlinarith only [hΔ, hs_hi]
              have hhi : θ ≤ τ ⟨a + 1 + j.val + 1, by omega⟩ := by
                have hidx : (⟨b, by omega⟩ : Fin (2 * (k + 1) + 1)) =
                    ⟨a + 1 + j.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [← hidx]
                have : θ ≤ y₂ := by nlinarith only [hθeq, hΔ, hc2]
                dsimp only [y₂] at this; linarith [hη_pos]
              exact hmem_avoid (a + 1 + j.val) (by omega) θ hlo hhi _ hθ2
        · by_cases hj3 : j.val + 1 < 2 * m
          · -- Backward interior interval `[3/4 - u_{r}, 3/4 - u_{r-1}] ⊆ (1/2, 3/4)`
            let r : ℕ := 2 * m - 1 - j.val
            have hr_ge : 1 ≤ r := by omega
            have hr_lt : r < m := by omega
            have hs_lo : 3 / 4 - uval r hr_lt ≤ s := by
              have h1 : ¬ (j.val < m) := by omega
              have h2 : j.val < 2 * m := by omega
              have : σ j.castSucc = 3 / 4 - uval r hr_lt := by simp [σ, h1, h2, r]
              linarith [hs.1]
            have hs_hi : s ≤ 3 / 4 - uval (r - 1) (by omega) := by
              have h1 : ¬ (j.val + 1 < m) := by omega
              have h3 : 2 * m - 1 - (j.val + 1) = r - 1 := by omega
              have : σ j.succ = 3 / 4 - uval (r - 1) (by omega) := by simp [σ, h1, hj3, h3]
              linarith [hs.2]
            have hs12 : 1 / 2 ≤ s := by linarith [huval_lt_quarter r hr_lt]
            have hs34 : s ≤ 3 / 4 := by linarith [huval_pos (r - 1) (by omega)]
            obtain ⟨θ, hθ2, -, -, h2, -⟩ := hγ z s ⟨by linarith, by linarith⟩
            have hθeq : θ = y₂ - 4 * (y₂ - y₁) * (s - 1 / 2) := h2 ⟨hs12, hs34⟩
            let idx : ℕ := a + r
            have hlo : τ ⟨idx, by omega⟩ ≤ θ := by
              have hidx : (⟨a + 1 + (r - 1), by omega⟩ : Fin (2 * (k + 1) + 1)) =
                  ⟨idx, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [← hidx, ← hR_uval (r - 1) (by omega), hθeq]; nlinarith only [hΔ, hs_hi]
            have hhi : θ ≤ τ ⟨idx + 1, by omega⟩ := by
              have hidx : (⟨a + 1 + r, by omega⟩ : Fin (2 * (k + 1) + 1)) =
                  ⟨idx + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [← hidx, ← hR_uval r hr_lt, hθeq]; nlinarith only [hΔ, hs_lo]
            have hpar : idx % 2 = (a + 1 + j.val) % 2 := by omega
            have hres := hmem_avoid idx (by omega) θ hlo hhi _ hθ2
            rwa [hpar] at hres
          · -- Left clasp wrap-around interval `[3/4 - u_0, u_0 + 1]`
            have hj_eq : j.val = 2 * m - 1 := by omega
            have hs_lo : 3 / 4 - uval 0 (by omega) ≤ s := by
              have h1 : ¬ (j.val < m) := by omega
              have h2 : j.val < 2 * m := by omega
              have h3 : 2 * m - 1 - j.val = 0 := by omega
              have : σ j.castSucc = 3 / 4 - uval 0 (by omega) := by simp [σ, h1, h2, h3]
              linarith [hs.1]
            have hs_hi : s ≤ uval 0 (by omega) + 1 := by
              have h1 : ¬ (j.val + 1 < m) := by omega
              have h2 : ¬ (j.val + 1 < 2 * m) := by omega
              have : σ j.succ = uval 0 (by omega) + 1 := by simp [σ, h1, h2]
              linarith [hs.2]
            have hpar : a % 2 = (a + 1 + j.val) % 2 := by omega
            by_cases hc1 : s ≤ 3 / 4
            · have hs12 : 1 / 2 ≤ s := by linarith [huval_lt_quarter 0 (by omega)]
              obtain ⟨θ, hθ2, -, -, h2, -⟩ := hγ z s ⟨by linarith, by linarith⟩
              have hθeq : θ = y₂ - 4 * (y₂ - y₁) * (s - 1 / 2) := h2 ⟨hs12, hc1⟩
              have hlo : τ ⟨a, by omega⟩ ≤ θ := by
                have : y₁ ≤ θ := by nlinarith only [hθeq, hΔ, hc1]
                dsimp only [y₁] at this; linarith [hη_pos]
              have hhi : θ ≤ τ ⟨a + 1, by omega⟩ := by
                have hidx : (⟨a + 1 + 0, by omega⟩ : Fin (2 * (k + 1) + 1)) =
                    ⟨a + 1, by omega⟩ := Fin.ext rfl
                rw [← hidx, ← hR_uval 0 (by omega), hθeq]; nlinarith only [hΔ, hs_lo]
              have hres := hmem_avoid a (by omega) θ hlo hhi _ hθ2
              rwa [hpar] at hres
            · by_cases hc2 : s ≤ 1
              · obtain ⟨θ, hθ2, -, -, -, h3⟩ := hγ z s ⟨by linarith, hc2⟩
                have hθin := h3 (le_of_not_ge hc1)
                have hpeq : γ (z, circleOfPhase s) = ((γ (z, circleOfPhase s)).1, circleOfPhase θ) :=
                  Prod.ext rfl hθ2
                rw [hpeq]
                have hg := hgap_a θ hθin (γ (z, circleOfPhase s)).1
                exact ⟨fun _ => hg.2, fun _ => hg.1⟩
              · let s' : ℝ := s - 1
                have hs'0 : 0 ≤ s' := by dsimp [s']; linarith
                have hs'hi : s' ≤ uval 0 (by omega) := by dsimp [s']; linarith
                have hs'14 : s' ≤ 1 / 4 := le_trans hs'hi (huval_lt_quarter 0 (by omega)).le
                have hcEq : circleOfPhase s = circleOfPhase s' := by
                  rw [← circleOfPhase_add_one s']; congr 1; dsimp [s']; ring
                rw [hcEq]
                obtain ⟨θ, hθ2, h0, -, -, -⟩ := hγ z s' ⟨hs'0, by linarith⟩
                have hθeq : θ = y₁ + 4 * (y₂ - y₁) * s' := h0 hs'14
                have hlo : τ ⟨a, by omega⟩ ≤ θ := by
                  have : y₁ ≤ θ := by nlinarith only [hθeq, hΔ, hs'0]
                  dsimp only [y₁] at this; linarith [hη_pos]
                have hhi : θ ≤ τ ⟨a + 1, by omega⟩ := by
                  have hidx : (⟨a + 1 + 0, by omega⟩ : Fin (2 * (k + 1) + 1)) =
                      ⟨a + 1, by omega⟩ := Fin.ext rfl
                  rw [← hidx, ← hL_uval 0 (by omega), hθeq]; nlinarith only [hΔ, hs'hi]
                have hres := hmem_avoid a (by omega) θ hlo hhi _ hθ2
                rwa [hpar] at hres
    -- Assemble `HasInterlacing (e ∘ γ) A B (m' + 1)` with parity-adjusted `(A'', B'')`.
    by_cases hapar : (a + 1) % 2 = 0
    · refine ⟨A', B', σ, hAB, hσ_mono, hσ_last, fun j s hs z => ?_⟩
      have hres := hinterval j s hs z
      split_ifs with hj
      · exact hres.1 (by omega)
      · exact hres.2 (by omega)
    · refine ⟨B', A', σ, hAB.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩),
        hσ_mono, hσ_last, fun j s hs z => ?_⟩
      have hres := hinterval j s hs z
      split_ifs with hj
      · exact hres.2 (by omega)
      · exact hres.1 (by omega)

/-! ### BKKPR Chapter 5 Bing Rotation Trick & Chapter 8 Whitehead Bound -/

/-- **BKKPR Chapter 5 — The Bing Rotation Trick (`D_B(k) ≤ k - 1`)**:
Given any continuous embedding `e : SolidTorus → SolidTorus` with `HasInterlacing e A B k`
(for closed `A, B`), there exists a boundary-fixing isotopy `H` preserving the `D²`-coordinate
identically such that BOTH components `bingL` and `bingR` (and hence all ramified parallel
copies inside them!) have meridional interlacing at most `bingStep k = k - 1`. -/
theorem bing_rotation_trick {e : SolidTorus → SolidTorus} (he : Continuous e)
    {A B : Set SolidTorus} (hA : IsClosed A) (hB : IsClosed B) {k : ℕ}
    (h : HasInterlacing e A B k) :
    ∃ H : BoundaryFixingIsotopy,
      (∀ p : SolidTorus, (H.toFun 1 p).1 = p.1) ∧
      HasInterlacing (e ∘ H.toFun 1 ∘ bingL.toFun) A B (bingStep k) ∧
      HasInterlacing (e ∘ H.toFun 1 ∘ bingR.toFun) A B (bingStep k) := by
  cases k with
  | zero =>
    refine ⟨BoundaryFixingIsotopy.refl, fun _ => rfl, ?_, ?_⟩
    · exact h.imp (Disjoint.mono_left (Set.range_comp_subset_range bingL.toFun e))
        (Disjoint.mono_left (Set.range_comp_subset_range bingL.toFun e))
    · exact h.imp (Disjoint.mono_left (Set.range_comp_subset_range bingR.toFun e))
        (Disjoint.mono_left (Set.range_comp_subset_range bingR.toFun e))
  | succ k =>
    rcases h with ⟨A', B', τ, hAB, hτ_mono, hτ_last, havoid⟩
    have hA' : IsClosed A' := hAB.elim (fun h => h.1 ▸ hA) (fun h => h.1 ▸ hB)
    have hB' : IsClosed B' := hAB.elim (fun h => h.2 ▸ hB) (fun h => h.2 ▸ hA)
    have hbp0 : ∀ z : ClosedUnitBall 2,
        e (z, circleOfPhase (τ 0)) ∉ A' ∧ e (z, circleOfPhase (τ 0)) ∉ B' :=
      fun z => hasInterlacing_breakpoint_avoids hτ_mono hτ_last havoid 0 z
    have hbpk : ∀ z : ClosedUnitBall 2,
        e (z, circleOfPhase (τ ⟨k + 1, by omega⟩)) ∉ A' ∧
          e (z, circleOfPhase (τ ⟨k + 1, by omega⟩)) ∉ B' :=
      fun z => hasInterlacing_breakpoint_avoids hτ_mono hτ_last havoid ⟨k + 1, by omega⟩ z
    obtain ⟨η₀, hη₀_pos, hη₀⟩ := exists_phase_gap_avoiding he hA' hB' hbp0
    obtain ⟨ηk, hηk_pos, hηk⟩ := exists_phase_gap_avoiding he hA' hB' hbpk
    let diffs : Finset ℝ := Finset.univ.image (fun i : Fin (2 * (k + 1)) => τ i.succ - τ i.castSucc)
    have hdiffs_ne : diffs.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
    let dmin : ℝ := diffs.min' hdiffs_ne
    have hdmin_pos : 0 < dmin := by
      rcases Finset.mem_image.mp (Finset.min'_mem diffs hdiffs_ne) with ⟨i, -, hi⟩
      dsimp only [dmin]
      rw [← hi]
      exact sub_pos.mpr (hτ_mono Fin.castSucc_lt_succ)
    have hdmin_le : ∀ i : Fin (2 * (k + 1)), dmin ≤ τ i.succ - τ i.castSucc := fun i =>
      Finset.min'_le diffs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    let η : ℝ := min (min η₀ ηk) (dmin / 3)
    have hη_pos : 0 < η := lt_min (lt_min hη₀_pos hηk_pos) (by positivity)
    have hη_le0 : η ≤ η₀ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hη_lek : η ≤ ηk := le_trans (min_le_left _ _) (min_le_right _ _)
    have hη_dmin : 3 * η ≤ dmin := by
      have : η ≤ dmin / 3 := min_le_right _ _
      linarith
    have hstep_gap : ∀ (i : ℕ) (hi : i < 2 * (k + 1)),
        τ ⟨i, by omega⟩ + 2 * η < τ ⟨i + 1, by omega⟩ := by
      intro i hi
      have := hdmin_le ⟨i, hi⟩
      change dmin ≤ τ ⟨i + 1, by omega⟩ - τ ⟨i, by omega⟩ at this
      linarith
    have h0k : τ 0 + η < τ ⟨k + 1, by omega⟩ - η := by
      have h1 : τ 0 + 2 * η < τ ⟨1, by omega⟩ := hstep_gap 0 (by omega)
      have h2 : τ ⟨1, by omega⟩ ≤ τ ⟨k + 1, by omega⟩ :=
        hτ_mono.monotone (show (⟨1, by omega⟩ : Fin (2 * (k + 1) + 1)) ≤ ⟨k + 1, by omega⟩ by
          simp [Fin.le_def])
      linarith
    have hk2k : τ ⟨k + 1, by omega⟩ + η < τ (Fin.last (2 * (k + 1))) - η := by
      have h1 := hstep_gap (k + 1) (by omega)
      have h2 : τ ⟨k + 1 + 1, by omega⟩ ≤ τ (Fin.last (2 * (k + 1))) :=
        hτ_mono.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith
    let y₀ : ℝ := τ 0 - η
    let y₁ : ℝ := τ 0 + η
    let y₂ : ℝ := τ ⟨k + 1, by omega⟩ - η
    let y₃ : ℝ := τ ⟨k + 1, by omega⟩ + η
    have hy01 : y₀ < y₁ := by dsimp [y₀, y₁]; linarith
    have hy12 : y₁ < y₂ := h0k
    have hy23 : y₂ < y₃ := by dsimp [y₂, y₃]; linarith
    have hlast_eq : (⟨2 * (k + 1), by omega⟩ : Fin (2 * (k + 1) + 1)) = Fin.last (2 * (k + 1)) := rfl
    have hy0_plus : y₀ + 1 = τ ⟨2 * (k + 1), by omega⟩ - η := by
      dsimp [y₀]; rw [hlast_eq, hτ_last]; ring
    have hy1_plus : y₁ + 1 = τ ⟨2 * (k + 1), by omega⟩ + η := by
      dsimp [y₁]; rw [hlast_eq, hτ_last]; ring
    have hy34 : y₃ < y₀ + 1 := by
      rw [hy0_plus]; exact hk2k
    let f : CircleLift := CircleLift.pwlCircleLift4 y₀ y₁ y₂ y₃ hy01 hy12 hy23 hy34
    let H : BoundaryFixingIsotopy := dampedTwist (1 / 2) (by norm_num) f
    have hgap0 : ∀ s ∈ Set.Icc (τ 0 - η) (τ 0 + η),
        ∀ z : ClosedUnitBall 2, e (z, circleOfPhase s) ∉ A' ∧ e (z, circleOfPhase s) ∉ B' :=
      fun s hs z => hη₀ s ⟨by linarith [hs.1], by linarith [hs.2]⟩ z
    have hgapk : ∀ s ∈ Set.Icc (τ ⟨k + 1, by omega⟩ - η) (τ ⟨k + 1, by omega⟩ + η),
        ∀ z : ClosedUnitBall 2, e (z, circleOfPhase s) ∉ A' ∧ e (z, circleOfPhase s) ∉ B' :=
      fun s hs z => hηk s ⟨by linarith [hs.1], by linarith [hs.2]⟩ z
    have hgap2k : ∀ s ∈ Set.Icc (τ (Fin.last (2 * (k + 1))) - η) (τ (Fin.last (2 * (k + 1))) + η),
        ∀ z : ClosedUnitBall 2, e (z, circleOfPhase s) ∉ A' ∧ e (z, circleOfPhase s) ∉ B' := by
      intro s hs z
      have hper : circleOfPhase s = circleOfPhase (s - 1) := by
        rw [← circleOfPhase_add_one (s - 1), sub_add_cancel]
      rw [hper]
      exact hgap0 (s - 1) ⟨by linarith [hs.1, hτ_last], by linarith [hs.2, hτ_last]⟩ z
    refine ⟨H, fun p => dampedTwist_fst (1 / 2) (by norm_num) f 1 p, ?_, ?_⟩
    · -- Left component `bingL`: `a = 0`, `b = k + 1`, `b - a - 1 = k = bingStep (k + 1)`.
      have hL := hasInterlacing_of_twoClaspLoop (e := e) (γ := H.toFun 1 ∘ bingL.toFun)
        hAB τ hτ_mono havoid (a := 0) (b := k + 1) (by omega) (by omega)
        hη_pos h0k
        (fun _ => by have := hstep_gap 0 (by omega); linarith)
        (fun _ => by
          have h1 : τ ⟨k + 1 - 1, by omega⟩ + 2 * η < τ ⟨k + 1, by omega⟩ := hstep_gap k (by omega)
          linarith)
        hgap0 hgapk ?_
      · simpa [bingStep] using hL
      · intro z u hu
        have hbing := bingLFun_apply_Icc z hu.1 hu.2
        have hnorm : ‖((bingL.toFun (z, circleOfPhase u)).1 : Euc 2)‖ ≤ 1 / 2 :=
          bingL_norm_le_half _
        have hsnd : (bingL.toFun (z, circleOfPhase u)).2 = circleOfPhase (bingLCoords z u).2.2 := by
          change (bingLFun (z, circleOfPhase u)).2 = _
          rw [hbing]; rfl
        have htwist : ((H.toFun 1 (bingL.toFun (z, circleOfPhase u))).2) =
            circleOfPhase (f.toFun (bingLCoords z u).2.2) := by
          have hpair : bingL.toFun (z, circleOfPhase u) =
              ((bingL.toFun (z, circleOfPhase u)).1, circleOfPhase (bingLCoords z u).2.2) :=
            Prod.ext rfl hsnd
          rw [hpair, dampedTwist_at_one_of_norm_le (by norm_num) f hnorm]
        refine ⟨f.toFun (bingLCoords z u).2.2, htwist, ?_, ?_, ?_, ?_⟩
        · intro hu1
          rw [bingLCoords_seg0 z hu1]; dsimp only
          rw [pwlCircleLift4_on_18_38 hy01 hy12 hy23 hy34 (by linarith [hu.1]) (by linarith)]
          dsimp [y₁, y₂]; ring
        · rintro ⟨hu1, hu2⟩
          have hθ_eq : (bingLCoords z u).2.2 =
              3 / 8 + bingLRho z * Real.sin (4 * Real.pi * (u - 1 / 4)) := by
            rw [bingLCoords_seg1 z hu1 hu2]
          have hρ := bingLRho_bounds z
          have hsin0 : 0 ≤ Real.sin (4 * Real.pi * (u - 1 / 4)) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith only [Real.pi_pos, hu1])
              (by nlinarith only [Real.pi_pos, hu2])
          have hsin1 : Real.sin (4 * Real.pi * (u - 1 / 4)) ≤ 1 := Real.sin_le_one _
          have hlo : (3 / 8 : ℝ) ≤ (bingLCoords z u).2.2 := by nlinarith only [hθ_eq, hρ.1, hsin0]
          have hhi : (bingLCoords z u).2.2 ≤ 5 / 8 := by nlinarith only [hθ_eq, hρ.1, hρ.2, hsin0, hsin1]
          have h1 := f.strictMono.monotone hlo
          have h2 := f.strictMono.monotone hhi
          rw [pwlCircleLift4_at_38 hy01 hy12 hy23 hy34] at h1
          rw [pwlCircleLift4_at_58 hy01 hy12 hy23 hy34] at h2
          exact ⟨h1, h2⟩
        · rintro ⟨hu1, hu2⟩
          rw [bingLCoords_seg2 z hu1 hu2]; dsimp only
          rw [pwlCircleLift4_on_18_38 hy01 hy12 hy23 hy34 (by linarith) (by linarith)]
          dsimp [y₁, y₂]; ring
        · intro hu1
          have hθ_eq : (bingLCoords z u).2.2 =
              1 / 8 - bingLRho z * Real.sin (4 * Real.pi * (u - 3 / 4)) := by
            rw [bingLCoords_seg3 z hu1]
          have hρ := bingLRho_bounds z
          have hsin0 : 0 ≤ Real.sin (4 * Real.pi * (u - 3 / 4)) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith only [Real.pi_pos, hu1])
              (by nlinarith only [Real.pi_pos, hu.2])
          have hsin1 : Real.sin (4 * Real.pi * (u - 3 / 4)) ≤ 1 := Real.sin_le_one _
          have hlo : (-1 / 8 : ℝ) ≤ (bingLCoords z u).2.2 := by
            nlinarith only [hθ_eq, hρ.1, hρ.2, hsin0, hsin1]
          have hhi : (bingLCoords z u).2.2 ≤ 1 / 8 := by nlinarith only [hθ_eq, hρ.1, hsin0]
          have h1 := f.strictMono.monotone hlo
          have h2 := f.strictMono.monotone hhi
          rw [pwlCircleLift4_at_m18 hy01 hy12 hy23 hy34] at h1
          rw [pwlCircleLift4_at_18 hy01 hy12 hy23 hy34] at h2
          exact ⟨h1, h2⟩
    · -- Right component `bingR`: `a = k + 1`, `b = 2 * (k + 1)`, `b - a - 1 = k = bingStep (k + 1)`.
      have hR := hasInterlacing_of_twoClaspLoop (e := e) (γ := H.toFun 1 ∘ bingR.toFun)
        hAB τ hτ_mono havoid (a := k + 1) (b := 2 * (k + 1)) (by omega) (by omega)
        hη_pos hk2k
        (fun _ => by have := hstep_gap (k + 1) (by omega); linarith)
        (fun _ => by
          have h1 := hstep_gap (2 * k + 1) (by omega)
          have hidx1 : (⟨2 * k + 1, by omega⟩ : Fin (2 * (k + 1) + 1)) =
              ⟨2 * (k + 1) - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hidx2 : (⟨2 * k + 1 + 1, by omega⟩ : Fin (2 * (k + 1) + 1)) =
              ⟨2 * (k + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx1, hidx2] at h1
          linarith)
        hgapk hgap2k ?_
      · have hsub : 2 * (k + 1) - (k + 1) - 1 = bingStep (k + 1) := by simp [bingStep]; omega
        rwa [hsub] at hR
      · intro z u hu
        have hbing := bingLFun_apply_Icc z hu.1 hu.2
        have hnorm : ‖((bingR.toFun (z, circleOfPhase u)).1 : Euc 2)‖ ≤ 1 / 2 :=
          bingR_norm_le_half _
        have hsnd : (bingR.toFun (z, circleOfPhase u)).2 =
            circleOfPhase ((bingLCoords z u).2.2 + 1 / 2) := by
          change (bingSwapFun (bingLFun (z, circleOfPhase u))).2 = _
          rw [hbing]
          simp only [bingLBase]
          rw [bingSwapFun_apply]
        have htwist : ((H.toFun 1 (bingR.toFun (z, circleOfPhase u))).2) =
            circleOfPhase (f.toFun ((bingLCoords z u).2.2 + 1 / 2)) := by
          have hpair : bingR.toFun (z, circleOfPhase u) =
              ((bingR.toFun (z, circleOfPhase u)).1,
                circleOfPhase ((bingLCoords z u).2.2 + 1 / 2)) :=
            Prod.ext rfl hsnd
          rw [hpair, dampedTwist_at_one_of_norm_le (by norm_num) f hnorm]
        refine ⟨f.toFun ((bingLCoords z u).2.2 + 1 / 2), htwist, ?_, ?_, ?_, ?_⟩
        · intro hu1
          rw [bingLCoords_seg0 z hu1]; dsimp only
          rw [pwlCircleLift4_on_58_78 hy01 hy12 hy23 hy34 (by linarith [hu.1]) (by linarith),
            hy0_plus]
          dsimp only [y₃]; ring
        · rintro ⟨hu1, hu2⟩
          have hθ_eq : (bingLCoords z u).2.2 + 1 / 2 =
              7 / 8 + bingLRho z * Real.sin (4 * Real.pi * (u - 1 / 4)) := by
            rw [bingLCoords_seg1 z hu1 hu2]; dsimp only; ring
          have hρ := bingLRho_bounds z
          have hsin0 : 0 ≤ Real.sin (4 * Real.pi * (u - 1 / 4)) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith only [Real.pi_pos, hu1])
              (by nlinarith only [Real.pi_pos, hu2])
          have hsin1 : Real.sin (4 * Real.pi * (u - 1 / 4)) ≤ 1 := Real.sin_le_one _
          have hlo : (7 / 8 : ℝ) ≤ (bingLCoords z u).2.2 + 1 / 2 := by
            nlinarith only [hθ_eq, hρ.1, hsin0]
          have hhi : (bingLCoords z u).2.2 + 1 / 2 ≤ 9 / 8 := by
            nlinarith only [hθ_eq, hρ.1, hρ.2, hsin0, hsin1]
          have h1 := f.strictMono.monotone hlo
          have h2 := f.strictMono.monotone hhi
          rw [pwlCircleLift4_at_78 hy01 hy12 hy23 hy34, hy0_plus] at h1
          rw [pwlCircleLift4_at_98 hy01 hy12 hy23 hy34, hy1_plus] at h2
          exact ⟨h1, h2⟩
        · rintro ⟨hu1, hu2⟩
          rw [bingLCoords_seg2 z hu1 hu2]; dsimp only
          rw [pwlCircleLift4_on_58_78 hy01 hy12 hy23 hy34 (by linarith) (by linarith),
            hy0_plus]
          dsimp only [y₃]; ring
        · intro hu1
          have hθ_eq : (bingLCoords z u).2.2 + 1 / 2 =
              5 / 8 - bingLRho z * Real.sin (4 * Real.pi * (u - 3 / 4)) := by
            rw [bingLCoords_seg3 z hu1]; dsimp only; ring
          have hρ := bingLRho_bounds z
          have hsin0 : 0 ≤ Real.sin (4 * Real.pi * (u - 3 / 4)) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith only [Real.pi_pos, hu1])
              (by nlinarith only [Real.pi_pos, hu.2])
          have hsin1 : Real.sin (4 * Real.pi * (u - 3 / 4)) ≤ 1 := Real.sin_le_one _
          have hlo : (3 / 8 : ℝ) ≤ (bingLCoords z u).2.2 + 1 / 2 := by
            nlinarith only [hθ_eq, hρ.1, hρ.2, hsin0, hsin1]
          have hhi : (bingLCoords z u).2.2 + 1 / 2 ≤ 5 / 8 := by
            nlinarith only [hθ_eq, hρ.1, hsin0]
          have h1 := f.strictMono.monotone hlo
          have h2 := f.strictMono.monotone hhi
          rw [pwlCircleLift4_at_38 hy01 hy12 hy23 hy34] at h1
          rw [pwlCircleLift4_at_58 hy01 hy12 hy23 hy34] at h2
          exact ⟨h1, h2⟩

/-- **BKKPR Chapter 8 — The Whitehead Interlacing Bound (`D_W(k) ≤ 2k - 1`)**:
Given any continuous embedding `e : SolidTorus → SolidTorus` with `HasInterlacing e A B k`
(for closed `A, B`), there exists a boundary-fixing isotopy `H` preserving the `D²`-coordinate
identically such that `whiteheadEmb` (and hence all ramified parallel copies inside it!) has
meridional interlacing at most `whiteheadStep k`. -/
theorem whitehead_interlacing_bound {e : SolidTorus → SolidTorus} (he : Continuous e)
    {A B : Set SolidTorus} (hA : IsClosed A) (hB : IsClosed B) {k : ℕ}
    (h : HasInterlacing e A B k) :
    ∃ H : BoundaryFixingIsotopy,
      (∀ p : SolidTorus, (H.toFun 1 p).1 = p.1) ∧
      HasInterlacing (e ∘ H.toFun 1 ∘ whiteheadEmb.toFun) A B (whiteheadStep k) := by
  cases k with
  | zero =>
    refine ⟨BoundaryFixingIsotopy.refl, fun _ => rfl, ?_⟩
    exact h.imp (Disjoint.mono_left (Set.range_comp_subset_range whiteheadEmb.toFun e))
      (Disjoint.mono_left (Set.range_comp_subset_range whiteheadEmb.toFun e))
  | succ k =>
    rcases h with ⟨A', B', τ, hAB, hτ_mono, hτ_last, havoid⟩
    have hA' : IsClosed A' := hAB.elim (fun h => h.1 ▸ hA) (fun h => h.1 ▸ hB)
    have hB' : IsClosed B' := hAB.elim (fun h => h.2 ▸ hB) (fun h => h.2 ▸ hA)
    have hbp0 : ∀ z : ClosedUnitBall 2,
        e (z, circleOfPhase (τ 0)) ∉ A' ∧ e (z, circleOfPhase (τ 0)) ∉ B' :=
      fun z => hasInterlacing_breakpoint_avoids hτ_mono hτ_last havoid 0 z
    obtain ⟨η₀, hη₀_pos, hη₀⟩ := exists_phase_gap_avoiding he hA' hB' hbp0
    let diffs : Finset ℝ := Finset.univ.image (fun i : Fin (2 * (k + 1)) => τ i.succ - τ i.castSucc)
    have hdiffs_ne : diffs.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
    let dmin : ℝ := diffs.min' hdiffs_ne
    have hdmin_pos : 0 < dmin := by
      rcases Finset.mem_image.mp (Finset.min'_mem diffs hdiffs_ne) with ⟨i, -, hi⟩
      dsimp only [dmin]
      rw [← hi]
      exact sub_pos.mpr (hτ_mono Fin.castSucc_lt_succ)
    have hdmin_le : ∀ i : Fin (2 * (k + 1)), dmin ≤ τ i.succ - τ i.castSucc := fun i =>
      Finset.min'_le diffs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    let η : ℝ := min η₀ (dmin / 3)
    have hη_pos : 0 < η := lt_min hη₀_pos (by positivity)
    have hη_le0 : η ≤ η₀ := min_le_left _ _
    have hη_dmin : 3 * η ≤ dmin := by
      have : η ≤ dmin / 3 := min_le_right _ _
      linarith
    have hstep_gap : ∀ (i : ℕ) (hi : i < 2 * (k + 1)),
        τ ⟨i, by omega⟩ + 2 * η < τ ⟨i + 1, by omega⟩ := by
      intro i hi
      have := hdmin_le ⟨i, hi⟩
      change dmin ≤ τ ⟨i + 1, by omega⟩ - τ ⟨i, by omega⟩ at this
      linarith
    have h02k : τ 0 + η < τ (Fin.last (2 * (k + 1))) - η := by
      have h1 : τ 0 + 2 * η < τ ⟨1, by omega⟩ := hstep_gap 0 (by omega)
      have h2 : τ ⟨1, by omega⟩ ≤ τ (Fin.last (2 * (k + 1))) :=
        hτ_mono.monotone (show (⟨1, by omega⟩ : Fin (2 * (k + 1) + 1)) ≤ Fin.last (2 * (k + 1)) by
          simp [Fin.le_def]; omega)
      linarith
    let y₀ : ℝ := τ 0 - η
    let y₁ : ℝ := τ 0 + η
    have hy01 : y₀ < y₁ := by dsimp [y₀, y₁]; linarith
    have hlast_eq : (⟨2 * (k + 1), by omega⟩ : Fin (2 * (k + 1) + 1)) = Fin.last (2 * (k + 1)) := rfl
    have hy0_plus : y₀ + 1 = τ ⟨2 * (k + 1), by omega⟩ - η := by
      dsimp [y₀]; rw [hlast_eq, hτ_last]; ring
    have hy1_plus : y₁ + 1 = τ ⟨2 * (k + 1), by omega⟩ + η := by
      dsimp [y₁]; rw [hlast_eq, hτ_last]; ring
    have hy12 : y₁ < y₀ + 1 := by
      rw [hy0_plus]; exact h02k
    let f : CircleLift := CircleLift.pwlCircleLift2 y₀ y₁ hy01 hy12
    let H : BoundaryFixingIsotopy := dampedTwist (1 / 2) (by norm_num) f
    have hgap0 : ∀ s ∈ Set.Icc (τ 0 - η) (τ 0 + η),
        ∀ z : ClosedUnitBall 2, e (z, circleOfPhase s) ∉ A' ∧ e (z, circleOfPhase s) ∉ B' :=
      fun s hs z => hη₀ s ⟨by linarith [hs.1], by linarith [hs.2]⟩ z
    have hgap2k : ∀ s ∈ Set.Icc (τ (Fin.last (2 * (k + 1))) - η) (τ (Fin.last (2 * (k + 1))) + η),
        ∀ z : ClosedUnitBall 2, e (z, circleOfPhase s) ∉ A' ∧ e (z, circleOfPhase s) ∉ B' := by
      intro s hs z
      have hper : circleOfPhase s = circleOfPhase (s - 1) := by
        rw [← circleOfPhase_add_one (s - 1), sub_add_cancel]
      rw [hper]
      exact hgap0 (s - 1) ⟨by linarith [hs.1, hτ_last], by linarith [hs.2, hτ_last]⟩ z
    refine ⟨H, fun p => dampedTwist_fst (1 / 2) (by norm_num) f 1 p, ?_⟩
    have hW := hasInterlacing_of_twoClaspLoop (e := e) (γ := H.toFun 1 ∘ whiteheadEmb.toFun)
      hAB τ hτ_mono havoid (a := 0) (b := 2 * (k + 1)) (by omega) le_rfl
      hη_pos h02k
      (fun _ => by have := hstep_gap 0 (by omega); linarith)
      (fun _ => by
        have h1 := hstep_gap (2 * k + 1) (by omega)
        have hidx1 : (⟨2 * k + 1, by omega⟩ : Fin (2 * (k + 1) + 1)) =
            ⟨2 * (k + 1) - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hidx2 : (⟨2 * k + 1 + 1, by omega⟩ : Fin (2 * (k + 1) + 1)) =
            ⟨2 * (k + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx1, hidx2] at h1
        linarith)
      hgap0 hgap2k ?_
    · have hsub : 2 * (k + 1) - 0 - 1 = whiteheadStep (k + 1) := by simp [whiteheadStep]
      rwa [hsub] at hW
    · intro z u hu
      have hwh := whFun_apply_Icc z hu.1 hu.2
      have hnorm : ‖((whiteheadEmb.toFun (z, circleOfPhase u)).1 : Euc 2)‖ ≤ 1 / 2 :=
        whiteheadEmb_norm_le_half _
      have hsnd : (whiteheadEmb.toFun (z, circleOfPhase u)).2 = circleOfPhase (whCoords z u).2.2 := by
        change (whFun (z, circleOfPhase u)).2 = _
        rw [hwh]; rfl
      have htwist : ((H.toFun 1 (whiteheadEmb.toFun (z, circleOfPhase u))).2) =
          circleOfPhase (f.toFun (whCoords z u).2.2) := by
        have hpair : whiteheadEmb.toFun (z, circleOfPhase u) =
            ((whiteheadEmb.toFun (z, circleOfPhase u)).1, circleOfPhase (whCoords z u).2.2) :=
          Prod.ext rfl hsnd
        rw [hpair, dampedTwist_at_one_of_norm_le (by norm_num) f hnorm]
      have h0_eq : (⟨0, by omega⟩ : Fin (2 * (k + 1) + 1)) = 0 := rfl
      refine ⟨f.toFun (whCoords z u).2.2, htwist, ?_, ?_, ?_, ?_⟩
      · intro hu1
        rw [whCoords_seg0 z hu1]; dsimp only
        rw [pwlCircleLift2_on_18_78 hy01 hy12 (by linarith [hu.1]) (by linarith), hy0_plus, h0_eq]
        dsimp only [y₁]; ring
      · rintro ⟨hu1, hu2⟩
        have hθ_eq : (whCoords z u).2.2 =
            7 / 8 + bingLRho z * Real.sin (4 * Real.pi * (u - 1 / 4)) := by
          rw [whCoords_seg1 z hu1 hu2]
        have hρ := bingLRho_bounds z
        have hsin0 : 0 ≤ Real.sin (4 * Real.pi * (u - 1 / 4)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith only [Real.pi_pos, hu1])
            (by nlinarith only [Real.pi_pos, hu2])
        have hsin1 : Real.sin (4 * Real.pi * (u - 1 / 4)) ≤ 1 := Real.sin_le_one _
        have hlo : (7 / 8 : ℝ) ≤ (whCoords z u).2.2 := by nlinarith only [hθ_eq, hρ.1, hsin0]
        have hhi : (whCoords z u).2.2 ≤ 9 / 8 := by nlinarith only [hθ_eq, hρ.1, hρ.2, hsin0, hsin1]
        have h1 := f.strictMono.monotone hlo
        have h2 := f.strictMono.monotone hhi
        rw [pwlCircleLift2_at_78 hy01 hy12, hy0_plus] at h1
        rw [pwlCircleLift2_at_98 hy01 hy12, hy1_plus] at h2
        exact ⟨h1, h2⟩
      · rintro ⟨hu1, hu2⟩
        rw [whCoords_seg2 z hu1 hu2]; dsimp only
        rw [pwlCircleLift2_on_18_78 hy01 hy12 (by linarith) (by linarith), hy0_plus, h0_eq]
        dsimp only [y₁]; ring
      · intro hu1
        have hθ_eq : (whCoords z u).2.2 =
            1 / 8 - bingLRho z * Real.sin (4 * Real.pi * (u - 3 / 4)) := by
          rw [whCoords_seg3 z hu1]
        have hρ := bingLRho_bounds z
        have hsin0 : 0 ≤ Real.sin (4 * Real.pi * (u - 3 / 4)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith only [Real.pi_pos, hu1])
            (by nlinarith only [Real.pi_pos, hu.2])
        have hsin1 : Real.sin (4 * Real.pi * (u - 3 / 4)) ≤ 1 := Real.sin_le_one _
        have hlo : (-1 / 8 : ℝ) ≤ (whCoords z u).2.2 := by
          nlinarith only [hθ_eq, hρ.1, hρ.2, hsin0, hsin1]
        have hhi : (whCoords z u).2.2 ≤ 1 / 8 := by nlinarith only [hθ_eq, hρ.1, hsin0]
        have h1 := f.strictMono.monotone hlo
        have h2 := f.strictMono.monotone hhi
        rw [pwlCircleLift2_at_m18 hy01 hy12] at h1
        rw [pwlCircleLift2_at_18 hy01 hy12] at h2
        exact ⟨h1, h2⟩

/-! ### Standard Equispaced Meridional Disc Families -/

/-- Union of `k` equally spaced meridional discs in an embedded solid torus `e`, shifted by `offset`. -/
noncomputable def stdDiscSet (e : SolidTorusEmb) (k : ℕ) (offset : ℝ) : Set SolidTorus :=
  ⋃ i : Fin k, e.toFun '' {p : SolidTorus | p.2 = circleOfPhase (offset + (i.val : ℝ) / (k : ℝ))}

noncomputable def stdDiscA (e : SolidTorusEmb) (k : ℕ) : Set SolidTorus := stdDiscSet e k 0

noncomputable def stdDiscB (e : SolidTorusEmb) (k : ℕ) : Set SolidTorus :=
  stdDiscSet e k (1 / (2 * (k : ℝ)))

lemma stdDiscSet_subset_range (e : SolidTorusEmb) (k : ℕ) (offset : ℝ) :
    stdDiscSet e k offset ⊆ Set.range e.toFun := by
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨i, ⟨p, -, rfl⟩⟩
  exact ⟨p, rfl⟩

lemma isClosed_stdDiscSet (e : SolidTorusEmb) (k : ℕ) (offset : ℝ) :
    IsClosed (stdDiscSet e k offset) := by
  refine isClosed_iUnion_of_finite fun i => ?_
  have hcl : IsClosed {p : SolidTorus | p.2 = circleOfPhase (offset + (i.val : ℝ) / (k : ℝ))} :=
    isClosed_eq continuous_snd continuous_const
  exact (hcl.isCompact.image e.continuous_toFun).isClosed

/-- Every embedded solid torus `e` has standard meridional `(k + 1)`-interlacing with its own
`2(k + 1)` alternating equally spaced meridional discs `stdDiscA e (k + 1)` and
`stdDiscB e (k + 1)`. -/
lemma hasInterlacing_standard (e : SolidTorusEmb) (k : ℕ) :
    HasInterlacing e.toFun (stdDiscA e (k + 1)) (stdDiscB e (k + 1)) (k + 1) := by
  let K : ℕ := k + 1
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  let τ : Fin (2 * K + 1) → ℝ := fun j => (2 * (j.val : ℝ) - 1) / (4 * (K : ℝ))
  refine ⟨stdDiscA e K, stdDiscB e K, τ, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro i j hij
    refine div_lt_div_of_pos_right ?_ (by positivity)
    have : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    linarith
  · dsimp only [τ, Fin.val_last, Fin.val_zero, K]
    push_cast
    field_simp [hKpos.ne']
    ring
  · intro j s hs z
    have hlo : (2 * (j.val : ℝ) - 1) ≤ 4 * (K : ℝ) * s := by
      have h1 := hs.1
      dsimp only [τ] at h1
      rw [div_le_iff₀ (by positivity)] at h1
      simp only [Fin.val_castSucc] at h1
      linarith
    have hhi : 4 * (K : ℝ) * s ≤ (2 * ((j.val : ℝ) + 1) - 1) := by
      have h2 := hs.2
      dsimp only [τ] at h2
      rw [le_div_iff₀ (by positivity)] at h2
      have : ((j.succ : Fin (2 * K + 1)).val : ℝ) = (j.val : ℝ) + 1 := by simp
      rw [this] at h2
      linarith
    split_ifs with hev
    · intro hmem
      rcases Set.mem_iUnion.mp hmem with ⟨i, ⟨p, hp2, hpEq⟩⟩
      have hp : p = (z, circleOfPhase s) := e.injective hpEq
      have hcEq : circleOfPhase s = circleOfPhase (1 / (2 * (K : ℝ)) + (i.val : ℝ) / (K : ℝ)) := by
        rw [← hp2, hp]
      obtain ⟨m, hm⟩ := (circleOfPhase_eq_iff _ _).mp hcEq
      have h4Ks : 4 * (K : ℝ) * s = 2 + 4 * (i.val : ℝ) + 4 * ((K : ℝ) * (m : ℝ)) := by
        have h1 : s = 1 / (2 * (K : ℝ)) + (i.val : ℝ) / (K : ℝ) + (m : ℝ) := by linarith
        rw [h1]; field_simp [hKpos.ne']; ring
      rw [h4Ks] at hlo hhi
      have hloZ : (2 * (j.val : ℤ) - 1) ≤ 2 + 4 * (i.val : ℤ) + 4 * ((K : ℤ) * m) := by
        exact_mod_cast hlo
      have hhiZ : 2 + 4 * (i.val : ℤ) + 4 * ((K : ℤ) * m) ≤ 2 * ((j.val : ℤ) + 1) - 1 := by
        exact_mod_cast hhi
      omega
    · intro hmem
      rcases Set.mem_iUnion.mp hmem with ⟨i, ⟨p, hp2, hpEq⟩⟩
      have hp : p = (z, circleOfPhase s) := e.injective hpEq
      have hcEq : circleOfPhase s = circleOfPhase (0 + (i.val : ℝ) / (K : ℝ)) := by
        rw [← hp2, hp]
      obtain ⟨m, hm⟩ := (circleOfPhase_eq_iff _ _).mp hcEq
      have h4Ks : 4 * (K : ℝ) * s = 4 * (i.val : ℝ) + 4 * ((K : ℝ) * (m : ℝ)) := by
        have h1 : s = (i.val : ℝ) / (K : ℝ) + (m : ℝ) := by linarith
        rw [h1]; field_simp [hKpos.ne']
      rw [h4Ks] at hlo hhi
      have hloZ : (2 * (j.val : ℤ) - 1) ≤ 4 * (i.val : ℤ) + 4 * ((K : ℤ) * m) := by
        exact_mod_cast hlo
      have hhiZ : 4 * (i.val : ℤ) + 4 * ((K : ℤ) * m) ≤ 2 * ((j.val : ℤ) + 1) - 1 := by
        exact_mod_cast hhi
      omega

/-! ### Concrete Ramified Mixed Bing–Whitehead Defining Sequences in `D² × S¹` -/

/-- Specification of an arbitrary ramified mixed Bing–Whitehead defining sequence in
`SolidTorus = D² × S¹`. At each stage `n`:
- If `sched n = .bing`, each stage-`n` solid torus indexed by a tree path `path` of length `n` is
  replaced by `bingLeftMul path` parallel copies of `bingL` and `bingRightMul path` parallel copies
  of `bingR`.
- If `sched n = .whitehead`, each stage-`n` solid torus `path` is replaced by `whiteheadMul path`
  parallel copies of `whiteheadEmb`. -/
structure RamifiedBWSpec where
  sched : ℕ → LayerKind
  bingLeftMul : List ℕ → ℕ
  bingRightMul : List ℕ → ℕ
  whiteheadMul : List ℕ → ℕ
  bingLeftMul_pos : ∀ p, 0 < bingLeftMul p
  bingRightMul_pos : ∀ p, 0 < bingRightMul p
  whiteheadMul_pos : ∀ p, 0 < whiteheadMul p

namespace RamifiedBWSpec

/-- Number of child solid tori inside the stage-`path.length` torus indexed by `path`. -/
def childCount (spec : RamifiedBWSpec) (path : List ℕ) : ℕ :=
  match spec.sched path.length with
  | .bing => spec.bingLeftMul path + spec.bingRightMul path
  | .whitehead => spec.whiteheadMul path

lemma childCount_pos (spec : RamifiedBWSpec) (path : List ℕ) : 0 < spec.childCount path := by
  unfold childCount
  cases spec.sched path.length
  · exact Nat.add_pos_left (spec.bingLeftMul_pos path) _
  · exact spec.whiteheadMul_pos path

/-- The `c`-th child solid torus embedding inside the stage-`path.length` torus `path`. -/
noncomputable def childEmb (spec : RamifiedBWSpec) (path : List ℕ) (c : ℕ) : SolidTorusEmb :=
  match spec.sched path.length with
  | .bing =>
    let nL := spec.bingLeftMul path
    let nR := spec.bingRightMul path
    if hL : c < nL then
      bingL.comp (parallelCopy nL (spec.bingLeftMul_pos path) ⟨c, hL⟩)
        (parallelCopy_range_subset_int _ _)
    else if hR : c - nL < nR then
      bingR.comp (parallelCopy nR (spec.bingRightMul_pos path) ⟨c - nL, hR⟩)
        (parallelCopy_range_subset_int _ _)
    else SolidTorusEmb.id
  | .whitehead =>
    let nW := spec.whiteheadMul path
    if hW : c < nW then
      whiteheadEmb.comp (parallelCopy nW (spec.whiteheadMul_pos path) ⟨c, hW⟩)
        (parallelCopy_range_subset_int _ _)
    else SolidTorusEmb.id

lemma childEmb_norm_le_half (spec : RamifiedBWSpec) (path : List ℕ) (c : ℕ)
    (hc : c < spec.childCount path) (p : SolidTorus) :
    ‖((spec.childEmb path c).toFun p).1.1‖ ≤ 1 / 2 := by
  unfold childEmb
  unfold childCount at hc
  cases hsc : spec.sched path.length with
  | bing =>
    rw [hsc] at hc
    dsimp only at hc ⊢
    split_ifs with hL hR
    · exact bingL_norm_le_half _
    · exact bingR_norm_le_half _
    · omega
  | whitehead =>
    rw [hsc] at hc
    dsimp only at hc ⊢
    rw [dite_eq_left hc]
    exact whiteheadEmb_norm_le_half _

lemma childEmb_range_subset_int (spec : RamifiedBWSpec) (path : List ℕ) (c : ℕ)
    (hc : c < spec.childCount path) :
    Set.range (spec.childEmb path c).toFun ⊆ intSolidTorus := by
  rintro _ ⟨p, rfl⟩
  rw [mem_intSolidTorus_iff]
  linarith [spec.childEmb_norm_le_half path c hc p]

lemma disjoint_range_childEmb (spec : RamifiedBWSpec) (path : List ℕ) {c₁ c₂ : ℕ}
    (hc₁ : c₁ < spec.childCount path) (hc₂ : c₂ < spec.childCount path) (hne : c₁ ≠ c₂) :
    Disjoint (Set.range (spec.childEmb path c₁).toFun) (Set.range (spec.childEmb path c₂).toFun) := by
  unfold childEmb
  unfold childCount at hc₁ hc₂
  cases hsc : spec.sched path.length with
  | bing =>
    rw [hsc] at hc₁ hc₂
    dsimp only at hc₁ hc₂ ⊢
    split_ifs with hL₁ hL₂ hR₂ hR₁ hL₂' hR₂'
    · rw [Set.disjoint_left]
      rintro _ ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
      have hpar := bingL.injective hEq
      have hneF : (⟨c₁, hL₁⟩ : Fin (spec.bingLeftMul path)) ≠ ⟨c₂, hL₂⟩ := fun h =>
        hne (congrArg Fin.val h)
      exact Set.disjoint_left.mp (disjoint_range_parallelCopy (spec.bingLeftMul_pos path) hneF)
        ⟨p₁, rfl⟩ ⟨p₂, hpar⟩
    · refine disjoint_range_bingL_bingR.mono ?_ ?_
      · exact Set.range_comp_subset_range _ bingL.toFun
      · exact Set.range_comp_subset_range _ bingR.toFun
    · omega
    · refine disjoint_range_bingL_bingR.symm.mono ?_ ?_
      · exact Set.range_comp_subset_range _ bingR.toFun
      · exact Set.range_comp_subset_range _ bingL.toFun
    · rw [Set.disjoint_left]
      rintro _ ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
      have hpar := bingR.injective hEq
      have hneF : (⟨c₁ - spec.bingLeftMul path, hR₁⟩ : Fin (spec.bingRightMul path)) ≠
          ⟨c₂ - spec.bingLeftMul path, hR₂'⟩ := fun h => by
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega
      exact Set.disjoint_left.mp (disjoint_range_parallelCopy (spec.bingRightMul_pos path) hneF)
        ⟨p₁, rfl⟩ ⟨p₂, hpar⟩
    · omega
    · omega
    · omega
    · omega
  | whitehead =>
    rw [hsc] at hc₁ hc₂
    dsimp only at hc₁ hc₂ ⊢
    rw [dite_eq_left hc₁, dite_eq_left hc₂, Set.disjoint_left]
    rintro _ ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
    have hpar := whiteheadEmb.injective hEq
    have hneF : (⟨c₁, hc₁⟩ : Fin (spec.whiteheadMul path)) ≠ ⟨c₂, hc₂⟩ := fun h =>
      hne (congrArg Fin.val h)
    exact Set.disjoint_left.mp (disjoint_range_parallelCopy (spec.whiteheadMul_pos path) hneF)
      ⟨p₁, rfl⟩ ⟨p₂, hpar⟩

/-- List of valid stage-`n` tree paths (stored newest-child-first: `c :: parent`). -/
def paths (spec : RamifiedBWSpec) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (spec.paths n).flatMap fun p =>
      (List.range (spec.childCount p)).map fun c => c :: p

lemma mem_paths_succ_iff (spec : RamifiedBWSpec) (n : ℕ) (q : List ℕ) :
    q ∈ spec.paths (n + 1) ↔ ∃ p ∈ spec.paths n, ∃ c < spec.childCount p, q = c :: p := by
  simp only [paths, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨p, hp, c, hc, rfl⟩; exact ⟨p, hp, c, hc, rfl⟩
  · rintro ⟨p, hp, c, hc, rfl⟩; exact ⟨p, hp, c, hc, rfl⟩

lemma paths_nonempty (spec : RamifiedBWSpec) (n : ℕ) : ∃ p, p ∈ spec.paths n := by
  induction n with
  | zero => exact ⟨[], by simp [paths]⟩
  | succ n ih =>
    rcases ih with ⟨p, hp⟩
    exact ⟨0 :: p, (spec.mem_paths_succ_iff n _).mpr ⟨p, hp, 0, spec.childCount_pos p, rfl⟩⟩

lemma paths_length (spec : RamifiedBWSpec) {n : ℕ} {p : List ℕ} (hp : p ∈ spec.paths n) :
    p.length = n := by
  induction n generalizing p with
  | zero =>
    have : p = [] := by simpa [paths] using hp
    simp [this]
  | succ n ih =>
    rcases (spec.mem_paths_succ_iff n p).mp hp with ⟨par, hpar, c, -, rfl⟩
    simp [ih hpar]

lemma drop_mem_paths (spec : RamifiedBWSpec) {m j : ℕ} {q : List ℕ}
    (hq : q ∈ spec.paths (m + j)) : q.drop j ∈ spec.paths m := by
  induction j generalizing q with
  | zero => simpa using hq
  | succ j ih =>
    have hq' : q ∈ spec.paths ((m + j) + 1) := hq
    rcases (spec.mem_paths_succ_iff (m + j) q).mp hq' with ⟨par, hpar, c, -, rfl⟩
    exact ih hpar

lemma paths_nodup (spec : RamifiedBWSpec) (n : ℕ) : (spec.paths n).Nodup := by
  induction n with
  | zero => simp [paths]
  | succ n ih =>
    have haux : ∀ (L : List (List ℕ)), L.Nodup →
        (L.flatMap fun p => (List.range (spec.childCount p)).map fun c => c :: p).Nodup := by
      intro L hL
      induction L with
      | nil => simp
      | cons a rest ihr =>
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨(List.nodup_range).map (fun c₁ c₂ h => (List.cons.inj h).1),
          ihr (List.nodup_cons.mp hL).2, ?_⟩
        intro q hq1 q' hq2 hEq
        subst hEq
        rcases List.mem_map.mp hq1 with ⟨c₁, -, rfl⟩
        rcases List.mem_flatMap.mp hq2 with ⟨b, hb, hcb⟩
        rcases List.mem_map.mp hcb with ⟨c₂, -, hcons⟩
        have hab : b = a := (List.cons.inj hcons).2
        exact (List.nodup_cons.mp hL).1 (hab ▸ hb)
    exact haux (spec.paths n) ih

/-- Cumulative solid torus embedding indexed by a tree path `path : List ℕ`. -/
noncomputable def emb (spec : RamifiedBWSpec) : List ℕ → SolidTorusEmb
  | [] => SolidTorusEmb.id
  | c :: p =>
    if hc : c < spec.childCount p then
      (spec.emb p).comp (spec.childEmb p c) (spec.childEmb_range_subset_int p c hc)
    else spec.emb p

lemma emb_cons_toFun (spec : RamifiedBWSpec) {p : List ℕ} {c : ℕ}
    (hc : c < spec.childCount p) :
    (spec.emb (c :: p)).toFun = (spec.emb p).toFun ∘ (spec.childEmb p c).toFun := by
  simp [emb, hc, SolidTorusEmb.comp]

lemma range_emb_cons_subset (spec : RamifiedBWSpec) {p : List ℕ} {c : ℕ}
    (hc : c < spec.childCount p) :
    Set.range (spec.emb (c :: p)).toFun ⊆ Set.range (spec.emb p).toFun := by
  rw [spec.emb_cons_toFun hc]
  exact Set.range_comp_subset_range _ _

lemma disjoint_range_emb (spec : RamifiedBWSpec) {n : ℕ} {p₁ p₂ : List ℕ}
    (hp₁ : p₁ ∈ spec.paths n) (hp₂ : p₂ ∈ spec.paths n) (hne : p₁ ≠ p₂) :
    Disjoint (Set.range (spec.emb p₁).toFun) (Set.range (spec.emb p₂).toFun) := by
  induction n generalizing p₁ p₂ with
  | zero =>
    have h1 : p₁ = [] := by simpa [paths] using hp₁
    have h2 : p₂ = [] := by simpa [paths] using hp₂
    exact (hne (h1.trans h2.symm)).elim
  | succ n ih =>
    rcases (spec.mem_paths_succ_iff n p₁).mp hp₁ with ⟨par₁, hpar₁, c₁, hc₁, rfl⟩
    rcases (spec.mem_paths_succ_iff n p₂).mp hp₂ with ⟨par₂, hpar₂, c₂, hc₂, rfl⟩
    by_cases hpar : par₁ = par₂
    · subst hpar
      have hcne : c₁ ≠ c₂ := fun h => hne (by rw [h])
      rw [spec.emb_cons_toFun hc₁, spec.emb_cons_toFun hc₂, Set.disjoint_left]
      rintro _ ⟨x₁, rfl⟩ ⟨x₂, hEq⟩
      exact Set.disjoint_left.mp (spec.disjoint_range_childEmb par₁ hc₁ hc₂ hcne)
        ⟨x₁, rfl⟩ ⟨x₂, (spec.emb par₁).injective hEq⟩
    · exact (ih hpar₁ hpar₂ hpar).mono
        (spec.range_emb_cons_subset hc₁) (spec.range_emb_cons_subset hc₂)

/-- The concrete `DefiningSequence SolidTorus` associated with a ramified mixed Bing–Whitehead
specification `spec`. Stage `0` is `{Set.univ}` (the whole solid torus `D² × S¹`), stage `1` lies
strictly inside `intSolidTorus`, and stage `n` consists of the pairwise disjoint solid tori
`Set.range (spec.emb p).toFun` for `p ∈ spec.paths n`. -/
noncomputable def definingSequence (spec : RamifiedBWSpec) : DefiningSequence SolidTorus where
  stage n := (spec.paths n).toFinset.image (fun p => Set.range (spec.emb p).toFun)
  nonempty n T hT := by
    rcases Finset.mem_image.mp hT with ⟨p, -, rfl⟩
    exact ⟨(spec.emb p).toFun (⟨0, by simp [ClosedUnitBall]⟩, circleOfPhase 0), ⟨_, rfl⟩⟩
  compact n T hT := by
    rcases Finset.mem_image.mp hT with ⟨p, -, rfl⟩
    exact (spec.emb p).isCompact_range
  pairwiseDisjoint n := by
    intro T₁ hT₁ T₂ hT₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hT₁) with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hT₂) with ⟨p₂, hp₂, rfl⟩
    have hpne : p₁ ≠ p₂ := fun h => hne (by rw [h])
    exact spec.disjoint_range_emb (List.mem_toFinset.mp hp₁) (List.mem_toFinset.mp hp₂) hpne
  nested n T hT := by
    rcases Finset.mem_image.mp hT with ⟨q, hq, rfl⟩
    rcases (spec.mem_paths_succ_iff n q).mp (List.mem_toFinset.mp hq) with ⟨p, hp, c, hc, rfl⟩
    exact ⟨Set.range (spec.emb p).toFun, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hp),
      spec.range_emb_cons_subset hc⟩

/-- All stage-1 solid tori lie inside `intSolidTorus`, so `solidTorusBoundary` is disjoint from
stage 1 and lies inside `(spec.definingSequence.stageUnion 1)ᶜ`. -/
lemma boundary_subset_compl_stageUnion_one (spec : RamifiedBWSpec) :
    solidTorusBoundary ⊆ (spec.definingSequence.stageUnion 1)ᶜ := by
  intro x hxB hxU
  rcases (spec.definingSequence.mem_stageUnion_iff).mp hxU with ⟨T, hT, hxT⟩
  rcases Finset.mem_image.mp hT with ⟨q, hq, rfl⟩
  rcases (spec.mem_paths_succ_iff 0 q).mp (List.mem_toFinset.mp hq) with ⟨p, hp, c, hc, rfl⟩
  have hp0 : p = [] := by simpa [paths] using hp
  subst hp0
  rw [spec.emb_cons_toFun hc] at hxT
  rcases hxT with ⟨y, rfl⟩
  have hint : (spec.childEmb [] c).toFun y ∈ intSolidTorus :=
    spec.childEmb_range_subset_int [] c hc ⟨y, rfl⟩
  exact mem_solidTorusBoundary_iff_not_int.mp hxB hint

/-! ### Staged Isotopic Shrinking (BKKPR Theorem 8.4 Sufficiency) -/

private lemma exists_uniform_modulus_list {α : Type*} (L : List α) (E : α → SolidTorusEmb)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ L, ∀ x y : SolidTorus,
      dist x y < δ → dist ((E a).toFun x) ((E a).toFun y) < ε := by
  induction L with
  | nil => exact ⟨1, zero_lt_one, fun _ ha => nomatch ha⟩
  | cons a rest ih =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (E a).continuous_toFun) ε hε
    obtain ⟨δ₂, hδ₂, h₂⟩ := ih
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun b hb x y hxy => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hrest
    · exact h₁ (lt_of_lt_of_le hxy (min_le_left _ _))
    · exact h₂ b hrest x y (lt_of_lt_of_le hxy (min_le_right _ _))

/-- Inductive prefix state for building the staged shrinking isotopies from stage `m` to `m + p`. -/
private structure ShrinkPrefix (spec : RamifiedBWSpec) (m : ℕ) (ρ : ℝ) (k₀ : ℕ)
    (A B : Set SolidTorus) (j : ℕ) where
  hs : Fin j → SolidTorus ≃ₜ SolidTorus
  hisot : ∀ i : Fin j,
    IsotopicToIdPreserving
      ((spec.definingSequence.stage (m + i.val)).image
        (fun T => partialComp hs i.val (Nat.le_of_lt i.isLt) '' T))
      (hs i)
  hinter : ∀ q ∈ spec.paths (m + j),
    HasInterlacing (partialComp hs j le_rfl ∘ (spec.emb q).toFun) A B
      (scheduleIter spec.sched m j k₀)
  hrad : 1 ≤ j → ∀ q ∈ spec.paths (m + j),
    Set.range (partialComp hs j le_rfl ∘ (spec.emb q).toFun) ⊆
      (spec.emb (q.drop j)).toFun '' {x : SolidTorus | ‖(x.1 : Euc 2)‖ ≤ ρ}

/-- One inductive step `j → j + 1` of the staged shrinking construction:
- At `j = 0`, combines the Bing rotation trick / Whitehead bound with `radialSqueeze ρ`.
- At `j ≥ 1`, applies the Bing rotation trick / Whitehead bound inside each repositioned stage
  `m + j` solid torus, automatically preserving the radial containment achieved at `j = 0`. -/
private theorem shrinkPrefix_step (spec : RamifiedBWSpec) (m : ℕ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (k₀ : ℕ) {A B : Set SolidTorus}
    (hA : IsClosed A) (hB : IsClosed B) (j : ℕ)
    (st : ShrinkPrefix spec m ρ k₀ A B j) :
    ∃ _ : ShrinkPrefix spec m ρ k₀ A B (j + 1), True := by
  classical
  let G : SolidTorus ≃ₜ SolidTorus := partialComp st.hs j le_rfl
  let E : List ℕ → SolidTorusEmb := fun q => (spec.emb q).homeoComp G
  have hE_disj : ∀ q₁ ∈ spec.paths (m + j), ∀ q₂ ∈ spec.paths (m + j), q₁ ≠ q₂ →
      Disjoint (Set.range (E q₁).toFun) (Set.range (E q₂).toFun) := by
    intro q₁ hq₁ q₂ hq₂ hne
    change Disjoint (Set.range (G ∘ (spec.emb q₁).toFun)) (Set.range (G ∘ (spec.emb q₂).toFun))
    rw [Set.range_comp, Set.range_comp]
    exact (spec.disjoint_range_emb hq₁ hq₂ hne).image G.injective.injOn
      (Set.subset_univ _) (Set.subset_univ _)
  -- Build a `BoundaryFixingIsotopy` `H q` for each `q ∈ spec.paths (m + j)`.
  have hbuild_H : ∀ q ∈ spec.paths (m + j),
      ∃ H : BoundaryFixingIsotopy,
        (∀ c (hc : c < spec.childCount q),
          HasInterlacing ((E q).toFun ∘ H.toFun 1 ∘ (spec.childEmb q c).toFun) A B
            (scheduleIter spec.sched m (j + 1) k₀)) ∧
        (j = 0 → ∀ c (hc : c < spec.childCount q), ∀ p : SolidTorus,
          ‖((H.toFun 1 ((spec.childEmb q c).toFun p)).1 : Euc 2)‖ ≤ ρ) := by
    intro q hq
    have hq_len : q.length = m + j := spec.paths_length hq
    have hint_q : HasInterlacing (E q).toFun A B (scheduleIter spec.sched m j k₀) :=
      st.hinter q hq
    have hrot_step : ∀ (e₀ : SolidTorus → SolidTorus), Continuous e₀ →
        HasInterlacing e₀ A B (scheduleIter spec.sched m j k₀) →
        ∃ Hrot : BoundaryFixingIsotopy,
          (∀ p : SolidTorus, (Hrot.toFun 1 p).1 = p.1) ∧
          ∀ c (hc : c < spec.childCount q),
            HasInterlacing (e₀ ∘ Hrot.toFun 1 ∘ (spec.childEmb q c).toFun) A B
              (scheduleIter spec.sched m (j + 1) k₀) := by
      intro e₀ he₀ hint₀
      change ∃ Hrot : BoundaryFixingIsotopy, (∀ p, (Hrot.toFun 1 p).1 = p.1) ∧
        ∀ c (hc : c < spec.childCount q),
          HasInterlacing (e₀ ∘ Hrot.toFun 1 ∘ (spec.childEmb q c).toFun) A B
            (layerStep (spec.sched (m + j)) (scheduleIter spec.sched m j k₀))
      cases hsc : spec.sched (m + j) with
      | bing =>
        obtain ⟨Hrot, hfst, hL, hR⟩ := bing_rotation_trick he₀ hA hB hint₀
        refine ⟨Hrot, hfst, fun c hc => ?_⟩
        change HasInterlacing (e₀ ∘ Hrot.toFun 1 ∘ (spec.childEmb q c).toFun) A B
          (bingStep (scheduleIter spec.sched m j k₀))
        unfold childEmb
        unfold childCount at hc
        rw [hq_len, hsc] at hc ⊢
        dsimp only at hc ⊢
        split_ifs with hL' hR'
        · have hcomp : e₀ ∘ Hrot.toFun 1 ∘
              (bingL.comp (parallelCopy (spec.bingLeftMul q) (spec.bingLeftMul_pos q) ⟨c, hL'⟩)
                (parallelCopy_range_subset_int _ _)).toFun =
              (e₀ ∘ Hrot.toFun 1 ∘ bingL.toFun) ∘
                (parallelCopy (spec.bingLeftMul q) (spec.bingLeftMul_pos q) ⟨c, hL'⟩).toFun := rfl
          rw [hcomp]
          exact hL.of_comp_snd_eq (parallelCopy_snd _ _)
        · have hcomp : e₀ ∘ Hrot.toFun 1 ∘
              (bingR.comp (parallelCopy (spec.bingRightMul q) (spec.bingRightMul_pos q)
                ⟨c - spec.bingLeftMul q, hR'⟩) (parallelCopy_range_subset_int _ _)).toFun =
              (e₀ ∘ Hrot.toFun 1 ∘ bingR.toFun) ∘
                (parallelCopy (spec.bingRightMul q) (spec.bingRightMul_pos q)
                  ⟨c - spec.bingLeftMul q, hR'⟩).toFun := rfl
          rw [hcomp]
          exact hR.of_comp_snd_eq (parallelCopy_snd _ _)
        · omega
      | whitehead =>
        obtain ⟨Hrot, hfst, hW⟩ := whitehead_interlacing_bound he₀ hA hB hint₀
        refine ⟨Hrot, hfst, fun c hc => ?_⟩
        change HasInterlacing (e₀ ∘ Hrot.toFun 1 ∘ (spec.childEmb q c).toFun) A B
          (whiteheadStep (scheduleIter spec.sched m j k₀))
        unfold childEmb
        unfold childCount at hc
        rw [hq_len, hsc] at hc ⊢
        dsimp only at hc ⊢
        rw [dite_eq_left hc]
        have hcomp : e₀ ∘ Hrot.toFun 1 ∘
            (whiteheadEmb.comp (parallelCopy (spec.whiteheadMul q) (spec.whiteheadMul_pos q) ⟨c, hc⟩)
              (parallelCopy_range_subset_int _ _)).toFun =
            (e₀ ∘ Hrot.toFun 1 ∘ whiteheadEmb.toFun) ∘
              (parallelCopy (spec.whiteheadMul q) (spec.whiteheadMul_pos q) ⟨c, hc⟩).toFun := rfl
        rw [hcomp]
        exact hW.of_comp_snd_eq (parallelCopy_snd _ _)
    by_cases hj0 : j = 0
    · let sq : BoundaryFixingIsotopy := radialSqueeze ρ hρ0 hρ1
      have hint_sq : HasInterlacing ((E q).toFun ∘ sq.toFun 1) A B
          (scheduleIter spec.sched m j k₀) :=
        hint_q.of_comp_snd_eq (radialSqueeze_snd ρ hρ0 hρ1 1)
      obtain ⟨Hrot, hfst, hinter_rot⟩ := hrot_step ((E q).toFun ∘ sq.toFun 1)
        ((E q).continuous_toFun.comp (sq.toFun 1).continuous) hint_sq
      refine ⟨Hrot.trans sq, ?_, ?_⟩
      · intro c hc
        exact hinter_rot c hc
      · intro _ c hc p
        have hnorm : ‖((Hrot.toFun 1 ((spec.childEmb q c).toFun p)).1 : Euc 2)‖ ≤ 1 / 2 := by
          rw [hfst]; exact spec.childEmb_norm_le_half q c hc p
        exact radialSqueeze_at_one_norm_le ρ hρ0 hρ1 hnorm
    · obtain ⟨Hrot, -, hinter_rot⟩ := hrot_step (E q).toFun (E q).continuous_toFun hint_q
      exact ⟨Hrot, hinter_rot, fun h => (hj0 h).elim⟩
  let H : List ℕ → BoundaryFixingIsotopy := fun q =>
    if hq : q ∈ spec.paths (m + j) then Classical.choose (hbuild_H q hq)
    else BoundaryFixingIsotopy.refl
  have hH_inter : ∀ q (hq : q ∈ spec.paths (m + j)), ∀ c (hc : c < spec.childCount q),
      HasInterlacing ((E q).toFun ∘ (H q).toFun 1 ∘ (spec.childEmb q c).toFun) A B
        (scheduleIter spec.sched m (j + 1) k₀) := by
    intro q hq c hc
    simpa [H, hq] using (Classical.choose_spec (hbuild_H q hq)).1 c hc
  have hH_rad0 : j = 0 → ∀ q (hq : q ∈ spec.paths (m + j)), ∀ c (hc : c < spec.childCount q),
      ∀ p : SolidTorus, ‖(((H q).toFun 1 ((spec.childEmb q c).toFun p)).1 : Euc 2)‖ ≤ ρ := by
    intro hj0 q hq c hc p
    simpa [H, hq] using (Classical.choose_spec (hbuild_H q hq)).2 hj0 c hc p
  obtain ⟨h_step, hisot_step, hact_step⟩ := SolidTorusEmb.exists_composeDisjointIsotopies
    (spec.paths (m + j)) (spec.paths_nodup (m + j)) E hE_disj H
  let hs' : Fin (j + 1) → SolidTorus ≃ₜ SolidTorus := fun i =>
    if hi : i.val < j then st.hs ⟨i.val, hi⟩ else h_step
  have hpre_eq : ∀ (r : ℕ) (hr : r ≤ j),
      partialComp hs' r (Nat.le_succ_of_le hr) = partialComp st.hs r hr := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      have hlt : r < j := hr
      simp only [partialComp]
      rw [ih (Nat.le_of_succ_le hr)]
      simp [hs', hlt]
  have hcomp_end : partialComp hs' (j + 1) le_rfl = G.trans h_step := by
    change (partialComp hs' j (Nat.le_succ j)).trans (hs' ⟨j, Nat.lt_succ_self j⟩) = G.trans h_step
    rw [hpre_eq j le_rfl]
    simp [hs', G]
  have hisot_new : ∀ i : Fin (j + 1),
      IsotopicToIdPreserving
        ((spec.definingSequence.stage (m + i.val)).image
          (fun T => partialComp hs' i.val (Nat.le_of_lt i.isLt) '' T))
        (hs' i) := by
    intro i
    by_cases hi : i.val < j
    · rw [hpre_eq i.val (Nat.le_of_lt hi)]
      simpa [hs', hi] using st.hisot ⟨i.val, hi⟩
    · have hi_eq : i = ⟨j, Nat.lt_succ_self j⟩ := Fin.ext (by dsimp only; omega)
      subst hi_eq
      have hhs_i : hs' ⟨j, Nat.lt_succ_self j⟩ = h_step := by simp [hs']
      rw [hhs_i, hpre_eq j le_rfl]
      have hcoll : ((spec.definingSequence.stage (m + j)).image (fun T => G '' T)) =
          (spec.paths (m + j)).toFinset.image (fun q => Set.range (E q).toFun) := by
        change ((spec.paths (m + j)).toFinset.image (fun q => Set.range (spec.emb q).toFun)).image
            (fun T => G '' T) = _
        rw [Finset.image_image]
        refine Finset.image_congr fun q _ => ?_
        change G '' Set.range (spec.emb q).toFun = Set.range (G ∘ (spec.emb q).toFun)
        rw [Set.range_comp]
      change IsotopicToIdPreserving ((spec.definingSequence.stage (m + j)).image (fun T => G '' T)) h_step
      rw [hcoll]
      exact hisot_step
  have hact_child : ∀ q (hq : q ∈ spec.paths (m + j)), ∀ c (hc : c < spec.childCount q),
      (partialComp hs' (j + 1) le_rfl ∘ (spec.emb (c :: q)).toFun) =
        (E q).toFun ∘ (H q).toFun 1 ∘ (spec.childEmb q c).toFun := by
    intro q hq c hc
    funext p
    rw [hcomp_end]
    change h_step (G ((spec.emb (c :: q)).toFun p)) = _
    rw [spec.emb_cons_toFun hc]
    exact hact_step q hq ((spec.childEmb q c).toFun p)
  refine ⟨⟨hs', hisot_new, ?_, ?_⟩, trivial⟩
  · intro q' hq'
    rcases (spec.mem_paths_succ_iff (m + j) q').mp hq' with ⟨q, hq, c, hc, rfl⟩
    rw [hact_child q hq c hc]
    exact hH_inter q hq c hc
  · intro _ q' hq'
    rcases (spec.mem_paths_succ_iff (m + j) q').mp hq' with ⟨q, hq, c, hc, rfl⟩
    rw [hact_child q hq c hc]
    by_cases hj0 : j = 0
    · subst hj0
      rintro _ ⟨p, rfl⟩
      have hGid : G = Homeomorph.refl SolidTorus := rfl
      change G ((spec.emb q).toFun ((H q).toFun 1 ((spec.childEmb q c).toFun p))) ∈
        (spec.emb q).toFun '' {x : SolidTorus | ‖(x.1 : Euc 2)‖ ≤ ρ}
      rw [hGid]
      exact ⟨(H q).toFun 1 ((spec.childEmb q c).toFun p), hH_rad0 rfl q hq c hc p, rfl⟩
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hsub := st.hrad hj1 q hq
      have hdrop : (c :: q).drop (j + 1) = q.drop j := rfl
      rw [hdrop]
      rintro _ ⟨p, rfl⟩
      exact hsub ⟨(H q).toFun 1 ((spec.childEmb q c).toFun p), rfl⟩

/-- **BKKPR Theorem 8.4 (Staged Isotopic Shrinking)**:
If the layer schedule `spec.sched` drives every interlacing number `k` to `0` from every starting
stage `m`, then `spec.definingSequence` satisfies `StageIsotopicallyShrinkable`. -/
theorem ramifiedBW_stageIsotopicallyShrinkable (spec : RamifiedBWSpec)
    (hzero : ∀ m k : ℕ, ∃ p : ℕ, scheduleIter spec.sched m p k = 0) :
    spec.definingSequence.StageIsotopicallyShrinkable := by
  intro m ε hε
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := exists_uniform_modulus_list (spec.paths m) spec.emb (half_pos hε)
  let ρ : ℝ := min (1 / 4) (δ / 3)
  have hρ0 : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ1 : ρ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h2ρ_lt : 2 * ρ < δ := by
    have : ρ ≤ δ / 3 := min_le_right _ _
    linarith
  let k₀' : ℕ := Nat.floor (2 * Real.pi / δ)
  let k₀ : ℕ := k₀' + 1
  have hk₀_pos : 0 < k₀ := Nat.succ_pos k₀'
  have h2pi_lt : 2 * Real.pi / (k₀ : ℝ) < δ := by
    have hlt : 2 * Real.pi / δ < (k₀ : ℝ) := by
      simpa [k₀, k₀', Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (2 * Real.pi / δ)
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hk₀_pos)]
    have h1 := (div_lt_iff₀ hδ_pos).mp hlt
    linarith
  obtain ⟨p, hp0⟩ := hzero m k₀
  have hp_ge : 1 ≤ p := by
    by_contra hnot
    have hpz : p = 0 := by omega
    subst hpz
    simp [scheduleIter, k₀] at hp0
  let A : Set SolidTorus := ⋃ anc ∈ spec.paths m, stdDiscA (spec.emb anc) k₀
  let B : Set SolidTorus := ⋃ anc ∈ spec.paths m, stdDiscB (spec.emb anc) k₀
  have hA_closed : IsClosed A :=
    (spec.paths m).finite_toSet.isClosed_biUnion fun anc _ => isClosed_stdDiscSet (spec.emb anc) k₀ 0
  have hB_closed : IsClosed B :=
    (spec.paths m).finite_toSet.isClosed_biUnion fun anc _ =>
      isClosed_stdDiscSet (spec.emb anc) k₀ (1 / (2 * (k₀ : ℝ)))
  have hinit_inter : ∀ anc ∈ spec.paths m, HasInterlacing (spec.emb anc).toFun A B k₀ := by
    intro anc hanc
    obtain ⟨A', B', τ, hAB, hmono, hlast, havoid⟩ := hasInterlacing_standard (spec.emb anc) k₀'
    have hliftA : ∀ z s, (spec.emb anc).toFun (z, circleOfPhase s) ∉ stdDiscA (spec.emb anc) k₀ →
        (spec.emb anc).toFun (z, circleOfPhase s) ∉ A := by
      intro z s hloc hmemA
      rcases Set.mem_iUnion₂.mp hmemA with ⟨anc', hanc', hmem'⟩
      by_cases heq : anc' = anc
      · exact hloc (heq ▸ hmem')
      · exact Set.disjoint_left.mp (spec.disjoint_range_emb hanc hanc' (Ne.symm heq))
          ⟨(z, circleOfPhase s), rfl⟩ (stdDiscSet_subset_range _ _ _ hmem')
    have hliftB : ∀ z s, (spec.emb anc).toFun (z, circleOfPhase s) ∉ stdDiscB (spec.emb anc) k₀ →
        (spec.emb anc).toFun (z, circleOfPhase s) ∉ B := by
      intro z s hloc hmemB
      rcases Set.mem_iUnion₂.mp hmemB with ⟨anc', hanc', hmem'⟩
      by_cases heq : anc' = anc
      · exact hloc (heq ▸ hmem')
      · exact Set.disjoint_left.mp (spec.disjoint_range_emb hanc hanc' (Ne.symm heq))
          ⟨(z, circleOfPhase s), rfl⟩ (stdDiscSet_subset_range _ _ _ hmem')
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨A, B, τ, Or.inl ⟨rfl, rfl⟩, hmono, hlast, fun j s hs z => ?_⟩
      have hloc := havoid j s hs z
      split_ifs with hev
      · rw [ite_eq_left hev] at hloc; exact hliftB z s hloc
      · rw [ite_eq_right hev] at hloc; exact hliftA z s hloc
    · refine ⟨B, A, τ, Or.inr ⟨rfl, rfl⟩, hmono, hlast, fun j s hs z => ?_⟩
      have hloc := havoid j s hs z
      split_ifs with hev
      · rw [ite_eq_left hev] at hloc; exact hliftA z s hloc
      · rw [ite_eq_right hev] at hloc; exact hliftB z s hloc
  let st0 : ShrinkPrefix spec m ρ k₀ A B 0 :=
    ⟨Fin.elim0, fun i => Fin.elim0 i,
      fun q hq => by simpa [partialComp, scheduleIter] using hinit_inter q hq,
      fun h => by omega⟩
  have hex_prefix : ∀ j : ℕ, ∃ _ : ShrinkPrefix spec m ρ k₀ A B j, True := by
    intro j
    induction j with
    | zero => exact ⟨st0, trivial⟩
    | succ j ih =>
      rcases ih with ⟨st, -⟩
      exact shrinkPrefix_step spec m hρ0 hρ1 k₀ hA_closed hB_closed j st
  obtain ⟨st, -⟩ := hex_prefix p
  refine ⟨p, st.hs, st.hisot, ?_⟩
  intro T hT
  rcases Finset.mem_image.mp hT with ⟨q, hq_fin, rfl⟩
  have hq : q ∈ spec.paths (m + p) := List.mem_toFinset.mp hq_fin
  let G : SolidTorus ≃ₜ SolidTorus := partialComp st.hs p le_rfl
  let anc : List ℕ := q.drop p
  have hanc : anc ∈ spec.paths m := spec.drop_mem_paths hq
  have hrad_q : Set.range (G ∘ (spec.emb q).toFun) ⊆
      (spec.emb anc).toFun '' {x : SolidTorus | ‖(x.1 : Euc 2)‖ ≤ ρ} :=
    st.hrad hp_ge q hq
  have hsub_range : Set.range (G ∘ (spec.emb q).toFun) ⊆ Set.range (spec.emb anc).toFun :=
    hrad_q.trans (Set.image_subset_range _ _)
  have hint0 : Disjoint (Set.range (G ∘ (spec.emb q).toFun)) A ∨
      Disjoint (Set.range (G ∘ (spec.emb q).toFun)) B := by
    have h := st.hinter q hq
    rwa [hp0] at h
  have hdisj_anc :
      Disjoint (Set.range (G ∘ (spec.emb q).toFun)) (stdDiscA (spec.emb anc) k₀) ∨
      Disjoint (Set.range (G ∘ (spec.emb q).toFun)) (stdDiscB (spec.emb anc) k₀) :=
    hint0.imp
      (Disjoint.mono_right (Set.subset_biUnion_of_mem (u := fun a => stdDiscA (spec.emb a) k₀) hanc))
      (Disjoint.mono_right (Set.subset_biUnion_of_mem (u := fun a => stdDiscB (spec.emb a) k₀) hanc))
  -- Pull back `G ∘ spec.emb q` into `SolidTorus` via `(spec.emb anc).toHomeoRange.symm`.
  let pull : SolidTorus → SolidTorus := fun r =>
    (spec.emb anc).toHomeoRange.symm ⟨G ((spec.emb q).toFun r), hsub_range ⟨r, rfl⟩⟩
  have hpull_cont : Continuous pull :=
    (spec.emb anc).toHomeoRange.symm.continuous.comp
      ((G.continuous.comp (spec.emb q).continuous_toFun).codRestrict fun r => hsub_range ⟨r, rfl⟩)
  have hpull_apply : ∀ r : SolidTorus, (spec.emb anc).toFun (pull r) = G ((spec.emb q).toFun r) := by
    intro r
    exact congrArg Subtype.val ((spec.emb anc).toHomeoRange.apply_symm_apply
      ⟨G ((spec.emb q).toFun r), hsub_range ⟨r, rfl⟩⟩)
  have hpull_norm : ∀ r : SolidTorus, ‖((pull r).1 : Euc 2)‖ ≤ ρ := by
    intro r
    obtain ⟨x, hxρ, hxEq⟩ := hrad_q ⟨r, rfl⟩
    have hEq : x = pull r := (spec.emb anc).injective (hxEq.trans (hpull_apply r).symm)
    rwa [← hEq]
  let W : Set (UnitSphere 2) := Set.range (fun r => (pull r).2)
  have hW_preconn : IsPreconnected W :=
    (isConnected_range (continuous_snd.comp hpull_cont)).isPreconnected
  have hW_dist : ∀ r₁ r₂ : SolidTorus, dist (pull r₁).2 (pull r₂).2 ≤ 2 * Real.pi / (k₀ : ℝ) := by
    have hfrom_disj : ∀ offset : ℝ,
        Disjoint (Set.range (G ∘ (spec.emb q).toFun)) (stdDiscSet (spec.emb anc) k₀ offset) →
        ∀ r₁ r₂ : SolidTorus, dist (pull r₁).2 (pull r₂).2 ≤ 2 * Real.pi / (k₀ : ℝ) := by
      intro offset hdisj r₁ r₂
      refine circleArc_of_avoid_equispaced hk₀_pos offset hW_preconn ?_
        (pull r₁).2 ⟨r₁, rfl⟩ (pull r₂).2 ⟨r₂, rfl⟩
      rintro j ⟨r, hr⟩
      have hmem : G ((spec.emb q).toFun r) ∈ stdDiscSet (spec.emb anc) k₀ offset := by
        rw [← hpull_apply r]
        exact Set.mem_iUnion.mpr ⟨j, ⟨pull r, hr, rfl⟩⟩
      exact Set.disjoint_left.mp hdisj ⟨r, rfl⟩ hmem
    rcases hdisj_anc with hA' | hB'
    · exact hfrom_disj 0 hA'
    · exact hfrom_disj (1 / (2 * (k₀ : ℝ))) hB'
  have hdiam_le : Metric.diam (G '' Set.range (spec.emb q).toFun) ≤ ε / 2 := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨_, ⟨r₁, rfl⟩, rfl⟩ _ ⟨_, ⟨r₂, rfl⟩, rfl⟩
    rw [← hpull_apply r₁, ← hpull_apply r₂]
    have hd1 : dist (pull r₁).1 (pull r₂).1 < δ := by
      have htri : dist (pull r₁).1 (pull r₂).1 ≤ 2 * ρ := by
        change ‖((pull r₁).1 : Euc 2) - ((pull r₂).1 : Euc 2)‖ ≤ 2 * ρ
        calc ‖((pull r₁).1 : Euc 2) - ((pull r₂).1 : Euc 2)‖
            ≤ ‖((pull r₁).1 : Euc 2)‖ + ‖((pull r₂).1 : Euc 2)‖ := norm_sub_le _ _
          _ ≤ ρ + ρ := add_le_add (hpull_norm r₁) (hpull_norm r₂)
          _ = 2 * ρ := by ring
      exact lt_of_le_of_lt htri h2ρ_lt
    have hd2 : dist (pull r₁).2 (pull r₂).2 < δ := lt_of_le_of_lt (hW_dist r₁ r₂) h2pi_lt
    have hdist_lt : dist (pull r₁) (pull r₂) < δ := by
      rw [Prod.dist_eq]
      exact max_lt hd1 hd2
    exact le_of_lt (hδ_uc anc hanc (pull r₁) (pull r₂) hdist_lt)
  exact lt_of_le_of_lt hdiam_le (half_lt_self hε)

/-- **BKKPR Theorem 8.4 (Sufficiency, rel `(DS.stageUnion 1)ᶜ`)**:
If `spec.sched` drives every interlacing number `k` to `0` from every stage `m`, then for any
compatible metric on the quotient `SolidTorus / D`, the quotient map `D.proj` is approximable by
homeomorphisms rel `(DS.stageUnion 1)ᶜ`. -/
theorem ramifiedBW_shrinks_of_hits_zero (spec : RamifiedBWSpec)
    (hzero : ∀ m k : ℕ, ∃ p : ℕ, scheduleIter spec.sched m p k = 0)
    (mQ : MetricSpace spec.definingSequence.decomp.QuotSpace)
    (hmQ : mQ.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace spec.definingSequence.decomp.QuotSpace)) :
    @ApproximableByHomeomorphsRel SolidTorus spec.definingSequence.decomp.QuotSpace _
      (mQ.replaceTopology hmQ.symm)
      ⟨spec.definingSequence.decomp.proj, spec.definingSequence.decomp.proj_continuous⟩
      (spec.definingSequence.stageUnion 1)ᶜ :=
  spec.definingSequence.definingSequence_shrinks_of_stage_shrink
    (spec.ramifiedBW_stageIsotopicallyShrinkable hzero).stage_shrink 1 mQ hmQ

/-- **BKKPR Theorem 8.4 (Sufficiency, rel `∂(D² × S¹)`)**:
Under the same hypothesis, `D.proj` is approximable by homeomorphisms rel `solidTorusBoundary`. -/
theorem ramifiedBW_shrinks_rel_boundary_of_hits_zero (spec : RamifiedBWSpec)
    (hzero : ∀ m k : ℕ, ∃ p : ℕ, scheduleIter spec.sched m p k = 0)
    (mQ : MetricSpace spec.definingSequence.decomp.QuotSpace)
    (hmQ : mQ.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace spec.definingSequence.decomp.QuotSpace)) :
    @ApproximableByHomeomorphsRel SolidTorus spec.definingSequence.decomp.QuotSpace _
      (mQ.replaceTopology hmQ.symm)
      ⟨spec.definingSequence.decomp.proj, spec.definingSequence.decomp.proj_continuous⟩
      solidTorusBoundary := by
  intro ε hε
  obtain ⟨h, hfix, hdist⟩ := spec.ramifiedBW_shrinks_of_hits_zero hzero mQ hmQ ε hε
  exact ⟨h, fun x hx => hfix x (spec.boundary_subset_compl_stageUnion_one hx), hdist⟩

/-- **BKKPR Theorem 8.1 / Theorem 26.1 (Sufficiency)**:
For any ramified mixed Bing–Whitehead decomposition of `D² × S¹` following the block schedule
`B^{b_0} W B^{b_1} W B^{b_2} W ⋯` (`spec.sched = bwSchedule b`), if `∑ b_i / 2^i = ∞`
(i.e. `¬ Summable (fun i => (b i : ℝ) / 2 ^ i)`), then the decomposition shrinks: for every
compatible metric on `D² × S¹ / D`, the quotient map `D.proj` is approximable by homeomorphisms
rel `(DS.stageUnion 1)ᶜ` and in particular rel `solidTorusBoundary`. -/
theorem mixedRamifiedBW_shrinks_of_not_summable (spec : RamifiedBWSpec) {b : ℕ → ℕ}
    (hsched : spec.sched = bwSchedule b)
    (hdiv : ¬ Summable (fun i : ℕ => (b i : ℝ) / (2 : ℝ) ^ i))
    (mQ : MetricSpace spec.definingSequence.decomp.QuotSpace)
    (hmQ : mQ.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace spec.definingSequence.decomp.QuotSpace)) :
    @ApproximableByHomeomorphsRel SolidTorus spec.definingSequence.decomp.QuotSpace _
      (mQ.replaceTopology hmQ.symm)
      ⟨spec.definingSequence.decomp.proj, spec.definingSequence.decomp.proj_continuous⟩
      solidTorusBoundary :=
  spec.ramifiedBW_shrinks_rel_boundary_of_hits_zero
    (fun m k => hsched ▸ bwSchedule_hits_zero_of_not_summable hdiv m k) mQ hmQ

/-- **BKKPR Scholium 8.13 / Scholium 26.2**:
Under the divergence hypothesis `¬ Summable (fun i => (b i : ℝ) / 2 ^ i)` for a ramified mixed
Bing–Whitehead defining sequence `spec` with `spec.sched = bwSchedule b`, there exist:
- a sequence of ambient homeomorphisms `h : ℕ → SolidTorus ≃ₜ SolidTorus`, where each `h n` is
  isotopic to the identity inside the repositioned `(n + 1)`-st stage solid tori;
- a surjective continuous map `G_∞ : C(SolidTorus, SolidTorus)` which is the uniform limit of
  `seqComp h n` in `C(SolidTorus, SolidTorus)` and fixes `solidTorusBoundary` (in fact all of
  `(DS.stageUnion 1)ᶜ`) pointwise;
- a homeomorphism `e : DS.decomp.QuotSpace ≃ₜ SolidTorus` with `e ∘ DS.decomp.proj = G_∞`;
such that the point-preimages of `G_∞` coincide **exactly** with the decomposition elements of
`DS.decomp`, and every decomposition element `Δ ∈ DS.decomp.elements` is mapped by `G_∞` to a
single point. -/
theorem mixedRamifiedBW_scholium_8_13 (spec : RamifiedBWSpec) {b : ℕ → ℕ}
    (hsched : spec.sched = bwSchedule b)
    (hdiv : ¬ Summable (fun i : ℕ => (b i : ℝ) / (2 : ℝ) ^ i)) :
    ∃ (h : ℕ → SolidTorus ≃ₜ SolidTorus) (G_inf : C(SolidTorus, SolidTorus))
      (e : spec.definingSequence.decomp.QuotSpace ≃ₜ SolidTorus),
      (∀ n : ℕ,
        IsotopicToIdPreserving
          ((spec.definingSequence.stage (1 + n)).image (fun T => seqComp h n '' T)) (h n)) ∧
      Filter.Tendsto (fun n : ℕ => (⟨seqComp h n, (seqComp h n).continuous⟩ : C(SolidTorus, SolidTorus)))
        Filter.atTop (nhds G_inf) ∧
      Function.Surjective G_inf ∧
      (∀ x ∈ (spec.definingSequence.stageUnion 1)ᶜ, G_inf x = x) ∧
      (∀ x ∈ solidTorusBoundary, G_inf x = x) ∧
      (∀ x y : SolidTorus, G_inf x = G_inf y ↔ spec.definingSequence.decomp.rel x y) ∧
      (∀ x : SolidTorus, e (spec.definingSequence.decomp.proj x) = G_inf x) ∧
      (∀ Δ ∈ spec.definingSequence.decomp.elements, ∃ y : SolidTorus, G_inf '' Δ = {y}) := by
  have hS : spec.definingSequence.StageIsotopicallyShrinkable :=
    spec.ramifiedBW_stageIsotopicallyShrinkable
      (fun m k => hsched ▸ bwSchedule_hits_zero_of_not_summable hdiv m k)
  obtain ⟨h, G_inf, e, hisot, htend, hsurj, hfix1, hfib, hfac⟩ :=
    spec.definingSequence.definingSequence_scholium_limit hS 1
  refine ⟨h, G_inf, e, hisot, htend, hsurj, hfix1,
    fun x hx => hfix1 x (spec.boundary_subset_compl_stageUnion_one hx), hfib, hfac, ?_⟩
  rintro Δ ⟨c, rfl⟩
  obtain ⟨x₀, hx₀⟩ := c.inter_nonempty
  refine ⟨G_inf x₀, ?_⟩
  ext y
  simp only [Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hxΔ, rfl⟩
    exact (hfib x x₀).mpr (Or.inr ⟨c.inter, ⟨c, rfl⟩, hxΔ, hx₀⟩)
  · rintro rfl
    exact ⟨x₀, hx₀, rfl⟩

/-- **BKKPR Theorem 5.4 (Pure Ramified Bing Decomposition Shrinks)**:
Every pure (possibly ramified) Bing decomposition of `D² × S¹` (`spec.sched = fun _ => .bing`)
shrinks rel `solidTorusBoundary`. -/
theorem pureBing_shrinks (spec : RamifiedBWSpec)
    (hsched : spec.sched = fun _ => LayerKind.bing)
    (mQ : MetricSpace spec.definingSequence.decomp.QuotSpace)
    (hmQ : mQ.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace spec.definingSequence.decomp.QuotSpace)) :
    @ApproximableByHomeomorphsRel SolidTorus spec.definingSequence.decomp.QuotSpace _
      (mQ.replaceTopology hmQ.symm)
      ⟨spec.definingSequence.decomp.proj, spec.definingSequence.decomp.proj_continuous⟩
      solidTorusBoundary :=
  spec.ramifiedBW_shrinks_rel_boundary_of_hits_zero
    (fun m k => ⟨k, hsched ▸ pureBing_hits_zero m k⟩) mQ hmQ

end RamifiedBWSpec

end Poincare4DModern.Decomposition


