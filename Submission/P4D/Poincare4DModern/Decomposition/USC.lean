import Submission.P4D.Port436
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UniformSpace.Compact

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.dupNamespace false

noncomputable section

namespace Poincare4DModern.Decomposition

/-!
# Upper Semicontinuous Decompositions and Null Collections

This module formalizes Chapter 4 (decomposition spaces and upper semicontinuous decompositions:
BKKPR Propositions 4.10 and 4.12, Corollary 4.13) and Lemma 9.3 (null compact decompositions are
upper semicontinuous) from Behrens–Kalmár–Kim–Powell–Ray (2021), *The Disc Embedding Theorem*.
-/

/-- A decomposition of a space `X`, specified by a pairwise disjoint collection of subsets; points
outside `⋃₀ elements` are implicitly treated as singleton decomposition elements. -/
structure Decomposition (X : Type*) where
  elements : Set (Set X)
  pairwiseDisjoint : elements.PairwiseDisjoint id

namespace Decomposition

section Basic

variable {X : Type*}

/-- The equivalence relation induced by a decomposition `D`: two points are related iff they are
equal or lie in a common decomposition element. -/
def rel (D : Decomposition X) (x y : X) : Prop :=
  x = y ∨ ∃ Δ ∈ D.elements, x ∈ Δ ∧ y ∈ Δ

lemma rel_refl (D : Decomposition X) (x : X) : D.rel x x :=
  Or.inl rfl

lemma rel_symm (D : Decomposition X) {x y : X} (h : D.rel x y) : D.rel y x := by
  rcases h with rfl | ⟨Δ, hΔ, hx, hy⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨Δ, hΔ, hy, hx⟩

lemma rel_trans (D : Decomposition X) {x y z : X} (hxy : D.rel x y) (hyz : D.rel y z) :
    D.rel x z := by
  rcases hxy with rfl | ⟨Δ₁, hΔ₁, hx₁, hy₁⟩
  · exact hyz
  · rcases hyz with rfl | ⟨Δ₂, hΔ₂, hy₂, hz₂⟩
    · exact Or.inr ⟨Δ₁, hΔ₁, hx₁, hy₁⟩
    · have hEq : Δ₁ = Δ₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (D.pairwiseDisjoint hΔ₁ hΔ₂ hne) hy₁ hy₂
      subst hEq
      exact Or.inr ⟨Δ₁, hΔ₁, hx₁, hz₂⟩

/-- The `Setoid` associated with a decomposition `D`. -/
def setoid (D : Decomposition X) : Setoid X where
  r := D.rel
  iseqv := ⟨D.rel_refl, fun h => D.rel_symm h, fun h₁ h₂ => D.rel_trans h₁ h₂⟩

/-- The decomposition quotient space `X / D`. -/
abbrev QuotSpace (D : Decomposition X) := Quotient D.setoid

/-- The canonical quotient projection `X → X / D`. -/
def proj (D : Decomposition X) : X → D.QuotSpace := Quotient.mk D.setoid

lemma proj_eq_iff (D : Decomposition X) {x y : X} : D.proj x = D.proj y ↔ D.rel x y :=
  Quotient.eq (r := D.setoid)

theorem proj_surjective (D : Decomposition X) : Function.Surjective D.proj :=
  Quotient.mk_surjective

theorem proj_continuous [TopologicalSpace X] (D : Decomposition X) : Continuous D.proj :=
  continuous_quotient_mk'

theorem proj_isQuotientMap [TopologicalSpace X] (D : Decomposition X) :
    Topology.IsQuotientMap D.proj :=
  isQuotientMap_quotient_mk'

lemma isOpen_iff_preimage [TopologicalSpace X] (D : Decomposition X) (W : Set D.QuotSpace) :
    IsOpen W ↔ IsOpen (D.proj ⁻¹' W) :=
  isOpen_coinduced

lemma isClosed_iff_preimage [TopologicalSpace X] (D : Decomposition X) (C : Set D.QuotSpace) :
    IsClosed C ↔ IsClosed (D.proj ⁻¹' C) :=
  isClosed_coinduced

lemma preimage_proj_singleton_of_mem (D : Decomposition X) {Δ : Set X} {x : X}
    (hΔ : Δ ∈ D.elements) (hx : x ∈ Δ) :
    D.proj ⁻¹' {D.proj x} = Δ := by
  ext y
  simp only [Set.mem_preimage, Set.mem_singleton_iff, D.proj_eq_iff, rel]
  constructor
  · rintro (rfl | ⟨Δ', hΔ', hy', hx'⟩)
    · exact hx
    · have hEq : Δ' = Δ := by
        by_contra hne
        exact Set.disjoint_left.mp (D.pairwiseDisjoint hΔ' hΔ hne) hx' hx
      subst hEq
      exact hy'
  · intro hy
    exact Or.inr ⟨Δ, hΔ, hy, hx⟩

lemma preimage_proj_singleton_of_not_mem (D : Decomposition X) {x : X}
    (hx : ∀ Δ ∈ D.elements, x ∉ Δ) :
    D.proj ⁻¹' {D.proj x} = {x} := by
  ext y
  simp only [Set.mem_preimage, Set.mem_singleton_iff, D.proj_eq_iff, rel]
  constructor
  · rintro (rfl | ⟨Δ, hΔ, -, hxΔ⟩)
    · rfl
    · exact (hx Δ hΔ hxΔ).elim
  · rintro rfl
    exact Or.inl rfl

lemma preimage_proj_singleton_eq_or_singleton (D : Decomposition X) (q : D.QuotSpace) :
    (∃ Δ ∈ D.elements, D.proj ⁻¹' {q} = Δ) ∨ ∃ x : X, D.proj ⁻¹' {q} = {x} := by
  obtain ⟨x, rfl⟩ := D.proj_surjective q
  by_cases h : ∃ Δ ∈ D.elements, x ∈ Δ
  · rcases h with ⟨Δ, hΔ, hxΔ⟩
    exact Or.inl ⟨Δ, hΔ, D.preimage_proj_singleton_of_mem hΔ hxΔ⟩
  · push Not at h
    exact Or.inr ⟨x, D.preimage_proj_singleton_of_not_mem h⟩

/-- The `D`-saturation of a subset `S ⊆ X`: the union of all decomposition elements meeting `S`. -/
def saturation (D : Decomposition X) (S : Set X) : Set X :=
  D.proj ⁻¹' (D.proj '' S)

/-- The `D`-saturated interior of `S ⊆ X`: the union of all decomposition elements contained in
`S`. -/
def saturatedInterior (D : Decomposition X) (S : Set X) : Set X :=
  S \ D.saturation Sᶜ

lemma subset_saturation (D : Decomposition X) (S : Set X) : S ⊆ D.saturation S :=
  Set.subset_preimage_image D.proj S

lemma saturatedInterior_eq_compl_saturation_compl (D : Decomposition X) (S : Set X) :
    D.saturatedInterior S = (D.saturation Sᶜ)ᶜ := by
  ext x
  simp only [saturatedInterior, Set.mem_sdiff, Set.mem_compl_iff, and_iff_right_iff_imp]
  intro hnot
  by_contra hx
  exact hnot (D.subset_saturation Sᶜ hx)

lemma saturatedInterior_eq_preimage (D : Decomposition X) (S : Set X) :
    D.saturatedInterior S = D.proj ⁻¹' (D.proj '' Sᶜ)ᶜ := by
  rw [D.saturatedInterior_eq_compl_saturation_compl, saturation, Set.preimage_compl]

lemma saturatedInterior_subset (D : Decomposition X) (S : Set X) :
    D.saturatedInterior S ⊆ S :=
  Set.sdiff_subset

lemma mem_saturatedInterior_iff (D : Decomposition X) {S : Set X} {x : X} :
    x ∈ D.saturatedInterior S ↔ D.proj ⁻¹' {D.proj x} ⊆ S := by
  rw [D.saturatedInterior_eq_compl_saturation_compl]
  simp only [Set.mem_compl_iff, saturation, Set.mem_preimage, Set.mem_image, not_exists, not_and]
  constructor
  · intro h y hy
    by_contra hyS
    exact h y hyS hy
  · intro h y hyS hy
    exact hyS (h hy)

end Basic

section Topology

variable {X : Type*}

/-- A decomposition `D` of a topological space `X` is upper semicontinuous (USC) if every
decomposition element is closed and compact, and the saturated interior of every open set is
open. -/
def IsUSC [TopologicalSpace X] (D : Decomposition X) : Prop :=
  (∀ Δ ∈ D.elements, IsClosed Δ ∧ IsCompact Δ) ∧
  ∀ U : Set X, IsOpen U → IsOpen (D.saturatedInterior U)

/-- BKKPR Proposition 4.10: assuming every decomposition element is closed and compact, `D` is
upper semicontinuous iff the quotient projection `D.proj` is a closed map. -/
theorem isUSC_iff_isClosedMap [TopologicalSpace X] (D : Decomposition X)
    (hElem : ∀ Δ ∈ D.elements, IsClosed Δ ∧ IsCompact Δ) :
    D.IsUSC ↔ IsClosedMap D.proj := by
  constructor
  · intro hUSC C hC
    rw [D.isClosed_iff_preimage]
    have hOpen : IsOpen (D.saturatedInterior Cᶜ) := hUSC.2 Cᶜ hC.isOpen_compl
    rw [D.saturatedInterior_eq_compl_saturation_compl, compl_compl] at hOpen
    exact isOpen_compl_iff.mp hOpen
  · intro hClosed
    refine ⟨hElem, fun U hU => ?_⟩
    rw [D.saturatedInterior_eq_compl_saturation_compl, isOpen_compl_iff]
    exact (hClosed Uᶜ hU.isClosed_compl).preimage D.proj_continuous

/-- Fibers of `D.proj` are compact whenever all decomposition elements are compact. -/
theorem isCompact_preimage_singleton [TopologicalSpace X] (D : Decomposition X)
    (hK : ∀ Δ ∈ D.elements, IsCompact Δ) (q : D.QuotSpace) :
    IsCompact (D.proj ⁻¹' {q}) := by
  rcases D.preimage_proj_singleton_eq_or_singleton q with ⟨Δ, hΔ, hEq⟩ | ⟨x, hEq⟩
  · rw [hEq]
    exact hK Δ hΔ
  · rw [hEq]
    exact isCompact_singleton

/-- BKKPR Proposition 4.12(1): if `X` is Hausdorff and `D` is USC, then `X / D` is Hausdorff. -/
theorem t2Space_quotSpace [TopologicalSpace X] [T2Space X]
    (D : Decomposition X) (hD : D.IsUSC) :
    T2Space D.QuotSpace := by
  refine ⟨fun q₁ q₂ hq => ?_⟩
  have hK₁ : IsCompact (D.proj ⁻¹' {q₁}) :=
    D.isCompact_preimage_singleton (fun Δ hΔ => (hD.1 Δ hΔ).2) q₁
  have hK₂ : IsCompact (D.proj ⁻¹' {q₂}) :=
    D.isCompact_preimage_singleton (fun Δ hΔ => (hD.1 Δ hΔ).2) q₂
  have hdisjK : Disjoint (D.proj ⁻¹' {q₁}) (D.proj ⁻¹' {q₂}) := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hq (hx₁.symm.trans hx₂)
  have hsep : Disjoint (nhdsSet (D.proj ⁻¹' {q₁})) (nhdsSet (D.proj ⁻¹' {q₂})) := by
    rw [hK₁.disjoint_nhdsSet_left]
    intro x hx
    rw [hK₂.disjoint_nhdsSet_right]
    intro y hy
    exact disjoint_nhds_nhds.mpr (hdisjK.ne_of_mem hx hy)
  obtain ⟨U₁, U₂, hU₁, hU₂, hKU₁, hKU₂, hdisjU⟩ := separatedNhds_iff_disjoint.mpr hsep
  refine ⟨(D.proj '' U₁ᶜ)ᶜ, (D.proj '' U₂ᶜ)ᶜ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [D.isOpen_iff_preimage, ← D.saturatedInterior_eq_preimage]
    exact hD.2 U₁ hU₁
  · rw [D.isOpen_iff_preimage, ← D.saturatedInterior_eq_preimage]
    exact hD.2 U₂ hU₂
  · rintro ⟨x, hxU₁, hx⟩
    exact hxU₁ (hKU₁ hx)
  · rintro ⟨x, hxU₂, hx⟩
    exact hxU₂ (hKU₂ hx)
  · rw [Set.disjoint_left]
    intro q hq₁ hq₂
    obtain ⟨x, rfl⟩ := D.proj_surjective q
    have hx₁ : x ∈ U₁ := by
      have hx : x ∈ D.saturatedInterior U₁ := by
        rw [D.saturatedInterior_eq_preimage]
        exact hq₁
      exact D.saturatedInterior_subset U₁ hx
    have hx₂ : x ∈ U₂ := by
      have hx : x ∈ D.saturatedInterior U₂ := by
        rw [D.saturatedInterior_eq_preimage]
        exact hq₂
      exact D.saturatedInterior_subset U₂ hx
    exact Set.disjoint_left.mp hdisjU hx₁ hx₂

/-- BKKPR Proposition 4.12(2): if `X` is second-countable and `D` is USC, then `X / D` is
second-countable. -/
theorem secondCountableTopology_quotSpace [TopologicalSpace X] [SecondCountableTopology X]
    (D : Decomposition X) (hD : D.IsUSC) :
    SecondCountableTopology D.QuotSpace := by
  obtain ⟨ℬ, hℬ_count, -, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis X
  have : Countable ℬ := hℬ_count.to_subtype
  let mkOpen : Finset ℬ → Set D.QuotSpace :=
    fun F => (D.proj '' (⋃ B ∈ F, (B : Set X))ᶜ)ᶜ
  let ℬ' : Set (Set D.QuotSpace) := Set.range mkOpen
  have hℬ'_open : ∀ V ∈ ℬ', IsOpen V := by
    rintro _ ⟨F, rfl⟩
    rw [D.isOpen_iff_preimage, ← D.saturatedInterior_eq_preimage]
    refine hD.2 _ (isOpen_biUnion fun B _ => hℬ_basis.isOpen B.2)
  have hℬ'_basis : TopologicalSpace.IsTopologicalBasis ℬ' := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds hℬ'_open ?_
    intro q W hqW hW
    let U : Set X := D.proj ⁻¹' W
    have hU_open : IsOpen U := hW.preimage D.proj_continuous
    have hK : IsCompact (D.proj ⁻¹' {q}) :=
      D.isCompact_preimage_singleton (fun Δ hΔ => (hD.1 Δ hΔ).2) q
    have hKU : D.proj ⁻¹' {q} ⊆ U := by
      intro x hx
      simpa [U, Set.mem_preimage, Set.mem_singleton_iff.mp hx] using hqW
    let ι := {B : ℬ // (B : Set X) ⊆ U}
    have hcov : D.proj ⁻¹' {q} ⊆ ⋃ i : ι, (i.1 : Set X) := by
      intro x hx
      obtain ⟨B, hB, hxB, hBU⟩ := hℬ_basis.exists_subset_of_mem_open (hKU hx) hU_open
      exact Set.mem_iUnion.mpr ⟨⟨⟨B, hB⟩, hBU⟩, hxB⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i : ι => (i.1 : Set X))
      (fun i => hℬ_basis.isOpen i.1.2) hcov
    let F : Finset ℬ := t.image Subtype.val
    refine ⟨mkOpen F, ⟨F, rfl⟩, ?_, ?_⟩
    · rintro ⟨x, hxNot, hxq⟩
      apply hxNot
      have hx := ht hxq
      simp only [Set.mem_iUnion, exists_prop] at hx ⊢
      rcases hx with ⟨i, hit, hxi⟩
      exact ⟨i.1, Finset.mem_image_of_mem Subtype.val hit, hxi⟩
    · intro p hp
      obtain ⟨x, rfl⟩ := D.proj_surjective p
      have hx : x ∈ ⋃ B ∈ F, (B : Set X) := by
        have hxSat : x ∈ D.saturatedInterior (⋃ B ∈ F, (B : Set X)) := by
          rw [D.saturatedInterior_eq_preimage]
          exact hp
        exact D.saturatedInterior_subset _ hxSat
      simp only [Set.mem_iUnion, exists_prop] at hx
      rcases hx with ⟨B, hBF, hxB⟩
      rcases Finset.mem_image.mp hBF with ⟨i, -, rfl⟩
      exact i.2 hxB
  exact hℬ'_basis.secondCountableTopology (Set.countable_range mkOpen)

/-- If `X` is compact, then `X / D` is compact. -/
theorem compactSpace_quotSpace [TopologicalSpace X] [CompactSpace X] (D : Decomposition X) :
    CompactSpace D.QuotSpace := by
  rw [← isCompact_univ_iff, ← Set.range_eq_univ.mpr D.proj_surjective]
  exact isCompact_range D.proj_continuous

/-- BKKPR Corollary 4.13: if `X` is compact and metrizable and `D` is USC, then `X / D` is
metrizable (via Urysohn's metrization theorem). -/
theorem metrizableSpace_quotSpace
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    (D : Decomposition X) (hD : D.IsUSC) :
    TopologicalSpace.MetrizableSpace D.QuotSpace := by
  have : SecondCountableTopology X := by
    let _ := TopologicalSpace.metrizableSpaceMetric X
    infer_instance
  have : T2Space D.QuotSpace := D.t2Space_quotSpace hD
  have : SecondCountableTopology D.QuotSpace := D.secondCountableTopology_quotSpace hD
  have : CompactSpace D.QuotSpace := D.compactSpace_quotSpace
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable D.QuotSpace

end Topology

end Decomposition

/-!
## Null Collections and Lemma 9.3
-/

/-- A collection `C` of subsets of a pseudometric space is null if for every `ε > 0`, only
finitely many elements of `C` have diameter strictly greater than `ε`. -/
def IsNullCollection {X : Type*} [PseudoMetricSpace X] (C : Set (Set X)) : Prop :=
  ∀ ε > 0, {S ∈ C | ε < Metric.diam S}.Finite

namespace IsNullCollection

lemma mono {X : Type*} [PseudoMetricSpace X] {C C' : Set (Set X)}
    (hC : IsNullCollection C) (hsub : C' ⊆ C) :
    IsNullCollection C' := by
  intro ε hε
  exact (hC ε hε).subset fun S hS => ⟨hsub hS.1, hS.2⟩

theorem finite_ge {X : Type*} [PseudoMetricSpace X] {C : Set (Set X)}
    (hC : IsNullCollection C) {ε : ℝ} (hε : 0 < ε) :
    {S ∈ C | ε ≤ Metric.diam S}.Finite := by
  refine (hC (ε / 2) (half_pos hε)).subset ?_
  intro S hS
  exact ⟨hS.1, lt_of_lt_of_le (half_lt_self hε) hS.2⟩

/-- The image of a null collection of bounded sets under a uniformly continuous map is null. -/
theorem image_of_uniformContinuous {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : UniformContinuous f) {C : Set (Set X)}
    (hC : IsNullCollection C) (hB : ∀ S ∈ C, Bornology.IsBounded S) :
    IsNullCollection ((fun S => f '' S) '' C) := by
  intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp hf (ε / 2) (half_pos hε)
  refine ((hC.finite_ge hδ).image (fun S => f '' S)).subset ?_
  rintro T ⟨⟨S, hSC, rfl⟩, hdiam⟩
  refine ⟨S, ⟨hSC, ?_⟩, rfl⟩
  by_contra hlt
  push Not at hlt
  have hle : Metric.diam (f '' S) ≤ ε / 2 := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have hab : dist a b < δ := lt_of_le_of_lt (Metric.dist_le_diam_of_mem (hB S hSC) ha hb) hlt
    exact le_of_lt (hδ_uc hab)
  linarith

end IsNullCollection

/-- BKKPR Lemma 9.3: a null collection of compact pairwise disjoint subsets of a metric space
defines an upper semicontinuous decomposition. -/
theorem Decomposition.isUSC_of_isNull {X : Type*} [MetricSpace X] (D : Decomposition X)
    (hnull : IsNullCollection D.elements) (hK : ∀ Δ ∈ D.elements, IsCompact Δ) :
    D.IsUSC := by
  refine ⟨fun Δ hΔ => ⟨(hK Δ hΔ).isClosed, hK Δ hΔ⟩, fun U hU => ?_⟩
  rw [Metric.isOpen_iff]
  intro x hx
  have hxU : x ∈ U := D.saturatedInterior_subset U hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  let bad : Set (Set X) := {Δ ∈ D.elements | δ / 2 ≤ Metric.diam Δ ∧ ¬ Δ ⊆ U}
  have hbad_fin : bad.Finite :=
    (hnull.finite_ge (half_pos hδ)).subset fun Δ hΔ => ⟨hΔ.1, hΔ.2.1⟩
  have hKbad_closed : IsClosed (⋃ Δ ∈ bad, Δ) :=
    hbad_fin.isClosed_biUnion fun Δ hΔ => (hK Δ hΔ.1).isClosed
  have hx_not_bad : x ∈ (⋃ Δ ∈ bad, Δ)ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and]
    intro Δ hΔ hxΔ
    have hΔsub : Δ ⊆ U := by
      have hfib : D.proj ⁻¹' {D.proj x} ⊆ U := (D.mem_saturatedInterior_iff).mp hx
      rwa [D.preimage_proj_singleton_of_mem hΔ.1 hxΔ] at hfib
    exact hΔ.2.2 hΔsub
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hKbad_closed.isOpen_compl x hx_not_bad
  refine ⟨min r₁ (δ / 2), lt_min hr₁ (half_pos hδ), ?_⟩
  intro z hz
  rw [D.mem_saturatedInterior_iff]
  intro w hw
  have hrel : D.rel w z := D.proj_eq_iff.mp hw
  have hzx : dist z x < min r₁ (δ / 2) := Metric.mem_ball.mp hz
  have hzx_r₁ : dist z x < r₁ := lt_of_lt_of_le hzx (min_le_left _ _)
  have hzx_half : dist z x < δ / 2 := lt_of_lt_of_le hzx (min_le_right _ _)
  rcases hrel with rfl | ⟨Δ, hΔ, hwΔ, hzΔ⟩
  · exact hball (Metric.mem_ball.mpr (lt_trans hzx_half (half_lt_self hδ)))
  · by_cases hΔsub : Δ ⊆ U
    · exact hΔsub hwΔ
    · have hdiam_lt : Metric.diam Δ < δ / 2 := by
        by_contra hge
        push Not at hge
        have hz_bad : z ∈ ⋃ Δ' ∈ bad, Δ' :=
          Set.mem_biUnion ⟨hΔ, hge, hΔsub⟩ hzΔ
        exact hball₁ (Metric.mem_ball.mpr hzx_r₁) hz_bad
      have hwz : dist w z < δ / 2 :=
        lt_of_le_of_lt (Metric.dist_le_diam_of_mem (hK Δ hΔ).isBounded hwΔ hzΔ) hdiam_lt
      have hwx : dist w x < δ := by
        calc
          dist w x ≤ dist w z + dist z x := dist_triangle w z x
          _ < δ / 2 + δ / 2 := add_lt_add hwz hzx_half
          _ = δ := add_halves δ
      exact hball (Metric.mem_ball.mpr hwx)

end Poincare4DModern.Decomposition
