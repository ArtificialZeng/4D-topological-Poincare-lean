import IdealAmbientCore
import MajorantLocalization

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealWholeModel
open Set Topology
open Poincare4D.IdealDesign
open Poincare4D.BingShrinking (restrictPiece NearHomeomorphismRel SupportedIn)
open Poincare4D.BingShrinking.Whitehead (Ambient)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

variable {P : List Bool → Set (List Step)} {θ : List Bool → List Step → ℝ × ℝ → ℝ}
variable {ρ ε κ : List Bool → ℝ} {W : List Bool → List Step → ℝ}

theorem core_approx_transfer (M : AlphaCoreModel P θ) (hP : IsPathDesign P)
    (hn : ∀ e, ([] : List Step) ∉ P e) (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e)
    (hF : IsDiskFamily P ρ ε κ W θ) {Y : Type} [MetricSpace Y]
    (q : Ambient → Y) (hq : IsAmbientMinusQuotient P θ q) {B : Set ↥coreK}
    (hrel : NearHomeomorphismRel M.F B) : NearHomeomorphismRel (restrictPiece q coreK) B := by
  haveI : CompactSpace ↥coreK := isCompact_iff_compactSpace.1 isCompact_coreK
  have hc : Continuous (restrictPiece q coreK) := (hq.1.continuous.comp continuous_subtype_val).subtype_mk _
  have hsur : Function.Surjective (restrictPiece q coreK) := by
    rintro ⟨u,⟨x,hx,hxu⟩⟩
    exact ⟨⟨x,hx⟩,Subtype.ext hxu⟩
  obtain ⟨e,he⟩ := quotient_comparison M.F (restrictPiece q coreK)
    (M.continuous_F.isClosedMap.isQuotientMap M.continuous_F M.surjective_F) (hc.isClosedMap.isQuotientMap hc hsur) (by
      intro x y
      rw [Subtype.ext_iff]
      change M.F x = M.F y ↔ q x = q y
      rw [hq.2,M.fibres hP hn hρ hF])
  haveI : CompactSpace M.Y := ⟨by
    rw [← M.surjective_F.range_eq]
    exact isCompact_range M.continuous_F⟩
  have hue : UniformContinuous e := CompactSpace.uniformContinuous_of_continuous e.continuous
  intro δ hδ
  obtain ⟨γ,hγ,hγe⟩ := Metric.uniformContinuous_iff.1 hue δ hδ
  obtain ⟨h,hh,hfix⟩ := hrel γ hγ
  refine ⟨h.trans e,fun x => ?_,fun x hx => ?_⟩
  · change dist (restrictPiece q coreK x) (e (h x)) < δ
    rw [← he x]
    exact hγe (hh x)
  · change e (h x) = restrictPiece q coreK x
    rw [hfix x hx,he]

theorem minus_supported {Y : Type} [MetricSpace Y] (q : Ambient → Y)
    (hq : IsAmbientMinusQuotient P θ q) (hP : IsPathDesign P)
    (hn : ∀ e, ([] : List Step) ∉ P e) (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e)
    (hF : IsDiskFamily P ρ ε κ W θ) : SupportedIn q coreK := by
  refine ⟨isCompact_coreK,?_,?_⟩
  · intro x hx z hz
    by_cases h : x = z
    · exact h ▸ hx
    · exact (minus_support hP hn hρ hF hq x z hz.symm h).2
  · intro x hx z hz
    by_contra hnz
    exact hx (minus_support hP hn hρ hF hq x z hz.symm (Ne.symm hnz)).1

theorem minus_metric_result (M : AlphaCoreModel P θ) (hs : idealStepThreeTarget)
    (hP : IsPathDesign P) (hn : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ)
    (hS : ∀ e, ∀ p ∈ P e, IsDiskSep e (lastSign p) (relBelow P e p) (θ e p))
    {Y : Type} [MetricSpace Y] (q : Ambient → Y) (hq : IsAmbientMinusQuotient P θ q) :
    IsProperMap q ∧ ∀ A : Set Ambient, IsClosed A → ∀ m : ℕ,
      (∀ x ∈ A, x ∉ stage4 P m) →
      (∀ e, ∀ p ∈ P e, ∀ x ∈ A, x ∉ placedDisk p (θ e p)) →
      (∀ e, ∀ p ∈ P e, ∀ x ∈ A, x ∉ closedHole e p) →
      MajorantNearHomeomorphismRel q (A ∪ coreUᶜ) := by
  have hsup := minus_support hP hn hρ hF hq
  have hcl := supported_closed q hq.1 (M.compact_kernel hP hn hρ hF q hq) hsup
  refine ⟨isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨hq.1.continuous,hcl,supported_fibres q hq.1 isCompact_coreK hsup⟩,?_⟩
  intro A hA m hAm hAd hAh
  let B : Set ↥coreK := {x | (x : Ambient) ∈ A ∪ coreUᶜ}
  have hB : IsClosed B := (hA.union isOpen_coreU.isClosed_compl).preimage continuous_subtype_val
  have hBm : ∀ x ∈ B, (x : Ambient) ∉ stage4 P m := by
    intro x hx
    rcases hx with hx | hx
    · exact hAm x hx
    · exact fun h => hx (stage4_subset_coreU m h)
  have hBd : ∀ e, ∀ p ∈ P e, ∀ x ∈ B, (x : Ambient) ∉ placedDisk p (θ e p) := by
    intro e p hp x hx
    rcases hx with hx | hx
    · exact hAd e p hp x hx
    · exact fun h => hx (placedDisk_subset_coreU hn hρ hF hp h)
  have hBh : ∀ e, ∀ p ∈ P e, ∀ x ∈ B, (x : Ambient) ∉ closedHole e p := by
    intro e p hp x hx
    rcases hx with hx | hx
    · exact hAh e p hp x hx
    · exact fun h => hx (closedHole_subset_coreU e p h)
  have happ := M.approx hs hP hn hρ hF hS B hB m hBm hBd hBh
  exact majorant_of_supported_core q hq.1.continuous hq.1.surjective hcl
    (minus_supported q hq hP hn hρ hF) coreU_subset_coreK disjoint_frontier_coreK_coreU
    (core_approx_transfer M hP hn hρ hF q hq happ)

theorem idealAmbientLocalization_holds : idealAmbientLocalizationTarget := by
  intro hs P hP hn ρ ε κ W θ hρ hF hS
  obtain ⟨M⟩ := exists_alphaCoreModel hP hn hρ hF
  let q := ambientMinusProjection P θ
  have hq : IsAmbientMinusQuotient P θ q := canonical_minus_spec
  haveI : TopologicalSpace.MetrizableSpace (AmbientMinusQuotient P θ) :=
    supported_metrizable q hq.1 isCompact_coreK (M.compact_kernel hP hn hρ hF q hq)
      (minus_support hP hn hρ hF hq)
  letI : MetricSpace (AmbientMinusQuotient P θ) := TopologicalSpace.metrizableSpaceMetric _
  have hall := fun {Y : Type} [MetricSpace Y] (q' : Ambient → Y) (hq' : IsAmbientMinusQuotient P θ q') =>
    minus_metric_result M hs hP hn hρ hF hS q' hq'
  have hempty := (hall q hq).2 ∅ isClosed_empty 0 (by simp) (by simp) (by simp)
  obtain ⟨h,_,hfix⟩ := hempty (fun _ => 1) continuous_const (fun _ => by norm_num)
  refine ⟨⟨AmbientMinusQuotient P θ,inferInstance,q,hq⟩,⟨h,?_⟩,fun q' hq' => hall q' hq'⟩
  intro x hx
  exact hfix x (Or.inr hx)
end Poincare4D.IdealWholeModel
