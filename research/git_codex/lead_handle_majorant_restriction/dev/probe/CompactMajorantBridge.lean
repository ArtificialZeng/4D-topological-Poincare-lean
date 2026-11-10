import MajorantRestrictionReduction
noncomputable section
set_option autoImplicit false
namespace Poincare4D.HandleMajorantRestriction
open Set Topology Metric
open Poincare4D.IdealWholeModel Poincare4D.BingShrinking
variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

/-- Compact source upgrades constant errors to source majorants. -/
theorem majorant_of_compact_relative [CompactSpace X] (q : X → Y) (A : Set X)
    (h : NearHomeomorphismRel q A) : MajorantNearHomeomorphismRel q A := by
  intro η hη hp
  cases isEmpty_or_nonempty X with
  | inl hX =>
    letI := hX
    obtain ⟨e,_,he⟩ := h 1 (by norm_num)
    exact ⟨e,fun x => isEmptyElim x,he⟩
  | inr hX =>
    letI := hX
    obtain ⟨x,_,hmin⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty : (univ : Set X).Nonempty) hη.continuousOn
    obtain ⟨e,he,hfix⟩ := h (η x) (hp x)
    exact ⟨e,fun z => (he z).trans_le (hmin (mem_univ z)),hfix⟩

/-- An actual closed chain from the October relative Bing criterion through
compact-core majorant localization. Its compact support is explicit. -/
theorem majorant_of_supported_shrinkable_core (q : X → Y) (hc : Continuous q)
    (hs : Function.Surjective q) (hcl : IsClosedMap q) {K U A : Set X}
    (hK : SupportedIn q K) (hU : U ⊆ K) (hfr : Disjoint (frontier K) U)
    (hsh : ShrinkableRel (restrictPiece q K) {x : ↥K | (x : X) ∈ A ∪ Uᶜ}) :
    MajorantNearHomeomorphismRel q (A ∪ Uᶜ) := by
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.1 hK.isCompact
  letI : CompactSpace ↥(q '' K) := isCompact_iff_compactSpace.1 (hK.isCompact.image hc)
  have hrc : Continuous (restrictPiece q K) := (hc.comp continuous_subtype_val).subtype_mk _
  have hrs : Function.Surjective (restrictPiece q K) := by
    rintro ⟨y,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  exact majorant_of_supported_core q hc hs hcl hK hU hfr
    (nearHomeomorphismRel_of_shrinkableRel (restrictPiece q K) hrc hrs hsh)
end Poincare4D.HandleMajorantRestriction
