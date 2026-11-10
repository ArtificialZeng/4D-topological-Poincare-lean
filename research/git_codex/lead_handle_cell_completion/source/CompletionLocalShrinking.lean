import CompletionCompactChart

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealHandleModel
open Set Metric Topology Function
open Poincare4D.BingShrinking
open Poincare4D.IdealWholeModel
variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

/-- A compact one-element decomposition needs only the chart of its unique
possibly nontrivial fibre. -/
theorem compact_single_starLike [CompactSpace X] [CompactSpace Y]
    (q : X → Y) (hc : Continuous q) (hs : Surjective q) (y₀ : Y)
    (hchart : Nonempty (StarLikeChart (q ⁻¹' {y₀})))
    (hsing : ∀ y, y ≠ y₀ → (q ⁻¹' {y}).Subsingleton)
    (A : Set X) (hA : IsClosed A) (hCA : Disjoint (q ⁻¹' {y₀}) A) :
    NearHomeomorphismRel q A := by
  refine nearHomeomorphismRel_of_countableNull_of_starLike q hc hs ?_ ?_ hA ?_
  · intro δ hδ
    apply (finite_singleton y₀).subset
    rintro y ⟨x,z,hx,hz,hd⟩
    by_contra hy
    have hxz := hsing y hy hx hz
    subst z
    exact (not_le_of_gt hδ) (by simpa using hd)
  · intro y hy
    by_cases h : y = y₀
    · simpa [h] using hchart
    · exact False.elim (hy.not_subsingleton (hsing y h))
  · intro y hy
    by_cases h : y = y₀
    · simpa [h] using hCA
    · exact False.elim (hy.not_subsingleton (hsing y h))

/-- Any compact neighborhood of the unique exceptional fibre is saturated and
supports the decomposition. -/
theorem supported_single_fibre (q : X → Y) (y₀ : Y)
    (hsing : ∀ y, y ≠ y₀ → (q ⁻¹' {y}).Subsingleton)
    {K : Set X} (hK : IsCompact K) (hCK : q ⁻¹' {y₀} ⊆ K) : SupportedIn q K := by
  refine ⟨hK,?_,?_⟩
  · intro x hx z hz
    by_cases hxy : q x = y₀
    · exact hCK (hz.trans hxy)
    · have he := hsing (q x) hxy hz rfl
      exact he ▸ hx
  · intro x hx z hz
    have hxy : q x ≠ y₀ := fun h => hx (hCK h)
    exact hsing (q x) hxy hz rfl

/-- The noncompact single-flat-cell theorem, relative to an arbitrary disjoint
closed set, with a continuous source majorant. -/
theorem majorant_of_single_flatFourCell [LocallyCompactSpace X]
    (q : X → Y) (hq : IsProperMap q) (hs : Surjective q) (y₀ : Y)
    (hflat : IsFlatFourCell (q ⁻¹' {y₀}))
    (hsing : ∀ y, y ≠ y₀ → (q ⁻¹' {y}).Subsingleton)
    (A : Set X) (hA : IsClosed A) (hCA : Disjoint (q ⁻¹' {y₀}) A) :
    MajorantNearHomeomorphismRel q A := by
  classical
  let C : Set X := q ⁻¹' {y₀}
  have hC : IsCompact C := hq.isCompact_preimage isCompact_singleton
  have hCN : C.Nonempty := by
    obtain ⟨φ,hφ,he⟩ := hflat
    change (q ⁻¹' {y₀}).Nonempty
    rw [← he]
    exact ⟨φ 0,0,by simp,rfl⟩
  obtain ⟨c⟩ := hflat.nonempty_starLikeChart
  obtain ⟨K,hK,hCK,hKU⟩ := exists_compact_between hC
    (c.isOpen_source.inter hA.isOpen_compl)
    (fun x hx => ⟨c.subset_source hx,Set.disjoint_left.1 hCA hx⟩)
  have hCNK : K.Nonempty := hCN.mono (fun x hx => interior_subset (hCK hx))
  have hsup : SupportedIn q K := supported_single_fibre q y₀ hsing hK
    (fun x hx => interior_subset (hCK hx))
  haveI : CompactSpace ↥K := isCompact_iff_compactSpace.1 hK
  haveI : CompactSpace ↥(q '' K) := isCompact_iff_compactSpace.1 (hK.image hq.continuous)
  obtain ⟨x₀,hx₀⟩ := hCN
  let yK : ↥(q '' K) := ⟨y₀,x₀,interior_subset (hCK hx₀),hx₀⟩
  let qK := restrictPiece q K
  have hqK : Continuous qK := (hq.continuous.comp continuous_subtype_val).subtype_mk _
  have hsK : Surjective qK := by
    rintro ⟨y,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  have hfK : qK ⁻¹' {yK} = (Subtype.val ⁻¹' C : Set ↥K) := by
    ext x
    change qK x = yK ↔ q x = y₀
    exact Subtype.ext_iff
  have hsingK : ∀ y, y ≠ yK → (qK ⁻¹' {y}).Subsingleton := by
    intro y hy x hx z hz
    have hne : (y : Y) ≠ y₀ := fun he => hy (Subtype.ext he)
    apply Subtype.ext
    exact hsing y hne (congrArg Subtype.val hx) (congrArg Subtype.val hz)
  have hchartK : Nonempty (StarLikeChart (qK ⁻¹' {yK})) := by
    rw [hfK]
    exact starLikeChart_on_compact c hK hCNK hCK (fun x hx => (hKU hx).1)
  let B : Set ↥K := Subtype.val ⁻¹' (A ∪ (interior K)ᶜ)
  have hB : IsClosed B := (hA.union isOpen_interior.isClosed_compl).preimage continuous_subtype_val
  have hdB : Disjoint (qK ⁻¹' {yK}) B := by
    rw [hfK,Set.disjoint_left]
    intro x hx hB
    rcases hB with hxA | hxout
    · exact Set.disjoint_left.1 hCA hx hxA
    · exact hxout (hCK hx)
  have hrel := compact_single_starLike qK hqK hsK yK hchartK hsingK B hB hdB
  have hg := majorant_of_supported_core q hq.continuous hs hq.isClosedMap hsup
    (interior_subset : interior K ⊆ K) disjoint_interior_frontier.symm hrel
  intro η hη hp
  obtain ⟨h,he,hfix⟩ := hg η hη hp
  exact ⟨h,he,fun x hx => hfix x (Or.inl hx)⟩

end Poincare4D.IdealHandleModel
