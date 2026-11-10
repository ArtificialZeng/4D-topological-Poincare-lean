import CompactQuotient
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealWholeModel
open Set Topology

variable {X Y : Type} [MetricSpace X] [TopologicalSpace Y]

def coreKernel (q : X → Y) (K : Set X) : Set (X × X) :=
  {p | p.1 ∈ K ∧ p.2 ∈ K ∧ q p.1 = q p.2}

theorem supported_closed (q : X → Y) (hq : IsQuotientMap q) {K : Set X}
    (hR : IsCompact (coreKernel q K))
    (hs : ∀ x y, q x = q y → x ≠ y → x ∈ K ∧ y ∈ K) : IsClosedMap q := by
  intro C hC
  rw [← hq.isCoinducing.isClosed_preimage]
  have heq : q ⁻¹' (q '' C) = C ∪ Prod.snd '' (coreKernel q K ∩ Prod.fst ⁻¹' C) := by
    ext y
    constructor
    · rintro ⟨x,hx,hxy⟩
      by_cases h : x = y
      · exact Or.inl (h ▸ hx)
      · have hh := hs x y hxy h
        exact Or.inr ⟨(x,y),⟨⟨hh.1,hh.2,hxy⟩,hx⟩,rfl⟩
    · rintro (hy | ⟨⟨x,z⟩,⟨⟨_,_,hxz⟩,hx⟩,rfl⟩)
      · exact ⟨y,hy,rfl⟩
      · exact ⟨x,hx,hxz⟩
  rw [heq]
  exact hC.union ((hR.inter_right (hC.preimage continuous_fst)).image continuous_snd).isClosed

theorem closed_surj_t1 (q : X → Y) (hs : Function.Surjective q) (hc : IsClosedMap q) : T1Space Y := by
  constructor
  intro y
  obtain ⟨x,rfl⟩ := hs y
  simpa only [image_singleton] using hc {x} isClosed_singleton

theorem supported_fibres [T1Space Y] (q : X → Y) (hq : IsQuotientMap q) {K : Set X}
    (hK : IsCompact K) (hs : ∀ x y, q x = q y → x ≠ y → x ∈ K ∧ y ∈ K) :
    ∀ y, IsCompact (q ⁻¹' {y}) := by
  intro y
  obtain ⟨x,rfl⟩ := hq.surjective y
  by_cases hx : x ∈ K
  · apply hK.of_isClosed_subset (isClosed_singleton.preimage hq.continuous)
    intro z hz
    by_cases hzx : x = z
    · exact hzx ▸ hx
    · exact (hs x z hz.symm hzx).2
  · have hh : q ⁻¹' {q x} = {x} := by
      ext z
      constructor
      · intro hz
        by_contra hn
        exact hx (hs x z hz.symm (Ne.symm hn)).1
      · rintro rfl
        rfl
    rw [hh]
    exact isCompact_singleton

theorem closed_quotient_normal (q : X → Y) (hq : IsQuotientMap q) (hc : IsClosedMap q) : NormalSpace Y := by
  constructor
  intro S T hS hT hST
  obtain ⟨U,V,hU,hV,hSU,hTV,hUV⟩ := normal_separation
    (hS.preimage hq.continuous) (hT.preimage hq.continuous) (hST.preimage q)
  refine ⟨(q '' Uᶜ)ᶜ,(q '' Vᶜ)ᶜ,(hc _ hU.isClosed_compl).isOpen_compl,
    (hc _ hV.isClosed_compl).isOpen_compl,?_,?_,?_⟩
  · rintro y hy ⟨x,hx,hxy⟩
    exact hx (hSU (by change q x ∈ S; rwa [hxy]))
  · rintro y hy ⟨x,hx,hxy⟩
    exact hx (hTV (by change q x ∈ T; rwa [hxy]))
  · rw [Set.disjoint_left]
    intro y hy1 hy2
    obtain ⟨x,rfl⟩ := hq.surjective y
    have hx1 : x ∈ U := by by_contra h; exact hy1 ⟨x,h,rfl⟩
    have hx2 : x ∈ V := by by_contra h; exact hy2 ⟨x,h,rfl⟩
    exact Set.disjoint_left.1 hUV hx1 hx2

theorem closed_quotient_secondCountable [SecondCountableTopology X]
    (q : X → Y) (hq : IsQuotientMap q) (hc : IsClosedMap q)
    (hf : ∀ y, IsCompact (q ⁻¹' {y})) : SecondCountableTopology Y := by
  obtain ⟨b,hbc,-,hb⟩ := TopologicalSpace.exists_countable_basis X
  have hUc : ((fun t : Set (Set X) => ⋃₀ t) '' {t | t.Finite ∧ t ⊆ b}).Countable :=
    (Set.countable_ofPred_finite_subset hbc).image _
  have hUo : ∀ U ∈ (fun t : Set (Set X) => ⋃₀ t) '' {t | t.Finite ∧ t ⊆ b}, IsOpen U := by
    rintro _ ⟨t,⟨_,htb⟩,rfl⟩
    exact isOpen_sUnion fun u hu => hb.isOpen (htb hu)
  have hmem : ∀ y U, q ⁻¹' {y} ⊆ U → y ∈ (q '' Uᶜ)ᶜ := by
    rintro y U h ⟨x,hx,hxy⟩
    exact hx (h hxy)
  have hsub : ∀ x U, q x ∈ (q '' Uᶜ)ᶜ → x ∈ U := by
    intro x U h
    by_contra hx
    exact h ⟨x,hx,rfl⟩
  have hbasis : TopologicalSpace.IsTopologicalBasis
      ((fun U : Set X => (q '' Uᶜ)ᶜ) '' ((fun t : Set (Set X) => ⋃₀ t) '' {t | t.Finite ∧ t ⊆ b})) := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨U,hU,rfl⟩
      exact (hc _ (hUo U hU).isClosed_compl).isOpen_compl
    · intro y W hyW hW
      have hO : IsOpen (q ⁻¹' W) := hW.preimage hq.continuous
      have hFO : q ⁻¹' {y} ⊆ q ⁻¹' W := fun z hz => by change q z ∈ W; rw [hz]; exact hyW
      have hch : ∀ z ∈ q ⁻¹' {y}, ∃ v ∈ b, z ∈ v ∧ v ⊆ q ⁻¹' W :=
        fun z hz => hb.exists_subset_of_mem_open (hFO hz) hO
      choose! v hvb hzv hvO using hch
      obtain ⟨t,hts,hcov⟩ := (hf y).elim_nhds_subcover v
        (fun z hz => (hb.isOpen (hvb z hz)).mem_nhds (hzv z hz))
      have hFU : q ⁻¹' {y} ⊆ ⋃₀ (v '' (t : Set X)) := by
        intro z hz
        obtain ⟨w,hw,hzw⟩ := mem_iUnion₂.1 (hcov hz)
        exact ⟨v w,⟨w,hw,rfl⟩,hzw⟩
      have hUO : ⋃₀ (v '' (t : Set X)) ⊆ q ⁻¹' W := by
        rintro z ⟨_,⟨w,hw,rfl⟩,hzw⟩
        exact hvO w (hts w hw) hzw
      refine ⟨(q '' (⋃₀ (v '' (t : Set X)))ᶜ)ᶜ,⟨⋃₀ (v '' (t : Set X)),⟨v '' (t : Set X),
        ⟨(Finset.finite_toSet t).image v,?_⟩,rfl⟩,rfl⟩,hmem y _ hFU,?_⟩
      · rintro _ ⟨w,hw,rfl⟩
        exact hvb w (hts w hw)
      · intro z hz
        obtain ⟨x,rfl⟩ := hq.surjective z
        exact hUO (hsub x _ hz)
  exact hbasis.secondCountableTopology (hUc.image _)

theorem supported_metrizable [SecondCountableTopology X]
    (q : X → Y) (hq : IsQuotientMap q) {K : Set X} (hK : IsCompact K)
    (hR : IsCompact (coreKernel q K))
    (hs : ∀ x y, q x = q y → x ≠ y → x ∈ K ∧ y ∈ K) : TopologicalSpace.MetrizableSpace Y := by
  have hc := supported_closed q hq hR hs
  haveI : T1Space Y := closed_surj_t1 q hq.surjective hc
  haveI : NormalSpace Y := closed_quotient_normal q hq hc
  haveI : SecondCountableTopology Y := closed_quotient_secondCountable q hq hc (supported_fibres q hq hK hs)
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable Y

end Poincare4D.IdealWholeModel
