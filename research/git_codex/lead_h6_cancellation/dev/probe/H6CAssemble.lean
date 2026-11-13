import H6CPairModel
import H6CLens
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
namespace Poincare4D.Section10H6
open Section10Skeleton ProperCobordism
variable {P : Type} [TopologicalSpace P] [T2Space P] {U : Opens P}
variable {Z : RelTriad U} (D : CancellingPresentation Z)

theorem pairAttachingRegion_closed (k : Fin D.three) : IsClosed (pairAttachingRegion D k) :=
  (pairCarrier_isCompact D k).isClosed.preimage
    (D.baseMap.continuous.comp (continuous_id.prodMk continuous_const))

theorem pairAttachingRegion_disjoint :
    Pairwise (fun k l => Disjoint (pairAttachingRegion D k) (pairAttachingRegion D l)) := by
  intro k l hkl
  rw [Set.disjoint_left]
  intro x hx hy
  exact Set.disjoint_left.1 (pairCarrier_disjoint D hkl) hx hy

theorem pairAttachingRegion_off_side (k : Fin D.three) (x : pairAttachingRegion D k) :
    x.val.val ∉ Z.side := (pair_base_top_off_side D k (x.val,1) x.property).2

variable (M : ∀ k, PairLensModel D k)

def modelOnPair (k : Fin D.three) : pairCarrier D k ≃ₜ PairLens D k (M k).height :=
  (pairHomeomorph D k).symm.trans (M k).e

@[simp] theorem modelOnPair_rel (k : Fin D.three) (x : pairAttachingRegion D k) :
    modelOnPair D M k ⟨D.baseMap (x.val,1),x.property⟩ =
      ⟨(x,0),le_rfl,(M k).nonneg x⟩ := (M k).rel x

def pairCoordinates (k : Fin D.three) (p : pairCarrier D k) : Z.lower × ℝ :=
  let q := modelOnPair D M k p
  (q.val.1.val,1 + q.val.2)

theorem pairCoordinates_continuous (k : Fin D.three) : Continuous (pairCoordinates D M k) := by
  exact (continuous_subtype_val.comp (continuous_fst.comp
    (continuous_subtype_val.comp (modelOnPair D M k).continuous))).prodMk
    (continuous_const.add (continuous_snd.comp
      (continuous_subtype_val.comp (modelOnPair D M k).continuous)))

theorem pairCoordinates_rel (k : Fin D.three) (x : pairAttachingRegion D k) :
    pairCoordinates D M k ⟨D.baseMap (x.val,1),x.property⟩ = (x.val,1) := by
  unfold pairCoordinates
  rw [modelOnPair_rel]
  simp only [add_zero]

theorem pairCoordinates_injective (k : Fin D.three) : Injective (pairCoordinates D M k) := by
  intro p q hpq
  apply (modelOnPair D M k).injective
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg Prod.fst hpq
  · have h := congrArg Prod.snd hpq
    exact add_left_cancel h

theorem pairCoordinates_ge_one (k : Fin D.three) (p : pairCarrier D k) :
    1 ≤ (pairCoordinates D M k p).2 := by
  have h := (modelOnPair D M k p).property.1
  change 1 ≤ 1 + (modelOnPair D M k p).val.2
  linarith

theorem pairCoordinates_mem (k : Fin D.three) (p : pairCarrier D k) :
    (pairCoordinates D M k p).1 ∈ pairAttachingRegion D k :=
  (modelOnPair D M k p).val.1.property

theorem pairCoordinates_at_one (k : Fin D.three) (p : pairCarrier D k)
    (hp : (pairCoordinates D M k p).2 = 1) :
    p.val = D.baseMap ((pairCoordinates D M k p).1,1) := by
  let x : pairAttachingRegion D k := (modelOnPair D M k p).val.1
  have hrel := pairCoordinates_rel D M k x
  have heq : pairCoordinates D M k p = pairCoordinates D M k ⟨D.baseMap (x.val,1),x.property⟩ := by
    rw [hrel]
    exact Prod.ext rfl hp
  exact congrArg Subtype.val (pairCoordinates_injective D M k heq)

abbrev PairAtlas := (Z.lower × unitInterval) ⊕ (Σ k : Fin D.three, pairCarrier D k)

def pairAtlasMap : PairAtlas D → Z.carrier
  | .inl b => ⟨D.baseMap b,by rw [D.carrier_eq]; exact Or.inl (Or.inl ⟨b,rfl⟩)⟩
  | .inr ⟨k,p⟩ => ⟨p.val,by
      rw [D.carrier_eq]
      rcases p.property with ⟨q,hq⟩ | ⟨q,hq⟩
      · exact Or.inl (Or.inr ⟨(D.matching k,q),hq⟩)
      · exact Or.inr ⟨(k,q),hq⟩⟩

theorem pairAtlasMap_continuous : Continuous (pairAtlasMap D) := by
  apply continuous_sum_dom.2
  constructor
  · exact D.baseMap.continuous.subtype_mk _
  · apply continuous_sigma
    intro k
    exact continuous_subtype_val.subtype_mk _

theorem pairAtlasMap_surjective : Surjective (pairAtlasMap D) := by
  rintro ⟨x,hx⟩
  rw [D.carrier_eq] at hx
  rcases hx with (⟨b,rfl⟩ | ⟨⟨j,q⟩,rfl⟩) | ⟨⟨k,q⟩,rfl⟩
  · exact ⟨.inl b,rfl⟩
  · refine ⟨.inr ⟨D.matching.symm j,⟨D.cell2 (j,q),?_⟩⟩,rfl⟩
    left
    exact ⟨q,by simp⟩
  · exact ⟨.inr ⟨k,⟨D.cell3 (k,q),Or.inr ⟨q,rfl⟩⟩⟩,rfl⟩

theorem pairAtlasMap_isQuotientMap : IsQuotientMap (pairAtlasMap D) := by
  letI : CompactSpace Z.lower := isCompact_iff_compactSpace.mp Z.lower_compact
  letI : ∀ k, CompactSpace (pairCarrier D k) := fun k => isCompact_iff_compactSpace.mp (pairCarrier_isCompact D k)
  exact (pairAtlasMap_continuous D).isClosedMap.isQuotientMap
    (pairAtlasMap_continuous D) (pairAtlasMap_surjective D)

/-- Choice descent along a surjection, with continuity obtained from the quotient map. -/
def compactDescend {A B C : Type*} (a : A → B) (c : A → C) (ha : Surjective a) : B → C :=
  fun b => c (surjInv ha b)

theorem compactDescend_comp {A B C : Type*} (a : A → B) (c : A → C) (ha : Surjective a)
    (hk : ∀ x y, a x = a y → c x = c y) (x : A) :
    compactDescend a c ha (a x) = c x := hk _ _ (surjInv_eq ha (a x))

def gluedHomeomorph {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [CompactSpace B] [T2Space C]
    (a : A → B) (c : A → C) (ha : IsQuotientMap a) (hc : Continuous c)
    (hs : Surjective c) (hk : ∀ x y, a x = a y ↔ c x = c y) : B ≃ₜ C := by
  let f := compactDescend a c ha.surjective
  have hf : Continuous f := ha.continuous_iff.2 (by
    have heq : f ∘ a = c := funext (compactDescend_comp a c ha.surjective (fun x y => (hk x y).1))
    rw [heq]
    exact hc)
  have hb : Bijective f := by
    constructor
    · intro x y h
      obtain ⟨x,rfl⟩ := ha.surjective x
      obtain ⟨y,rfl⟩ := ha.surjective y
      rw [show f (a x) = c x from compactDescend_comp a c ha.surjective (fun x y => (hk x y).1) x,
        show f (a y) = c y from compactDescend_comp a c ha.surjective (fun x y => (hk x y).1) y] at h
      exact (hk x y).2 h
    · intro z
      obtain ⟨x,rfl⟩ := hs z
      exact ⟨a x,compactDescend_comp a c ha.surjective (fun x y => (hk x y).1) x⟩
  exact hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb)

theorem base_pair_kernel (k : Fin D.three) (b : Z.lower × unitInterval)
    (p : pairCarrier D k) : D.baseMap b = p.val ↔
      (b.1,(b.2 : ℝ)) = pairCoordinates D M k p := by
  constructor
  · intro h
    have hmem : D.baseMap b ∈ pairCarrier D k := by rw [h]; exact p.property
    have ht := (pair_base_top_off_side D k b hmem).1
    let x : pairAttachingRegion D k := ⟨b.1,by
      change D.baseMap (b.1,1) ∈ pairCarrier D k
      simpa only [← ht] using hmem⟩
    have hp : p = ⟨D.baseMap (x.val,1),x.property⟩ := by
      apply Subtype.ext
      simpa only [← ht] using h.symm
    rw [hp,pairCoordinates_rel]
    exact Prod.ext rfl (by simp [ht])
  · intro h
    have ht : (b.2 : ℝ) = 1 := le_antisymm b.2.property.2
      (by calc
        1 ≤ (pairCoordinates D M k p).2 := pairCoordinates_ge_one D M k p
        _ = (b.2 : ℝ) := (congrArg Prod.snd h).symm)
    have hp := pairCoordinates_at_one D M k p ((congrArg Prod.snd h).symm.trans ht)
    rw [hp]
    apply congrArg D.baseMap
    apply Prod.ext
    · exact congrArg (fun z : Z.lower × ℝ => z.1) h
    · exact Subtype.ext ht

theorem pair_pair_kernel (k l : Fin D.three) (p : pairCarrier D k) (q : pairCarrier D l) :
    p.val = q.val ↔ pairCoordinates D M k p = pairCoordinates D M l q := by
  constructor
  · intro h
    have hkl : k = l := by
      by_contra hn
      exact Set.disjoint_left.1 (pairCarrier_disjoint D hn) p.property (h.symm ▸ q.property)
    subst l
    exact congrArg (pairCoordinates D M k) (Subtype.ext h)
  · intro h
    have hkl : k = l := by
      by_contra hn
      have hp := pairCoordinates_mem D M k p
      have hq := pairCoordinates_mem D M l q
      rw [← congrArg Prod.fst h] at hq
      exact Set.disjoint_left.1 (pairAttachingRegion_disjoint D hn) hp hq
    subst l
    exact congrArg Subtype.val (pairCoordinates_injective D M k h)

def atlasCoordinates : PairAtlas D → Z.lower × ℝ
  | .inl b => (b.1,(b.2 : ℝ))
  | .inr ⟨k,p⟩ => pairCoordinates D M k p

def atlasLensCoordinates : PairAtlas D → lensesUnion (pairAttachingRegion D) (fun k => (M k).height) :=
  fun a => ⟨atlasCoordinates D M a,by
    cases a with
    | inl b => exact Or.inl b.2.property
    | inr q =>
      obtain ⟨k,p⟩ := q
      let l := modelOnPair D M k p
      refine Or.inr ⟨k,l.val.1.property,?_,?_⟩
      · change 1 ≤ 1 + l.val.2
        linarith [l.property.1]
      · change 1 + l.val.2 ≤ 1 + (M k).height l.val.1
        linarith [l.property.2]⟩

theorem atlasLensCoordinates_continuous : Continuous (atlasLensCoordinates D M) := by
  apply Continuous.subtype_mk
  apply continuous_sum_dom.2
  constructor
  · exact continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  · apply continuous_sigma
    intro k
    exact pairCoordinates_continuous D M k

theorem atlas_kernel (a b : PairAtlas D) :
    pairAtlasMap D a = pairAtlasMap D b ↔ atlasLensCoordinates D M a = atlasLensCoordinates D M b := by
  suffices h : (pairAtlasMap D a).val = (pairAtlasMap D b).val ↔
      (atlasLensCoordinates D M a).val = (atlasLensCoordinates D M b).val by
    exact ⟨fun hab => Subtype.ext (h.1 (congrArg Subtype.val hab)),
      fun hab => Subtype.ext (h.2 (congrArg Subtype.val hab))⟩
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      change D.baseMap a = D.baseMap b ↔ (a.1,(a.2 : ℝ)) = (b.1,(b.2 : ℝ))
      constructor
      · intro h; rw [D.base_embedding.injective h]
      · intro h
        apply congrArg D.baseMap
        apply Prod.ext
        · exact congrArg (fun z : Z.lower × ℝ => z.1) h
        · exact Subtype.ext (congrArg (fun z : Z.lower × ℝ => z.2) h)
    | inr b => exact base_pair_kernel D M b.1 a b.2
  | inr a =>
    cases b with
    | inl b => exact ⟨fun h => ((base_pair_kernel D M a.1 b a.2).1 h.symm).symm,
        fun h => ((base_pair_kernel D M a.1 b a.2).2 h.symm).symm⟩
    | inr b => exact pair_pair_kernel D M a.1 b.1 a.2 b.2

theorem atlasLensCoordinates_surjective : Surjective (atlasLensCoordinates D M) := by
  rintro ⟨⟨x,t⟩,h⟩
  rcases h with ⟨h0,h1⟩ | ⟨k,hx,h1,h2⟩
  · exact ⟨.inl (x,⟨t,h0,h1⟩),rfl⟩
  · let l : PairLens D k (M k).height :=
      ⟨(⟨x,hx⟩,t-1),by linarith,by linarith⟩
    let p := (modelOnPair D M k).symm l
    refine ⟨.inr ⟨k,p⟩,?_⟩
    apply Subtype.ext
    change pairCoordinates D M k p = (x,t)
    unfold pairCoordinates p
    rw [Homeomorph.apply_symm_apply]
    exact Prod.ext rfl (by dsimp [l]; linarith)

def carrierLensHomeomorph :
    Z.carrier ≃ₜ lensesUnion (pairAttachingRegion D) (fun k => (M k).height) := by
  letI : CompactSpace Z.carrier := isCompact_iff_compactSpace.mp Z.compact
  exact gluedHomeomorph (pairAtlasMap D) (atlasLensCoordinates D M)
    (pairAtlasMap_isQuotientMap D) (atlasLensCoordinates_continuous D M)
    (atlasLensCoordinates_surjective D M) (atlas_kernel D M)

theorem carrierLensHomeomorph_atlas (a : PairAtlas D) :
    carrierLensHomeomorph D M (pairAtlasMap D a) = atlasLensCoordinates D M a :=
  compactDescend_comp (pairAtlasMap D) (atlasLensCoordinates D M) (pairAtlasMap_surjective D)
    (fun x y => (atlas_kernel D M x y).1) a

def modelProductHomeomorph : Z.carrier ≃ₜ Z.lower × unitInterval :=
  (carrierLensHomeomorph D M).trans
    (absorbLenses (pairAttachingRegion D) (fun k => (M k).height)
      (pairAttachingRegion_closed D) (pairAttachingRegion_disjoint D) (fun k => (M k).nonneg)
      (fun k x hx => ((M k).zero_iff x).2 hx))

theorem modelProductHomeomorph_atlas (a : PairAtlas D) :
    modelProductHomeomorph D M (pairAtlasMap D a) =
    absorbLenses (pairAttachingRegion D) (fun k => (M k).height)
      (pairAttachingRegion_closed D) (pairAttachingRegion_disjoint D) (fun k => (M k).nonneg)
      (fun k x hx => ((M k).zero_iff x).2 hx) (atlasLensCoordinates D M a) := by
  simp only [modelProductHomeomorph,Homeomorph.trans_apply,carrierLensHomeomorph_atlas]

theorem base_upper_time (b : Z.lower × unitInterval) (hb : D.baseMap b ∈ Z.upper) : b.2 = 1 := by
  rw [D.upper_eq] at hb
  rcases hb with (hbase | hcell) | hcell
  · obtain ⟨⟨b',hb',heq⟩,hn⟩ := hbase
    exact (congrArg Prod.snd (D.base_embedding.injective heq)).symm.trans hb'
  · obtain ⟨q,hq,heq⟩ := hcell.1
    exact (D.cell2_base q b heq).2.1
  · obtain ⟨q,hq,heq⟩ := hcell
    exact (D.cell3_base q b heq).2.1

theorem base_top_upper_outside (x : Z.lower) (hx : ∀ k, x ∉ pairAttachingRegion D k) :
    D.baseMap (x,1) ∈ Z.upper := by
  rw [D.upper_eq]
  left; left
  refine ⟨⟨(x,1),rfl,rfl⟩,?_⟩
  rintro (⟨⟨j,q⟩,hq,heq⟩ | ⟨⟨k,q⟩,hq,heq⟩)
  · apply hx (D.matching.symm j)
    exact Or.inl ⟨q,by simpa using heq⟩
  · exact hx k (Or.inr ⟨q,heq⟩)

theorem modelOnPair_top (k : Fin D.three) (p : pairCarrier D k) :
    p.val ∈ Z.upper ↔ (modelOnPair D M k p).val.2 = (M k).height (modelOnPair D M k p).val.1 := by
  have h := (M k).top ((pairHomeomorph D k).symm p)
  simpa only [modelOnPair,Homeomorph.trans_apply,Homeomorph.apply_symm_apply] using h

theorem base_upper_iff (b : Z.lower × unitInterval) :
    D.baseMap b ∈ Z.upper ↔ b.2 = 1 ∧
      lensesHeight (pairAttachingRegion D) (fun k => (M k).height) b.1 = 0 := by
  classical
  constructor
  · intro hb
    have ht := base_upper_time D b hb
    refine ⟨ht,?_⟩
    by_cases hx : ∃ k, b.1 ∈ pairAttachingRegion D k
    · obtain ⟨k,hx⟩ := hx
      rw [lensesHeight_on _ _ (pairAttachingRegion_disjoint D) k ⟨b.1,hx⟩]
      have hp := (modelOnPair_top D M k ⟨D.baseMap (b.1,1),hx⟩).1 (by simpa only [← ht] using hb)
      rw [modelOnPair_rel D M k ⟨b.1,hx⟩] at hp
      exact hp.symm
    · exact lensesHeight_off _ _ b.1 (by simpa only [not_exists] using hx)
  · rintro ⟨ht,hh⟩
    by_cases hx : ∃ k, b.1 ∈ pairAttachingRegion D k
    · obtain ⟨k,hx⟩ := hx
      have hp := (modelOnPair_top D M k ⟨D.baseMap (b.1,1),hx⟩)
      rw [modelOnPair_rel D M k ⟨b.1,hx⟩] at hp
      have hupper : D.baseMap (b.1,1) ∈ Z.upper := hp.2 (by
        rw [lensesHeight_on _ _ (pairAttachingRegion_disjoint D) k ⟨b.1,hx⟩] at hh
        exact hh.symm)
      simpa only [← ht] using hupper
    · have h := base_top_upper_outside D b.1 (by simpa only [not_exists] using hx)
      simpa only [← ht] using h

theorem modelProductHomeomorph_upper (z : Z.carrier) :
    z.val ∈ Z.upper ↔ (modelProductHomeomorph D M z).2 = 1 := by
  obtain ⟨a,rfl⟩ := pairAtlasMap_surjective D z
  rw [modelProductHomeomorph_atlas,absorbLenses_top_iff]
  cases a with
  | inl b =>
    change D.baseMap b ∈ Z.upper ↔ (b.2 : ℝ) = 1 +
      lensesHeight (pairAttachingRegion D) (fun k => (M k).height) b.1
    rw [base_upper_iff]
    constructor
    · rintro ⟨ht,hh⟩
      rw [hh,add_zero]
      exact congrArg Subtype.val ht
    · intro h
      have hn := lensesHeight_nonneg (pairAttachingRegion D) (fun k => (M k).height)
        (fun k => (M k).nonneg) b.1
      have hh : lensesHeight (pairAttachingRegion D) (fun k => (M k).height) b.1 = 0 :=
        by linarith [b.2.property.2]
      exact ⟨Subtype.ext (by simpa [hh] using h),hh⟩
  | inr a =>
    obtain ⟨k,p⟩ := a
    change p.val ∈ Z.upper ↔ (pairCoordinates D M k p).2 = 1 +
      lensesHeight (pairAttachingRegion D) (fun k => (M k).height) (pairCoordinates D M k p).1
    rw [lensesHeight_on _ _ (pairAttachingRegion_disjoint D) k
      ⟨_,pairCoordinates_mem D M k p⟩]
    rw [modelOnPair_top]
    change _ = _ ↔ 1 + (modelOnPair D M k p).val.2 = 1 + _
    exact ⟨fun h => congrArg (fun u : ℝ => 1+u) h,fun h => add_left_cancel h⟩

theorem modelProductHomeomorph_lower (x : Z.lower) :
    modelProductHomeomorph D M ⟨x.val,Z.lower_in x.property⟩ = (x,0) := by
  have heq : pairAtlasMap D (.inl (x,0)) = ⟨x.val,Z.lower_in x.property⟩ :=
    Subtype.ext (D.base_lower x)
  rw [← heq,modelProductHomeomorph_atlas]
  exact absorbLenses_lower _ _ _ _ _ _ x

theorem modelProductHomeomorph_side (x : Z.side) :
    ((modelProductHomeomorph D M ⟨x.val,Z.side_in x.property⟩).1.val,
      (modelProductHomeomorph D M ⟨x.val,Z.side_in x.property⟩).2) =
    ((Z.side_chart x).1.val,(Z.side_chart x).2) := by
  let b : Z.lower × unitInterval :=
    (edgeLower Z (Z.side_chart x).1,(Z.side_chart x).2)
  have heq : pairAtlasMap D (.inl b) = ⟨x.val,Z.side_in x.property⟩ :=
    Subtype.ext (D.base_side x)
  have hside : b.1.val ∈ Z.side := by
    have h := (Z.side_chart x).1.property
    have h' : (Z.side_chart x).1.val ∈ Z.side ∩ Z.lower := Z.edge_eq ▸ h
    exact h'.1
  have hoff : ∀ k, b.1 ∉ pairAttachingRegion D k := by
    intro k hk
    exact pairAttachingRegion_off_side D k ⟨b.1,hk⟩ hside
  rw [← heq,modelProductHomeomorph_atlas]
  have hf := absorbLenses_off (pairAttachingRegion D) (fun k => (M k).height)
    (pairAttachingRegion_closed D) (pairAttachingRegion_disjoint D) (fun k => (M k).nonneg)
    (fun k x hx => ((M k).zero_iff x).2 hx) (atlasLensCoordinates D M (.inl b)) hoff
  apply Prod.ext
  · exact congrArg (fun p : Z.lower × ℝ => p.1.val) hf
  · apply Subtype.ext
    exact congrArg (fun p : Z.lower × ℝ => p.2) hf

/-- The whole marked product, conditional only on the individual frozen C2 models. -/
def triadProductOfPairModels : TriadProduct Z where
  e := modelProductHomeomorph D M
  lower := modelProductHomeomorph_lower D M
  upper := modelProductHomeomorph_upper D M
  side := modelProductHomeomorph_side D M

/-- C5: no existence or whole-carrier assembly is hidden in the C2 hypothesis. -/
theorem cancellationProduct_of_pairModel : PairModelStatement → cancellationProductTarget := by
  intro h P _ _ _ U Z c D
  exact ⟨triadProductOfPairModels D (fun k => Classical.choice (h Z c D k))⟩
end Poincare4D.Section10H6
