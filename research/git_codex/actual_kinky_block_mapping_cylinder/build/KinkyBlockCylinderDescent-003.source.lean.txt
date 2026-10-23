import KinkyBlockCylinderMap
import PlumbingCylinderTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualKinkyBlockMappingCylinder
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology
open ActualReembeddingContract
open ActualPlumbingMappingCylinder (PositiveTime unitTime)
variable {n : ℕ}

def positiveRay (sign : Fin n → Bool) (p : PositiveBoundary sign × PositiveTime) : Block sign :=
  blockRay sign (p.1,unitTime p.2)

theorem blockRay_positive (sign : Fin n → Bool) (b : PositiveBoundary sign) (t : I)
    (ht : t ≠ 0) :
    ∃ s : PositiveTime, unitTime s = t ∧ positiveRay sign (b,s) = blockRay sign (b,t) := by
  have hpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (fun h => ht (Subtype.ext h.symm))
  exact ⟨⟨t.val,hpos,t.property.2⟩,rfl,rfl⟩

/-- Internal descent lemma. Its positive-time geometric hypotheses are proved
from the original local and outside cylinder suppliers in the actual consumer. -/
theorem blockRealization_injective_of_positive (sign : Fin n → Bool)
    (hinj : Injective (positiveRay sign))
    (haway : ∀ p, positiveRay sign p ∉ range (FiniteKinkCore.coreDisk sign)) :
    Injective (blockRealization sign) := by
  have hzero (b : PositiveBoundary sign) (t : I) (c : ActualCore sign)
      (h : blockRay sign (b,t) = c.val) : t = 0 := by
    by_contra ht
    obtain ⟨s,hs,he⟩ := blockRay_positive sign b t ht
    exact haway (b,s) ((he.trans h).symm ▸ c.property)
  intro x y h
  obtain ⟨x,rfl⟩ := Quot.exists_rep x
  obtain ⟨y,rfl⟩ := Quot.exists_rep y
  rcases x with x | x <;> rcases y with y | y
  · change blockRay sign x = blockRay sign y at h
    rcases x with ⟨b,s⟩
    rcases y with ⟨c,t⟩
    by_cases hs : s = 0
    · subst s
      have ht : t = 0 := hzero c t (blockProjection sign b) (by simpa using h.symm)
      subst t
      change mappingCylinderProduct (blockProjection sign) (b,0) =
        mappingCylinderProduct (blockProjection sign) (c,0)
      rw [mappingCylinder_seam,mappingCylinder_seam]
      exact congrArg (mappingCylinderOriginal (blockProjection sign))
        (Subtype.ext (by simpa using h))
    · have ht : t ≠ 0 := by
        intro ht
        subst t
        exact hs (hzero b s (blockProjection sign c) (by simpa using h))
      obtain ⟨s',hs',heS⟩ := blockRay_positive sign b s hs
      obtain ⟨t',ht',heT⟩ := blockRay_positive sign c t ht
      have he := hinj (heS.trans (h.trans heT.symm))
      have hbc : b = c := congrArg Prod.fst he
      have hst := congrArg (fun p : PositiveBoundary sign × PositiveTime => unitTime p.2) he
      rw [hs',ht'] at hst
      exact congrArg (mappingCylinderProduct (blockProjection sign)) (Prod.ext hbc hst)
  · change blockRay sign x = y.val at h
    apply (mappingCylinder_product_eq_original_iff (blockProjection sign) x y).mpr
    have ht := hzero x.1 x.2 y h
    have hx : x = (x.1,0) := Prod.ext rfl ht
    rw [hx] at h
    exact ⟨ht,Subtype.ext (by simpa using h)⟩
  · change x.val = blockRay sign y at h
    symm
    apply (mappingCylinder_product_eq_original_iff (blockProjection sign) y x).mpr
    have ht := hzero y.1 y.2 x h.symm
    have hy : y = (y.1,0) := Prod.ext rfl ht
    rw [hy] at h
    exact ⟨ht,Subtype.ext (by simpa using h.symm)⟩
  · change x.val = y.val at h
    exact congrArg (mappingCylinderOriginal (blockProjection sign)) (Subtype.ext h)

theorem blockRealization_surjective_of_positive (sign : Fin n → Bool)
    (hcover : ∀ x : Block sign, x ∉ range (FiniteKinkCore.coreDisk sign) →
      ∃ p, positiveRay sign p = x) : Surjective (blockRealization sign) := by
  intro x
  by_cases hx : x ∈ range (FiniteKinkCore.coreDisk sign)
  · exact ⟨mappingCylinderOriginal (blockProjection sign) ⟨x,hx⟩,rfl⟩
  · obtain ⟨p,hp⟩ := hcover x hx
    exact ⟨mappingCylinderProduct (blockProjection sign) (p.1,unitTime p.2),hp⟩

instance compactBlockMappingCylinder (sign : Fin n → Bool) :
    CompactSpace (MappingCylinder (blockProjection sign)) :=
  (isQuotientMap_adjunctionMk (fun a : PositiveBoundary sign => (a,(0:I)))
    (blockProjection sign)).surjective.compactSpace (continuous_adjunctionMk _ _)

def blockHomeomorphOfPositive (sign : Fin n → Bool)
    (hinj : Injective (positiveRay sign))
    (haway : ∀ p, positiveRay sign p ∉ range (FiniteKinkCore.coreDisk sign))
    (hcover : ∀ x : Block sign, x ∉ range (FiniteKinkCore.coreDisk sign) →
      ∃ p, positiveRay sign p = x) : MappingCylinder (blockProjection sign) ≃ₜ Block sign :=
  (isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨(blockRealization sign).continuous,(blockRealization sign).continuous.isClosedMap,
      blockRealization_injective_of_positive sign hinj haway,
      blockRealization_surjective_of_positive sign hcover⟩).homeomorph

@[simp] theorem blockHomeomorphOfPositive_apply (sign : Fin n → Bool)
    (hinj : Injective (positiveRay sign))
    (haway : ∀ p, positiveRay sign p ∉ range (FiniteKinkCore.coreDisk sign))
    (hcover : ∀ x : Block sign, x ∉ range (FiniteKinkCore.coreDisk sign) →
      ∃ p, positiveRay sign p = x) (x : MappingCylinder (blockProjection sign)) :
    blockHomeomorphOfPositive sign hinj haway hcover x = blockRealization sign x := rfl

end Poincare4D.ActualKinkyBlockMappingCylinder
