import PositiveRayOpenTarget
import PositiveRayOpenRaw

/-! Proof of CL-ACTUAL-POSITIVE-RAY-OPEN: the EXISTING positive ray of the ORIGINAL block is an open embedding onto
the complement of the original core.

Route (NO injectivity of the projection is assumed):
- root's `blockRay` is continuous on the compact `PositiveBoundary × I` (root `compactPositive`) into the T2 original
  quotient, hence a CLOSED map;
- its full preimage of the open core complement `V` is EXACTLY the positive times (root `blockRay_zero`,
  `blockRay_positive`, `positiveRay_away`);
- its restriction there is a continuous CLOSED bijection onto `V` (root `positiveRay_injective`, `positiveRay_cover`),
  hence a homeomorphism;
- compose with the embedding `(0,1] ↪ I`; the range is `V`, which is open;
- `positiveRay` is literally the actual presentation's positive product chart (`rfl`), and pulling back by
  `realization.symm` makes the ordinary mapping-cylinder positive product part an open embedding. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualPositiveRayOpenProof
open Set Topology Function unitInterval
open DifferentialGeometry.Topology
open ActualReembeddingContract
open ActualPlumbingMappingCylinder (PositiveTime unitTime)
open ActualKinkyBlockMappingCylinder (positiveRay blockRay blockProjection)
open ActualPositiveRayOpenNext
variable {n : ℕ}

/-- The complement of the ORIGINAL core. -/
def coreCompl (sign : Fin n → Bool) : Set (Block sign) := (range (FiniteKinkCore.coreDisk sign))ᶜ

theorem isOpen_coreCompl (sign : Fin n → Bool) : IsOpen (coreCompl sign) :=
  (isCompact_range (FiniteKinkCore.coreDisk sign).continuous).isClosed.isOpen_compl

theorem range_positiveRay (sign : Fin n → Bool) : range (positiveRay sign) = coreCompl sign := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ActualKinkyBlockMappingCylinder.positiveRay_away sign p
  · intro hx
    exact ActualKinkyBlockMappingCylinder.positiveRay_cover sign x hx

/-- The time inclusion `(0,1] ↪ I` paired with the identity of the positive boundary. -/
def timeIn (sign : Fin n → Bool) (p : PositiveBoundary sign × PositiveTime) : PositiveBoundary sign × I :=
  (p.1, unitTime p.2)

theorem isEmbedding_timeIn (sign : Fin n → Bool) : IsEmbedding (timeIn sign) := by
  have hu : IsEmbedding unitTime :=
    (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp IsEmbedding.subtypeVal
  exact IsEmbedding.id.prodMap hu

/-- The full preimage of the core complement is EXACTLY the positive times. -/
theorem mem_preimage_iff (sign : Fin n → Bool) (x : PositiveBoundary sign × I) :
    x ∈ blockRay sign ⁻¹' coreCompl sign ↔ x.2 ≠ 0 := by
  constructor
  · intro hx h0
    apply hx
    have he : blockRay sign x = (blockProjection sign x.1).val := by
      rw [show x = (x.1, (0 : I)) from Prod.ext rfl h0]
      exact ActualKinkyBlockMappingCylinder.blockRay_zero sign x.1
    rw [he]
    exact (blockProjection sign x.1).property
  · intro ht
    obtain ⟨s, -, hs⟩ := ActualKinkyBlockMappingCylinder.blockRay_positive sign x.1 x.2 ht
    change blockRay sign (x.1, x.2) ∈ coreCompl sign
    rw [← hs]
    exact ActualKinkyBlockMappingCylinder.positiveRay_away sign (x.1, s)

theorem timeIn_mem (sign : Fin n → Bool) (p : PositiveBoundary sign × PositiveTime) :
    timeIn sign p ∈ blockRay sign ⁻¹' coreCompl sign := by
  rw [mem_preimage_iff]
  intro h
  have h0 : ((unitTime p.2 : I) : ℝ) = 0 := congrArg Subtype.val h
  exact (ne_of_gt p.2.2.1) h0

theorem exists_timeIn (sign : Fin n → Bool) (x : PositiveBoundary sign × I) (hx : x.2 ≠ 0) :
    ∃ p, timeIn sign p = x := by
  have hpos : 0 < (x.2 : ℝ) := lt_of_le_of_ne x.2.2.1 (fun h => hx (Subtype.ext h.symm))
  exact ⟨(x.1, ⟨x.2, hpos, x.2.2.2⟩), rfl⟩

/-- The positive-time restriction of the block ray, onto the core complement. -/
def restricted (sign : Fin n → Bool) :
    blockRay sign ⁻¹' coreCompl sign → coreCompl sign :=
  (coreCompl sign).restrictPreimage (blockRay sign)

theorem isHomeomorph_restricted (sign : Fin n → Bool) : IsHomeomorph (restricted sign) := by
  apply isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
  refine ⟨(blockRay sign).continuous.restrictPreimage,
    ((blockRay sign).continuous.isClosedMap).restrictPreimage _, ?_, ?_⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    obtain ⟨p, rfl⟩ := exists_timeIn sign x ((mem_preimage_iff sign x).mp hx)
    obtain ⟨q, rfl⟩ := exists_timeIn sign y ((mem_preimage_iff sign y).mp hy)
    have he : positiveRay sign p = positiveRay sign q := congrArg Subtype.val hxy
    exact Subtype.ext (congrArg (timeIn sign) (ActualKinkyBlockMappingCylinder.positiveRay_injective sign he))
  · rintro ⟨v, hv⟩
    obtain ⟨p, hp⟩ := ActualKinkyBlockMappingCylinder.positiveRay_cover sign v hv
    exact ⟨⟨timeIn sign p, timeIn_mem sign p⟩, Subtype.ext hp⟩

theorem isOpenEmbedding_positiveRay (sign : Fin n → Bool) : IsOpenEmbedding (positiveRay sign) := by
  let g : PositiveBoundary sign × PositiveTime → blockRay sign ⁻¹' coreCompl sign :=
    fun p => ⟨timeIn sign p, timeIn_mem sign p⟩
  have hg : IsEmbedding g :=
    (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp (isEmbedding_timeIn sign)
  have heq : positiveRay sign = Subtype.val ∘ restricted sign ∘ g := rfl
  have hemb : IsEmbedding (positiveRay sign) := by
    rw [heq]
    exact (IsEmbedding.subtypeVal.comp (isHomeomorph_restricted sign).isEmbedding).comp hg
  refine ⟨hemb, ?_⟩
  rw [range_positiveRay]
  exact isOpen_coreCompl sign

theorem positiveRay_eq_presentation (sign : Fin n → Bool) (p : PositiveBoundary sign × PositiveTime) :
    positiveRay sign p = (ActualKinkyBlockMappingCylinder.blockPresentation sign).realization
      (mappingCylinderProduct (blockProjection sign) (p.1, unitTime p.2)) := rfl

theorem isOpenEmbedding_cylinderProduct (sign : Fin n → Bool) :
    IsOpenEmbedding (fun p : PositiveBoundary sign × PositiveTime =>
      mappingCylinderProduct (blockProjection sign) (p.1, unitTime p.2)) := by
  have heq : (fun p : PositiveBoundary sign × PositiveTime =>
      mappingCylinderProduct (blockProjection sign) (p.1, unitTime p.2)) =
      (ActualKinkyBlockMappingCylinder.blockPresentation sign).realization.symm ∘ positiveRay sign := by
    funext p
    rw [Function.comp_apply, positiveRay_eq_presentation, Homeomorph.symm_apply_apply]
  rw [heq]
  exact (ActualKinkyBlockMappingCylinder.blockPresentation sign).realization.symm.isOpenEmbedding.comp
    (isOpenEmbedding_positiveRay sign)

theorem positiveRayOpenTarget_holds : positiveRayOpenTarget :=
  ⟨fun _ sign => isOpenEmbedding_positiveRay sign,
   fun _ sign => range_positiveRay sign,
   fun _ sign p => positiveRay_eq_presentation sign p,
   fun _ sign => isOpenEmbedding_cylinderProduct sign⟩

/-- The exact frozen raw consumer, applied to the real producer. -/
theorem exact_consumer : positiveRayOpenTarget := exactRaw positiveRayOpenTarget_holds

end Poincare4D.ActualPositiveRayOpenProof

#print axioms Poincare4D.ActualPositiveRayOpenProof.positiveRayOpenTarget_holds
