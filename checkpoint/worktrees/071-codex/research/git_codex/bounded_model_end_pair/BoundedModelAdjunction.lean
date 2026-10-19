import BoundedAttachingFace
import OriginalLowerSupport

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped NNReal
namespace Poincare4D.BoundedModelEndPair
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open PositiveConeGauge PositiveConeCompactCollar EndRoundingSameCut CompactLowerNormalExtension

variable {n k : ℕ} (hk : k≤n) (c ε : ℝ) (hε : 0<ε)
variable (C : Config) (D : ℝ) (hD : 0<D)

/-- The entire closed original attaching face is identified with the actual
target attaching face. All corners are retained by the subtype restriction. -/
def boundedAttachingFaceHomeomorph :
    OriginalFace hk c ε C.r₀ C.h ≃ₜ
      {z : halfEllipsoid hk ε C.r₁ // z.1∈lowerCone hk c ε} :=
  (actualRectangularCapHomeomorph hk ε C.r₀ C.h C.r₁ hε
    C.r₀_pos C.h_pos C.r₁_pos).subtype fun z =>
      (comparisonCell_lower_iff hk c ε C.r₀ C.h C.r₁ hε C.r₀_pos C.h_pos C.r₁_pos z).symm

theorem boundedAttachingFace_ambient (z : OriginalFace hk c ε C.r₀ C.h) :
    (boundedAttachingFaceHomeomorph hk c ε hε C z).1.1 =
      (lowerHomeomorph hk c ε hε C D hD 1 (originalAttaching hk c ε C.r₀ C.h z)).1 :=
  (bounded_original_attaching hk c ε hε C D hD z).symm

/-- Realization of the original cap, attached to the SAME original lower cone
by the compactly supported lower map. The cap map is the existing original
rectangle/ellipsoid producer. Its full attaching equation is proved, not input. -/
def boundedComparisonRealization :
    AdjunctionSpace (fun z : OriginalFace hk c ε C.r₀ C.h => z.1)
      (lowerHomeomorph hk c ε hε C D hD 1 ∘ originalAttaching hk c ε C.r₀ C.h) ≃ₜ
      (lowerCone hk c ε ∪ halfEllipsoid hk ε C.r₁ : Set (MorseModel n × ℝ)) := by
  letI : CompactSpace (OriginalCap hk ε C.r₀ C.h) :=
    isCompact_iff_compactSpace.mp (isCompact_rectangularCap hk ε hε C.r₀ C.h C.r₀_pos C.h_pos)
  let e := adjunctionHomeomorphUnionImage
    (fun z : OriginalFace hk c ε C.r₀ C.h => z.1)
    (lowerHomeomorph hk c ε hε C D hD 1 ∘ originalAttaching hk c ε C.r₀ C.h)
    (comparisonCell hk ε C.r₀ C.h C.r₁ hε C.r₀_pos C.h_pos C.r₁_pos)
    (bounded_original_attaching hk c ε hε C D hD)
    (comparisonCell_injective hk ε C.r₀ C.h C.r₁ hε C.r₀_pos C.h_pos C.r₁_pos)
    (continuous_comparisonCell hk ε C.r₀ C.h C.r₁ hε C.r₀_pos C.h_pos C.r₁_pos)
    (fun z hz => ⟨⟨z,(comparisonCell_lower_iff hk c ε C.r₀ C.h C.r₁ hε
      C.r₀_pos C.h_pos C.r₁_pos z).mp hz⟩,rfl⟩)
    (isClosed_lowerCone hk c ε)
  exact e.trans (Homeomorph.setCongr (by
    rw [range_comparisonCell hk ε C.r₀ C.h C.r₁ hε C.r₀_pos C.h_pos C.r₁_pos]))

/-- A produced relative end-pair homeomorphism of the literal closed unions.
Unlike the old raw gauge extension, its lower piece is compactly supported. -/
def boundedModelEndPairHomeomorph :
    (lowerCone hk c ε ∪ rectangularCap hk ε C.r₀ C.h : Set (MorseModel n × ℝ)) ≃ₜ
      (lowerCone hk c ε ∪ halfEllipsoid hk ε C.r₁ : Set (MorseModel n × ℝ)) :=
  (originalUnionRealization hk c ε C.r₀ C.h hε C.r₀_pos C.h_pos).symm.trans
    ((adjunctionHomeoOfLowerEquiv
      (fun z : OriginalFace hk c ε C.r₀ C.h => z.1)
      (originalAttaching hk c ε C.r₀ C.h)
      (lowerHomeomorph hk c ε hε C D hD 1)).symm.trans
        (boundedComparisonRealization hk c ε hε C D hD))

theorem boundedComparisonRealization_lower (z : lowerCone hk c ε) :
    boundedComparisonRealization hk c ε hε C D hD
      (adjunctionLower (lowerHomeomorph hk c ε hε C D hD 1 ∘
        originalAttaching hk c ε C.r₀ C.h) z) = ⟨z.1,Or.inl z.2⟩ := rfl

theorem boundedComparisonRealization_cell (z : OriginalCap hk ε C.r₀ C.h) :
    boundedComparisonRealization hk c ε hε C D hD
      (adjunctionCell (fun q : OriginalFace hk c ε C.r₀ C.h => q.1)
        (lowerHomeomorph hk c ε hε C D hD 1 ∘ originalAttaching hk c ε C.r₀ C.h) z) =
      ⟨comparisonCell hk ε C.r₀ C.h C.r₁ hε C.r₀_pos C.h_pos C.r₁_pos z,
        Or.inr (actualRectangularCapHomeomorph hk ε C.r₀ C.h C.r₁ hε
          C.r₀_pos C.h_pos C.r₁_pos z).2⟩ := rfl

theorem boundedModelEndPair_lower (z : lowerCone hk c ε) :
    boundedModelEndPairHomeomorph hk c ε hε C D hD ⟨z.1,Or.inl z.2⟩ =
      ⟨(lowerHomeomorph hk c ε hε C D hD 1 z).1,
        Or.inl (lowerHomeomorph hk c ε hε C D hD 1 z).2⟩ := by
  have hs := originalUnionRealization_lower hk c ε C.r₀ C.h hε C.r₀_pos C.h_pos z
  have hi : (originalUnionRealization hk c ε C.r₀ C.h hε C.r₀_pos C.h_pos).symm
      ⟨z.1,Or.inl z.2⟩ = adjunctionLower (originalAttaching hk c ε C.r₀ C.h) z := by
    rw [←hs,Homeomorph.symm_apply_apply]
  change boundedComparisonRealization hk c ε hε C D hD
    ((adjunctionHomeoOfLowerEquiv
      (fun q : OriginalFace hk c ε C.r₀ C.h => q.1)
      (originalAttaching hk c ε C.r₀ C.h)
      (lowerHomeomorph hk c ε hε C D hD 1)).symm
        ((originalUnionRealization hk c ε C.r₀ C.h hε C.r₀_pos C.h_pos).symm _)) = _
  rw [hi]
  exact boundedComparisonRealization_lower hk c ε hε C D hD
    (lowerHomeomorph hk c ε hε C D hD 1 z)

theorem boundedModelEndPair_cell (z : OriginalCap hk ε C.r₀ C.h) :
    boundedModelEndPairHomeomorph hk c ε hε C D hD ⟨z.1,Or.inr z.2⟩ =
      ⟨comparisonCell hk ε C.r₀ C.h C.r₁ hε C.r₀_pos C.h_pos C.r₁_pos z,
        Or.inr (actualRectangularCapHomeomorph hk ε C.r₀ C.h C.r₁ hε
          C.r₀_pos C.h_pos C.r₁_pos z).2⟩ := by
  have hs := originalUnionRealization_cell hk c ε C.r₀ C.h hε C.r₀_pos C.h_pos z
  have hi : (originalUnionRealization hk c ε C.r₀ C.h hε C.r₀_pos C.h_pos).symm
      ⟨z.1,Or.inr z.2⟩ = adjunctionCell (fun q : OriginalFace hk c ε C.r₀ C.h => q.1)
        (originalAttaching hk c ε C.r₀ C.h) z := by
    rw [←hs,Homeomorph.symm_apply_apply]
  change boundedComparisonRealization hk c ε hε C D hD
    ((adjunctionHomeoOfLowerEquiv
      (fun q : OriginalFace hk c ε C.r₀ C.h => q.1)
      (originalAttaching hk c ε C.r₀ C.h)
      (lowerHomeomorph hk c ε hε C D hD 1)).symm
        ((originalUnionRealization hk c ε C.r₀ C.h hε C.r₀_pos C.h_pos).symm _)) = _
  rw [hi]
  exact boundedComparisonRealization_cell hk c ε hε C D hD z

end Poincare4D.BoundedModelEndPair
