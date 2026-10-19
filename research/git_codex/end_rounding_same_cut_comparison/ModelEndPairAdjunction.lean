import CapAttachmentBoundary

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped NNReal
namespace Poincare4D.EndRoundingSameCut
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open PositiveConeGauge

variable {n k : ℕ} (hk : k≤n) (c ε R h r D : ℝ)
variable (hε : 0<ε) (hR : 0<R) (hh : 0<h) (hr : 0<r)

abbrev OriginalCap := rectangularCap hk ε R h
abbrev OriginalFace := {z : OriginalCap hk ε R h // z.1∈lowerCone hk c ε}

def originalAttaching (z : OriginalFace hk c ε R h) : lowerCone hk c ε := ⟨z.1.1,z.2⟩

def comparisonCell (z : OriginalCap hk ε R h) : MorseModel n × ℝ :=
  (actualRectangularCapHomeomorph hk ε R h r hε hR hh hr z).1

theorem comparisonCell_lower_iff (z : OriginalCap hk ε R h) :
    comparisonCell hk ε R h r hε hR hh hr z∈lowerCone hk c ε ↔ z.1∈lowerCone hk c ε := by
  change (capTransport hk ε hε (gaugeHomeomorph R h r hR hh hr 1)
    ⟨z.1,⟨z.2.1,z.2.2.2.2⟩⟩).1∈lowerCone hk c ε ↔ _
  exact capTransport_lower_iff hk c ε hε _ _

theorem original_attaching_comparison (z : OriginalFace hk c ε R h) :
    (actualLowerRectangleHomeomorph hk c ε R h r D hε hR hh hr
      (originalAttaching hk c ε R h z)).1 =
      comparisonCell hk ε R h r hε hR hh hr z.1 := by
  let q : filledCap hk ε := ⟨z.1.1,⟨z.1.2.1,z.1.2.2.2.2⟩⟩
  obtain ⟨u,w,hlo,hcap⟩:=boundary_representation hk c ε hε q z.2
  have hl : originalAttaching hk c ε R h z=boundaryLower hk c ε hε u w :=
    Subtype.ext hlo.symm
  rw [hl]
  change _=(capTransport hk ε hε (gaugeHomeomorph R h r hR hh hr 1) q).1
  rw [←hcap]
  exact actual_lower_cap_gluing hk c ε R h r D hε hR hh hr u w

theorem comparisonCell_injective :
    Injective (comparisonCell hk ε R h r hε hR hh hr) :=
  Subtype.val_injective.comp (actualRectangularCapHomeomorph hk ε R h r hε hR hh hr).injective

theorem continuous_comparisonCell : Continuous (comparisonCell hk ε R h r hε hR hh hr) :=
  continuous_subtype_val.comp (actualRectangularCapHomeomorph hk ε R h r hε hR hh hr).continuous

theorem range_comparisonCell :
    range (comparisonCell hk ε R h r hε hR hh hr)=halfEllipsoid hk ε r := by
  ext z
  constructor
  · rintro ⟨q,rfl⟩
    exact (actualRectangularCapHomeomorph hk ε R h r hε hR hh hr q).2
  · intro hz
    exact ⟨(actualRectangularCapHomeomorph hk ε R h r hε hR hh hr).symm ⟨z,hz⟩,
      congrArg Subtype.val ((actualRectangularCapHomeomorph hk ε R h r hε hR hh hr).apply_symm_apply ⟨z,hz⟩)⟩

def originalUnionRealization :
    AdjunctionSpace (fun z : OriginalFace hk c ε R h => z.1)
      (originalAttaching hk c ε R h) ≃ₜ
      (lowerCone hk c ε ∪ rectangularCap hk ε R h : Set (MorseModel n × ℝ)) := by
  letI : CompactSpace (OriginalCap hk ε R h) :=
    isCompact_iff_compactSpace.mp (isCompact_rectangularCap hk ε hε R h hR hh)
  let e:=adjunctionHomeomorphUnionImage
    (fun z : OriginalFace hk c ε R h => z.1) (originalAttaching hk c ε R h)
    (fun z : OriginalCap hk ε R h => z.1) (fun _ => rfl)
    Subtype.val_injective continuous_subtype_val
    (fun z hz => ⟨⟨z,hz⟩,rfl⟩) (isClosed_lowerCone hk c ε)
  have hs : range (fun z : OriginalCap hk ε R h => z.1)=rectangularCap hk ε R h := by
    ext z; constructor
    · rintro ⟨q,rfl⟩; exact q.2
    · intro hz; exact ⟨⟨z,hz⟩,rfl⟩
  exact e.trans (Homeomorph.setCongr (by rw [hs]))

def comparisonUnionRealization :
    AdjunctionSpace (fun z : OriginalFace hk c ε R h => z.1)
      (actualLowerRectangleHomeomorph hk c ε R h r D hε hR hh hr ∘
        originalAttaching hk c ε R h) ≃ₜ
      (lowerCone hk c ε ∪ halfEllipsoid hk ε r : Set (MorseModel n × ℝ)) := by
  letI : CompactSpace (OriginalCap hk ε R h) :=
    isCompact_iff_compactSpace.mp (isCompact_rectangularCap hk ε hε R h hR hh)
  let e:=adjunctionHomeomorphUnionImage
    (fun z : OriginalFace hk c ε R h => z.1)
    (actualLowerRectangleHomeomorph hk c ε R h r D hε hR hh hr ∘ originalAttaching hk c ε R h)
    (comparisonCell hk ε R h r hε hR hh hr)
    (original_attaching_comparison hk c ε R h r D hε hR hh hr)
    (comparisonCell_injective hk ε R h r hε hR hh hr)
    (continuous_comparisonCell hk ε R h r hε hR hh hr)
    (fun z hz => ⟨⟨z,(comparisonCell_lower_iff hk c ε R h r hε hR hh hr z).mp hz⟩,rfl⟩)
    (isClosed_lowerCone hk c ε)
  exact e.trans (Homeomorph.setCongr (by rw [range_comparisonCell hk ε R h r hε hR hh hr]))

/-- Complete model pair comparison for the literal original rectangular
half-cap and the combined half-ellipsoid, obtained from the proved positive
cone isotopy, lower normal collar and actual attaching equation.
The raw gauge is not compactly supported, so finite original-chart patching
requires the separate radial support collar. -/
def modelEndPairHomeomorph :
    (lowerCone hk c ε ∪ rectangularCap hk ε R h : Set (MorseModel n × ℝ)) ≃ₜ
      (lowerCone hk c ε ∪ halfEllipsoid hk ε r : Set (MorseModel n × ℝ)) :=
  (originalUnionRealization hk c ε R h hε hR hh).symm.trans
    ((adjunctionHomeoOfLowerEquiv
      (fun z : OriginalFace hk c ε R h => z.1)
      (originalAttaching hk c ε R h)
      (actualLowerRectangleHomeomorph hk c ε R h r D hε hR hh hr)).symm.trans
      (comparisonUnionRealization hk c ε R h r D hε hR hh hr))

end Poincare4D.EndRoundingSameCut
