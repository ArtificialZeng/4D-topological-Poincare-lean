import ModelEndPairAdjunction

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

theorem originalUnionRealization_lower (z : lowerCone hk c ε) :
    originalUnionRealization hk c ε R h hε hR hh
      (adjunctionLower (originalAttaching hk c ε R h) z) =
      ⟨z.1,Or.inl z.2⟩ := rfl

theorem originalUnionRealization_cell (z : OriginalCap hk ε R h) :
    originalUnionRealization hk c ε R h hε hR hh
      (adjunctionCell (fun q : OriginalFace hk c ε R h => q.1)
        (originalAttaching hk c ε R h) z) =
      ⟨z.1,Or.inr z.2⟩ := rfl

theorem comparisonUnionRealization_lower (z : lowerCone hk c ε) :
    comparisonUnionRealization hk c ε R h r D hε hR hh hr
      (adjunctionLower
        (actualLowerRectangleHomeomorph hk c ε R h r D hε hR hh hr ∘
          originalAttaching hk c ε R h) z) = ⟨z.1,Or.inl z.2⟩ := rfl

theorem comparisonUnionRealization_cell (z : OriginalCap hk ε R h) :
    comparisonUnionRealization hk c ε R h r D hε hR hh hr
      (adjunctionCell (fun q : OriginalFace hk c ε R h => q.1)
        (actualLowerRectangleHomeomorph hk c ε R h r D hε hR hh hr ∘
          originalAttaching hk c ε R h) z) =
      ⟨comparisonCell hk ε R h r hε hR hh hr z,
        Or.inr (actualRectangularCapHomeomorph hk ε R h r hε hR hh hr z).2⟩ := rfl

theorem modelEndPair_lower (z : lowerCone hk c ε) :
    modelEndPairHomeomorph hk c ε R h r D hε hR hh hr ⟨z.1,Or.inl z.2⟩ =
      ⟨(actualLowerRectangleHomeomorph hk c ε R h r D hε hR hh hr z).1,
        Or.inl (actualLowerRectangleHomeomorph hk c ε R h r D hε hR hh hr z).2⟩ := by
  have hs := originalUnionRealization_lower hk c ε R h hε hR hh z
  have hi : (originalUnionRealization hk c ε R h hε hR hh).symm ⟨z.1,Or.inl z.2⟩=
      adjunctionLower (originalAttaching hk c ε R h) z := by
    rw [←hs,Homeomorph.symm_apply_apply]
  change comparisonUnionRealization hk c ε R h r D hε hR hh hr
    ((adjunctionHomeoOfLowerEquiv
      (fun q : OriginalFace hk c ε R h => q.1) (originalAttaching hk c ε R h)
      (actualLowerRectangleHomeomorph hk c ε R h r D hε hR hh hr)).symm
      ((originalUnionRealization hk c ε R h hε hR hh).symm _))=_
  rw [hi]
  exact comparisonUnionRealization_lower hk c ε R h r D hε hR hh hr
    (actualLowerRectangleHomeomorph hk c ε R h r D hε hR hh hr z)

theorem modelEndPair_cell (z : OriginalCap hk ε R h) :
    modelEndPairHomeomorph hk c ε R h r D hε hR hh hr ⟨z.1,Or.inr z.2⟩ =
      ⟨comparisonCell hk ε R h r hε hR hh hr z,
        Or.inr (actualRectangularCapHomeomorph hk ε R h r hε hR hh hr z).2⟩ := by
  have hs := originalUnionRealization_cell hk c ε R h hε hR hh z
  have hi : (originalUnionRealization hk c ε R h hε hR hh).symm ⟨z.1,Or.inr z.2⟩=
      adjunctionCell (fun q : OriginalFace hk c ε R h => q.1) (originalAttaching hk c ε R h) z := by
    rw [←hs,Homeomorph.symm_apply_apply]
  change comparisonUnionRealization hk c ε R h r D hε hR hh hr
    ((adjunctionHomeoOfLowerEquiv
      (fun q : OriginalFace hk c ε R h => q.1) (originalAttaching hk c ε R h)
      (actualLowerRectangleHomeomorph hk c ε R h r D hε hR hh hr)).symm
      ((originalUnionRealization hk c ε R h hε hR hh).symm _))=_
  rw [hi]
  exact comparisonUnionRealization_cell hk c ε R h r D hε hR hh hr z

theorem comparisonCell_end_iff (z : OriginalCap hk ε R h) :
    (comparisonCell hk ε R h r hε hR hh hr z).2=0 ↔ z.1.2=0 := by
  let q : filledCap hk ε := ⟨z.1,⟨z.2.1,z.2.2.2.2⟩⟩
  have hp := capTransport_positive hk ε hε (gaugeHomeomorph R h r hR hh hr 1) q
  have ht := congrArg (fun w : PositiveCoordinates (n-k) => (w.2:ℝ)) hp
  change ((capTransport hk ε hε (gaugeHomeomorph R h r hR hh hr 1) q).1).2=0 ↔ _
  change (capTransport hk ε hε (gaugeHomeomorph R h r hR hh hr 1) q).1.2=
    ((forward R h r 1 (capPositive hk ε q)).2:ℝ) at ht
  rw [ht,NNReal.coe_eq_zero,forward_boundary_iff R h r hR hh hr]
  exact NNReal.coe_eq_zero.symm

theorem modelEndPair_end_iff
    (z : (lowerCone hk c ε ∪ rectangularCap hk ε R h : Set (MorseModel n × ℝ))) :
    (modelEndPairHomeomorph hk c ε R h r D hε hR hh hr z).1.2=0 ↔ z.1.2=0 := by
  rcases z.2 with hz|hz
  · have hm:=congrArg (fun q : (lowerCone hk c ε ∪ halfEllipsoid hk ε r :
        Set (MorseModel n × ℝ)) => q.1.2)
      (modelEndPair_lower hk c ε R h r D hε hR hh hr ⟨z.1,hz⟩)
    change (modelEndPairHomeomorph hk c ε R h r D hε hR hh hr z).1.2=
      (actualLowerRectangleHomeomorph hk c ε R h r D hε hR hh hr ⟨z.1,hz⟩).1.2 at hm
    rw [hm]
    exact actualLowerRectangle_end_iff hk c ε R h r D hε hR hh hr ⟨z.1,hz⟩
  · have hm:=congrArg (fun q : (lowerCone hk c ε ∪ halfEllipsoid hk ε r :
        Set (MorseModel n × ℝ)) => q.1.2)
      (modelEndPair_cell hk c ε R h r D hε hR hh hr ⟨z.1,hz⟩)
    change (modelEndPairHomeomorph hk c ε R h r D hε hR hh hr z).1.2=
      (comparisonCell hk ε R h r hε hR hh hr ⟨z.1,hz⟩).2 at hm
    rw [hm]
    exact comparisonCell_end_iff hk ε R h r hε hR hh hr ⟨z.1,hz⟩

theorem modelEndPair_deep_fixed (hD : 0<D)
    (z : (lowerCone hk c ε ∪ rectangularCap hk ε R h : Set (MorseModel n × ℝ)))
    (ht : 0≤z.1.2) (hz : morseNormalForm hk c z.1.1+z.1.2≤c-ε-D/2) :
    (modelEndPairHomeomorph hk c ε R h r D hε hR hh hr z).1=z.1 := by
  have hl : z.1∈lowerCone hk c ε := ⟨ht,by linarith⟩
  have hdepth : D≤lowerDepth hk ε z.1 := by rw [lowerDepth_value hk c ε] at hz; linarith
  have hm:=congrArg (fun q : (lowerCone hk c ε ∪ halfEllipsoid hk ε r :
      Set (MorseModel n × ℝ)) => q.1)
    (modelEndPair_lower hk c ε R h r D hε hR hh hr ⟨z.1,hl⟩)
  change (modelEndPairHomeomorph hk c ε R h r D hε hR hh hr z).1=
    (actualLowerRectangleHomeomorph hk c ε R h r D hε hR hh hr ⟨z.1,hl⟩).1 at hm
  rw [actualLowerRectangle_deep_fixed hk c ε R h r D hε hR hh hr hD ⟨z.1,hl⟩ hdepth] at hm
  exact hm

end Poincare4D.EndRoundingSameCut
