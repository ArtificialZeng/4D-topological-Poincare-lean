import EndAdjunctionStarter

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical BigOperators
namespace Poincare4D.EndAdjunctionStarter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open CommonEndCutProducer AllStrataCommonCut HCCommonEndCutContract ActualJointRoundingContract
open ActualBoundedEndPair ActualNativeRegionContainment ActualFiniteEndPairPasting
open ActualThreeStratumJointPatch

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}
variable (A : JointRoundings F c η)

/-- Actual continuity/smoothness of the retained-interior baseline is a
producer from the original function and original correction slices. It is
not a new unexplained premise of the adjunction comparison. -/
theorem interiorBaseline_smooth
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g) :
    ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ (interiorBaseline A) := by
  let := indexFintype F c
  unfold interiorBaseline
  refine hg.add (ContMDiff.sum (fun i _ => ?_))
  rcases i with p|i
  · exact (correction_native_smooth A hg (.inl p)).comp
      (contMDiff_id.prodMk contMDiff_const)
  · exact contMDiff_const

/-- CP3: the genuine original-end adjunction quotient is homeomorphic to
the literal source already consumed by the actual end-cell pasting.
The original interior corrections remain in the actual lower copy. -/
def endAdjunctionUnionHomeomorph
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g) :
    endAdjunction A ≃ₜ endAttachmentSource A :=
  (adjunctionHomeomorphUnionImage (endInclusion A) (endAttaching A) (endCellMap A)
    (fun _ => rfl) (endCellMap_injective A) (continuous_endCellMap A)
    (fun q hq => ⟨⟨q,(endCellMap_face_iff A q).mp hq⟩,rfl⟩)
    (isClosed_le (interiorBaseline_smooth A hg).continuous continuous_const)).trans
      (Homeomorph.setCongr (by rw [range_endCellMap]; rfl))

theorem endAdjunctionUnionHomeomorph_lower
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (x : endLower A) :
    (endAdjunctionUnionHomeomorph A hg (endLowerCopy A x)).val=x.val :=
  congrArg Subtype.val (adjunctionHomeomorphUnionImage_lower (endInclusion A) (endAttaching A)
    (endCellMap A) (fun _ => rfl) (endCellMap_injective A) (continuous_endCellMap A)
    (fun q hq => ⟨⟨q,(endCellMap_face_iff A q).mp hq⟩,rfl⟩)
    (isClosed_le (interiorBaseline_smooth A hg).continuous continuous_const) x)

theorem endAdjunctionUnionHomeomorph_cell
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (q : endCells A) :
    (endAdjunctionUnionHomeomorph A hg (endCellCopy A q)).val=endCellMap A q := rfl

theorem endAdjunctionUnionHomeomorph_trace
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (Q : Set (CappedCylinder (U:Set P))) (z : endAdjunction A) :
    (endAdjunctionUnionHomeomorph A hg z).val∈Q ↔
      (∃x : endLower A, x.val∈Q ∧ z=endLowerCopy A x) ∨
      (∃q : endCells A, endCellMap A q∈Q ∧ z=endCellCopy A q) := by
  constructor
  · intro hz
    obtain ⟨q,rfl⟩ := Quot.exists_rep z
    rcases q with q|x
    · exact Or.inr ⟨q,hz,rfl⟩
    · exact Or.inl ⟨x,hz,rfl⟩
  · rintro (⟨x,hx,rfl⟩|⟨q,hq,rfl⟩)
    · simpa only [endAdjunctionUnionHomeomorph_lower] using hx
    · simpa only [endAdjunctionUnionHomeomorph_cell] using hq

end Poincare4D.EndAdjunctionStarter
