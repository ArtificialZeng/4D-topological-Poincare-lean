import HalfPlaneRetraction

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualLensSourceComplementRetraction
open Set Topology
open scoped Classical
open ActualWholeWhitneyBoundarySection ActualPrescribedFramingConsumerSpec
open ActualGlobalBoundaryTwistInsertion
open WholeWhitneyCollar

variable {τ ε : ℝ}

theorem lens_inverse_nonneg (he : 0 < ε) (z : complexLens) :
    0 ≤ (inverseSource τ ε z.val).2 := by
  apply source_lens_side he
  rw [source_inverse he]
  exact z.property

def lensHalf (he : 0 < ε) (z : complexLens) : HalfPlane :=
  ⟨inverseSource τ ε z.val, lens_inverse_nonneg he z⟩

theorem continuous_lensHalf (he : 0 < ε) : Continuous (lensHalf (τ := τ) he) := by
  apply Continuous.subtype_mk
  exact (inverseSource_smooth τ ε).continuous.comp continuous_subtype_val

theorem inverse_outside_iff (he : 0 < ε) (z : complexLens) :
    inverseSource τ ε z.val ∈ outside ↔ z ∈ OriginalComplement τ ε := by
  constructor
  · intro ho hz
    obtain ⟨q, hq, heq⟩ := hz
    change sourceMap τ ε q = z.val at heq
    have hi : inverseSource τ ε z.val = q := by rw [← heq, inverse_source he]
    rw [hi] at ho
    rcases ho with h | h | h
    · exact (not_le.mpr hq.1) h
    · exact (not_le.mpr hq.2.1) h
    · exact (not_le.mpr hq.2.2.2) h
  · intro hz
    by_contra ho
    change ¬ ( (inverseSource τ ε z.val).1 ≤ 0 ∨
      1 ≤ (inverseSource τ ε z.val).1 ∨ 2 ≤ (inverseSource τ ε z.val).2) at ho
    push Not at ho
    apply hz
    refine ⟨inverseSource τ ε z.val, ⟨ho.1, ho.2.1, lens_inverse_nonneg he z, ho.2.2⟩, ?_⟩
    exact source_inverse he z.val

def lensPoint (he : 0 < ε) (z : complexLens) : ℂ :=
  sourceMap τ ε (halfPoint (lensHalf (τ := τ) he z))

theorem lensPoint_mem (he : 0 < ε)
    (hr : ∀ q ∈ ClosedBoundaryTwistPatch.rectangle, sourceMap τ ε q ∈ complexLens)
    (z : complexLens) : lensPoint (τ := τ) he z ∈ complexLens := by
  unfold lensPoint halfPoint
  split_ifs with h
  · exact hr _ (ActualThreeSideFrameExtension.retractPoint_mem ⟨_, h⟩)
  · rw [show (lensHalf (τ := τ) he z).val = inverseSource τ ε z.val from rfl, source_inverse he]
    exact z.property

def lensResult (he : 0 < ε)
    (hr : ∀ q ∈ ClosedBoundaryTwistPatch.rectangle, sourceMap τ ε q ∈ complexLens)
    (z : complexLens) : complexLens := ⟨lensPoint (τ := τ) he z, lensPoint_mem he hr z⟩

theorem lensResult_outside (he : 0 < ε)
    (hr : ∀ q ∈ ClosedBoundaryTwistPatch.rectangle, sourceMap τ ε q ∈ complexLens)
    (z : complexLens) : lensResult he hr z ∈ OriginalComplement τ ε := by
  apply (inverse_outside_iff he _).mp
  change inverseSource τ ε (sourceMap τ ε (halfPoint (lensHalf (τ := τ) he z))) ∈ outside
  rw [inverse_source he]
  exact halfPoint_outside _

def lensRetract (he : 0 < ε)
    (hr : ∀ q ∈ ClosedBoundaryTwistPatch.rectangle, sourceMap τ ε q ∈ complexLens)
    (z : complexLens) : OriginalComplement τ ε :=
  ⟨lensResult he hr z, lensResult_outside he hr z⟩

theorem continuous_lensRetract (he : 0 < ε)
    (hr : ∀ q ∈ ClosedBoundaryTwistPatch.rectangle, sourceMap τ ε q ∈ complexLens) :
    Continuous (lensRetract he hr) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (sourceMap_smooth τ ε).continuous.comp (continuous_halfPoint.comp (continuous_lensHalf (τ := τ) he))

theorem lensRetract_fixed (he : 0 < ε)
    (hr : ∀ q ∈ ClosedBoundaryTwistPatch.rectangle, sourceMap τ ε q ∈ complexLens)
    (z : OriginalComplement τ ε) : lensRetract he hr z.val = z := by
  apply Subtype.ext
  apply Subtype.ext
  change sourceMap τ ε (halfPoint (lensHalf (τ := τ) he z.val)) = z.val.val
  rw [halfPoint_fixed _ ((inverse_outside_iff he z.val).mpr z.property)]
  exact source_inverse he z.val.val

theorem lensComplementRetractionTarget_holds : lensComplementRetractionTarget := by
  intro τ ε he hr
  exact ⟨lensRetract he hr, continuous_lensRetract he hr, lensRetract_fixed he hr⟩

theorem lensComplementRetractionTarget_expanded :
    ∀ (τ ε : ℝ), 0 < ε →
      (∀ q ∈ ClosedBoundaryTwistPatch.rectangle, sourceMap τ ε q ∈ complexLens) →
      ∃ R : complexLens → OriginalComplement τ ε,
        Continuous R ∧ ∀ z : OriginalComplement τ ε, R z.val = z :=
  lensComplementRetractionTarget_holds

end Poincare4D.ActualLensSourceComplementRetraction
