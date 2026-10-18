import SignedClaspDiagram
import Poincare4D.Freedman.Casson.FiniteCancellation.FiniteSingleCancellation

/-! The independent model on the EXISTING complete original outer parameter
space. The only reused geometric inputs are the actual sign, radius, and
explicit coordinate/twist maps. Neither parentComparison nor any cap or
finitePair image enters the target's definition. The corrected candidate's
zero-linking interpretation is not asserted.

The downstream comparison is with SingleKinkCancellation.parentComparison
of the original corrected outer mark. Once relative recognition is actually
constructed, the existing adjunctionHomeomorph used by filledToReference
consumes its full generator seam equation. No such recognition is an input
or a claimed output of this file.
-/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.IndependentSignedClasp
open Set Metric Topology

def oneSign (negative : Bool) : Fin 1 → Bool := fun _ => negative

def parameterCoordinates : FiniteKinkPorts.OuterTorus 1 ≃ₜ Torus :=
  (FiniteOuterCoordinates.torusCoordinates 1 (1/100) (by norm_num)).trans
    (FiniteOuterTorusTwist.phaseCoordinate.prodCongr (Homeomorph.refl _))

theorem parameterCoordinates_circle (a : FiniteKinkPorts.OuterTorus 1) :
    (parameterCoordinates a).1 = FiniteOuterTorusTwist.phaseCoordinate
      (FiniteOuterCoordinates.circleCoordinate 1 a.1) := rfl

theorem parameterCoordinates_normal (a : FiniteKinkPorts.OuterTorus 1) :
    ((parameterCoordinates a).2:ℂ)=(2/25:ℝ) • (a.2:ℂ) := by
  change ((1/100:ℝ)/GlobalSelfPlumbing.normalRadius) • (a.2:ℂ)=_
  norm_num [GlobalSelfPlumbing.normalRadius]

def rawMark (negative : Bool) :
    C(FiniteKinkPorts.OuterTorus 1,StandardDottedComplement.Space (1/2)) :=
  (orientedTube negative).comp parameterCoordinates

def correctedParameter (negative : Bool) : FiniteKinkPorts.OuterTorus 1 ≃ₜ Torus :=
  (FiniteCorrectedOuterMark.markingTwist (oneSign negative)).trans parameterCoordinates

/-- An explicitly corrected candidate, not a certified preferred framing. -/
def correctedCandidate (negative : Bool) :
    C(FiniteKinkPorts.OuterTorus 1,StandardDottedComplement.Space (1/2)) :=
  (orientedTube negative).comp (correctedParameter negative)

theorem correction_value (negative : Bool) :
    FiniteCorrectedOuterMark.correction (oneSign negative)=if negative then 2 else -2 := by
  cases negative <;> simp [FiniteCorrectedOuterMark.correction,oneSign]

theorem correctedParameter_circle (negative : Bool) (a : FiniteKinkPorts.OuterTorus 1) :
    (correctedParameter negative a).1=FiniteOuterTorusTwist.phaseCoordinate
      (FiniteOuterCoordinates.circleCoordinate 1 a.1) := by
  change (parameterCoordinates (FiniteCorrectedOuterMark.markingTwist (oneSign negative) a)).1=_
  rw [parameterCoordinates_circle,FiniteCorrectedOuterMark.markingTwist_base]

/-- The entire original normal disk, including its center and rim, is
explicitly scaled and rotated. No equality restricted to the core is used. -/
theorem correctedParameter_normal (negative : Bool) (a : FiniteKinkPorts.OuterTorus 1) :
    ((correctedParameter negative a).2:ℂ)=(2/25:ℝ) •
      (((FiniteOuterTorusTwist.phaseCoordinate
        (FiniteOuterCoordinates.circleCoordinate 1 a.1))^
          (if negative then (2:ℤ) else -2):Circle)*(a.2:ℂ)) := by
  change ((parameterCoordinates (FiniteCorrectedOuterMark.markingTwist (oneSign negative) a)).2:ℂ)=_
  rw [parameterCoordinates_normal,FiniteCorrectedOuterMark.markingTwist_normal,correction_value]

theorem correctedParameter_normal_norm (negative : Bool) (a : FiniteKinkPorts.OuterTorus 1) :
    ‖((correctedParameter negative a).2:ℂ)‖=(2/25:ℝ)*‖(a.2:ℂ)‖ := by
  rw [correctedParameter_normal,norm_smul,norm_mul,Circle.norm_coe,one_mul]
  norm_num

theorem correctedParameter_rim_iff (negative : Bool) (a : FiniteKinkPorts.OuterTorus 1) :
    ‖((correctedParameter negative a).2:ℂ)‖=1/100 ↔
      ‖(a.2:ℂ)‖=GlobalSelfPlumbing.normalRadius := by
  rw [correctedParameter_normal_norm]
  change (2/25:ℝ)*‖(a.2:ℂ)‖=1/100 ↔ ‖(a.2:ℂ)‖=1/8
  constructor <;> intro h <;> linarith

theorem correctedCandidate_center (negative : Bool)
    (q : sphere (0:ℂ) (FiniteKinkPorts.outerRadius 1)) :
    correctedCandidate negative (q,GlobalPlumbingCore.normalZero)=
      curve negative (FiniteOuterTorusTwist.phaseCoordinate
        (FiniteOuterCoordinates.circleCoordinate 1 q)) := by
  change orientedTube negative (parameterCoordinates
    (FiniteCorrectedOuterMark.markingTwist (oneSign negative) (q,GlobalPlumbingCore.normalZero)))=_
  rw [FiniteCorrectedOuterMark.markingTwist_center]
  have he : parameterCoordinates (q,GlobalPlumbingCore.normalZero)=
      (FiniteOuterTorusTwist.phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 1 q),normalZero) := by
    refine Prod.ext rfl (Subtype.ext ?_)
    rw [parameterCoordinates_normal]
    simp [GlobalPlumbingCore.normalZero,normalZero]
  rw [he,orientedTube_center]

theorem isClosedEmbedding_rawMark (negative : Bool) : IsClosedEmbedding (rawMark negative) :=
  (isClosedEmbedding_orientedTube negative).comp parameterCoordinates.isClosedEmbedding

theorem isClosedEmbedding_correctedCandidate (negative : Bool) :
    IsClosedEmbedding (correctedCandidate negative) :=
  (isClosedEmbedding_orientedTube negative).comp (correctedParameter negative).isClosedEmbedding

theorem correctedCandidate_range (negative : Bool) :
    range (correctedCandidate negative)=range (tube negative) := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact mem_range_self (orientedParameters (correctedParameter negative a))
  · rintro ⟨p,rfl⟩
    obtain ⟨a,ha⟩ := ((correctedParameter negative).trans orientedParameters).surjective p
    exact ⟨a,congrArg (tube negative) ha⟩

theorem correctedCandidate_nonempty (negative : Bool) :
    (range (correctedCandidate negative)).Nonempty := by
  rw [correctedCandidate_range]
  exact tube_nonempty negative

/-- This is exactly the generator appearing on the right of the existing
parentComparison_restrictedTube and in filledToReference, at the actual
one-block finite radius. -/
def actualReferenceGenerator (negative : Bool) :=
  StandardDottedComplement.referenceTube (by norm_num : (0:ℝ)<1/2)
    (FiniteSingleCancellation.tubeRadius_pos (oneSign negative))
    ((FiniteSingleCancellation.tubeRadius_le (oneSign negative)).trans_lt
      (SingleKinkCancellation.radius_lt_one negative))
    (SingleKinkCancellation.restricted_reference_margin negative
      (FiniteSingleCancellation.tubeRadius_pos (oneSign negative))
      (FiniteSingleCancellation.tubeRadius_le (oneSign negative))).le

/-- A genuine new geometric certificate on the existing consumer's radius;
it uses the whole target disk and the whole generator disk. -/
theorem correctedCandidate_disjoint_actual_generator (negative : Bool) :
    Disjoint (range (correctedCandidate negative)) (range (actualReferenceGenerator negative)) := by
  rw [correctedCandidate_range]
  apply tube_disjoint_referenceTube
  exact (FiniteSingleCancellation.tubeRadius_le (oneSign negative)).trans
    (SingleKinkCancellation.radius_lt_eighth negative).le

end Poincare4D.IndependentSignedClasp
