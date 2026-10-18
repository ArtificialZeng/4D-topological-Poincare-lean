import Poincare4D.Freedman.Casson.FiniteCancellation.ActualFiniteStandardPair
import Poincare4D.Freedman.Casson.FiniteCancellation.StandardNormalComparison

/-! Parameter-preserving standardization of the same original finite filling.
The original whole corrected attaching solid torus, including the normal rim,
is fixed in its original radius coordinates. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonFiniteStandardPair
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open StandardKirbyReference FiniteOuterTorusTwist CassonStandardHandle
open CoreFramedTubeBridge GeneratorCompressionSphere
open FiniteKinkPorts (outerRadius outerRadius_pos)

abbrev OriginalCompactHandle :=
  closedBall (0 : ℂ) (outerRadius 1) × closedBall (0 : ℂ) normalRadius

def originalNormalCoordinates : closedBall (0 : ℂ) normalRadius ≃ₜ Disk :=
  (BoundaryTubeMarking.diskScale normalRadius canonicalRadius
    (by norm_num [normalRadius]) canonicalRadius_pos).trans standardNormalHomeomorph

theorem originalNormalCoordinates_coe (w : closedBall (0 : ℂ) normalRadius) :
    (originalNormalCoordinates w : ℂ) =
      (height ((canonicalRadius / normalRadius) • (w : ℂ)))⁻¹ •
        ((canonicalRadius / normalRadius) • (w : ℂ)) := by
  exact standardNormalHomeomorph_coe _

/-- Every original marking parameter is preserved. The input is the actual
one-kink sign data; no standardness or framing certificate is assumed. -/
theorem exists_actual_finite_marked_pair (sign : Fin 1 → Bool) :
    ∃ H : FiniteSingleCancellation.Filled sign ≃ₜ OriginalCompactHandle,
      ∀ p : FiniteKinkPorts.OuterTorus 1,
        H (correctedInclusion sign p) =
          (⟨p.1,sphere_subset_closedBall p.1.property⟩,p.2) := by
  obtain ⟨B,hB⟩ := CassonTorusPair.exists_actual_torus_standardization sign
    canonicalRadius_pos canonicalRadius_lt_one
  let G : FiniteSingleCancellation.Filled sign ≃ₜ (Disk × Disk) :=
    ((finiteBallCoordinates sign).trans (closedBallHomeomorphExtension B)).trans markedBall.symm
  have hG (p : FiniteKinkPorts.OuterTorus 1) :
      G (correctedInclusion sign p) =
        markedBall.symm (tubeInBall canonicalRadius_pos canonicalRadius_lt_one
          (standardTorusParameters canonicalRadius_pos p)) := by
    apply markedBall.injective
    change markedBall (markedBall.symm (closedBallHomeomorphExtension B
      (finiteBallCoordinates sign (correctedInclusion sign p)))) = _
    rw [markedBall.apply_symm_apply,finiteBallCoordinates_corrected,
      closedBallHomeomorphExtension_apply_sphere,markedBall.apply_symm_apply]
    apply Subtype.ext
    exact congrArg (fun x : sphere (0 : E4) 1 => (x : E4)) (hB p)
  let R : Disk ≃ₜ closedBall (0 : ℂ) (outerRadius 1) :=
    BoundaryTubeMarking.diskScale 1 (outerRadius 1) zero_lt_one (outerRadius_pos 1)
  refine ⟨G.trans (R.prodCongr originalNormalCoordinates.symm),?_⟩
  intro p
  change (R (G (correctedInclusion sign p)).1,
    originalNormalCoordinates.symm (G (correctedInclusion sign p)).2) = _
  rw [hG]
  apply Prod.ext
  · apply Subtype.ext
    change ((outerRadius 1) / 1) •
      ((markedBall.symm (tubeInBall canonicalRadius_pos canonicalRadius_lt_one
        (standardTorusParameters canonicalRadius_pos p))).1 : ℂ) = (p.1 : ℂ)
    rw [div_one,markedBall_symm_tube_first]
    exact (FiniteOuterCoordinates.circleCoordinate_symm_coe 1
      (FiniteOuterCoordinates.circleCoordinate 1 p.1)).symm.trans
        (congrArg (fun z : sphere (0 : ℂ) (outerRadius 1) => (z : ℂ))
          ((FiniteOuterCoordinates.circleCoordinate 1).symm_apply_apply p.1))
  · apply originalNormalCoordinates.injective
    rw [originalNormalCoordinates.apply_symm_apply]
    apply Subtype.ext
    rw [markedBall_symm_tube_second,originalNormalCoordinates_coe]
    rfl

end Poincare4D.CassonFiniteStandardPair
