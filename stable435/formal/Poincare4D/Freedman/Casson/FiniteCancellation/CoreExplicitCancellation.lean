import Poincare4D.Freedman.Casson.FiniteCancellation.CoreCutNormalization
import Poincare4D.Freedman.Casson.FiniteCancellation.SliceFoldComparison
import Poincare4D.ActualStandardFold

/-! Actual one-kink to the independent dotted complement, retaining every
parameter of the real explicit generator tube. All intermediate ball and
whole-foot comparisons are constructed here, not supplied as hypotheses. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CoreExplicitCancellation
open Set Metric Topology unitInterval
open DifferentialGeometry.Topology StandardFoldComparison

variable (negative : Bool) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hsmall : ε ^ 2 + (ExplicitPeriodicTube.radius negative) ^ 2 < 1)

/-- The same actual cut ball, normalized by the constructed full-face map. -/
def cutBallHomeomorph : Ball4 ≃ₜ Ball4 :=
  (StandardSliceCut.ballCoordinates hε hε1).symm.trans
    (StandardSliceNormalization.normalization hε hε1
      (ExplicitPeriodicTube.radius_pos negative) hsmall)

def footCoordinates : StandardDottedComplement.radialBody ε ≃ₜ
    FootParameters (ExplicitPeriodicTube.radius negative) :=
  StandardCapAttachment.markedCoordinates hε hε1
    (ExplicitPeriodicTube.radius_pos negative) hsmall

theorem cutBallHomeomorph_feet (b : Bool)
    (p : StandardDottedComplement.radialBody ε) :
    cutBallHomeomorph negative hε hε1 hsmall
        (StandardSliceCut.ballFeet hε hε1 b p) =
      standardFoot (ExplicitPeriodicTube.radius_pos negative) b
        (footCoordinates negative hε hε1 hsmall p) := by
  change StandardSliceNormalization.normalization hε hε1
    (ExplicitPeriodicTube.radius_pos negative) hsmall
    ((StandardSliceCut.ballCoordinates hε hε1).symm
      (StandardSliceCut.ballCoordinates hε hε1 (StandardSliceCut.feet ε b p))) = _
  rw [Homeomorph.symm_apply_apply]
  exact StandardSliceNormalization.normalization_feet hε hε1
    (ExplicitPeriodicTube.radius_pos negative) hsmall b p

theorem cutBallHomeomorph_tube
    (q : I × NormalDisk (ExplicitPeriodicTube.radius negative)) :
    cutBallHomeomorph negative hε hε1 hsmall
      (StandardSliceCut.ballTube hε hε1 (ExplicitPeriodicTube.radius_pos negative)
        (StandardSliceNormalization.radius_lt_one
          (ExplicitPeriodicTube.radius_pos negative) hsmall) hsmall.le q) =
      standardTube (ExplicitPeriodicTube.radius_pos negative) q := by
  change StandardSliceNormalization.normalization hε hε1
    (ExplicitPeriodicTube.radius_pos negative) hsmall
    ((StandardSliceCut.ballCoordinates hε hε1).symm
      (StandardSliceCut.ballCoordinates hε hε1 _)) = _
  rw [Homeomorph.symm_apply_apply]
  exact StandardSliceNormalization.normalization_tubeLift hε hε1
    (ExplicitPeriodicTube.radius_pos negative) hsmall q

/-- Descent uses the complete actual fibers and the proved whole-foot
identity, with no assumed framing or desired marked homeomorphism. -/
def foldHomeomorph : StandardFoldComparison.ActualModel negative ≃ₜ
    StandardDottedComplement.Space ε :=
  SliceFoldComparison.quotientHomeomorph hε hε1
    (ExplicitPeriodicTube.radius_pos negative)
    (cutBallHomeomorph negative hε hε1 hsmall)
    (footCoordinates negative hε hε1 hsmall)
    (cutBallHomeomorph_feet negative hε hε1 hsmall)

theorem foldHomeomorph_projection (x : Ball4) :
    foldHomeomorph negative hε hε1 hsmall
      (projection (ExplicitPeriodicTube.radius_pos negative) x) =
      StandardSliceCut.ballFold hε hε1
        ((cutBallHomeomorph negative hε hε1 hsmall).symm x) := rfl

theorem foldHomeomorph_circleTube (θ : loopCircle)
    (w : NormalDisk (ExplicitPeriodicTube.radius negative)) :
    foldHomeomorph negative hε hε1 hsmall
      (modelCircleTube (ExplicitPeriodicTube.radius_pos negative) (θ, w)) =
      StandardDottedComplement.referenceTube hε
        (ExplicitPeriodicTube.radius_pos negative)
        (StandardSliceNormalization.radius_lt_one
          (ExplicitPeriodicTube.radius_pos negative) hsmall) hsmall.le (θ, w) :=
  SliceFoldComparison.quotientHomeomorph_circleTube hε hε1
    (ExplicitPeriodicTube.radius_pos negative)
    (cutBallHomeomorph negative hε hε1 hsmall)
    (footCoordinates negative hε hε1 hsmall)
    (cutBallHomeomorph_feet negative hε hε1 hsmall)
    (StandardSliceNormalization.radius_lt_one
      (ExplicitPeriodicTube.radius_pos negative) hsmall) hsmall.le
    (cutBallHomeomorph_tube negative hε hε1 hsmall) θ w

/-- The whole actual parent, not just its tube or its homotopy type. -/
def parentHomeomorph : GlobalSelfPlumbing.Space negative ≃ₜ
    StandardDottedComplement.Space ε :=
  (StandardFoldComparison.actualHomeomorph negative).trans
    (foldHomeomorph negative hε hε1 hsmall)

/-- The exact formula on every point of the same actual cut ball. This
retains its original global marking; no standard outer-mark formula is claimed. -/
theorem parentHomeomorph_ballFold (x : Ball4) :
    parentHomeomorph negative hε hε1 hsmall (CutParentBall.ballFold negative x) =
      StandardSliceCut.ballFold hε hε1
        ((cutBallHomeomorph negative hε hε1 hsmall).symm
          (StandardFoldComparison.actualBallExtension negative x)) := by
  change foldHomeomorph negative hε hε1 hsmall
    (StandardFoldComparison.actualHomeomorph negative (CutParentBall.ballFold negative x)) = _
  rw [StandardFoldComparison.actualHomeomorph_ballFold, foldHomeomorph_projection]

/-- The entire real closed solid torus, with exact positive time shift and
the same complex transverse parameter, including its disk boundary. -/
theorem parentHomeomorph_periodicTube (θ : loopCircle)
    (w : NormalDisk (ExplicitPeriodicTube.radius negative)) :
    parentHomeomorph negative hε hε1 hsmall
      (ExplicitPeriodicTube.tube negative (θ, w) : GlobalSelfPlumbing.Space negative) =
      StandardDottedComplement.referenceTube hε
        (ExplicitPeriodicTube.radius_pos negative)
        (StandardSliceNormalization.radius_lt_one
          (ExplicitPeriodicTube.radius_pos negative) hsmall) hsmall.le
        (θ - ((3 / 4 : ℝ) : loopCircle), w) := by
  change foldHomeomorph negative hε hε1 hsmall
    (StandardFoldComparison.actualHomeomorph negative _) = _
  rw [StandardFoldComparison.actualHomeomorph_periodicTube, foldHomeomorph_circleTube]

end Poincare4D.CoreExplicitCancellation
