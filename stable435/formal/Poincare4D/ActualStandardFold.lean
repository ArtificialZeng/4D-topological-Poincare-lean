import Poincare4D.StandardFoldComparison
import Poincare4D.DumbbellAmbientStraightening

/-! The standard-foot quotient comparison for the actual original parent.
Every ambient and marking premise of the generic construction is supplied
by the already constructed same-S3 homeomorphism. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.StandardFoldComparison
open Set Metric Topology unitInterval
open DifferentialGeometry.Topology ActualParentKirbyBridge

abbrev ActualModel (negative:Bool) := Space (ExplicitPeriodicTube.radius_pos negative)

def actualBallExtension (negative:Bool) : Ball4≃ₜBall4 :=
  ballExtension (DumbbellAmbientStraightening.ambientHomeomorph negative)

theorem actualBallExtension_feet (negative b:Bool) (p:Cocore) :
    actualBallExtension negative (CutParentBall.ballCocore negative b p)=
      standardFoot (ExplicitPeriodicTube.radius_pos negative) b
        (CocoreStandardAttachment.normalized negative p) :=
  ballExtension_feet negative (DumbbellAmbientStraightening.ambientHomeomorph negative)
    (DumbbellAmbientStraightening.ambientHomeomorph_ball negative) b p

theorem actualBallExtension_tube (negative:Bool)
    (q:I×NormalDisk (ExplicitPeriodicTube.radius negative)) :
    actualBallExtension negative (CutParentBall.ballTube negative q)=
      standardTube (ExplicitPeriodicTube.radius_pos negative) q :=
  ballExtension_tube negative (DumbbellAmbientStraightening.ambientHomeomorph negative)
    (DumbbellAmbientStraightening.ambientHomeomorph_ball negative) q

/-- A constructed homeomorphism to the independent explicit full-foot
identification quotient, with no standardness or framing premise. -/
def actualHomeomorph (negative:Bool) : GlobalSelfPlumbing.Space negative≃ₜActualModel negative :=
  homeomorph negative (DumbbellAmbientStraightening.ambientHomeomorph negative)
    (DumbbellAmbientStraightening.ambientHomeomorph_ball negative)

theorem actualHomeomorph_ballFold (negative:Bool) (x:Ball4) :
    actualHomeomorph negative (CutParentBall.ballFold negative x)=
      projection (ExplicitPeriodicTube.radius_pos negative) (actualBallExtension negative x) :=
  homeomorph_ballFold negative (DumbbellAmbientStraightening.ambientHomeomorph negative)
    (DumbbellAmbientStraightening.ambientHomeomorph_ball negative) x

theorem actualHomeomorph_cocore (negative:Bool) (p:Cocore) :
    actualHomeomorph negative (cocore negative p)=
      projection (ExplicitPeriodicTube.radius_pos negative)
        (standardFoot (ExplicitPeriodicTube.radius_pos negative) false
          (CocoreStandardAttachment.normalized negative p)) :=
  homeomorph_cocore negative (DumbbellAmbientStraightening.ambientHomeomorph negative)
    (DumbbellAmbientStraightening.ambientHomeomorph_ball negative) p

theorem actualHomeomorph_tube (negative:Bool) (t:I)
    (w:NormalDisk (ExplicitPeriodicTube.radius negative)) :
    actualHomeomorph negative
      (ExplicitPeriodicTube.tube negative ((((3/4+(t:ℝ)):ℝ):loopCircle),w):GlobalSelfPlumbing.Space negative)=
      modelTube (ExplicitPeriodicTube.radius_pos negative) (t,w) :=
  homeomorph_tube negative (DumbbellAmbientStraightening.ambientHomeomorph negative)
    (DumbbellAmbientStraightening.ambientHomeomorph_ball negative) t w

/-- The entire real tube, including all complex normal parameters and
closed-disk edges, has the calibrated standard angle θ−3/4. -/
theorem actualHomeomorph_periodicTube (negative:Bool) (θ:loopCircle)
    (w:NormalDisk (ExplicitPeriodicTube.radius negative)) :
    actualHomeomorph negative
      (ExplicitPeriodicTube.tube negative (θ,w):GlobalSelfPlumbing.Space negative)=
      modelCircleTube (ExplicitPeriodicTube.radius_pos negative)
        (θ-((3/4:ℝ):loopCircle),w) :=
  homeomorph_periodicTube negative (DumbbellAmbientStraightening.ambientHomeomorph negative)
    (DumbbellAmbientStraightening.ambientHomeomorph_ball negative) θ w

end Poincare4D.StandardFoldComparison
