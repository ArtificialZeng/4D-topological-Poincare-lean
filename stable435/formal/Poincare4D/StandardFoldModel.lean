import Poincare4D.CocoreCylinderCoordinates
import Poincare4D.StandardJoiningCylinder
import Poincare4D.FlatSphereStraightening
import DifferentialGeometry.Topology.LoopSpace.Rotation

/-! An independent explicit quotient of the standard closed four-ball.
Only the two complete standard feet are identified, at the same parameter.
No handlebody, dotted-complement or framing property is included in the
model's definition. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.StandardFoldComparison
open Set Metric Topology unitInterval
open DifferentialGeometry.Topology

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev Ball4 := closedBall (0:E4) 1
abbrev S3 := sphere (0:E4) 1
abbrev NormalDisk (δ:ℝ) := closedBall (0:ℂ) δ
abbrev FootParameters (δ:ℝ) := I×NormalDisk δ

def boundaryInclusion : C(S3,Ball4) :=
  ⟨fun x=>⟨x.val,sphere_subset_closedBall x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

def standardFoot {δ:ℝ} (hδ:0<δ) (b:Bool) : C(FootParameters δ,Ball4) :=
  boundaryInclusion.comp ⟨fun q=>lowerHemisphere 2
    (CocoreCylinderCoordinates.longCylinderBall hδ
      (StandardJoiningCylinder.feetMap (NormalDisk δ) (b,q))),
    (continuous_lowerHemisphere 2).comp
      ((CocoreCylinderCoordinates.longCylinderBall hδ).continuous.comp
        ((StandardJoiningCylinder.feetMap (NormalDisk δ)).continuous.comp
          (continuous_const.prodMk continuous_id)))⟩

def standardTube {δ:ℝ} (hδ:0<δ) : C(I×NormalDisk δ,Ball4) :=
  boundaryInclusion.comp ⟨fun q=>lowerHemisphere 2
    (CocoreCylinderCoordinates.longCylinderBall hδ
      (StandardJoiningCylinder.tubeMap (NormalDisk δ) q)),
    (continuous_lowerHemisphere 2).comp
      ((CocoreCylinderCoordinates.longCylinderBall hδ).continuous.comp
        (StandardJoiningCylinder.tubeMap (NormalDisk δ)).continuous)⟩

@[simp] theorem standardFoot_value {δ:ℝ} (hδ:0<δ) (b:Bool) (q:FootParameters δ) :
    (standardFoot hδ b q:E4)=lowerHemisphere 2
      (CocoreCylinderCoordinates.longCylinderBall hδ
        (StandardJoiningCylinder.feetMap (NormalDisk δ) (b,q))) := rfl

@[simp] theorem standardTube_value {δ:ℝ} (hδ:0<δ) (q:I×NormalDisk δ) :
    (standardTube hδ q:E4)=lowerHemisphere 2
      (CocoreCylinderCoordinates.longCylinderBall hδ
        (StandardJoiningCylinder.tubeMap (NormalDisk δ) q)) := rfl

/-- This generating relation uses only the explicit standard model data.
`Quot` supplies the genuine generated equivalence and quotient topology. -/
def foldRelation {δ:ℝ} (hδ:0<δ) (x y:Ball4) : Prop :=
  ∃q:FootParameters δ,x=standardFoot hδ false q ∧ y=standardFoot hδ true q

abbrev Space {δ:ℝ} (hδ:0<δ) := Quot (foldRelation hδ)

def projection {δ:ℝ} (hδ:0<δ) : C(Ball4,Space hδ) :=
  ⟨Quot.mk (foldRelation hδ),continuous_quot_mk⟩

theorem isQuotientMap_projection {δ:ℝ} (hδ:0<δ) :
    IsQuotientMap (projection hδ) := isQuotientMap_quot_mk

theorem projection_feet {δ:ℝ} (hδ:0<δ) (q:FootParameters δ) :
    projection hδ (standardFoot hδ false q)=projection hδ (standardFoot hδ true q) :=
  Quot.sound ⟨q,rfl,rfl⟩

def modelTube {δ:ℝ} (hδ:0<δ) : C(I×NormalDisk δ,Space hδ) :=
  (projection hδ).comp (standardTube hδ)

theorem modelTube_zero_eq_one {δ:ℝ} (hδ:0<δ) (w:NormalDisk δ) :
    modelTube hδ (0,w)=modelTube hδ (1,w) := by
  have h0:standardTube hδ (0,w)=standardFoot hδ false (1,w) := by
    apply congrArg (fun x=>boundaryInclusion (lowerHemisphere 2
      (CocoreCylinderCoordinates.longCylinderBall hδ x)))
    exact StandardJoiningCylinder.tube_end (NormalDisk δ) (false,w)
  have h1:standardTube hδ (1,w)=standardFoot hδ true (1,w) := by
    apply congrArg (fun x=>boundaryInclusion (lowerHemisphere 2
      (CocoreCylinderCoordinates.longCylinderBall hδ x)))
    exact StandardJoiningCylinder.tube_end (NormalDisk δ) (true,w)
  change projection hδ (standardTube hδ (0,w))=projection hδ (standardTube hδ (1,w))
  rw [h0,h1]
  exact projection_feet hδ (1,w)


def modelTubeLoop {δ:ℝ} (hδ:0<δ) (w:NormalDisk δ) :
    Path (modelTube hδ (0,w)) (modelTube hδ (0,w)) where
  toFun t:=modelTube hδ (t,w)
  continuous_toFun:=(modelTube hδ).continuous.comp (continuous_id.prodMk continuous_const)
  source':=rfl
  target':=(modelTube_zero_eq_one hδ w).symm

theorem continuous_modelCircleFamily {δ:ℝ} (hδ:0<δ) :
    Continuous (fun p:NormalDisk δ×loopCircle=>pathToCircle (modelTubeLoop hδ p.1) p.2) := by
  apply (unitInterval_to_loopCircle_prod_quotient (NormalDisk δ)).continuous_iff.mpr
  exact ((modelTube hδ).continuous.comp continuous_swap).congr
    (fun p=>(pathToCircle_coe (modelTubeLoop hδ p.1) p.2).symm)

def modelRawCircleTube {δ:ℝ} (hδ:0<δ) : C(NormalDisk δ×loopCircle,Space hδ) :=
  ⟨fun p=>pathToCircle (modelTubeLoop hδ p.1) p.2,continuous_modelCircleFamily hδ⟩

/-- The standard tube has its own positive circle parameter: the cut time,
not an uncalibrated angle inherited from the actual parent. -/
def modelCircleTube {δ:ℝ} (hδ:0<δ) : C(loopCircle×NormalDisk δ,Space hδ) :=
  (modelRawCircleTube hδ).comp
    (⟨Prod.swap,continuous_swap⟩:C(loopCircle×NormalDisk δ,NormalDisk δ×loopCircle))

theorem modelCircleTube_interval {δ:ℝ} (hδ:0<δ) (t:I) (w:NormalDisk δ) :
    modelCircleTube hδ (((t:ℝ):loopCircle),w)=modelTube hδ (t,w) :=
  pathToCircle_coe (modelTubeLoop hδ w) t

end Poincare4D.StandardFoldComparison
