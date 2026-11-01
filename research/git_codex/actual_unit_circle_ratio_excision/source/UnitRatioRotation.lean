import UnitRatioExcisionTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCircleRatioExcision
open Set Function Topology unitInterval
open scoped Classical
open ActualIntegerFramingObstruction

def rotatedRatio (c : C(Circle,Punctured)) (start : Circle) : C(Circle,Punctured) :=
  ⟨fun z=>c (start*z),c.continuous.comp (continuous_const.mul continuous_id)⟩

/-- Actual circle path rotation, through continuous maps into the punctured
plane. No winding tag or asserted degree of rotation is supplied. -/
def ratioRotationHomotopy (c : C(Circle,Punctured)) (start : Circle) :
    c.Homotopy (rotatedRatio c start) where
  toFun p := c (Circle.path 1 start p.1*p.2)
  continuous_toFun := c.continuous.comp
    (((Circle.path 1 start).continuous.comp continuous_fst).mul continuous_snd)
  map_zero_left := by
    intro z
    change c (Circle.path 1 start 0*z)=c z
    rw [(Circle.path 1 start).source,one_mul]
  map_one_left := by
    intro z
    change c (Circle.path 1 start 1*z)=c (start*z)
    rw [(Circle.path 1 start).target]

lemma integerWinding_rotatedRatio (c : C(Circle,Punctured)) (start : Circle) :
    integerWinding c=integerWinding (rotatedRatio c start) :=
  integerWinding_homotopy ⟨ratioRotationHomotopy c start⟩
end Poincare4D.ActualUnitCircleRatioExcision
#print axioms Poincare4D.ActualUnitCircleRatioExcision.integerWinding_rotatedRatio
