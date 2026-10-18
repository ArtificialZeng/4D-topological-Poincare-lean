import ClaspSpanningDisk
import Poincare4D.CircleHomologyAction

/-! Intrinsic target for the frozen preferred-framing problem. This file
DEFINES the zero homology condition on actual nonempty objects. It does not
assume it, replace it with a coordinate winding, or claim to prove it. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.ClaspSpanning
open Set Metric Topology IndependentSignedClasp
open DifferentialGeometry.Topology DifferentialGeometry.Homology

def sphereCurve (negative : Bool) : C(Circle,SphereThree) :=
  ⟨fun q => ⟨(curve negative q).val,value_sphere negative q⟩,
    ((continuous_subtype_val.comp (curve negative).continuous)).subtype_mk _⟩

def sphereParallel (negative : Bool) : C(Circle,SphereThree) :=
  ⟨fun q => ⟨(parallel negative q).val,
      tubeValue_sphere negative (orientedParameters (parallelParameter negative q))⟩,
    (continuous_subtype_val.comp (parallel negative).continuous).subtype_mk _⟩

abbrev CurveComplement (negative : Bool) := {p : SphereThree // p∉range (sphereCurve negative)}

def parallelInComplement (negative : Bool) : C(Circle,CurveComplement negative) :=
  ⟨fun q => ⟨sphereParallel negative q,by
    rintro ⟨q',he⟩
    have he' : curve negative q'=parallel negative q := Subtype.ext (congrArg (fun p : SphereThree => p.val) he)
    exact (disjoint_left.mp (parallel_disjoint_curve negative))
      (mem_range_self q) (he' ▸ mem_range_self q')⟩,
    (sphereParallel negative).continuous.subtype_mk _⟩

/-- The actual preferred longitude condition. No meridian generator or
coordinate choice enters the vanishing of this genuine homology class. -/
def ZeroFraming (negative : Bool) : Prop :=
  ∀ c : integralSingularHomology 1 Circle,
    integralSingularHomologyMap 1 (parallelInComplement negative) c=0

end Poincare4D.ClaspSpanning
