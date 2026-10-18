import Poincare4D.FiniteLoopMotion

/-! Actual whole-map nullity of the full finite pinched interval, obtained
from explicit simultaneous circle contractions and a contractible real image. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FinitePinchedNullity
open Set Topology ContinuousMap Function unitInterval
open DifferentialGeometry.Topology FiniteKinkCoreGraph FiniteKinkFundamentalGroup
variable {n:ℕ} {Y:Type*} [TopologicalSpace Y]

def motionFun (f:C(PinchedInterval n,Y))
    (hnull:∀k:Fin n,(f.comp (pinchedCircle n k)).Nullhomotopic) (p:I×PinchedInterval n):Y:=
  Quotient.lift (fun s=>rawMotion f hnull (p.1,s))
    (fun s u h=>rawMotion_preserves_fibers f hnull p.1 s u (Quotient.sound h)) p.2

theorem motionFun_mk (f:C(PinchedInterval n,Y))
    (hnull:∀k:Fin n,(f.comp (pinchedCircle n k)).Nullhomotopic) (t:I) (s:AxisInterval n):
    motionFun f hnull (t,quotientMap n s)=rawMotion f hnull (t,s):=rfl

theorem continuous_motionFun (f:C(PinchedInterval n,Y))
    (hnull:∀k:Fin n,(f.comp (pinchedCircle n k)).Nullhomotopic):Continuous (motionFun f hnull):=
  isQuotientMap_quotient_mk'.continuous_lift_prod_right (rawMotion f hnull).continuous

theorem motionFun_zero (f:C(PinchedInterval n,Y))
    (hnull:∀k:Fin n,(f.comp (pinchedCircle n k)).Nullhomotopic) (q:PinchedInterval n):
    motionFun f hnull (0,q)=f q:=by
  induction q using Quotient.inductionOn with
  |_ s=>exact rawMotion_zero f hnull s

def finalRaw (f:C(PinchedInterval n,Y))
    (hnull:∀k:Fin n,(f.comp (pinchedCircle n k)).Nullhomotopic):C(AxisInterval n,Y):=
  (rawMotion f hnull).comp ⟨fun s=>(1,s),continuous_const.prodMk continuous_id⟩

theorem finalRaw_factors (f:C(PinchedInterval n,Y))
    (hnull:∀k:Fin n,(f.comp (pinchedCircle n k)).Nullhomotopic):
    FactorsThrough (finalRaw f hnull) (collapseAxis n):=by
  intro s u h
  have he:collapse n (s:ℝ)=collapse n (u:ℝ):=congrArg Subtype.val h
  rcases collapse_fibers n he with he|⟨k,hs,hu⟩
  · exact congrArg (finalRaw f hnull) (Subtype.ext he)
  · change rawMotion f hnull (1,s)=rawMotion f hnull (1,u)
    rw [rawMotion_one_on_loop f hnull k s hs,rawMotion_one_on_loop f hnull k u hu]

def finalFactor (f:C(PinchedInterval n,Y))
    (hnull:∀k:Fin n,(f.comp (pinchedCircle n k)).Nullhomotopic):C(CollapsedRange n,Y):=
  (isQuotientMap_collapseAxis n).lift (finalRaw f hnull) (finalRaw_factors f hnull)

theorem finalFactor_axis (f:C(PinchedInterval n,Y))
    (hnull:∀k:Fin n,(f.comp (pinchedCircle n k)).Nullhomotopic) (s:AxisInterval n):
    finalFactor f hnull (collapseAxis n s)=rawMotion f hnull (1,s):=
  DFunLike.congr_fun ((isQuotientMap_collapseAxis n).lift_comp
    (finalRaw f hnull) (finalRaw_factors f hnull)) s

def endMap (f:C(PinchedInterval n,Y))
    (hnull:∀k:Fin n,(f.comp (pinchedCircle n k)).Nullhomotopic):C(PinchedInterval n,Y):=
  (finalFactor f hnull).comp (collapseQuotient n)

theorem motionFun_one (f:C(PinchedInterval n,Y))
    (hnull:∀k:Fin n,(f.comp (pinchedCircle n k)).Nullhomotopic) (q:PinchedInterval n):
    motionFun f hnull (1,q)=endMap f hnull q:=by
  induction q using Quotient.inductionOn with
  |_ s=>
    change rawMotion f hnull (1,s)=finalFactor f hnull (collapseQuotient n (quotientMap n s))
    rw [collapseQuotient_mk,finalFactor_axis]

/-- Every actual positive circle composite contracts, so the entire map on
all n-pair interval points, including the bridges and outer tails, contracts.
No fundamental-group, CW, or graph-retraction premise is used. -/
theorem nullhomotopic_of_circle_nullhomotopic (f:C(PinchedInterval n,Y))
    (hnull:∀k:Fin n,(f.comp (pinchedCircle n k)).Nullhomotopic):f.Nullhomotopic:=by
  let H:f.Homotopy (endMap f hnull):=
    ⟨⟨motionFun f hnull,continuous_motionFun f hnull⟩,motionFun_zero f hnull,motionFun_one f hnull⟩
  obtain ⟨y,hy⟩:=((id_nullhomotopic (CollapsedRange n)).comp_right (finalFactor f hnull)).comp_left
    (collapseQuotient n)
  exact ⟨y,(show f.Homotopic (endMap f hnull) from ⟨H⟩).trans hy⟩
end Poincare4D.FinitePinchedNullity
