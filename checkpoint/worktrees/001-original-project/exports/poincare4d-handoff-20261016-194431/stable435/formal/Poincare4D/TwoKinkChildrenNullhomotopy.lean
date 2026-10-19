import Poincare4D.PinchedIntervalNullity
import Poincare4D.TwoKinkChildrenAttachment

/-! The entire actual two-kink parent inclusion is nullhomotopic after its two
actual child attachments. This uses the explicit graph homotopy type and the
actual child disk fillings; no connectivity assumption on the new quotient is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.TwoKinkActualChildren
open ContinuousMap
open TwoKinkFundamentalGroup

/-- The actual child disk also nullhomotopes the positively oriented canonical
core circle, using the previously constructed free homotopy of actual maps. -/
theorem attached_canonicalCircle_nullhomotopic (parentSign childSign : Bool→Bool) (k : Bool) :
    ((parentInclusion parentSign childSign).comp (TwoKinkCoreCircles.circleMap parentSign k)).Nullhomotopic := by
  obtain ⟨y,hy⟩:=attached_centerCircle_nullhomotopic parentSign childSign k
  have h:= (Homotopic.refl (parentInclusion parentSign childSign)).comp
    (TwoKinkTubeGenerators.centerCircle_homotopic_canonicalCircle parentSign k)
  exact ⟨y,h.symm.trans hy⟩

/-- This proves nullity of the whole parent map, rather than only the induced
fundamental-group homomorphism. It makes no assertion that the new space is simply connected. -/
theorem parentInclusion_nullhomotopic (parentSign childSign : Bool→Bool) :
    (parentInclusion parentSign childSign).Nullhomotopic := by
  let e:=TwoKinkHomotopyType.homotopyEquivPinchedInterval parentSign
  let f: C(TwoKinkCoreGraph.PinchedInterval,Next parentSign childSign):=
    (parentInclusion parentSign childSign).comp e.invFun
  have hn: f.Nullhomotopic := by
    apply PinchedIntervalNullity.nullhomotopic_of_two_circle_nullhomotopic
    intro k
    have he: f.comp (pinchedCircle k)=
        (parentInclusion parentSign childSign).comp (TwoKinkCoreCircles.circleMap parentSign k) := by
      change (parentInclusion parentSign childSign).comp (e.invFun.comp (pinchedCircle k))=_
      rw [actual_circle_factorization]
    rw [he]
    exact attached_canonicalCircle_nullhomotopic parentSign childSign k
  obtain ⟨y,hy⟩:=hn.comp_left e.toFun
  have h: (f.comp e.toFun).Homotopic (parentInclusion parentSign childSign) :=
    (Homotopic.refl (parentInclusion parentSign childSign)).comp e.left_inv
  exact ⟨y,h.symm.trans hy⟩
end Poincare4D.TwoKinkActualChildren
