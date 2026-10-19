import Poincare4D.FinitePinchedNullity
import Poincare4D.FiniteKinkChildrenAttachment
import Poincare4D.FinitePositiveGenerators

/-! Every actual independently sized finite-kink child fills its parent's
specified positive core circle. The constructed graph contraction then kills
the entire actual parent map, including zero-kink parents and children. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.FiniteKinkActualChildren
open ContinuousMap FiniteKinkFundamentalGroup
variable {n:ℕ}

/-- Whole-map nullity for the actual finite family of actual child attachments;
there is no supplied circle-nullity, group-generation, CW, or connectivity input. -/
theorem parentInclusion_nullhomotopic (parentSign:Fin n→Bool) (count:Fin n→ℕ)
    (childSign:∀k,Fin (count k)→Bool):
    (parentInclusion parentSign count childSign).Nullhomotopic:=by
  let e:=FiniteKinkHomotopyType.homotopyEquivPinchedInterval parentSign
  let f:C(FiniteKinkCoreGraph.PinchedInterval n,Next parentSign count childSign):=
    (parentInclusion parentSign count childSign).comp e.invFun
  have hn:f.Nullhomotopic:=by
    apply FinitePinchedNullity.nullhomotopic_of_circle_nullhomotopic
    intro k
    have he:f.comp (pinchedCircle n k)=
        (parentInclusion parentSign count childSign).comp
          (FiniteKinkCoreCircles.circleMap parentSign k):=by
      change (parentInclusion parentSign count childSign).comp (e.invFun.comp (pinchedCircle n k))=_
      rw [actual_circle_factorization]
    rw [he]
    exact attached_canonicalCircle_nullhomotopic parentSign count childSign k
  obtain ⟨y,hy⟩:=hn.comp_left e.toFun
  have h:(f.comp e.toFun).Homotopic (parentInclusion parentSign count childSign):=
    (Homotopic.refl (parentInclusion parentSign count childSign)).comp e.left_inv
  exact ⟨y,h.symm.trans hy⟩
end Poincare4D.FiniteKinkActualChildren
