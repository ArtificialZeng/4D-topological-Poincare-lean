import Poincare4D.FiniteKinkBoundaryAtlas

/-! Interface probe (NOT a deliverable proof): the actual port gluing of the finite-kink block, read in the explicit
ambient coordinates, is an explicit affine map. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.MarkedSmoothSpecProbe
open GlobalSelfPlumbing (Plane normalRadius portRadius)

/-- Explicit ambient coordinates of the outside piece. -/
def outsideAmbient {n : ℕ} (p : FiniteKinkPorts.Outside n) : Plane × Plane := ((p.1 : Plane), (p.2 : Plane))

/-- Explicit ambient coordinates of one local plumbing patch (the canonical closed realization). -/
def localAmbient (negative : Bool) (p : GlobalSelfPlumbing.LocalPatch negative) : Plane × Plane :=
  KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) p

theorem port_affine_left {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (q : GlobalSelfPlumbing.Torus) :
    outsideAmbient (FiniteKinkPorts.outsidePort (⟨(k,false),q⟩ : FiniteKinkPorts.Trace n)) =
      (FiniteKinkPorts.center ((k,false) : FiniteKinkPorts.Label n), 0) +
        localAmbient (sign k) (GlobalSelfPlumbing.localPorts (sign k) (false,q)) := by
  refine Prod.ext ?_ ?_ <;>
    simp [outsideAmbient, localAmbient, GlobalSelfPlumbing.localPorts, GlobalSelfPlumbing.leftOuter,
      KinkyPlumbing.closedRealization_outerSolidTorus, FiniteKinkPorts.outsidePort]

theorem port_affine_right {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (q : GlobalSelfPlumbing.Torus) :
    outsideAmbient (FiniteKinkPorts.outsidePort (⟨(k,true),q⟩ : FiniteKinkPorts.Trace n)) =
      (FiniteKinkPorts.center ((k,true) : FiniteKinkPorts.Label n), 0) +
        KinkyPlumbing.signedSwap (sign k)
          (localAmbient (sign k) (GlobalSelfPlumbing.localPorts (sign k) (true,q))) := by
  refine Prod.ext ?_ ?_ <;>
    simp [outsideAmbient, localAmbient, GlobalSelfPlumbing.localPorts, GlobalSelfPlumbing.rightOuter,
      KinkyPlumbing.closedRealization_right, KinkyPlumbing.signedSwap_apply, FiniteKinkPorts.outsidePort]

end Poincare4D.MarkedSmoothSpecProbe
