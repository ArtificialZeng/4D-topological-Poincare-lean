import TypeIIComponentDescendantTarget
import TypeIIRamifiedChild

/-!
# CL-ACTUAL-TYPE-II-RAMIFIED-COMPONENT-DESCENDANTS: transported paths and the routed descendant path

* `stdPath_cast`: the original `stdPath` is unchanged by transporting its vertex along an equality of depths.
* `stdPath_liftVertex`: the transported `u′ = liftVertex u` has the SAME `stdPath` as `u.val`.
* `stdPath_routed`: under the routing `ancestor T (D + 2) j u′ = v₀.val`, the descendant's path factors as
  `stdPath T (D + 2) v₀.val ∘ relStd T (D + 2) j u′` (`stdPath_ancestor`).
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIComponentDescendant

open Set
open Poincare4D.ActualDepthDesign (stdPath relStd ancestor)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.ActualTypeIIDescendantTrace (Desc)

/-- **The original `stdPath` along a transported vertex.** -/
theorem stdPath_cast (T : LevelTree) {n n' : ℕ} (hn : n = n') (x : Vertex T n) :
    stdPath T n' (Fin.cast (congrArg T.width hn) x) = stdPath T n x := by
  subst hn
  rfl

/-- **The transported descendant has the SAME original path.** -/
theorem stdPath_liftVertex {T : LevelTree} {D : ℕ} {w : Vertex T (D + 1)} {j : ℕ} (u : Desc T D w j) :
    stdPath T (D + 1 + 1 + j) (liftVertex u) = stdPath T (D + 1 + (j + 1)) u.val :=
  stdPath_cast T (Nat.add_right_comm (D + 1) j 1) u.val

/-- **The routed descendant path.** -/
theorem stdPath_routed {T : LevelTree} {D : ℕ} {w : Vertex T (D + 1)} {j : ℕ} (u : Desc T D w j)
    (v₀ : Vertex T (D + 1 + 1)) (hr : ancestor T (D + 1 + 1) j (liftVertex u) = v₀) :
    stdPath T (D + 1 + (j + 1)) u.val = stdPath T (D + 1 + 1) v₀ ∘ relStd T (D + 1 + 1) j (liftVertex u) := by
  rw [← stdPath_liftVertex u, Poincare4D.ActualDepthDesign.stdPath_ancestor T (D + 1 + 1) j (liftVertex u), hr]

end Poincare4D.ActualTypeIIComponentDescendant
