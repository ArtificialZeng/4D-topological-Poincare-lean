import ActualWhiteheadPeripheralLift
import ActualWhiteheadMeridianWinding

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum
open Real Topology
open scoped unitInterval

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- The native integer of a closed angular path, with its actual base. -/
def angularLoopWinding {x : Real.Angle} (a : Path x x) : ℤ :=
  AddCircle.windingNumber (FundamentalGroup.fromPath ⟦a⟧)

def angleFamilyLoop (F : C(unitInterval × unitInterval, Real.Angle))
    (periodic : ∀ s, F (s,1) = F (s,0)) (s : unitInterval) :
    Path (F (s,0)) (F (s,0)) where
  toFun t := F (s,t)
  continuous_toFun := F.continuous.comp (continuous_const.prodMk continuous_id)
  source' := rfl
  target' := periodic s

/-- Equality of the original path functions suffices even when their
displayed basepoint expressions differ propositionally. -/
theorem angularLoopWinding_eq_of_pointwise {x y : Real.Angle} {a : Path x x} {b : Path y y}
    (e : ∀ t, a t = b t) : angularLoopWinding a = angularLoopWinding b := by
  have he : x = y := a.source.symm.trans ((e 0).trans b.source)
  subst y
  have h : a = b := Path.ext (funext e)
  rw [h]

/-- Lift a family of loops through the actual angle covering. The real
endpoint difference is continuous and stays in the single zero fiber. -/
theorem angleFamilyLoop_winding_eq (F : C(unitInterval × unitInterval, Real.Angle))
    (periodic : ∀ s, F (s,1) = F (s,0)) (s t : unitInterval) :
    angularLoopWinding (angleFamilyLoop F periodic s) =
      angularLoopWinding (angleFamilyLoop F periodic t) := by
  let h := angleFamilyLoop F periodic 0
  let f := whiteheadAngleCover.liftPath h.toContinuousMap (F (0,0)).toReal
    (Real.Angle.coe_toReal _).symm
  have hf (u : unitInterval) : F (0,u) = (f u : Real.Angle) :=
    (congrFun (whiteheadAngleCover.liftPath_lifts h.toContinuousMap (F (0,0)).toReal
      (Real.Angle.coe_toReal _).symm) u).symm
  let L := whiteheadAngleCover.liftHomotopy F f hf
  have hL (v u : unitInterval) : (L (v,u) : Real.Angle) = F (v,u) :=
    congrFun (whiteheadAngleCover.liftHomotopy_lifts F f hf) (v,u)
  let D : unitInterval → ℝ := fun v => L (v,1) - L (v,0)
  have hD : Continuous D :=
    (L.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (L.continuous.comp (continuous_id.prodMk continuous_const))
  have hDq (v : unitInterval) : (D v : Real.Angle) = 0 := by
    change ((L (v,1) - L (v,0) : ℝ) : Real.Angle) = 0
    rw [Real.Angle.coe_sub,hL,hL,periodic,sub_self]
  have hc : D s = D t :=
    whiteheadAngleCover.const_of_comp hD (fun u v => (hDq u).trans (hDq v).symm) s t
  have hread (u : unitInterval) :
      (angularLoopWinding (angleFamilyLoop F periodic u) : ℝ) = D u / (2 * π) := by
    let k : C(unitInterval,ℝ) :=
      ⟨fun v => L (u,v),L.continuous.comp (continuous_const.prodMk continuous_id)⟩
    exact AddCircle.windingNumber_eq_div (angleFamilyLoop F periodic u) k (funext (hL u))
  exact Int.cast_injective ((hread s).trans ((congrArg (fun x => x / (2 * π)) hc).trans (hread t).symm))

theorem angularLoopWinding_const (x : Real.Angle) :
    angularLoopWinding (Path.refl x) = 0 := by
  let f : C(unitInterval, ℝ) := ⟨fun _ => x.toReal, continuous_const⟩
  apply Int.cast_injective (α := ℝ)
  exact (AddCircle.windingNumber_eq_div (Path.refl x) f
    (funext (fun _ => Real.Angle.coe_toReal _))).trans (by simp [f])

end Poincare4D.ActualDesignDatum
