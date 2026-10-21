import PinnedPantsSemicircles
import PinnedPantsCircleTransport

/-! Based inversion of the original exponential Circle loop. No winding or
boundary-word certificate is an input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
open DifferentialGeometry.Topology
open scoped ContinuousMap Topology unitInterval ComplexConjugate
namespace Poincare4D.PreferredFramingPantsBoundaryCell.ReferencePants

def circleInverse : C(Circle,Circle) := ⟨fun z => z⁻¹,by fun_prop⟩

theorem transport_eq_cast {X : Type*} [TopologicalSpace X] {p q : X} (h : p=q)
    (a : FundamentalGroup X q) :
    fundamentalGroupChangeBasepoint ((Path.refl q).cast h rfl) a =
      CategoryTheory.End.of (Path.Homotopic.Quotient.cast a.asHom h h) := by
  cases h
  apply CategoryTheory.End.ext
  change ((Path.Homotopic.Quotient.refl p).trans a.asHom).trans
    (Path.Homotopic.Quotient.refl p) = Path.Homotopic.Quotient.cast a.asHom rfl rfl
  simp only [Path.Homotopic.Quotient.refl_trans,Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.cast_rfl_rfl]

theorem circleRead_mapOfEq {X : Type*} [TopologicalSpace X] (f : C(X,Circle))
    (x : X) (h : f x=1) (a : FundamentalGroup X x) :
    circleRead f x a = fundamentalGroupCircleEquivInt (FundamentalGroup.mapOfEq f h a) := by
  change fundamentalGroupCircleEquivInt
    (fundamentalGroupChangeBasepoint (PathConnectedSpace.somePath 1 (f x))
      (FundamentalGroup.map f x a)) = _
  have ht := comm_transport_independent fundamentalGroupCircleEquivInt.toMonoidHom
    (PathConnectedSpace.somePath 1 (f x)) ((Path.refl (f x)).cast h.symm rfl)
    (FundamentalGroup.map f x a)
  rw [transport_eq_cast] at ht
  rw [FundamentalGroup.mapOfEq_apply]
  exact ht

theorem inverse_map_circleLoop :
    FundamentalGroup.mapOfEq circleInverse (by simp [circleInverse])
      (FundamentalGroup.fromPath ⟦circleLoop⟧) =
        (FundamentalGroup.fromPath ⟦circleLoop⟧)⁻¹ := by
  rw [FundamentalGroup.mapOfEq_apply,FundamentalGroup.inv_def]
  apply CategoryTheory.End.ext
  change Path.Homotopic.Quotient.mk
    ((circleLoop.map circleInverse.continuous).cast _ _) =
      Path.Homotopic.Quotient.mk circleLoop.symm
  congr 1
  apply Path.ext
  funext t
  change (Circle.exp (2*Real.pi*(t:ℝ)))⁻¹ = Circle.exp (2*Real.pi*(1-(t:ℝ)))
  rw [←Circle.exp_neg]
  rw [show 2*Real.pi*(1-(t:ℝ)) = -(2*Real.pi*(t:ℝ))+2*Real.pi by ring,
    Circle.exp_add_two_pi]

theorem circleRead_inverse_generator :
    circleRead circleInverse 1 (FundamentalGroup.fromPath ⟦circleLoop⟧) =
      (fundamentalGroupCircleEquivInt (FundamentalGroup.fromPath ⟦circleLoop⟧))⁻¹ := by
  rw [circleRead_mapOfEq circleInverse 1 (by simp [circleInverse]),inverse_map_circleLoop,map_inv]

end Poincare4D.PreferredFramingPantsBoundaryCell.ReferencePants
