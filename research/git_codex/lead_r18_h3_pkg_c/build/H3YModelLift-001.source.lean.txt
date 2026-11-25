import H3YModelNegChain
import Mathlib.Topology.Connected.PathConnected

/-! # H3YModelLift — Generic level-slice homeomorphism `lvlGen` and path-connectedness (MODEL) -/
noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

def lvlGen {X : Type*} [TopologicalSpace X] (h : ℝ) :
    X ≃ₜ ({p : ℝ × X | p.1 = h} : Set (ℝ × X)) where
  toFun x := ⟨(h, x), rfl⟩
  invFun p := p.val.2
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext p.property.symm rfl)
  continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
  continuous_invFun := continuous_snd.comp continuous_subtype_val

theorem lvlGen_pathConnected {X : Type*} [TopologicalSpace X] (h : ℝ)
    (hX : IsPathConnected (univ : Set X)) :
    PathConnectedSpace {p : ℝ × X | p.1 = h} := by
  have heq : {p : ℝ × X | p.1 = h} = (fun x : X => (h, x)) '' univ := by
    ext p; exact ⟨fun hp => ⟨p.2, trivial, Prod.ext hp.symm rfl⟩, fun ⟨_, _, hx⟩ => congrArg Prod.fst hx.symm⟩
  exact isPathConnected_iff_pathConnectedSpace.mp (heq ▸ hX.image (continuous_const.prodMk continuous_id))

end Poincare4D.H3Y.Model
