import LocalActualUnionShape
import Mathlib.Topology.Order.ProjIcc

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Set Function Topology

namespace Poincare4D.ActualFootCornerPullback
open NativeArcNormalLift

/-- The native clock is genuinely a real coordinate only on its true open
INTERIOR. Projection completes the inverse outside the true target only. -/
def clockInterior : OpenPartialHomeomorph unitInterval ℝ where
  toFun := fun s=>(s:ℝ)
  invFun := Set.projIcc 0 1 zero_le_one
  source := {s | 0<(s:ℝ) ∧ (s:ℝ)<1}
  target := Ioo 0 1
  map_source' := fun _ h=>h
  map_target' := by
    intro t ht
    rw [Set.projIcc_of_mem zero_le_one ⟨ht.1.le,ht.2.le⟩]
    exact ht
  left_inv' := by
    intro s _
    exact Set.projIcc_of_mem zero_le_one s.property
  right_inv' := by
    intro t ht
    rw [Set.projIcc_of_mem zero_le_one ⟨ht.1.le,ht.2.le⟩]
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := continuous_projIcc.continuousOn
  open_source := (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)
  open_target := isOpen_Ioo

/-- A true open partial chart, with the original native model retained at0/1. -/
def arcInterior : OpenPartialHomeomorph ArcEndParameters ((ℝ×(Fin 3→ℝ))×ℝ) :=
  (Homeomorph.refl (ℝ×(Fin 3→ℝ))).toOpenPartialHomeomorph.prod clockInterior

theorem arcInterior_source (z : ArcEndParameters) :
    z∈arcInterior.source ↔ 0<(z.2:ℝ) ∧ (z.2:ℝ)<1 := by
  change (True ∧ (0<(z.2:ℝ) ∧ (z.2:ℝ)<1)) ↔ _
  simp only [true_and]

theorem arcInterior_apply (z : ArcEndParameters) : arcInterior z=(z.1,(z.2:ℝ)) := rfl

def timeReflection : ℝ≃ₜℝ where
  toFun := fun t=>1-t
  invFun := fun t=>1-t
  left_inv := by intro t; ring
  right_inv := by intro t; ring
  continuous_toFun := continuous_const.sub continuous_id
  continuous_invFun := continuous_const.sub continuous_id

def orientTime (c : ℝ) : ℝ≃ₜℝ :=
  if c=0 then Homeomorph.refl ℝ else timeReflection

theorem orientTime_outside_iff (c t : ℝ) :
    orientTime c t≤0 ↔ if c=0 then t≤0 else 1≤t := by
  by_cases hc : c=0
  · simp only [orientTime,hc,ite_true,Homeomorph.refl_apply,id_eq]
  · simp only [orientTime,hc,ite_false]
    change 1-t≤0 ↔ 1≤t
    constructor <;> intro h <;> linarith

end Poincare4D.ActualFootCornerPullback
