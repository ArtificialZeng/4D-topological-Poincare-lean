import NativeClockInterior

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Set Function Topology

namespace Poincare4D.ActualFootCornerPullback
open NativeArcNormalLift

/-- The original physical boundary is modeled by its actual HALF-LINE, not
silently identified with a real interior coordinate or rounded away. -/
def clockBoundary : OpenPartialHomeomorph unitInterval (Ici (0:ℝ)) where
  toFun := fun s=>⟨(s:ℝ),s.property.1⟩
  invFun := fun s=>Set.projIcc 0 1 zero_le_one (s:ℝ)
  source := {s | (s:ℝ)<1}
  target := {s | (s:ℝ)<1}
  map_source' := fun _ h=>h
  map_target' := by
    intro s hs
    rw [Set.projIcc_of_mem zero_le_one ⟨s.property,hs.le⟩]
    exact hs
  left_inv' := by
    intro s _
    exact Set.projIcc_of_mem zero_le_one s.property
  right_inv' := by
    intro s hs
    apply Subtype.ext
    rw [Set.projIcc_of_mem zero_le_one ⟨s.property,hs.le⟩]
  continuousOn_toFun := (continuous_subtype_val.subtype_mk _).continuousOn
  continuousOn_invFun := (continuous_projIcc.comp continuous_subtype_val).continuousOn
  open_source := isOpen_lt continuous_subtype_val continuous_const
  open_target := isOpen_lt continuous_subtype_val continuous_const

def arcBoundary : OpenPartialHomeomorph ArcEndParameters
    ((ℝ×(Fin 3→ℝ))×Ici (0:ℝ)) :=
  (Homeomorph.refl (ℝ×(Fin 3→ℝ))).toOpenPartialHomeomorph.prod clockBoundary

theorem arcBoundary_source (z : ArcEndParameters) :
    z∈arcBoundary.source ↔ (z.2:ℝ)<1 := by
  change (True ∧ (z.2:ℝ)<1) ↔ _
  simp only [true_and]

theorem arcBoundary_clock (z : ArcEndParameters) :
    ((arcBoundary z).2:ℝ)=(z.2:ℝ) := rfl

theorem arcBoundary_zero_iff (z : ArcEndParameters) :
    ((arcBoundary z).2:ℝ)=0 ↔ z.2=0 := by
  constructor
  · exact fun h=>Subtype.ext h
  · exact fun h=>congrArg (fun s : unitInterval=>(s:ℝ)) h

end Poincare4D.ActualFootCornerPullback
