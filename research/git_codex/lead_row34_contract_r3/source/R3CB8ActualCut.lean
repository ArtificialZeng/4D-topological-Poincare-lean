import R3CB8ShadowCut
import R3CB8LastHit
import R3CB8InnerFrontier

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R31
open Thm51Rows34
open Thm51Rows34.R2 (AnnulusCircle BlockPin)
open PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Row4Design (theorem41Strong)

variable {Q T : LevelTree} (I : InternalTower Q 3 T 3) (a : PortIndex Q 3)

/-- Geometric penetration of every ray of the literal terminal cylinder. -/
def ShadowRaysMeet : Prop :=
  ∀ z : AnnulusCircle Q a, ∃ t : unitInterval, 0 < (t : ℝ) ∧ shadowRay Q a (z,t) ∈ range I.into

theorem shadowRayContacts (h : ShadowRaysMeet I a) : RayContacts (shadowRay Q a) (range I.into) :=
  ⟨(isCompact_range I.into.continuous).isClosed,h,shadowRay_top_outside I a⟩

/-- Inner-side access to each last contact. It is enough to approach the
last contact by interior points on the same ray. -/
def ShadowRayInnerAccess (h : ShadowRaysMeet I a) : Prop :=
  ∀ (z : AnnulusCircle Q a) (ε : ℝ), 0 < ε → ∃ t : unitInterval,
    ((shadowRayContacts I a h).stop z : ℝ) - ε < (t : ℝ) ∧
      shadowRay Q a (z,t) ∈ interior (range I.into)

def shadowCut_of_innerAccess (S : SmoothStage Q 3) (S' : SmoothStage T 3)
    (h : ShadowRaysMeet I a) (hi : ShadowRayInnerAccess I a h) : ShadowCut I a := by
  let H := shadowRayContacts I a h
  refine ⟨⟨H.stop,H.continuous_stop hi⟩,H.stop_pos,H.stop_lt,?_,?_⟩
  · intro z
    have hF : shadowRay Q a (z,H.stop z) ∈ frontier (range I.into) := H.stop_frontier z
    exact internal_frontier_subset (Q := Q) (T := T) I S S' hF
  · intro z t ht hmem
    exact ht.not_ge (H.largest (t := t) hmem)

/-- The remaining geometry on the actual 4.2 paste for this particular
mapping-cylinder construction of the shadows. -/
def actualShadowRayAccessTarget (h41 : theorem41Strong) : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3) (pin : BlockPin G) (a : PortIndex Q 3),
    ∃ h : ShadowRaysMeet (actualGraft h41 G pin).I a,
      ShadowRayInnerAccess (actualGraft h41 G pin).I a h

theorem actualShadowCutsTarget_of_rayAccess (h41 : theorem41Strong)
    (h : actualShadowRayAccessTarget h41) : actualShadowCutsTarget h41 := by
  intro Q G pin a
  let P := actualGraft h41 G pin
  obtain ⟨hm,ha⟩ := h Q G pin a
  exact ⟨shadowCut_of_innerAccess P.I a G.smoothStage (B7GraftSource.theorem42Tower h41 G pin).smoothStage hm ha⟩

end Poincare4D.Row34R31
