import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_15_GraftHandleIndex4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Rebuilt negative-handle image formula

A local exterior dual avoiding the old Stage-3/4/5 body and all the
new Stage-6 images therefore avoids the rebuilt negative subtree.
This is the chart transport needed after the simultaneous graft.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core

open Set Function
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

theorem cdxS1_rebuilt_minus_h2_image_eq {T : Tower} (dec : SixLevelTowerDecomp T)
    {M : Type*}
    (Φold Φgraft : complexTwoSpace → M)
    (rnew : {j : dec.Stage5Idx // dec.isPlus5 j = false} → TowerStage .partiallyCapped)
    (Φnew : {j : dec.Stage5Idx // dec.isPlus5 j = false} → complexTwoSpace → M)
    (hBody : EqOn Φgraft Φold dec.body5Support)
    (hNew : ∀ j, EqOn Φgraft (Φnew j) (rnew j).support)
    (i : dec.r₁.Outlet) (o : (dec.r₂ i).Outlet)
    (ho : dec.isPlus2 o = false) :
    Φgraft '' ((p1bStep3_rebuiltDecomp dec (dec.replaceMinusStage6 rnew)).h₂ i o).support =
      Φold '' cdxS1_h2Body5 dec i o ∪
      ⋃ q : CdxS1Stage5Tail dec i o,
        Φnew ⟨⟨i,o,q.1,q.2.1,q.2.2⟩,ho⟩ '' (rnew ⟨⟨i,o,q.1,q.2.1,q.2.2⟩,ho⟩).support := by
  rw [cdxS1_rebuilt_h2_support,image_union,image_iUnion,
    (hBody.mono (cdxS1_h2Body5_sub_body5 dec i o)).image_eq]
  congr 1
  apply iUnion_congr
  intro q
  have he : dec.replaceMinusStage6 rnew ⟨i,o,q.1,q.2.1,q.2.2⟩ =
      rnew ⟨⟨i,o,q.1,q.2.1,q.2.2⟩,ho⟩ := by
    unfold SixLevelTowerDecomp.replaceMinusStage6
    exact dite_eq_left (show dec.isPlus5 ⟨i,o,q.1,q.2.1,q.2.2⟩ = false from ho)
  rw [he]
  exact (hNew _).image_eq

/-- Equations on the kept body imply the exact old/new root surface
image and eliminate the need to reprove the collar formulas. -/
theorem cdxS1_rebuilt_r3_image_eq {T : Tower} (dec : SixLevelTowerDecomp T)
    {M : Type*} (Φold Φgraft : complexTwoSpace → M)
    (r₆' : dec.Stage5Idx → TowerStage .partiallyCapped)
    (hBody : EqOn Φgraft Φold dec.body5Support)
    (i : dec.r₁.Outlet) (o : (dec.r₂ i).Outlet) :
    Φgraft '' ((p1bStep3_rebuiltDecomp dec r₆').r₃ i o).surface.image =
      Φold '' (dec.r₃ i o).surface.image := by
  change Φgraft '' (dec.r₃ i o).surface.image = _
  apply (hBody.mono ?_).image_eq
  exact (dec.r₃ i o).body.trans fun _ hx =>
    Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i,o,hx⟩)))

theorem cdxS1_rebuilt_r2_image_eq {T : Tower} (dec : SixLevelTowerDecomp T)
    {M : Type*} (Φold Φgraft : complexTwoSpace → M)
    (r₆' : dec.Stage5Idx → TowerStage .partiallyCapped)
    (hBody : EqOn Φgraft Φold dec.body5Support)
    (i : dec.r₁.Outlet) :
    Φgraft '' ((p1bStep3_rebuiltDecomp dec r₆').r₂ i).surface.image =
      Φold '' (dec.r₂ i).surface.image := by
  change Φgraft '' (dec.r₂ i).surface.image = _
  exact (hBody.mono ((dec.r₂ i).body.trans fun _ hx =>
    Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i,hx⟩)))))).image_eq

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS1_rebuilt_minus_h2_image_eq
#print axioms Poincare4DModern.Core.cdxS1_rebuilt_r3_image_eq
#print axioms Poincare4DModern.Core.cdxS1_rebuilt_r2_image_eq
