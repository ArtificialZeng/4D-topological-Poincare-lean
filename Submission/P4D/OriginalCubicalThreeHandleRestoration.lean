import Submission.P4D.Port436
import Submission.P4D.ThreeHandleGermTransport

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-!
# Conditional restoration to the literal original p3 cubical contract

This is the original p1 contract with only the physical handle replaced by
D³×D¹ in its actual Space. The model-family-extension premise remains explicit;
this file does not prove that premise, full p3, B, S2 or Poincare.
-/

noncomputable section
set_option autoImplicit false
open Set Topology LashofSourceTransport
open LashofHandleContract (RegularFamily Cube front AgreeNear)
open LashofThreeHandleGeometry
open scoped ContinuousMap

namespace LashofOriginalCubicalThreeHandleRestoration

/-- The unchanged original cubical/germ contract on the genuine three-handle. -/
def CubicalIndexThreeHandleInput : Prop :=
  ∀ (k : ℕ) (U : TopologicalSpace.Opens Space),
    (U : Set Space) ⊆ expanded → outerAttaching ⊆ U →
    ∀ (f : RegularFamily (Cube k) expanded Space)
      (g : RegularFamily (Cube k × unitInterval) U Space),
      AgreeNear attaching f.eval (g.along (front k)) →
      ∃ (N : TopologicalSpace.Opens Space) (_hMN : core ⊆ N)
        (hNE : (N : Set Space) ⊆ expanded)
        (F : RegularFamily (Cube k × unitInterval) N Space),
        (∀ (p : Cube k) (x : N), F.eval ((p,0),x) =
          f.eval (p,⟨x.val,hNE x.property⟩)) ∧ AgreeNear attaching F.eval g.eval

/-- Genuine inclusion families satisfy all raw input conditions, for every k. -/
theorem identity_input_data (k : ℕ) :
    ∃ (U : TopologicalSpace.Opens Space),
      (U : Set Space) ⊆ expanded ∧ outerAttaching ⊆ U ∧
      ∃ (f : RegularFamily (Cube k) expanded Space)
        (g : RegularFamily (Cube k × unitInterval) U Space),
        AgreeNear attaching f.eval (g.along (front k)) := by
  refine ⟨collar,(fun _ hx => hx.2),?_,?_⟩
  · intro x hx
    exact ⟨(by norm_num : (1/2 : ℝ) < 1).trans hx.1,hx.2⟩
  · exact LashofThreeHandleGeometry.identity_handle_data k

/-- CONDITIONAL: actual model-family extension implies the original p3 contract.
The premise is not proved here. Compression and physical restoration are real. -/
theorem cubicalIndexThreeHandle_of_modelFamilyExtension
    (hmodel : ∀ (k : ℕ)
      (g : RegularFamily (Cube k × unitInterval) collar Space)
      (f : RegularFamily (Cube k) expanded Space)
      (A : TopologicalSpace.Opens Space) (_hXA : attaching ⊆ A)
      (hAE : A ≤ expanded) (hAC : A ≤ collar),
      (∀ (p : Cube k) (x : A),
        f.eval (p,⟨x.val,hAE x.property⟩) =
          g.eval ((p,0),⟨x.val,hAC x.property⟩)) →
      ∃ (N : TopologicalSpace.Opens Space) (_hMN : core ⊆ N)
        (hNE : N ≤ expanded) (F : RegularFamily (Cube k × unitInterval) N Space),
        (∀ (p : Cube k) (x : N), F.eval ((p,0),x) =
          f.eval (p,⟨x.val,hNE x.property⟩)) ∧ AgreeNear attaching F.eval g.eval) :
    CubicalIndexThreeHandleInput := by
  intro k U _hUE _houter f g hfg
  obtain ⟨e,hcore,hfix,hE,hU,hfront⟩ :=
    LashofThreeHandleGermTransport.exists_straightened_front k U f g hfg
  let fmodel := pullOpen e expanded expanded hE f
  let gmodel := pullOpen e collar U hU g
  obtain ⟨N,hMN,hNE,F,hFfront,hFgerm⟩ :=
    hmodel k gmodel fmodel collar attaching_subset_collar
      (fun _ hx => hx.2) le_rfl hfront
  exact LashofThreeHandleGermTransport.restore_handle_extension k U f g e
    hcore hfix hE hU N hMN hNE F hFfront hFgerm

end LashofOriginalCubicalThreeHandleRestoration
