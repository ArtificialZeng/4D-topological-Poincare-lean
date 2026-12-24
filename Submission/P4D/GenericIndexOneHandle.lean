import Submission.P4D.Port436
import Submission.P4D.GenericIndexOneGermTransport
import Submission.P4D.GenericIndexOneGridAssembly

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology Poincare4D LashofHandleContract LashofSourceTransport
open scoped ContinuousMap

namespace LashofGenericIndexOne

/-- The original p1 cubical contract, changing ONLY the target to Q. -/
def CubicalIndexOneHandleInput (Q : Type*) [TopologicalSpace Q] : Prop :=
  ∀ (k : ℕ) (U : TopologicalSpace.Opens Euclidean4),
    (U : Set Euclidean4) ⊆ expanded → outerAttaching ⊆ U →
    ∀ (f : RegularFamily (Cube k) expanded Q)
      (g : RegularFamily (Cube k × unitInterval) U Q),
      AgreeNear attaching f.eval (g.along (front k)) →
      ∃ (N : TopologicalSpace.Opens Euclidean4) (_hMN : handleCore ⊆ N)
        (hNE : (N : Set Euclidean4) ⊆ expanded)
        (F : RegularFamily (Cube k × unitInterval) N Q),
        (∀ (p : Cube k) (x : N), F.eval ((p,0),x) =
          f.eval (p,⟨x.val,hNE x.property⟩)) ∧ AgreeNear attaching F.eval g.eval

/-- Actual original-data lifting into ANY Hausdorff target. The finite model
extension is proved in this package, not supplied as a wanted premise. -/
theorem exists_original_cubical_handle_extension
    {Q : Type*} [TopologicalSpace Q] [T2Space Q]
    (k : ℕ) (U : TopologicalSpace.Opens Euclidean4)
    (_hUE : (U : Set Euclidean4) ⊆ expanded) (_houter : outerAttaching ⊆ U)
    (f : RegularFamily (Cube k) expanded Q)
    (g : RegularFamily (Cube k × unitInterval) U Q)
    (hfg : AgreeNear attaching f.eval (g.along (front k))) :
    ∃ (N : TopologicalSpace.Opens Euclidean4) (_hMN : handleCore ⊆ N)
      (hNE : (N : Set Euclidean4) ⊆ expanded)
      (F : RegularFamily (Cube k × unitInterval) N Q),
      (∀ (p : Cube k) (x : N), F.eval ((p,0),x) =
        f.eval (p,⟨x.val,hNE x.property⟩)) ∧ AgreeNear attaching F.eval g.eval := by
  obtain ⟨e,hcore,hfix,hE,hU,hfront⟩ :=
    LashofGenericIndexOneGermTransport.exists_straightened_front k U f g hfg
  let fmodel := pullOpen e expanded expanded hE f
  let gmodel := pullOpen e collar U hU g
  obtain ⟨N,hMN,hNE,F,hFfront,hFgerm⟩ :=
    LashofGenericIndexOneGridAssembly.exists_model_family_extension
      k gmodel fmodel collar attaching_subset_collar
      collar_subset_expanded le_rfl hfront
  exact LashofGenericIndexOneGermTransport.restore_handle_extension k U f g e
    hcore hfix hE hU N hMN hNE F hFfront hFgerm

/-- No target chart, global fibre injection or model-family certificate remains. -/
theorem cubical_index_one_handle (Q : Type*) [TopologicalSpace Q] [T2Space Q] :
    CubicalIndexOneHandleInput Q :=
  exists_original_cubical_handle_extension

/-- The original nonempty inclusion inputs remain literal for every k, including0. -/
theorem identity_input_data (k : ℕ) :
    ∃ (U : TopologicalSpace.Opens Euclidean4),
      (U : Set Euclidean4) ⊆ expanded ∧ outerAttaching ⊆ U ∧
      ∃ (f : RegularFamily (Cube k) expanded Euclidean4)
        (g : RegularFamily (Cube k × unitInterval) U Euclidean4),
        AgreeNear attaching f.eval (g.along (front k)) := by
  refine ⟨collar,collar_subset_expanded,?_,identity_handle_data k⟩
  intro x hx
  exact ⟨(by norm_num : (1/2 : ℝ) < 1).trans hx.1,hx.2⟩

/-- Specialization is definitionally the unchanged old public Euclidean Prop. -/
theorem euclidean_target_recovers_original :
    LashofHandleContract.CubicalIndexOneHandleInput :=
  cubical_index_one_handle Euclidean4

end LashofGenericIndexOne
