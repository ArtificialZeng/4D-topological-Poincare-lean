import Submission.P4D.Port436
import Submission.P4D.AllLocalHornLifting

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology
open LashofHandleContract (RegularFamily Cube front AgreeNear)

namespace LashofFreeAttachingDomain

namespace One
open Poincare4D LashofHandleContract LashofSourceTransport

theorem cubical_extension
    {Q : Type*} [TopologicalSpace Q] [T2Space Q]
    (k : ℕ) (U : TopologicalSpace.Opens Euclidean4)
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

end One

namespace Two
open LashofTwoHandleGeometry LashofSourceTransport

theorem cubical_extension
    {Q : Type*} [TopologicalSpace Q] [T2Space Q]
    (k : ℕ) (U : TopologicalSpace.Opens Space)
    (f : RegularFamily (Cube k) expanded Q)
    (g : RegularFamily (Cube k × unitInterval) U Q)
    (hfg : AgreeNear attaching f.eval (g.along (front k))) :
    ∃ (N : TopologicalSpace.Opens Space) (_hMN : core ⊆ N)
      (hNE : (N : Set Space) ⊆ expanded)
      (F : RegularFamily (Cube k × unitInterval) N Q),
      (∀ (p : Cube k) (x : N), F.eval ((p,0),x) =
        f.eval (p,⟨x.val,hNE x.property⟩)) ∧ AgreeNear attaching F.eval g.eval := by
  obtain ⟨e,hcore,hfix,hE,hU,hfront⟩ :=
    LashofTwoHandleGermTransport.exists_straightened_front k U f g hfg
  let fmodel := pullOpen e expanded expanded hE f
  let gmodel := pullOpen e collar U hU g
  obtain ⟨N,hMN,hNE,F,hFfront,hFgerm⟩ :=
    LashofTwoHandleGridAssembly.exists_model_family_extension
      k gmodel fmodel collar attaching_subset_collar (fun _ hx => hx.2) le_rfl hfront
  exact LashofTwoHandleGermTransport.restore_handle_extension k U f g e
    hcore hfix hE hU N hMN hNE F hFfront hFgerm

end Two

namespace Three
open LashofThreeHandleGeometry LashofSourceTransport

theorem cubical_extension
    {Q : Type*} [TopologicalSpace Q] [T2Space Q]
    (k : ℕ) (U : TopologicalSpace.Opens Space)
    (f : RegularFamily (Cube k) expanded Q)
    (g : RegularFamily (Cube k × unitInterval) U Q)
    (hfg : AgreeNear attaching f.eval (g.along (front k))) :
    ∃ (N : TopologicalSpace.Opens Space) (_hMN : core ⊆ N)
      (hNE : (N : Set Space) ⊆ expanded)
      (F : RegularFamily (Cube k × unitInterval) N Q),
      (∀ (p : Cube k) (x : N), F.eval ((p,0),x) =
        f.eval (p,⟨x.val,hNE x.property⟩)) ∧ AgreeNear attaching F.eval g.eval := by
  obtain ⟨e,hcore,hfix,hE,hU,hfront⟩ :=
    LashofThreeHandleGermTransport.exists_straightened_front k U f g hfg
  let fmodel := pullOpen e expanded expanded hE f
  let gmodel := pullOpen e collar U hU g
  obtain ⟨N,hMN,hNE,F,hFfront,hFgerm⟩ :=
    LashofThreeHandleGridAssembly.exists_model_family_extension
      k gmodel fmodel collar attaching_subset_collar (fun _ hx => hx.2) le_rfl hfront
  exact LashofThreeHandleGermTransport.restore_handle_extension k U f g e
    hcore hfix hE hU N hMN hNE F hFfront hFgerm

end Three

namespace Zero
open LashofZeroHandle
theorem cubical_extension {Q : Type*} [TopologicalSpace Q]
    (k : ℕ) (U : TopologicalSpace.Opens Space)
    (f : RegularFamily (Cube k) expanded Q)
    (g : RegularFamily (Cube k × unitInterval) U Q)
    (_hfg : AgreeNear attaching f.eval (g.along (front k))) :
    ∃ (N : TopologicalSpace.Opens Space) (_hMN : core ⊆ N)
      (hNE : N ≤ expanded) (F : RegularFamily (Cube k × unitInterval) N Q),
      (∀ (p : Cube k) (x : N), F.eval ((p, 0), x) =
        f.eval (p, ⟨x.val, hNE x.property⟩)) ∧ AgreeNear attaching F.eval g.eval := by
  let F : RegularFamily (Cube k × unitInterval) expanded Q :=
    f.reparam ContinuousMap.fst
  refine ⟨expanded, core_subset_expanded, le_rfl, F, (fun _ _ => rfl), ?_⟩
  refine ⟨⊥, ?_, bot_le, bot_le, ?_⟩
  · rw [attaching_eq_empty]
    exact empty_subset _
  · intro p x
    exact False.elim x.property
end Zero

end LashofFreeAttachingDomain
