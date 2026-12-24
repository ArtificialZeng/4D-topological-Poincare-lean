import Submission.P4D.Port436
import Submission.P4D.OriginalCubicalThreeHandleRestoration
import Submission.P4D.ThreeHandleFiniteGridAssembly

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual original p3 lifting into arbitrary Hausdorff Q.
Only the old physical-target specialization was narrow; all actual source
compression, model extension and restoration proofs are reused unchanged. -/
noncomputable section
set_option autoImplicit false
open Set Topology LashofSourceTransport LashofThreeHandleGeometry
open LashofHandleContract (RegularFamily Cube front AgreeNear)

namespace LashofGenericIndexThree

/-- The original physical cubical contract, with ONLY its target generalized. -/
def CubicalIndexThreeHandleInput (Q : Type*) [TopologicalSpace Q] : Prop :=
  ∀ (k : ℕ) (U : TopologicalSpace.Opens Space),
    (U : Set Space) ⊆ expanded → outerAttaching ⊆ U →
    ∀ (f : RegularFamily (Cube k) expanded Q)
      (g : RegularFamily (Cube k × unitInterval) U Q),
      AgreeNear attaching f.eval (g.along (front k)) →
      ∃ (N : TopologicalSpace.Opens Space) (_hMN : core ⊆ N)
        (hNE : (N : Set Space) ⊆ expanded)
        (F : RegularFamily (Cube k × unitInterval) N Q),
        (∀ (p : Cube k) (x : N), F.eval ((p,0),x) =
          f.eval (p,⟨x.val,hNE x.property⟩)) ∧ AgreeNear attaching F.eval g.eval

/-- The complete original k/U/f/g front/core/common-germ theorem, no hmodel. -/
theorem exists_original_cubical_handle_extension
    {Q : Type*} [TopologicalSpace Q] [T2Space Q]
    (k : ℕ) (U : TopologicalSpace.Opens Space)
    (_hUE : (U : Set Space) ⊆ expanded) (_houter : outerAttaching ⊆ U)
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

/-- The generalized Prop is proved rather than supplied as an input. -/
theorem cubical_index_three_handle (Q : Type*) [TopologicalSpace Q] [T2Space Q] :
    CubicalIndexThreeHandleInput Q :=
  exists_original_cubical_handle_extension

/-- Literal original inclusion inputs witness all k, including0. -/
theorem identity_input_data (k : ℕ) :
    ∃ (U : TopologicalSpace.Opens Space),
      (U : Set Space) ⊆ expanded ∧ outerAttaching ⊆ U ∧
      ∃ (f : RegularFamily (Cube k) expanded Space)
        (g : RegularFamily (Cube k × unitInterval) U Space),
        AgreeNear attaching f.eval (g.along (front k)) :=
  LashofOriginalCubicalThreeHandleRestoration.identity_input_data k

/-- Target=the actual physical source recovers the unchanged old public Prop. -/
theorem physical_target_recovers_original :
    LashofOriginalCubicalThreeHandleRestoration.CubicalIndexThreeHandleInput :=
  cubical_index_three_handle Space

end LashofGenericIndexThree
