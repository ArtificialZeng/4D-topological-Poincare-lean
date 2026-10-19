import FlatCollarGermTransport

/-!
# Conditional restoration from the model collar to the original source

Lashof, Aarhus 1970, pp.312–317. The explicit `hmodel` premise is precisely
that of the pending finite-grid model-family producer. This file proves only
its implication to the unchanged original `CubicalIndexOneHandleInput`.
It does not assert the premise or completion of CX-101.
-/

noncomputable section
set_option autoImplicit false
open Set Topology Poincare4D LashofHandleContract LashofSourceTransport
open scoped ContinuousMap

namespace LashofOriginalCubicalHandleRestoration

/-- CONDITIONAL: the original-U cubical handle contract follows from the
actual model-family extension statement. Source compression, total-regular
pullback and the physical restoration use one and the same homeomorphism. -/
theorem cubicalIndexOneHandle_of_modelFamilyExtension
    (hmodel : ∀ (k : ℕ)
      (g : RegularFamily (Cube k × unitInterval) collar Euclidean4)
      (f : RegularFamily (Cube k) expanded Euclidean4)
      (A : TopologicalSpace.Opens Euclidean4) (_hXA : attaching ⊆ A)
      (hAE : A ≤ expanded) (hAC : A ≤ collar),
      (∀ (p : Cube k) (x : A),
        f.eval (p,⟨x.val,hAE x.property⟩) =
          g.eval ((p,0),⟨x.val,hAC x.property⟩)) →
      ∃ (N : TopologicalSpace.Opens Euclidean4) (_hMN : handleCore ⊆ N)
        (hNE : N ≤ expanded)
        (F : RegularFamily (Cube k × unitInterval) N Euclidean4),
        (∀ (p : Cube k) (x : N), F.eval ((p,0),x) =
          f.eval (p,⟨x.val,hNE x.property⟩)) ∧
        AgreeNear attaching F.eval g.eval) :
    CubicalIndexOneHandleInput := by
  intro k U _hUE _houter f g hfg
  obtain ⟨e,hcore,hfix,hE,hU,hfront⟩ :=
    LashofCollarGermTransport.exists_straightened_front k U f g hfg
  let fmodel := pullOpen e expanded expanded hE f
  let gmodel := pullOpen e collar U hU g
  obtain ⟨N,hMN,hNE,F,hFfront,hFgerm⟩ :=
    hmodel k gmodel fmodel collar attaching_subset_collar
      collar_subset_expanded le_rfl hfront
  exact LashofCollarGermTransport.restore_handle_extension k U f g e
    hcore hfix hE hU N hMN hNE F hFfront hFgerm

end LashofOriginalCubicalHandleRestoration
