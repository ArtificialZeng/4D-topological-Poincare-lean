import FiniteRadiusCutTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalOpposingCleanRadius
open Set

/-- Finite data gives a common strict upper bound below R, then the remaining
nonempty open interval has a point outside all finitely many bad self radii. -/
theorem finiteRadiusSelectionTarget_holds : finiteRadiusSelectionTarget := by
  intro b R A B hbR hA hB hBelow
  have upper (s : Set ℝ) (hs : s.Finite) :
      (∀ x∈s,x<R) → ∃ c : ℝ, b<c ∧ c<R ∧ ∀ x∈s,x<c := by
    induction s,hs using Set.Finite.induction_on with
    | empty =>
      intro _
      refine ⟨(b+R)/2,(by linarith),(by linarith),?_⟩
      intro x hx
      exact False.elim hx
    | @insert a s _ha _hs ih =>
      intro h
      obtain ⟨c,hbc,hcR,hsc⟩ := ih (fun x hx => h x (Or.inr hx))
      have haR := h a (Or.inl rfl)
      refine ⟨max c ((a+R)/2),hbc.trans_le (le_max_left _ _),
        max_lt hcR (by linarith),?_⟩
      intro x hx
      rcases hx with hxa|hx
      · subst x
        exact (show a<(a+R)/2 by linarith).trans_le (le_max_right _ _)
      · exact (hsc x hx).trans_le (le_max_left _ _)
  obtain ⟨c,hbc,hcR,hAc⟩ := upper A hA hBelow
  obtain ⟨r,hr,hBad⟩ := (Set.Ioo_infinite hcR).exists_notMem_finite hB
  exact ⟨r,⟨hbc.trans hr.1,hr.2⟩,(fun x hx => (hAc x hx).trans hr.1),hBad⟩

end Poincare4D.ActualOriginalOpposingCleanRadius
#print axioms Poincare4D.ActualOriginalOpposingCleanRadius.finiteRadiusSelectionTarget_holds
