import ExpandedSphereBranchEquiv

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Classical
namespace Poincare4D.ActualExpandedSphereResidualLedger
open DifferentialGeometry.Topology (CellBoundary)
open ActualCompressionCapPairing

/-- Glue the two ACTUAL closed cap source-pair bijections and the genuine
noncap singleton into the ENTIRE spherical-source incidence bijection. -/
def assembleExpandedIncidences {X I : Type}
    (S : CellBoundary 3 → X) (g : ℂ → X) (R κ : ℝ)
    (eL : I ≃ branchSphereHits S g R (lowerCore κ))
    (eU : I ≃ branchSphereHits S g R (upperCore κ))
    (qUnit : CellBoundary 3) (y0 : closedBall (0:ℂ) R)
    (hUnit : S qUnit=g (y0:ℂ)) (hNot : qUnit∉lowerCore κ∪upperCore κ)
    (hOutside : ∀ (q : CellBoundary 3) (y : closedBall (0:ℂ) R),
      (S q=g (y:ℂ) ∧ q∉lowerCore κ∪upperCore κ ↔ q=qUnit ∧ y=y0)) :
    Option (Sum I I) ≃ expandedSphereHits S g R := by
  let F : Option (Sum I I) → expandedSphereHits S g R
    | none => ⟨(qUnit,y0),hUnit⟩
    | some (.inl i) => ⟨(eL i).val,(eL i).property.2⟩
    | some (.inr i) => ⟨(eU i).val,(eU i).property.2⟩
  let G : expandedSphereHits S g R → Option (Sum I I) := fun p=>
    if hl : p.val.1∈lowerCore κ then some (.inl (eL.symm ⟨p.val,hl,p.property⟩))
    else if hu : p.val.1∈upperCore κ then some (.inr (eU.symm ⟨p.val,hu,p.property⟩))
    else none
  have hdisj : ∀ q : CellBoundary 3,q∈upperCore κ → q∉lowerCore κ := by
    intro q hu hl
    linarith [hu.1,hl.1]
  have hLeft : LeftInverse G F := by
    intro i
    cases i with
    | none =>
      have hl : qUnit∉lowerCore κ := fun h=>hNot (Or.inl h)
      have hu : qUnit∉upperCore κ := fun h=>hNot (Or.inr h)
      simp only [F,G,hl,hu,↓reduceDIte]
    | some i =>
      cases i with
      | inl i =>
        have hl := (eL i).property.1
        simp only [F,G,hl,↓reduceDIte]
        congr 2
        exact eL.symm_apply_apply i
      | inr i =>
        have hu := (eU i).property.1
        have hl := hdisj _ hu
        simp only [F,G,hl,hu,↓reduceDIte]
        congr 2
        exact eU.symm_apply_apply i
  have hRight : RightInverse G F := by
    intro p
    by_cases hl : p.val.1∈lowerCore κ
    · simp only [G,hl,↓reduceDIte,F]
      apply Subtype.ext
      exact congrArg (fun q : branchSphereHits S g R (lowerCore κ)=>q.val)
        (eL.apply_symm_apply ⟨p.val,hl,p.property⟩)
    · by_cases hu : p.val.1∈upperCore κ
      · simp only [G,hl,hu,↓reduceDIte,F]
        apply Subtype.ext
        exact congrArg (fun q : branchSphereHits S g R (upperCore κ)=>q.val)
          (eU.apply_symm_apply ⟨p.val,hu,p.property⟩)
      · have hn : p.val.1∉lowerCore κ∪upperCore κ := by
          rintro (h|h)
          · exact hl h
          · exact hu h
        obtain ⟨hq,hy⟩ := (hOutside p.val.1 p.val.2).mp ⟨p.property,hn⟩
        simp only [G,hl,hu,↓reduceDIte,F]
        exact Subtype.ext (Prod.ext hq.symm hy.symm)
  exact ⟨F,G,hLeft,hRight⟩

end Poincare4D.ActualExpandedSphereResidualLedger
#print axioms Poincare4D.ActualExpandedSphereResidualLedger.assembleExpandedIncidences
