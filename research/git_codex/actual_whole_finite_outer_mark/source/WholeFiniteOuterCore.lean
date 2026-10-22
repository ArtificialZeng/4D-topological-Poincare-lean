import WholeFiniteOuterTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualWholeFiniteOuterMark
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualLocalSignedQuotient
open ActualRealizedPlumbingCut ActualPlumbingCollisionClassification DifferentialGeometry.Topology
open WholeWhitneyCollar ActualWhitneyCircle ActualCollarImmersionBridge
open ActualWholeWhitneyBoundarySection CollarFillingInsertion
open ActualWholeFiniteCutComparison ActualOriginalOuterMark

theorem wholeFiniteOuterTarget_holds : wholeFiniteOuterTarget := by
  intro X _ _ _ _ d P G n κ a r ha hr hra h hl hu e he B hBmap χ hχ0 hA hB hc hχsphere hroom sign hsign R
  obtain ⟨O,T,L,hO,hT,⟨C⟩⟩ := transportedWholeFiniteCutTarget_holds
    X d complexLens P G n κ a r ha hr hra h B hBmap χ hχ0 hA hB hc hχsphere hroom sign hsign R
  refine ⟨O,T,L,hO,hT,C,?_⟩
  intro θ w
  have hO' : ∀ p, (O p).1.val=(h p.1.val).val ∧ (O p).2.val=χ p.2.val := by
    intro p
    exact ⟨(congrArg Subtype.val (hO p).1).trans (hBmap p.1),(hO p).2⟩
  obtain ⟨hp,hm⟩ := originalOuterMarkTarget_holds X d P G n a r ha h hl hu e he χ hB O hO' θ w
  change realizedMap R C.equiv
    (FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkPorts.outerMark (standardOuter n χ hB θ w)))=_
  rw [←hm]
  exact C.frontier (boundaryParameter e θ w) hp

#print axioms wholeFiniteOuterTarget_holds
end Poincare4D.ActualWholeFiniteOuterMark
