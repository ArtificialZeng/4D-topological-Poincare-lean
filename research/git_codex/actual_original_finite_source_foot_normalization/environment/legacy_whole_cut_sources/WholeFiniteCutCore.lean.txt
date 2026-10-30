import WholeFiniteCutTarget
import OutsideTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualWholeFiniteCutComparison
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualLocalSignedQuotient
open ActualRealizedPlumbingCut ActualPlumbingCollisionClassification DifferentialGeometry.Topology

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}

/-- Genuine quotient gluing via both component homeomorphisms and their common
WHOLE trace. The final whole-cut equivalence is constructed, never an input. -/
def comparisonOfComponents (G : CompatiblePlumbingData d S P)
    (a r : ℝ) (ha : CutRadius G a) (n : ℕ) (sign : Fin n → Bool)
    (T : Trace P a r ≃ₜ FiniteKinkPorts.Trace n)
    (L : LocalPieces G a r ≃ₜ FiniteKinkPlumbing.LocalPatches sign)
    (O : Outside G a r ≃ₜ FiniteKinkPorts.Outside n)
    (hloc : ∀ t, L (localPort G ha t)=FiniteKinkPlumbing.localPorts sign (T t))
    (hout : ∀ t, O (outsidePort G ha t)=FiniteKinkPorts.outsidePort (T t))
    (R : RealizedCut G a r ha) : WholeFiniteCutComparison G a r ha n sign L O R := by
  let E : ActualCutAdjunction G r ha ≃ₜ FiniteKinkPlumbing.Space sign :=
    adjunctionHomeomorph (localPort G ha) (outsidePort G ha)
      (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort T.toEquiv L O hloc hout
  have hEout (p : Outside G a r) :
      E (adjunctionLower (i:=localPort G ha) (outsidePort G ha) p)=
        FiniteKinkPlumbing.outsideInclusion sign (O p) := rfl
  have hEloc (p : LocalPieces G a r) :
      E (adjunctionCell (localPort G ha) (outsidePort G ha) p)=
        FiniteKinkPlumbing.localsInclusion sign (L p) := rfl
  refine {
    equiv := E
    outside_eq := hEout
    local_eq := hEloc
    realization_closed := ?_
    realized_outside := ?_
    realized_local := ?_
    frontier := ?_
  }
  · exact R.cut_closed.comp E.symm.isClosedEmbedding
  · intro p
    unfold realizedMap
    simp only [Function.comp_apply]
    rw [←hEout p,E.symm_apply_apply,R.outside,R.realization_mk]
  · intro i p
    unfold realizedMap
    simp only [Function.comp_apply]
    rw [←hEloc ⟨i,Quotient.mk _ p⟩,E.symm_apply_apply,R.localCell,R.realization_mk]
  · intro p hp
    unfold realizedMap
    simp only [Function.comp_apply]
    rw [←hEout (originalBoundaryOutside G ha p hp),E.symm_apply_apply]
    exact R.frontier p hp

theorem wholeFiniteCutTarget_holds : wholeFiniteCutTarget := by
  intro X _ _ _ _ d S P G a r ha n sign T L O hloc hout R
  exact ⟨comparisonOfComponents G a r ha n sign T L O hloc hout R⟩

/-- Local L and its square are actually produced; outside O,T and its square
are actually produced, retaining the literal common trace coordinate formula. -/
theorem transportedWholeFiniteCutTarget_holds : transportedWholeFiniteCutTarget := by
  intro X _ _ _ _ d S P G n κ a r ha hr hra h B hBmap χ hχ0 hA hB hc hχ hroom sign hsign R
  obtain ⟨O,T,hO,hT,hout⟩ :=
    ActualOriginalOutsideTransport.outsideTransportTarget_holds
      X d S P G n κ a r ha h B hBmap χ hA hB hχ hroom
  obtain ⟨L,hL⟩ := finiteLocalSignedTarget_holds
    X d S P G a r ha hr hra n κ sign hsign χ hχ0 hA hB hc
  have hloc : ∀ t, L (localPort G ha t)=FiniteKinkPlumbing.localPorts sign (T t) := by
    rintro ⟨⟨i,side⟩,u,w⟩
    rw [hL i side u w,hT i side u w]
  exact ⟨O,T,L,hO,hT,⟨comparisonOfComponents G a r ha n sign T L O hloc hout R⟩⟩

#print axioms wholeFiniteCutTarget_holds
#print axioms transportedWholeFiniteCutTarget_holds
end Poincare4D.ActualWholeFiniteCutComparison
