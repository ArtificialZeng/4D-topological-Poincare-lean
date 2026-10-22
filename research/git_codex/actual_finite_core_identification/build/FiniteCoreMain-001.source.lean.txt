import FiniteCoreRange
import WholeFiniteCutCore
import Poincare4D.FiniteKinkCore
import FiniteCoreTarget
import FiniteCoreLocal

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteCoreIdentification
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualLocalSignedQuotient
open ActualRealizedPlumbingCut ActualPlumbingCollisionClassification DifferentialGeometry.Topology
open ActualWholeFiniteCutComparison

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}




/-- Actual original cut comparison with full core-axis formulas. The local
comparison is explicitly constructed, so its branch formulas are not hidden. -/
theorem finiteCoreIdentificationTarget_holds : finiteCoreIdentificationTarget := by
  intro X _ _ _ _ d S P G n κ a r ha hr hra h B hBmap χ hχ0 hA hB hc hχ hroom sign hsign R
  let Ci : ∀i:P.representatives,LocalSignedComparison G i a r ha (sign (κ i)) χ :=
    fun i => (actualLocalSignedTarget_holds X d S P G i a r ha hr hra (sign (κ i))
      (hsign i) χ hχ0 hA hB hc).some
  let L := finiteLocalComparison Ci
  obtain ⟨O,T,hO,hT,hout⟩ :=
    ActualOriginalOutsideTransport.outsideTransportTarget_holds
      X d S P G n κ a r ha h B hBmap χ hA hB hχ hroom
  have hloc : ∀t,L (localPort G ha t)=FiniteKinkPlumbing.localPorts sign (T t) := by
    rintro ⟨⟨i,side⟩,u,w⟩
    rw [hT i side u w]
    exact finiteLocalComparison_port Ci hA hB i side u w
  let C := comparisonOfComponents G a r ha n sign T L O hloc hout R
  have hco := core_outside hr h B hBmap hχ0 hO R C
  have hch := core_hole Ci hr hχ0 hA R C
  refine ⟨O,L,C,hco,hch,?_⟩
  exact range_of_piece_formulas ha h B hBmap hA _ hco hch

#print axioms finiteCoreIdentificationTarget_holds
end Poincare4D.ActualFiniteCoreIdentification
