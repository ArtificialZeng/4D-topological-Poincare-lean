import PreparedConsumers
import FiniteProtectedCurveFinal

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.OriginalBoundaryCleanWhitneyFilling
open WholeWhitneyCollar ManifoldRelativeImmersion ActualCollarImmersionBridge
open ActualImmersionSelfPairs ActualFiniteTripleExclusion ActualFiniteProtectedCurveAvoidance
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The actual finite-avoidance supplier is applied to the two original
polynomial source edges. The resulting conclusion concerns the ENTIRE
frontier against the ENTIRE compact source, including both corner vertices. -/
theorem protected_boundary_clean_step (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (hr : ∀ z∈planeCoordinates⁻¹'lens, Injective (mfderiv IPlane JFour d z))
    (hi : ∀ z∈planeCoordinates⁻¹'lens, JFour.IsInteriorPoint (d z))
    (ht : NativeSelfTransverse d (planeCoordinates⁻¹'lens))
    (hn : selfTriples d (planeCoordinates⁻¹'lens)=∅)
    (c : Plane→X) (K : Set Plane) (hK : IsCompact K) (hKf : frontier lens⊆interior K)
    (hEmb : IsClosedEmbedding (fun z : K=>c z.val))
    (hEq : ∀ z∈K, d (planeCoordinates.symm z)=c z) :
    ∃ β : ℂ→X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈planeCoordinates⁻¹'lens, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈planeCoordinates⁻¹'lens, JFour.IsInteriorPoint (β z)) ∧
      NativeSelfTransverse β (planeCoordinates⁻¹'lens) ∧
      selfTriples β (planeCoordinates⁻¹'lens)=∅ ∧
      RelativeReplacement d β ((planeCoordinates⁻¹'interior lens) \ (planeCoordinates⁻¹'K)) ∧
      (∀ z∈planeCoordinates⁻¹'frontier lens, ∀ y∈planeCoordinates⁻¹'lens,
        β z=β y → z=y) ∧
      (selfPairs β (planeCoordinates⁻¹'lens)).Finite ∧
      ActualPairInvolution β (planeCoordinates⁻¹'lens) ∧
      (doublePointImages β (planeCoordinates⁻¹'lens)).Finite := by
  obtain ⟨hS,hU,_hUS,hprotected,hc,hcurve,hcover⟩ :=
    protected_boundary_preparation d c K hK hKf hEmb hEq
  obtain ⟨β,hβ,hβr,hβi,hβt,hβn,hrep,hclean,hpairs,hswap,himages⟩ :=
    finiteProtectedCurveAvoidanceTarget_holds X d hd (planeCoordinates⁻¹'lens)
      ((planeCoordinates⁻¹'interior lens) \ (planeCoordinates⁻¹'K))
      hS hU hr hi ht hn hprotected 2 boundaryCurves hc hcurve
  refine ⟨β,hβ,hβr,hβi,hβt,hβn,hrep,?_,hpairs,hswap,himages⟩
  intro z hz y hy he
  obtain ⟨i,t,ht,rfl⟩ := hcover z hz
  exact hclean i t ht y hy he

end Poincare4D.OriginalBoundaryCleanWhitneyFilling
