import OriginalSameCapRealizedReadyTarget
import PlumbingPastingUniform
import FiniteIsolatedDoublePoints
import FixedBoundaryEnrichment

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSameCapCompatibleRealization
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualGlobalPlumbingPasting ActualOriginalBoundarySelfCleaning

/-- Application of the EXISTING full packet and full compatibility factories
at this fixed cap. No match to the old normal frame is asserted. -/
theorem produce_same_cap_compatible_packet
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (hcap : ContMDiff IPlane JFour ∞ cap)
    (hRank : ∀ z∈closedBall (0:ℂ) 1,Injective (mfderiv IPlane JFour cap z))
    (hInt : ∀ z∈closedBall (0:ℂ) 1,JFour.IsInteriorPoint (cap z))
    (hTrans : NativeSelfTransverse cap (closedBall (0:ℂ) 1))
    (hNo : selfTriples cap (closedBall (0:ℂ) 1)=∅)
    (hPairs : (selfPairs cap (closedBall (0:ℂ) 1)).Finite)
    (hSwap : ActualPairInvolution cap (closedBall (0:ℂ) 1))
    (hImages : (doublePointImages cap (closedBall (0:ℂ) 1)).Finite)
    (hClean : BoundarySelfClean cap) :
    ∃ Pcap : IsolatedDoublePointPacket cap (closedBall (0:ℂ) 1),
      Nonempty (CompatiblePlumbingData cap (closedBall (0:ℂ) 1) Pcap) := by
  obtain ⟨Pcap⟩ := finite_isolated_double_point_packet cap hcap
    (closedBall (0:ℂ) 1) (isCompact_closedBall _ _) hInt hTrans hNo hPairs hSwap hImages
  have hCenters : ∀ i : Pcap.representatives,
      i.val.val.1∈interior (closedBall (0:ℂ) 1) ∧
      i.val.val.2∈interior (closedBall (0:ℂ) 1) := by
    intro i
    exact boundary_clean_pair_interior cap hClean i.val.val.1 i.val.val.2
      i.val.property.1 i.val.property.2.1 i.val.property.2.2.1 i.val.property.2.2.2
  let : ContractibleSpace (closedBall (0:ℂ) 1) :=
    (convex_closedBall (0:ℂ) 1).contractibleSpace ⟨0,mem_closedBall_self (by norm_num)⟩
  exact ⟨Pcap,exact_old_full_raw_target_holds X cap hcap
    (closedBall (0:ℂ) 1) (isCompact_closedBall _ _) hRank hInt Pcap hCenters⟩

end Poincare4D.ActualOriginalSameCapCompatibleRealization
#print axioms Poincare4D.ActualOriginalSameCapCompatibleRealization.produce_same_cap_compatible_packet
