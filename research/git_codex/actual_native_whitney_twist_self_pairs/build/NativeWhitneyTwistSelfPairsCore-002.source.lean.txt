import NativeWhitneyTwistSelfPairsGeometry
import NativeGenericity
import FiniteIsolatedDoublePoints
import InteriorSelfPairs
import SourceCoordinates

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneyTwistSelfPairs
open ManifoldRelativeImmersion (JFour)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualCollarImmersionBridge (compact_coordinate_preimage isCompact_lens)
open ActualImmersionSelfPairs (selfPairs NativeSelfTransverse ActualPairInvolution doublePointImages)
open ActualFiniteTripleExclusion (selfTriples)
open ActualGlobalPostInsertionLedger (nativeSelfTransverse_of_pair_germs no_triples_of_selfPairs)
open OriginalBoundaryCleanWhitneyFilling (coordinate_preimage_interior)
open OriginalRawGenericWhitneyFilling (finite_isolated_double_point_packet)

theorem nativeWhitneyTwistSelfPairsTarget_holds : nativeWhitneyTwistSelfPairsTarget := by
  intro X ι _ _ _ _ S g R E i j D Ψ ε r δ V m hAxis hExt G β'
  obtain ⟨hPairs,hGerms⟩ := fitted_twist_selfPairs_and_germs D.β Ψ ε r δ V
    (range S) (g '' closedBall (0 : ℂ) R ∪ ActualNativeWhitneyMiddleEdgeRooms.sphereDoubleImages S)
    m hAxis hExt G
  have hTrans : NativeSelfTransverse β' complexLens :=
    nativeSelfTransverse_of_pair_germs hPairs D.selfTransverse (fun p hp => (hGerms p hp).2.2)
  have hNo : selfTriples β' complexLens = ∅ := no_triples_of_selfPairs hPairs D.noTriples
  have hFinite : (selfPairs β' complexLens).Finite := hPairs.symm ▸ D.finitePairs
  have hInv : ActualPairInvolution β' complexLens := by
    unfold ActualPairInvolution
    rw [hPairs]
    exact D.involution
  have hImages : doublePointImages β' complexLens = doublePointImages D.β complexLens := by
    unfold doublePointImages
    rw [hPairs]
    apply Set.image_congr
    rintro x ⟨p,hp,rfl⟩
    exact ((hGerms p hp).2.2.1).eq_of_nhds
  have hImgFinite : (doublePointImages β' complexLens).Finite := hImages.symm ▸ D.finiteImages
  have hInt : ∀ z ∈ complexLens, JFour.IsInteriorPoint (β' z) :=
    fun z hz => G.homotopy_interior 1 z hz
  obtain ⟨P⟩ := finite_isolated_double_point_packet β' G.smooth complexLens
    (compact_coordinate_preimage isCompact_lens) hInt hTrans hNo hFinite hInv hImgFinite
  refine ⟨hPairs,hGerms,hTrans,hNo,hFinite,hInv,hImages,hImgFinite,P,?_⟩
  intro p
  have hp : p.val.val ∈ selfPairs D.β complexLens := by
    rw [← hPairs]
    exact p.val.property
  simpa only [complexLens,coordinate_preimage_interior,Set.mem_prod] using D.pairsInterior hp

end Poincare4D.ActualNativeWhitneyTwistSelfPairs
#print axioms Poincare4D.ActualNativeWhitneyTwistSelfPairs.nativeWhitneyTwistSelfPairsTarget_holds
