import CanonicalMarkedCoreTarget
import MarkedOriginalCore
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Function Metric Topology
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualMarkedOriginalCoreAssembly
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualLocalSignedQuotient ActualRealizedPlumbingCut
open ActualPlumbingCollisionClassification DifferentialGeometry.Topology
open WholeWhitneyCollar ActualWhitneyCircle ActualCollarImmersionBridge
open ActualWholeWhitneyBoundarySection CollarFillingInsertion
open ActualWholeFiniteCutComparison ActualOriginalOuterMark
open ActualCanonicalPlumbingRealization ActualOriginalLensRoundRooms
open ActualFrameFromThickening ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualDoublePointPlumbing ActualGlobalPlumbingPasting ActualTriangularPlumbingIsotopy
open ActualOriginalLensCutBridge ActualOriginalMarkedFinite

/-- SAME original packet, SAME prescribed source boundary, actual normalized
thickening and actual cut. Only the named geometric round-room theorem remains
explicit; no successful G', h, B, radial map, cut, signed comparison, or full
outer marking is assumed. -/
theorem canonicalMarkedCoreTarget_holds : canonicalMarkedCoreTarget := by
  intro hL X _ _ _ _ d hd P G oX n κ e he
  let _ : ContractibleSpace ClosedDisk :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0,by simp⟩
  let _ : ContractibleSpace Lens := e.contractibleSpace
  let _ : ContractibleSpace complexLens := sourceLensHomeo.contractibleSpace
  have hcompact : IsCompact complexLens := compact_coordinate_preimage isCompact_lens
  obtain ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,hleft,hright,htrans,hfront,_⟩ :=
    actualCanonicalPlumbingRealizationTarget_holds X d hd complexLens hcompact P G oX
  refine ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hρ,hδ,hrooms,hfront,?_⟩
  intro rmax hrmax
  let sign := fun j : Fin n => decide (normalDet (G.jets.left (κ.symm j)).change<0)
  change ∃ (a : ℝ) (ha : CutRadius G' a) (r : ℝ), _
  obtain ⟨a,ha,r,hr,hrr,hhalf,haA,h,hl,hu,hformula,⟨R⟩⟩ :=
    originalLensCutBridgeTarget_holds hL X d P G' n κ rmax hrmax
  have hs : ∀ i, plumbingTransition (G'.jets.left i).change (G'.jets.right i).change =
      KinkyPlumbing.signedSwap (sign (κ i)) := by
    intro i
    change _ = KinkyPlumbing.signedSwap (decide (normalDet (G.jets.left (κ.symm (κ i))).change<0))
    rw [κ.symm_apply_apply]
    exact htrans i
  obtain ⟨χ,hA,hB,hχ0,hconj,hinner,houter,O,T,L,hO,hT,C,hcore,hmark⟩ :=
    markedOriginalCoreTarget_holds X d P G' n κ a r ha hr hhalf h hl hu e he
      hformula sign hs R
  refine ⟨a,ha,r,hr,hrr,hhalf,χ,hB,hχ0,hinner,O,L,R,C,C.realization_closed,hcore.2.2,?_,?_⟩
  · intro p
    exact all_original_parameters_realized C p
  · intro θ w
    calc
      realizedMap R C.equiv (FiniteKinkPlumbing.outerMark sign (standardOuter n χ hB θ w)) =
          G'.H (boundaryParameter e θ w).val := hmark θ w
      _ = G.H (boundaryParameter e θ w).val := by
        exact hfront (sourcePoint e θ).val (sourcePoint_frontier e he θ) w.val

#print axioms canonicalMarkedCoreTarget_holds
end Poincare4D.ActualMarkedOriginalCoreAssembly
