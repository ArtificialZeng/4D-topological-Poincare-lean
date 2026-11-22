import I4CCompactH1FG
import I3CFiniteLoopAssembly
import I4CStatementsR23
import I4CReductionR23
open Set Topology
open scoped Manifold ContDiff
open Poincare4D Poincare4D.H1 Poincare4D.H1.Handle
open Poincare4D.H1.Handle.I4C
#check mfderiv_mul
#check mfderiv_sub
#check MDifferentiableAt.mfderiv_mul
#check MDifferentiableAt.mfderiv_sub
#check HasMFDerivAt.mul
#check mfderiv_const
#check mfderivWithin_mul
#check LocallyPathConnectedSpace
#check connectedComponent_eq_iff_joined
#check IsClopen.preimage
#check CompactExhaustion.mem_find
#check improveTarget_two_of_W
#check H1I2.neat_locallyPathConnected
#check H1I2.neat_minus_side_locallyPathConnected
#check H1I2.neatSide_locallyPathConnected
#check I3C.actual_compactRelativeCover
#check originalNeat
#check Set.Finite.to_subtype
#check isClopen_connectedComponent
#check ConnectedComponents.isOpen_singleton
#check IsCompact.finite_connectedComponents
#check Finite.of_compact_of_discrete
#check Path.Homotopic.map
#check ContinuousMap.Homotopy.compContinuousMap
#check ContinuousMap.Homotopy.comp
#check ContinuousMap.Homotopy.cast
#check ContinuousMap.HomotopyRel
#check Subgroup.closure_induction
#check Subgroup.closure_induction_left
#check Relator.LiftFun
