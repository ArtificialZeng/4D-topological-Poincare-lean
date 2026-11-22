import I4DStage15Assembly
import I4SBandRelPi1

/-!
# I4 conclusion modulo Stage 2 (`I4DAsm`, nested scope `asm/`)

* `i4GeometryWR22_of_stage2_R23`: `I4Stage2ArchFreeR23 R → i4GeometryWR22 R`, combining the
  proved Stage 1 (`i4Stage1ArchFree_holds`, module `I4DStage15Assembly`) and the proved band leaf
  (`I4S.i4BandRelPi1Leaf_holds`, module `I4SBandRelPi1`) with the frozen gated reduction
  `i4GeometryWR22_of_stage1_stage2_R23`.
* `I4SActualInput` (which would give the conditional non-vacuity producer) is NOT imported: it needs
  `I5XCircleActual6` from `lead_h1_i5_chain_r16_cx/r6/objects`, which is not on this environment
  (see ../HANDOFF.md).
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- **T2**: the I4 conclusion modulo Stage 2. Stage 1 and the band leaf are discharged. -/
theorem i4GeometryWR22_of_stage2_R23 (R : OriginalRealization U) :
    I4Stage2ArchFreeR23 R → i4GeometryWR22 R := fun hStage2 =>
  i4GeometryWR22_of_stage1_stage2_R23 R (i4Stage1ArchFree_holds R)
    (I4S.i4BandRelPi1Leaf_holds R) hStage2

end Poincare4D.H1.Handle.I4C
