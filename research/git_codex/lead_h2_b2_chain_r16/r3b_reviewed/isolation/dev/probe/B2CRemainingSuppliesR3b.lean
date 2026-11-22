import B2CIsolatedZeroOneWindowR3b
import B2CReversedLowR3b
import B2CTradeCrossingR3b
import B2CIntrinsicOrderingR3b
import B2CBandedSeedHeightR3b

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] [SecondCountableTopology P]
  {U : Opens P} {Z : RelTriad U} {D : BoundaryData Z}

variable (A : AdmissibleInputR3 D)

/-- The proved leaves and all counting and reversal are discharged. The
geometric suppliers work on the actual original and reflected collars. -/
theorem b2R3b_of_remaining_supplies
    (seed : B2CBandedSeedHeightR3b A)
    (ends : B2CIntrinsicEndSupplyR3b A)
    (separation : B2CIntrinsicSeparationSupplyR3b A)
    (isolate : B2CSupportedZeroOneIsolationR3b A)
    (trade : B2CTradeCrossingSupplyR3b A)
    (dualIsolate : B2CSupportedZeroOneIsolationR3b (reverseInputR3b A))
    (dualTrade : B2CTradeCrossingSupplyR3b (reverseInputR3b A)) : B2R3b A := by
  letI : SigmaCompactSpace (W U) := b2c_ambient_sigmaCompactR3b
  have h2 := b2s2R3b_of_intrinsic_separation A ends separation
  have h2dual := b2s2R3b_reversed h2
  have h8 := b2s8R3b_of_reversed_low_supplies (A := A)
    ⟨prepared_zero_one_of_supported_isolationR3b dualIsolate,ordered_banded_trade_of_crossingR3b h2dual dualTrade⟩
  exact b2R3b_of_leaves A (b2s1R3b_of_banded_seed_height seed) h2
    (b2s3R3b_of_supported_isolation isolate) literal_b2s4 b2s5_holds
    (b2s6R3b_of_trade_crossing h2 trade) (b2s7R3b_holds A) h8

end Poincare4D.B2S.StandaloneR3b
