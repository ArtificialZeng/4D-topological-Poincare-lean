import R11FCanonicalR3
import R11FH4FramingLeaf

noncomputable section

namespace Poincare4D.R11F.R3

open Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5Port H2R5PortBridge H3
open FiniteBranchingPlumbingTower Consumers

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}

/-- Local calibration inputs for the two actual chart families on one H4 return. -/
def CanonicalCalibratedAtlasInputs (C : CanonicalReturns seed)
    (M : H4BoundaryPhaseReads C.h3 C.h4) : Prop :=
  (∀ i j, CalibratedAtlasInput (M.b i j) (FiniteKinkPorts.outerRadius_pos _)
    (C.bFirst i j) (C.bSecond i j)) ∧
  (∀ i j, CalibratedAtlasInput (M.x i j) (FiniteKinkPorts.outerRadius_pos _)
    (C.xFirst i j) (C.xSecond i j))

/-- Reuse the existing chart selection. Its proof inputs certify the same
chosen glued centers, returns and reference sheets as the R3 assembler. -/
def canonicalChartsOfH4Framing (C : CanonicalReturns seed) (M : H4BoundaryPhaseReads C.h3 C.h4)
    (framing : H4WhitneyFramingLeaf C.h3 C.h4 M)
    (geometry : CanonicalCalibratedAtlasInputs C M) : CanonicalChartFamily C :=
  canonicalChartsOfRelativeProducts C
    (fun i j => (canonicalB_fit_iff_relative_product_atlas C i j).mp
      (canonicalB_fit_of_h4_framing C M framing i j (geometry.1 i j)))
    (fun i j => (canonicalX_fit_iff_relative_product_atlas C i j).mp
      (canonicalX_fit_of_h4_framing C M framing i j (geometry.2 i j)))

theorem canonical_active_h5_of_h4_framing_R3 (h : actualActiveReturns seed) :
    let C := (canonicalReturns h).returns
    ∀ (M : H4BoundaryPhaseReads C.h3 C.h4)
      (framing : H4WhitneyFramingLeaf C.h3 C.h4 M)
      (geometry : CanonicalCalibratedAtlasInputs C M),
      let A := canonicalChartsOfH4Framing C M framing geometry
      CanonicalRooms C A → ∀ (moves : CanonicalExtensions C A)
        (windows : BeltWindowsR3 (canonicalR3World C) moves.b.side),
        (∀ i a, IsEmbedding (windows.belts.belt i a)) →
        FinalPairingR3 (canonicalR3World C) moves.x.side windows.belts →
        Nonempty (CanonicalH5OutputR3 C) := by
  intro C M framing geometry A rooms moves windows embed pair
  exact canonical_h5_of_relative_products_R3 C _ _ rooms moves windows embed pair

end Poincare4D.R11F.R3
