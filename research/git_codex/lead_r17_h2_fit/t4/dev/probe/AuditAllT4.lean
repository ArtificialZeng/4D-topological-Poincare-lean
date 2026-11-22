import H2NFitR2
import H2NLayoutOf
import H2NA2R2
import H2NChartsR2
import H2NSlabChartsR2
import H2NWallReadR2
import H2NWallChartCore
import H2NWallChartsR2
import H2NModelBridge
import H2NDisjointSupply
import H2NDisjointBands
import H2NBallModel
import H2NBallCollars
import H2NSlabCollarR2
import H2NSlabBandsR2
import H2KRoundedAdapter
import Lean

set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K ProperMorseHandleCharts B2S
open DifferentialGeometry.Topology NativeRelativeCriticalSwap
open CompactTriadInterface (Corner5 triadModel CollaredFace)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

-- Compiled non-vacuity checks on the canonical R2 layout at index 0 and positive indices
example {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    A2TargetR2 (jointLayoutR2 O B X) (jointSlabsR2 O B X) (jointPushR2 O B X) :=
  a2_on_jointR2 O B X

example {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed) :
    (designedFitR2 O 0).bottomExtra = none :=
  designedFitR2_zero_no_extra O

example {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    Nonempty (CorneredPiece ((jointLayoutR2 O B X).Yplus i).carrier) ∧
    Nonempty (CorneredPiece ((jointLayoutR2 O B X).Qplus i).carrier) :=
  ⟨joint_y_pieceR2_nonempty O B X i, joint_q_pieceR2_nonempty O B X i⟩

example {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    ∃ x : ((jointLayoutR2 O B X).Yplus 0).carrier,
      MarkSlabWallPointOf (designedFitR2 O) 0 .yAway x.val ∧
      slabHeight O 0 .yAway x.val = 1 / 2 :=
  joint_slab_wall_residentR2_zero_away O B X

example {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    ((jointLayoutR2 O B X).Yplus i).side.Nonempty ∧
    ((jointLayoutR2 O B X).Qplus i).side.Nonempty :=
  joint_side_residentsR2 O B X i

-- Exact kernel audit across all 6 parent + 9 t4 official modules
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[
    `H2NFitR2, `H2NLayoutOf, `H2NA2R2, `H2NChartsR2, `H2NSlabChartsR2, `H2NWallReadR2,
    `H2NWallChartCore, `H2NWallChartsR2, `H2NModelBridge, `H2NDisjointSupply,
    `H2NDisjointBands, `H2NBallModel, `H2NBallCollars, `H2NSlabCollarR2, `H2NSlabBandsR2
  ]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for m in modules do
    let some j := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let ns := env.header.moduleData[j]!.constNames
    for n in ns do
      let some ci := env.find? n | throwError "Missing declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome ||
          (n.toString.splitOn "_unsafe_rec").length != 1 then
        throwError "Forbidden declaration {n}"
      let axs ← collectAxioms n
      unless axs.all allowed.contains do
        throwError "{n} uses disallowed axioms {axs}"
      count := count + 1
  logInfo m!"FULL AUDIT PASS: {modules.size} modules, {count} declarations, allowed axioms only"

end Poincare4D.H2N
