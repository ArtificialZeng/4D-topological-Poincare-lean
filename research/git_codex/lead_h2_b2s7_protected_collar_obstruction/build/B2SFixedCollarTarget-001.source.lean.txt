import B2SStatements
import NativeGradientFlowLaws

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {Z : RelTriad U} {D : BoundaryData Z}

/-- The exact requested output of the original cancellation clause at one pair. -/
def PairRemoval {S : MorseState D} (C : NativePair S) : Prop :=
  ∃ T : MorseState D, Changes S T ∧ Crit T = Crit S \ {C.p,C.q} ∧
    (∀ x ∈ Crit T, Index T x = Index S x)

/-- The closure obstruction on the literal original crossing. -/
def FixedCollarObstruction (D : BoundaryData Z) : Prop :=
  ∀ (S : MorseState D) (C : NativePair S), OneCrossing C →
    (C.p ∈ closure D.N ∨ C.q ∈ closure D.N) → ¬ PairRemoval C

/-- Room in the original carrier for a compactly supported interior move. -/
def CancellationRoom (D : BoundaryData Z) (K : Set (W U)) : Prop :=
  ∃ O : Set (W U), IsOpen O ∧ K ⊆ O ∧ IsCompact (closure O) ∧
    closure O ⊆ (interior Z.carrier \ closure D.N) ∩ {x | nativeModel.IsInteriorPoint x}

/-- The strengthened check retains a genuine crossing with identical orbit,
strip and flow in the same carrier, and changes the protected open set. -/
def ExpandedCollarCounterexample {S : MorseState D} {C : NativePair S}
    (X : OneCrossing C) : Prop :=
  ∃ (D' : BoundaryData Z) (S' : MorseState D') (C' : NativePair S') (X' : OneCrossing C'),
    D'.N = D.N ∪ (interior Z.carrier ∩ (closure (range X.gamma) ∪ Crit S)ᶜ) ∧
    D'.base = S.f ∧ (∀ x, D'.Vref x = S.V x) ∧
    S'.f = S.f ∧ (∀ x, S'.V x = S.V x) ∧ Crit S' = Crit S ∧
    C'.p = C.p ∧ C'.q = C.q ∧ C'.a = C.a ∧ C'.b = C.b ∧
    HEq C'.strip C.strip ∧ HEq C'.flow C.flow ∧ X'.gamma = X.gamma ∧
    C'.tube = closure (range X.gamma) ∧ C.p ∈ closure D'.N ∧ ¬ B2S7 D'

end Poincare4D.B2S
