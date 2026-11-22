import B2CCancellationReduction
import B2SReduce

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable (Z : RelTriad U)

/-- Seed controls on the same marked chunk. The existing `BoundaryData`
supplies the collar height equations, smoothness and side tangency. -/
structure AdmissibleInput (D : BoundaryData Z) : Prop where
  /-- The horizontal input face has a resident, from the A3 choice of lower face. -/
  lower_nonempty : Z.lower.Nonempty
  /-- The horizontal output face has a resident, from the A3 choice of upper face. -/
  upper_nonempty : Z.upper.Nonempty
  /-- The prescribed descent survives at the frontier, from the A3 face collars
  on the H1 neat chunk. On the side the descent is along the product time. -/
  frontier_descent : ∀ x ∈ frontier Z.carrier, dfV fiveModel D.base D.Vref x < 0
  /-- The chosen fixed collar has closure in the A3 regular descending
  collar along the carrier, leaving a compact interior region for the seed. -/
  closed_collar_descent : ∀ x ∈ closure D.N ∩ Z.carrier, dfV fiveModel D.base D.Vref x < 0

variable {Z : RelTriad U} (D : BoundaryData Z)

def B2S1R2 : Prop := AdmissibleInput Z D → Nonempty (MorseState D)

/-- Clearance belongs to the actual crossing and its actual old strip. -/
structure B2CCrossingClearance {S : MorseState D} {C : NativePair S}
    (X : OneCrossing C) : Prop where
  hclear : closure (range X.gamma) ⊆ originalCancellationRoom D
  hOld : originalSweep C (C.b - C.a) (originalStripUnitDefect C) ∩
    S.f ⁻¹' Ioo C.a C.b ⊆ originalCancellationRoom D
  hmark : Disjoint (Crit S \ {C.p, C.q}) (closure D.N)

/-- First cancellation consumes the clearance of the individual crossing. -/
def B2S7R2 : Prop := ∀ (S : MorseState D) (C : NativePair S) (X : OneCrossing C),
  B2CCrossingClearance D X →
  ∃ T : MorseState D, Changes S T ∧ Crit T = Crit S \ {C.p,C.q} ∧
    (∀ x ∈ Crit T, Index T x = Index S x)

/-- The lower-index producer has to supply clearance at each cancellation call. -/
def B2S3R2 : Prop := AdmissibleInput Z D → B2S7R2 D → Pi1Data Z →
  ∀ S : MorseState D, Ordered S →
    ∃ T : MorseState D, Changes S T ∧ Allowed T {k | 1 ≤ k} ∧
      (∀ k, 2 ≤ k → countIndex T k = countIndex S k)

/-- The trade keeps the original index accounting and uses cleared cancellation. -/
def B2S6R2 : Prop := AdmissibleInput Z D → B2S4 → B2S5 → B2S7R2 D → Pi1Data Z →
  ∀ S : MorseState D, Ordered S → Allowed S {k | 1 ≤ k} →
    ∃ T : MorseState D, Changes S T ∧ Allowed T {k | 2 ≤ k} ∧
      countIndex T 3 = countIndex S 3 + countIndex S 1 ∧
      (∀ k, k ≠ 0 → k ≠ 1 → k ≠ 3 → countIndex T k = countIndex S k)

/-- The reversed collar and the original high-index output with R2 dependencies. -/
def B2S8R2 : Prop := AdmissibleInput Z D → B2S8Reverse D ∧
  (B2S2 D → B2S3R2 D → B2S4 → B2S5 → B2S6R2 D → B2S7R2 D →
    Pi1Data Z → ∀ S : MorseState D, Allowed S {k | 2 ≤ k} →
      ∃ T : MorseState D, Changes S T ∧ Allowed T {2,3})

/-- The final B2 output on the same admissible chunk and the same B1 data. -/
def B2R2 : Prop := AdmissibleInput Z D → Pi1Data Z → RelativeMorse23 D

theorem b2R2_of_leaves
    (h1 : B2S1R2 D) (h2 : B2S2 D) (h3 : B2S3R2 D) (h4 : B2S4)
    (h5 : B2S5) (h6 : B2S6R2 D) (h7 : B2S7R2 D) (h8 : B2S8R2 D) : B2R2 D := by
  intro hA hpi
  obtain ⟨S⟩ := h1 hA
  obtain ⟨S', _, ho, _, _⟩ := h2 S
  obtain ⟨T, _, ht, _⟩ := h3 hA h7 hpi S' ho
  obtain ⟨T', _, hot, heq, hi⟩ := h2 T
  have ht' := allowed_of_reorder heq hi ht
  obtain ⟨R, _, hr, _, _⟩ := h6 hA h4 h5 h7 hpi T' hot ht'
  obtain ⟨R', _, hr'⟩ := (h8 hA).2 h2 h3 h4 h5 h6 h7 hpi R hr
  obtain ⟨F, _, hof, heqf, hif⟩ := h2 R'
  exact ⟨F, allowed_of_reorder heqf hif hr', hof⟩

end Poincare4D.B2S
