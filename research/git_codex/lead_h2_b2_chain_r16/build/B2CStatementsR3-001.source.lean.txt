import B2CStatementsR2

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport NativeRelativeCriticalSwap
open ProperMorseHandleCharts DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {Z : RelTriad U}

/-- The flow-direction data of the product collar on the carrier. The time
coordinate increases along the descending field. A lower face is reached in
positive time, an upper face in negative time. On the side this is the
longitudinal coordinate, not the inward collar normal. -/
structure B2CProductCollarFiber (D : BoundaryData Z) (x : W U) where
  time : ℝ
  line : ℝ → W U
  /-- Start at the point in the fixed A3 collar. -/
  start : line 0 = x
  /-- A2's slab lines run to their end slice. A3 must retain the appropriate
  lower or upper face where the retained segment meets the mark. -/
  face : line time ∈ Z.lower ∪ Z.upper
  /-- Retain the full segment in the closed fixed region. A2's carved slab
  has whole side lines. For an A3 rounded chunk the fixed neighborhood
  must be chosen with this property. -/
  trace : MapsTo line (uIcc 0 time) (closure D.N ∩ Z.carrier)
  /-- A3 prescribes the product field in the collared smooth structure. -/
  product_field : IsMIntegralCurveOn (I := fiveModel) line D.Vref (uIcc 0 time)
  /-- A3's height is the affine product-time coordinate along the segment. -/
  product_height : ∀ t ∈ uIcc 0 time, D.base (line t) = D.base x - t

variable (Z)

/-- The R2 frontier and regularity rules, with the saturated segments of
the actual marked product collar. The regularity of the reference height on
the closed retained region is already part of the R2 rules. -/
structure AdmissibleInputR3 (D : BoundaryData Z) : Prop extends AdmissibleInput Z D where
  collar_fibers : ∀ x ∈ closure D.N ∩ Z.carrier, Nonempty (B2CProductCollarFiber D x)

variable {Z} (D : BoundaryData Z)

def B2S2R3 : Prop := AdmissibleInputR3 Z D → B2S2 D

def B2S3R3 : Prop := AdmissibleInputR3 Z D → B2S3 D

def B2S6R3 : Prop := AdmissibleInputR3 Z D → B2S6 D

def B2S7R3 : Prop := AdmissibleInputR3 Z D → B2S7 D

def B2S8R3 : Prop := AdmissibleInputR3 Z D → B2S8Reverse D ∧
  (B2S2R3 D → B2S3R3 D → B2S4 → B2S5 → B2S6R3 D → B2S7R3 D →
    Pi1Data Z → ∀ S : MorseState D, Allowed S {k | 2 ≤ k} →
      ∃ T : MorseState D, Changes S T ∧ Allowed T {2,3})

def B2R3 : Prop := AdmissibleInputR3 Z D → Pi1Data Z → RelativeMorse23 D

theorem b2R3_of_leaves
    (h1 : B2S1R2 D) (h2 : B2S2R3 D) (h3 : B2S3R3 D) (h4 : B2S4)
    (h5 : B2S5) (h6 : B2S6R3 D) (h7 : B2S7R3 D) (h8 : B2S8R3 D) : B2R3 D := by
  intro hA hpi
  have order := h2 hA
  obtain ⟨S⟩ := h1 hA.toAdmissibleInput
  obtain ⟨S', _, ho, _, _⟩ := order S
  obtain ⟨T, _, ht, _⟩ := h3 hA (h7 hA) hpi S' ho
  obtain ⟨T', _, hot, heq, hi⟩ := order T
  have ht' := allowed_of_reorder heq hi ht
  obtain ⟨R, _, hr, _, _⟩ := h6 hA h4 h5 (h7 hA) hpi T' hot ht'
  obtain ⟨R', _, hr'⟩ := (h8 hA).2 h2 h3 h4 h5 h6 h7 hpi R hr
  obtain ⟨F, _, hof, heqf, hif⟩ := order R'
  exact ⟨F, allowed_of_reorder heqf hif hr', hof⟩

end Poincare4D.B2S
