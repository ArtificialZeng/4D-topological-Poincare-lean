import BoundaryCompatibleNeatFamily

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.BoundaryCompatibleNeatFamily
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalDisjointEndTubes
  ActualOriginalTransverseEndTubes ActualRetainedTubePieces ActualOriginalNeatTube
  OriginalCollaredNeatTubeFamily ProperCobordism OriginalCountableMorseDecomposition
  ActualClosedTailCompactRegion
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- SAME R and ONE j/k on BOTH original physical ends, with actual finite
source-safe retained halfspaces on exactly the family's stored ambient charts.
The original finite hypotheses are retained; no family/chart/germ/H is input. -/
theorem exists_original_boundary_compatible_neat_family (R : OriginalRealization U) :
    ∃ j k : ℕ → ℕ, j 0 = 0 ∧ StrictMono j ∧ (∀ m : ℕ, ∃ n : ℕ, m < j n) ∧
      (∀ n : ℕ, j n < k n ∧ k n < j (n + 1)) ∧ ∀ n : ℕ,
      (∀ {nPairs : ℕ} (p q : Fin nPairs → P),
        Injective (FiniteDisjointRegularArcFamily.endpoint p q) →
        (∀ i, bottom (U : Set P) (p i) ∈ retainedSet R (j (n + 1))) →
        (∀ i, bottom (U : Set P) (q i) ∈
          connectedComponentIn (retainedSet R (j (n + 1))) (bottom (U : Set P) (p i))) →
        (∀ i, q i ∉ connectedComponentIn
          {z : P | bottom (U : Set P) z ∈ retainedSet R (k n)} (p i)) →
        ∃ (γ : Fin nPairs → ℝ → P) (V : Fin nPairs → Set P)
          (T : ∀ i, RegularArcTube
            {z : P | bottom (U : Set P) z ∈ interior (retainedSet R (j n))} (p i) (q i))
          (B : TransverseTubeFamily R.bottom_function (R.inputs.level (k n))
            {z : P | bottom (U : Set P) z ∈ interior (retainedSet R (j n))} p q γ V T)
          (C : RetainedTubeFamily B {z : P | bottom (U : Set P) z ∈ retainedSet R (k n)})
          (Q : CollaredFiniteNeatTubeFamily C)
          (F : BoundaryCompatibleFamily C R.function (bottom (U : Set P))),
          (∀ x, F.charted.family.regions x = Q.family.regions x) ∧
          (∀ x,
            (F.charted.collars x).neat.correction = (Q.collars x).neat.correction ∧
            (F.charted.collars x).neat.radius ≤ (Q.collars x).neat.radius ∧
            range (F.charted.collars x).neat.map ⊆ range (Q.collars x).neat.map ∧
            range (F.charted.family.tubes x).map ⊆ range (Q.family.tubes x).map) ∧
          ∀ (x : Σ i : Fin nPairs, Fin (C.pieces i).count)
            (v : Metric.closedBall (0 : Fin 3 → ℝ) (F.charted.collars x).neat.radius),
            bottom (U : Set P) ((F.charted.collars x).neat.map (⟨0, by constructor <;> norm_num⟩, v)) ∈
              frontier (retainedSet R (k n)) ∧
            bottom (U : Set P) ((F.charted.collars x).neat.map (⟨1, by constructor <;> norm_num⟩, v)) ∈
              frontier (retainedSet R (k n))) ∧
      (∀ {nPairs : ℕ} (p q : Fin nPairs → U),
        Injective (FiniteDisjointRegularArcFamily.endpoint p q) →
        (∀ i, top (U : Set P) (p i) ∈ retainedSet R (j (n + 1))) →
        (∀ i, top (U : Set P) (q i) ∈
          connectedComponentIn (retainedSet R (j (n + 1))) (top (U : Set P) (p i))) →
        (∀ i, q i ∉ connectedComponentIn
          {z : U | top (U : Set P) z ∈ retainedSet R (k n)} (p i)) →
        ∃ (γ : Fin nPairs → ℝ → U) (V : Fin nPairs → Set U)
          (T : ∀ i, RegularArcTube
            {z : U | top (U : Set P) z ∈ interior (retainedSet R (j n))} (p i) (q i))
          (B : TransverseTubeFamily R.top_function (R.inputs.level (k n))
            {z : U | top (U : Set P) z ∈ interior (retainedSet R (j n))} p q γ V T)
          (C : RetainedTubeFamily B {z : U | top (U : Set P) z ∈ retainedSet R (k n)})
          (Q : CollaredFiniteNeatTubeFamily C)
          (F : BoundaryCompatibleFamily C R.function (top (U : Set P))),
          (∀ x, F.charted.family.regions x = Q.family.regions x) ∧
          (∀ x,
            (F.charted.collars x).neat.correction = (Q.collars x).neat.correction ∧
            (F.charted.collars x).neat.radius ≤ (Q.collars x).neat.radius ∧
            range (F.charted.collars x).neat.map ⊆ range (Q.collars x).neat.map ∧
            range (F.charted.family.tubes x).map ⊆ range (Q.family.tubes x).map) ∧
          ∀ (x : Σ i : Fin nPairs, Fin (C.pieces i).count)
            (v : Metric.closedBall (0 : Fin 3 → ℝ) (F.charted.collars x).neat.radius),
            top (U : Set P) ((F.charted.collars x).neat.map (⟨0, by constructor <;> norm_num⟩, v)) ∈
              frontier (retainedSet R (k n)) ∧
            top (U : Set P) ((F.charted.collars x).neat.map (⟨1, by constructor <;> norm_num⟩, v)) ∈
              frontier (retainedSet R (k n))) := by
  obtain ⟨j, k, hj0, hjmono, hjcofinal, hjk, hfamilies⟩ :=
    exists_original_collared_finite_neat_tube_family R
  refine ⟨j, k, hj0, hjmono, hjcofinal, hjk, ?_⟩
  intro n
  constructor
  · intro nPairs p q hend hp hq hsep
    obtain ⟨γ, V, T, B, C, Q, _oldfeet⟩ := (hfamilies n).1 p q hend hp hq hsep
    have hD : IsOpen {z : P | bottom (U : Set P) z ∈ interior (retainedSet R (j n))} :=
      isOpen_interior.preimage (bottom (U : Set P)).continuous
    obtain ⟨F, hregions, hrefine⟩ := exists_boundary_compatible_neat_family (M := P)
      R.function (bottom (U : Set P)) (bottom (U : Set P)).continuous R.bottom_baseline
      hD R.data.bottom_smooth C Q
    refine ⟨γ, V, T, B, C, Q, F, hregions, hrefine, ?_⟩
    intro x v
    have hfeet := (C.pieces x.1).piece_feet x.2
    exact original_bottom_neat_tube_feet_frontier R (k n) (F.charted.collars x).neat
      hfeet.1 hfeet.2.1 v
  · intro nPairs p q hend hp hq hsep
    obtain ⟨γ, V, T, B, C, Q, _oldfeet⟩ := (hfamilies n).2 p q hend hp hq hsep
    have hD : IsOpen {z : U | top (U : Set P) z ∈ interior (retainedSet R (j n))} :=
      isOpen_interior.preimage (top (U : Set P)).continuous
    obtain ⟨F, hregions, hrefine⟩ := exists_boundary_compatible_neat_family (M := U)
      R.function (top (U : Set P)) (top (U : Set P)).continuous R.top_baseline
      hD R.data.top_smooth C Q
    refine ⟨γ, V, T, B, C, Q, F, hregions, hrefine, ?_⟩
    intro x v
    have hfeet := (C.pieces x.1).piece_feet x.2
    exact original_top_neat_tube_feet_frontier R (k n) (F.charted.collars x).neat
      hfeet.1 hfeet.2.1 v

end Poincare4D.BoundaryCompatibleNeatFamily
