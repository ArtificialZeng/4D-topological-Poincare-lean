import CollaredFiniteNeatTubeFamily

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.OriginalCollaredNeatTubeFamily
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalDisjointEndTubes
  ActualOriginalTransverseEndTubes ActualRetainedTubePieces ActualOriginalNeatTube
  ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualFilledRegularTailIdentity
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- ONE SAME original j/k produces complete positive retained-complement
intervals AND disjoint WHOLE collared neat tubes with compatible actual
ambient charts on BOTH physical ends.
Protected neighborhoods, intervals, parents, corrections, radii, collars and
charts are outputs; no desired family/chart/germ is a terminal input. -/
theorem exists_original_collared_finite_neat_tube_family (R : OriginalRealization U) :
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
          (Q : CollaredFiniteNeatTubeFamily C),
          ∀ (x : Σ i : Fin nPairs, Fin (C.pieces i).count)
            (v : Metric.closedBall (0 : Fin 3 → ℝ) ((Q.collars x).neat).radius),
            bottom (U : Set P) (((Q.collars x).neat).map (⟨0, by constructor <;> norm_num⟩, v)) ∈
              frontier (retainedSet R (k n)) ∧
            bottom (U : Set P) (((Q.collars x).neat).map (⟨1, by constructor <;> norm_num⟩, v)) ∈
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
          (Q : CollaredFiniteNeatTubeFamily C),
          ∀ (x : Σ i : Fin nPairs, Fin (C.pieces i).count)
            (v : Metric.closedBall (0 : Fin 3 → ℝ) ((Q.collars x).neat).radius),
            top (U : Set P) (((Q.collars x).neat).map (⟨0, by constructor <;> norm_num⟩, v)) ∈
              frontier (retainedSet R (k n)) ∧
            top (U : Set P) (((Q.collars x).neat).map (⟨1, by constructor <;> norm_num⟩, v)) ∈
              frontier (retainedSet R (k n))) := by
  obtain ⟨j, k, hj0, hjmono, hjcofinal, hjk, hfamilies⟩ :=
    exists_original_retained_complement_tube_pieces R
  refine ⟨j, k, hj0, hjmono, hjcofinal, hjk, ?_⟩
  intro n
  have hclosed : IsClosed (retainedSet R (k n)) := by
    rw [original_retained_eq_compl_interior_filledHull R (k n)]
    exact isOpen_interior.isClosed_compl
  constructor
  · intro nPairs p q hend hp hq hsep
    obtain ⟨γ, V, T, B, ⟨C⟩⟩ := (hfamilies n).1 p q hend hp hq hsep
    have hD : IsOpen {z : P | bottom (U : Set P) z ∈ interior (retainedSet R (j n))} :=
      isOpen_interior.preimage (bottom (U : Set P)).continuous
    have hS : IsClosed {z : P | bottom (U : Set P) z ∈ retainedSet R (k n)} :=
      hclosed.preimage (bottom (U : Set P)).continuous
    have hraw : {z : P | bottom (U : Set P) z ∈ retainedSet R (k n)} ⊆
        {z : P | R.inputs.level (k n) ≤ R.bottom_function z} := by
      intro z hz
      have hz' := hz.1
      change R.inputs.level (k n) ≤ R.function (bottom (U : Set P) z) at hz'
      rwa [R.bottom_baseline] at hz'
    obtain ⟨Q⟩ := exists_collared_finite_neat_tube_family R.data.bottom_smooth hD hS hraw C
    refine ⟨γ, V, T, B, C, Q, ?_⟩
    intro x v
    have hfeet := (C.pieces x.1).piece_feet x.2
    exact original_bottom_neat_tube_feet_frontier R (k n) ((Q.collars x).neat) hfeet.1 hfeet.2.1 v
  · intro nPairs p q hend hp hq hsep
    obtain ⟨γ, V, T, B, ⟨C⟩⟩ := (hfamilies n).2 p q hend hp hq hsep
    have hD : IsOpen {z : U | top (U : Set P) z ∈ interior (retainedSet R (j n))} :=
      isOpen_interior.preimage (top (U : Set P)).continuous
    have hS : IsClosed {z : U | top (U : Set P) z ∈ retainedSet R (k n)} :=
      hclosed.preimage (top (U : Set P)).continuous
    have hraw : {z : U | top (U : Set P) z ∈ retainedSet R (k n)} ⊆
        {z : U | R.inputs.level (k n) ≤ R.top_function z} := by
      intro z hz
      have hz' := hz.1
      change R.inputs.level (k n) ≤ R.function (top (U : Set P) z) at hz'
      rwa [R.top_baseline] at hz'
    obtain ⟨Q⟩ := exists_collared_finite_neat_tube_family R.data.top_smooth hD hS hraw C
    refine ⟨γ, V, T, B, C, Q, ?_⟩
    intro x v
    have hfeet := (C.pieces x.1).piece_feet x.2
    exact original_top_neat_tube_feet_frontier R (k n) ((Q.collars x).neat) hfeet.1 hfeet.2.1 v

end Poincare4D.OriginalCollaredNeatTubeFamily
