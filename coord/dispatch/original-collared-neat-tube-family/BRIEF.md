# CX-ORIGINAL-COLLARED-NEAT-TUBE-FAMILY

Exact implemented original-R signature:

```lean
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
              frontier (retainedSet R (k n))) 
```

Internally selected protected open neighborhoods contain WHOLE old compact closed ranges. Fresh SAME-correction collars and genuine ambient charts constructed within these, preserving actual global height germ. Whole new images pairwise disjoint, actual complete retained intervals and true frontier feet. No desired family/germ/chart input. Current successor boundary_compatible_neat_family consumes root halfspacechart; do not count as relative handle tracing/cancellation/product. Official435 two primary001 and allownedAudit001 supplied; root handles exact Git.
