# CX-ORIGINAL-BOUNDARY-COMPATIBLE-NEAT-FAMILY

```lean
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
              frontier (retainedSet R (k n))) 
```

Actual SAME-R/both-end/one-jk finite family, genuine H.chart equals same saved ambientchart as a PartialDiffeomorphism, wholefoot source/D safety and actual retainedhalfspaces. Internal true C.piecefeet/signs supply all roothalfspace inputs; old protectedregions and image-subset preserve whole disjointness. No desiredQ/H/germ premise. Actual relative(5,4)trace, globalpi0, Whitney/DET/product remain absent.
