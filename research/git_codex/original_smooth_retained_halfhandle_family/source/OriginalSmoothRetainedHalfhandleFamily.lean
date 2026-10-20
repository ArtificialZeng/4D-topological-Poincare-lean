import OriginalPieceSmoothRetainedHalfhandle

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.OriginalSmoothRetainedHalfhandleFamily
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalDisjointEndTubes
  ActualOriginalTransverseEndTubes ActualRetainedTubePieces ActualOriginalNeatTube
  OriginalCollaredNeatTubeFamily BoundaryCompatibleNeatFamily
  ActualSmoothRetainedHalfhandle ActualWholeCalibratedHalfhandle ActualWholeHalfhandleSeparation

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- The SAME original interleaved j/k and endpoint hypotheses produce actual
smooth retained whole half-handles on every original complement piece, with
disjoint WHOLE W images. The protected-region assertion concerns native bases. -/
theorem exists_original_smooth_retained_halfhandle_family (R : OriginalRealization U) :
    ∃ j k : ℕ → ℕ, j 0 = 0 ∧ StrictMono j ∧ (∀ m : ℕ, ∃ n : ℕ, m < j n) ∧
      (∀ n : ℕ, j n < k n ∧ k n < j (n + 1)) ∧ ∀ n : ℕ,
      (∀ {nPairs : ℕ} (p q : Fin nPairs → P),
        Injective (FiniteDisjointRegularArcFamily.endpoint p q) →
        (∀ i, bottom (U:Set P) (p i) ∈ retainedSet R (j (n+1))) →
        (∀ i, bottom (U:Set P) (q i) ∈
          connectedComponentIn (retainedSet R (j (n+1))) (bottom (U:Set P) (p i))) →
        (∀ i, q i ∉ connectedComponentIn
          {z : P | bottom (U:Set P) z ∈ retainedSet R (k n)} (p i)) →
        ∃ (γ : Fin nPairs → ℝ → P) (V : Fin nPairs → Set P)
          (T : ∀ i, RegularArcTube
            {z : P | bottom (U:Set P) z ∈ interior (retainedSet R (j n))} (p i) (q i))
          (B : TransverseTubeFamily R.bottom_function (R.inputs.level (k n))
            {z : P | bottom (U:Set P) z ∈ interior (retainedSet R (j n))} p q γ V T)
          (C : RetainedTubeFamily B {z : P | bottom (U:Set P) z ∈ retainedSet R (k n)})
          (Q : CollaredFiniteNeatTubeFamily C)
          (F : BoundaryCompatibleFamily C R.function (bottom (U:Set P)))
          (G : ∀ x : Σ i : Fin nPairs, Fin (C.pieces i).count,
            BottomSmoothRetainedHalfhandle R (k n) (F.charted.collars x) (F.halfspaces x)),
          (∀ x, F.charted.family.regions x = Q.family.regions x) ∧
          (∀ x,
            (F.charted.collars x).neat.correction = (Q.collars x).neat.correction ∧
            (F.charted.collars x).neat.radius ≤ (Q.collars x).neat.radius ∧
            range (F.charted.collars x).neat.map ⊆ range (Q.collars x).neat.map ∧
            range (F.charted.family.tubes x).map ⊆ range (Q.family.tubes x).map) ∧
          (∀ (x : Σ i : Fin nPairs, Fin (C.pieces i).count)
            (v : Metric.closedBall (0:Fin 3 → ℝ) (F.charted.collars x).neat.radius),
            bottom (U:Set P) ((F.charted.collars x).neat.map (⟨0,by constructor <;> norm_num⟩,v)) ∈
              frontier (retainedSet R (k n)) ∧
            bottom (U:Set P) ((F.charted.collars x).neat.map (⟨1,by constructor <;> norm_num⟩,v)) ∈
              frontier (retainedSet R (k n))) ∧
          (Pairwise fun (x y : Σ i : Fin nPairs, Fin (C.pieces i).count) =>
            Disjoint (range (G x).calibrated.map) (range (G y).calibrated.map)) ∧
          ∀ (x : Σ i : Fin nPairs, Fin (C.pieces i).count)
            (z : WholeHalfHandleDomain (G x).calibrated.base.radius),
            (G x).calibrated.base_point z ∈ Q.family.regions x) ∧
      (∀ {nPairs : ℕ} (p q : Fin nPairs → U),
        Injective (FiniteDisjointRegularArcFamily.endpoint p q) →
        (∀ i, top (U:Set P) (p i) ∈ retainedSet R (j (n+1))) →
        (∀ i, top (U:Set P) (q i) ∈
          connectedComponentIn (retainedSet R (j (n+1))) (top (U:Set P) (p i))) →
        (∀ i, q i ∉ connectedComponentIn
          {z : U | top (U:Set P) z ∈ retainedSet R (k n)} (p i)) →
        ∃ (γ : Fin nPairs → ℝ → U) (V : Fin nPairs → Set U)
          (T : ∀ i, RegularArcTube
            {z : U | top (U:Set P) z ∈ interior (retainedSet R (j n))} (p i) (q i))
          (B : TransverseTubeFamily R.top_function (R.inputs.level (k n))
            {z : U | top (U:Set P) z ∈ interior (retainedSet R (j n))} p q γ V T)
          (C : RetainedTubeFamily B {z : U | top (U:Set P) z ∈ retainedSet R (k n)})
          (Q : CollaredFiniteNeatTubeFamily C)
          (F : BoundaryCompatibleFamily C R.function (top (U:Set P)))
          (G : ∀ x : Σ i : Fin nPairs, Fin (C.pieces i).count,
            TopSmoothRetainedHalfhandle R (k n) (F.charted.collars x) (F.halfspaces x)),
          (∀ x, F.charted.family.regions x = Q.family.regions x) ∧
          (∀ x,
            (F.charted.collars x).neat.correction = (Q.collars x).neat.correction ∧
            (F.charted.collars x).neat.radius ≤ (Q.collars x).neat.radius ∧
            range (F.charted.collars x).neat.map ⊆ range (Q.collars x).neat.map ∧
            range (F.charted.family.tubes x).map ⊆ range (Q.family.tubes x).map) ∧
          (∀ (x : Σ i : Fin nPairs, Fin (C.pieces i).count)
            (v : Metric.closedBall (0:Fin 3 → ℝ) (F.charted.collars x).neat.radius),
            top (U:Set P) ((F.charted.collars x).neat.map (⟨0,by constructor <;> norm_num⟩,v)) ∈
              frontier (retainedSet R (k n)) ∧
            top (U:Set P) ((F.charted.collars x).neat.map (⟨1,by constructor <;> norm_num⟩,v)) ∈
              frontier (retainedSet R (k n))) ∧
          (Pairwise fun (x y : Σ i : Fin nPairs, Fin (C.pieces i).count) =>
            Disjoint (range (G x).calibrated.map) (range (G y).calibrated.map)) ∧
          ∀ (x : Σ i : Fin nPairs, Fin (C.pieces i).count)
            (z : WholeHalfHandleDomain (G x).calibrated.base.radius),
            (G x).calibrated.base_point z ∈ Q.family.regions x) := by
  classical
  obtain ⟨j,k,hj0,hjmono,hjcofinal,hjk,hfamilies⟩ :=
    exists_original_boundary_compatible_neat_family R
  refine ⟨j,k,hj0,hjmono,hjcofinal,hjk,?_⟩
  intro n
  constructor
  · intro nPairs p q hend hp hq hsep
    obtain ⟨γ,V,T,B,C,Q,F,hregions,hrefine,hfeet⟩ :=
      (hfamilies n).1 p q hend hp hq hsep
    let G : ∀ x : Σ i : Fin nPairs, Fin (C.pieces i).count,
        BottomSmoothRetainedHalfhandle R (k n) (F.charted.collars x) (F.halfspaces x) :=
      fun x => Classical.choice (exists_bottom_piece_smooth_retained_halfhandle R (k n) F x)
    refine ⟨γ,V,T,B,C,Q,F,G,hregions,hrefine,hfeet,?_,?_⟩
    · intro x y hxy
      apply bottom_images_disjoint R (G x).calibrated (G y).calibrated
      rw [F.charted.same_neat x,F.charted.same_neat y]
      exact F.charted.family.disjoint hxy
    · intro x z
      have hx : (G x).calibrated.base_point z ∈ range (F.charted.collars x).neat.map :=
        (G x).calibrated.base_original_range z
      rw [F.charted.same_neat x] at hx
      have hregion := F.charted.family.ranges x hx
      rw [hregions x] at hregion
      exact hregion
  · intro nPairs p q hend hp hq hsep
    obtain ⟨γ,V,T,B,C,Q,F,hregions,hrefine,hfeet⟩ :=
      (hfamilies n).2 p q hend hp hq hsep
    let G : ∀ x : Σ i : Fin nPairs, Fin (C.pieces i).count,
        TopSmoothRetainedHalfhandle R (k n) (F.charted.collars x) (F.halfspaces x) :=
      fun x => Classical.choice (exists_top_piece_smooth_retained_halfhandle R (k n) F x)
    refine ⟨γ,V,T,B,C,Q,F,G,hregions,hrefine,hfeet,?_,?_⟩
    · intro x y hxy
      apply top_images_disjoint R (G x).calibrated (G y).calibrated
      rw [F.charted.same_neat x,F.charted.same_neat y]
      exact F.charted.family.disjoint hxy
    · intro x z
      have hx : (G x).calibrated.base_point z ∈ range (F.charted.collars x).neat.map :=
        (G x).calibrated.base_original_range z
      rw [F.charted.same_neat x] at hx
      have hregion := F.charted.family.ranges x hx
      rw [hregions x] at hregion
      exact hregion

end Poincare4D.OriginalSmoothRetainedHalfhandleFamily
