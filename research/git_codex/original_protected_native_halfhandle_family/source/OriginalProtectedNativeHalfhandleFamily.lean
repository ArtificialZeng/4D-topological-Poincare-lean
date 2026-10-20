import OriginalProtectedSmoothRetainedHalfhandleFamily
import DisjointNativeTargetFamily

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.OriginalProtectedNativeHalfhandleFamily
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalDisjointEndTubes
  ActualOriginalTransverseEndTubes ActualRetainedTubePieces ActualOriginalNeatTube
  OriginalCollaredNeatTubeFamily BoundaryCompatibleNeatFamily
  ActualSmoothRetainedHalfhandle ActualWholeCalibratedHalfhandle ActualWholeHalfhandleSeparation
  ActualWholeHalfhandleProtectedTail ActualDisjointNativeHalfhandleTargets

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- The SAME original interleaved j/k and endpoint hypotheses produce actual
smooth retained whole half-handles whose ENTIRE five-dimensional images lie
in the original lower protected tail interior. Internally constructed genuine native open targets are pairwise disjoint and contained in that same interior. All saved G maps are unchanged. -/
theorem exists_original_protected_native_halfhandle_family (R : OriginalRealization U) :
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
        ∃ N : RestrictedNativeTargetFamily (fun x => (G x).chart)
          (fun x => range (G x).calibrated.map) (interior (retainedSet R (j n))),
          (∀ (x : Σ i : Fin nPairs, Fin (C.pieces i).count)
            (z : WholeHalfHandleDomain (G x).calibrated.base.radius),
            ActualWholeHalfhandleNativeExtension.wholeAmbientParameters z ∈ (N.chart x).source ∧
            N.chart x (ActualWholeHalfhandleNativeExtension.wholeAmbientParameters z) =
              (G x).calibrated.map z) ∧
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
          (∀ (x : Σ i : Fin nPairs, Fin (C.pieces i).count)
            (z : WholeHalfHandleDomain (G x).calibrated.base.radius),
            (G x).calibrated.base_point z ∈ Q.family.regions x) ∧
          ∀ (x : Σ i : Fin nPairs, Fin (C.pieces i).count)
            (z : WholeHalfHandleDomain (G x).calibrated.base.radius),
            (G x).calibrated.map z ∈ interior (retainedSet R (j n))) ∧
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
        ∃ N : RestrictedNativeTargetFamily (fun x => (G x).chart)
          (fun x => range (G x).calibrated.map) (interior (retainedSet R (j n))),
          (∀ (x : Σ i : Fin nPairs, Fin (C.pieces i).count)
            (z : WholeHalfHandleDomain (G x).calibrated.base.radius),
            ActualWholeHalfhandleNativeExtension.wholeAmbientParameters z ∈ (N.chart x).source ∧
            N.chart x (ActualWholeHalfhandleNativeExtension.wholeAmbientParameters z) =
              (G x).calibrated.map z) ∧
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
          (∀ (x : Σ i : Fin nPairs, Fin (C.pieces i).count)
            (z : WholeHalfHandleDomain (G x).calibrated.base.radius),
            (G x).calibrated.base_point z ∈ Q.family.regions x) ∧
          ∀ (x : Σ i : Fin nPairs, Fin (C.pieces i).count)
            (z : WholeHalfHandleDomain (G x).calibrated.base.radius),
            (G x).calibrated.map z ∈ interior (retainedSet R (j n))) := by
  classical
  obtain ⟨j,k,hj0,hjmono,hjcofinal,hjk,hfamilies⟩ :=
    ActualWholeHalfhandleProtectedTail.exists_original_protected_smooth_retained_halfhandle_family R
  refine ⟨j,k,hj0,hjmono,hjcofinal,hjk,?_⟩
  intro n
  constructor
  · intro nPairs p q hend hp hq hsep
    obtain ⟨γ,V,T,B,C,Q,F,G,hregions,hrefine,hfeet,hdisjoint,hbase,hprotected⟩ :=
      (hfamilies n).1 p q hend hp hq hsep
    have hcompact : ∀ x : Σ i : Fin nPairs, Fin (C.pieces i).count,
        IsCompact (range (G x).calibrated.map) := by
      intro x
      exact isCompact_range (G x).calibrated.closed_embedding.continuous
    have htarget : ∀ x : Σ i : Fin nPairs, Fin (C.pieces i).count,
        range (G x).calibrated.map ⊆ (G x).chart.target := by
      intro x w hw
      rcases hw with ⟨z,rfl⟩
      rw [← (G x).restriction z]
      exact (G x).chart.map_source ((G x).whole_source z)
    obtain ⟨N⟩ := exists_restricted_native_target_family (fun x => (G x).chart)
      (fun x => range (G x).calibrated.map) hcompact hdisjoint htarget
      (interior (retainedSet R (j n))) isOpen_interior
      (fun x w hw => by rcases hw with ⟨z,rfl⟩; exact hprotected x z)
    have hwhole : ∀ (x : Σ i : Fin nPairs, Fin (C.pieces i).count)
        (z : WholeHalfHandleDomain (G x).calibrated.base.radius),
        ActualWholeHalfhandleNativeExtension.wholeAmbientParameters z ∈ (N.chart x).source ∧
        N.chart x (ActualWholeHalfhandleNativeExtension.wholeAmbientParameters z) =
          (G x).calibrated.map z := by
      intro x z
      constructor
      · apply N.source_of_image_mem x _ ((G x).whole_source z)
        rw [(G x).restriction]
        exact mem_range_self z
      · exact (G x).restriction z
    exact ⟨γ,V,T,B,C,Q,F,G,N,hwhole,hregions,hrefine,hfeet,hdisjoint,hbase,hprotected⟩
  · intro nPairs p q hend hp hq hsep
    obtain ⟨γ,V,T,B,C,Q,F,G,hregions,hrefine,hfeet,hdisjoint,hbase,hprotected⟩ :=
      (hfamilies n).2 p q hend hp hq hsep
    have hcompact : ∀ x : Σ i : Fin nPairs, Fin (C.pieces i).count,
        IsCompact (range (G x).calibrated.map) := by
      intro x
      exact isCompact_range (G x).calibrated.closed_embedding.continuous
    have htarget : ∀ x : Σ i : Fin nPairs, Fin (C.pieces i).count,
        range (G x).calibrated.map ⊆ (G x).chart.target := by
      intro x w hw
      rcases hw with ⟨z,rfl⟩
      rw [← (G x).restriction z]
      exact (G x).chart.map_source ((G x).whole_source z)
    obtain ⟨N⟩ := exists_restricted_native_target_family (fun x => (G x).chart)
      (fun x => range (G x).calibrated.map) hcompact hdisjoint htarget
      (interior (retainedSet R (j n))) isOpen_interior
      (fun x w hw => by rcases hw with ⟨z,rfl⟩; exact hprotected x z)
    have hwhole : ∀ (x : Σ i : Fin nPairs, Fin (C.pieces i).count)
        (z : WholeHalfHandleDomain (G x).calibrated.base.radius),
        ActualWholeHalfhandleNativeExtension.wholeAmbientParameters z ∈ (N.chart x).source ∧
        N.chart x (ActualWholeHalfhandleNativeExtension.wholeAmbientParameters z) =
          (G x).calibrated.map z := by
      intro x z
      constructor
      · apply N.source_of_image_mem x _ ((G x).whole_source z)
        rw [(G x).restriction]
        exact mem_range_self z
      · exact (G x).restriction z
    exact ⟨γ,V,T,B,C,Q,F,G,N,hwhole,hregions,hrefine,hfeet,hdisjoint,hbase,hprotected⟩

end Poincare4D.OriginalProtectedNativeHalfhandleFamily
