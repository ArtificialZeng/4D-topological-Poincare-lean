import I5XCircleAvoidTrack

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The finite circle approximation works on the original free homotopy
classes. Each new circle avoids the entire previously constructed family. -/
theorem finite_embedded_circles_with_band_tracks {X B : Set (W U)} (N : NeatFrontier U X)
    (hB : IsOpen B) {k : ℕ} (f : Fin k → C(CollarCircle,frontier X))
    (hf : ∀ i q, (f i q).val ∈ B ∩ interiorStratum U) :
    ∃ G : Fin k → I5PeriodicEmbeddedRead N B,
      Pairwise (fun i j => Disjoint (range (G i).read) (range (G j).read)) ∧
      ∀ i, ∃ H : (f i).Homotopy (G i).germ.frontierRead, ∀ z, (H z).val ∈ B := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨G,hG,hTrack⟩ := ih (fun i => f i.succ) (fun i => hf i.succ)
    obtain ⟨g,hDis,H,hH⟩ := embedded_circle_avoiding_with_track N hB (f 0) (hf 0)
      (fun i => (G i).read) (fun i => (G i).smooth) (fun i => (G i).period)
    let A : Fin (k+1) → I5PeriodicEmbeddedRead N B := Fin.cons g G
    refine ⟨A,?_,?_⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j' => simpa [A] using hDis j'
      | succ i' =>
        cases j using Fin.cases with
        | zero => simpa [A] using (hDis i').symm
        | succ j' =>
          have hn : i' ≠ j' := fun he => hij (congrArg Fin.succ he)
          simpa [A] using hG hn
    · intro i
      cases i using Fin.cases with
      | zero =>
        change ∃ K : (f 0).Homotopy g.germ.frontierRead, ∀ z, (K z).val ∈ B
        exact ⟨H,hH⟩
      | succ j =>
        change ∃ K : (f j.succ).Homotopy (G j).germ.frontierRead, ∀ z, (K z).val ∈ B
        exact hTrack j

/-- The final I5 circle leaf. No normal generation or contraction is
needed for this approximation; those premises are used by its consumer. -/
theorem i5InteriorCircleGermApproximationLeaf_holds : I5InteriorCircleGermApproximationLeaf U := by
  intro X N B hB k f _ hf _
  obtain ⟨G,hG,hH⟩ := finite_embedded_circles_with_band_tracks N hB f hf
  refine ⟨fun i => (G i).germ,?_,hH⟩
  intro i j hij
  rw [(G i).germ_image,(G j).germ_image]
  rw [Set.range_comp,Set.range_comp]
  exact disjoint_image_of_injective Subtype.val_injective (hG hij)

end Poincare4D.H1.Handle.I5X
