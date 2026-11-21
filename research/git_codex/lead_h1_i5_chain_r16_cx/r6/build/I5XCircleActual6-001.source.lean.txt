import I5XCircleClosure

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Two literal copies of the same constant loop exercise the disjoint
construction on the actual first positive anchored frontier. -/
theorem anchored_i5_two_constant_circle_germs (R : OriginalRealization U) :
    let S := H1F.anchoredOriginalRealization R
    let X := originalTail S 4
    ∃ (b : ℕ) (_ : 4 ≤ b) (p : frontier X)
      (A : Fin 2 → I5RegularCircleGerm X (band S 0 b)),
      p.val ∈ band S 0 b ∩ interiorStratum U ∧
      Pairwise (fun i j => Disjoint ((A i).read '' sphere 0 1) ((A j).read '' sphere 0 1)) ∧
      ∀ i, ∃ H : (ContinuousMap.const CollarCircle p).Homotopy (A i).frontierRead,
        ∀ z, (H z).val ∈ band S 0 b := by
  let S := H1F.anchoredOriginalRealization R
  let X := originalTail S 4
  let N := originalNeat S 4
  obtain ⟨b,x,ψ,i,r,hb,hx,hr,_,h₀,hBand,_,_,_⟩ := anchored_i5_interior_level_chart R
  let p : frontier X := ⟨x.val,hx⟩
  have hp : p.val ∈ band S 0 b ∩ interiorStratum U := by
    refine ⟨?_,?_⟩
    · change x.val ∈ band S 0 b
      rw [← h₀]
      exact hBand (mem_ball_self hr)
    · rw [I3Middle.physical_interior_native]
      exact x.property
  let l : Fin 2 → C(CollarCircle,frontier X) := fun _ => ContinuousMap.const CollarCircle p
  obtain ⟨G,hG,hH⟩ := finite_embedded_circles_with_band_tracks N (isOpen_band S 0 b) l
    (fun _ _ => hp)
  refine ⟨b,hb,p,fun i => (G i).germ,hp,?_,hH⟩
  intro i j hij
  rw [(G i).germ_image,(G j).germ_image]
  rw [Set.range_comp,Set.range_comp]
  exact disjoint_image_of_injective Subtype.val_injective (hG hij)

/-- The universal collar conclusion on all actual positive-count normal
generators, with their actual compact frontier and band. -/
theorem anchored_i5_collared_generator_family (R : OriginalRealization U) :
    let S := H1F.anchoredOriginalRealization R
    ∃ b k : ℕ, 4 ≤ b ∧ 0 < k ∧
      Nonempty (DGP.I5CollaredGenerators (originalNeat S 4) (band S 0 b) k) := by
  let S := H1F.anchoredOriginalRealization R
  obtain ⟨b,hb,hX,hB,G,hPos,hGen,hNull⟩ := anchored_i5_collar_actual_input R
  exact ⟨b,G.count,hb,hPos,i5GeneratorCollarLeaf_holds (originalTail S 4)
    (originalNeat S 4) hX (band S 0 b) hB G.count G.base G.loop hGen hNull⟩

/-- The actual positive-count normal generators have pairwise disjoint
transverse embedded disks after the accepted disk general position theorem. -/
theorem anchored_i5_transverse_disk_family (R : OriginalRealization U) :
    let S := H1F.anchoredOriginalRealization R
    let X := originalTail S 4
    let N := originalNeat S 4
    ∃ b k : ℕ, 4 ≤ b ∧ 0 < k ∧
      ∃ D : Fin k → I5C.TransverseInteriorDisk X N (band S 0 b),
        Pairwise (fun i j => Disjoint (D i).disk (D j).disk) ∧
        I5C.GeneratesPi1Normal (fun i => (D i).boundaryBase) (fun i => (D i).boundaryLoop) := by
  let S := H1F.anchoredOriginalRealization R
  obtain ⟨b,hb,hX,hB,G,hPos,hGen,hNull⟩ := anchored_i5_collar_actual_input R
  exact ⟨b,G.count,hb,hPos,transverseDiskApproximationLeaf_holds (originalTail S 4)
    (originalNeat S 4) hX (band S 0 b) hB G.count G.base G.loop hGen hNull⟩

end Poincare4D.H1.Handle.I5X
