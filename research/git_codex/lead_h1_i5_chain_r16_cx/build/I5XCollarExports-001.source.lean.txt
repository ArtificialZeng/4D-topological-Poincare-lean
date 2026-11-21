import I5XCollarAssembly

noncomputable section
set_option autoImplicit false

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- Assemble the frozen DGPI5 consumer from disk general position and the
smaller interior marked-circle approximation premise. -/
theorem transverseDiskApproximationLeaf_of_diskGeneralPosition'
    (h : DGP.DiskGeneralPosition U) (hCircles : I5InteriorMarkedCircleApproximationLeaf U) :
    I5C.TransverseDiskApproximationLeaf U :=
  DGP.transverseDiskApproximationLeaf_of_diskGeneralPosition h
    (i5GeneratorCollarLeaf_of_interiorMarkedCircleApproximation hCircles)

theorem i5GeometryW_of_diskGeneralPosition (R : OriginalRealization U)
    (h : DGP.DiskGeneralPosition U) (hCircles : I5InteriorMarkedCircleApproximationLeaf U) :
    i5GeometryW R :=
  i5GeometryW_of_disk_approximation R
    (transverseDiskApproximationLeaf_of_diskGeneralPosition' h hCircles)

/-- The residual approximation premise has a literal positive-count
input on the actual first frontier of the anchored realization. -/
theorem anchored_i5_interiorCircle_actual_input (R : OriginalRealization U) :
    let S := H1F.anchoredOriginalRealization R
    let X := originalTail S 4
    ∃ b k : ℕ, 4 ≤ b ∧ 0 < k ∧ IsOpen (band S 0 b) ∧
      ∃ f : Fin k → C(CollarCircle,frontier X),
        I5C.GeneratesPi1Normal (fun i => f i (collarTurn 0)) (fun i => readCollarLoop (f i)) ∧
        (∀ i q, (f i q).val ∈ band S 0 b ∩ interiorStratum U) ∧
        ∀ i, ∃ F : (ambientCollarLoop (f i)).Homotopy (Path.refl (f i (collarTurn 0)).val),
          ∀ z, F z ∈ band S 0 b ∩ interiorStratum U := by
  let S := H1F.anchoredOriginalRealization R
  obtain ⟨b,hb,_,hB,G,hG,hgen,hnull⟩ := anchored_i5_collar_actual_input R
  obtain ⟨f,hf,hfi,hfn⟩ :=
    prepare_collar_circle_input (originalNeat S 4) hB G.base G.loop hgen hnull
  exact ⟨b,G.count,hb,hG,hB,f,hf,hfi,hfn⟩

end Poincare4D.H1.Handle.I5X
