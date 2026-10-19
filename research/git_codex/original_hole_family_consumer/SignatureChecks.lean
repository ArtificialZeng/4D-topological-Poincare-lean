import AnchoredTubeGeometry
import DifferentialGeometry.Topology.Homeomorph.CompactSupportExtension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

open Set Metric Topology

-- TYPE-CHECK ONLY: this file proves no new theorem and declares no axiom.
#check (∀ {M ι : Type*} [TopologicalSpace M] [T2Space M]
    (c : ι → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) M)
    (hc : ∀ i, closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2 ⊆ (c i).source)
    (hsep : Pairwise (fun i j => Disjoint
      (c i '' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2)
      (c j '' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2)))
    (hLF : LocallyFinite (fun i => c i '' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2))
    (W : ι → Set M) (hW : ∀ i, IsOpen (W i)) (hcenter : ∀ i, c i 0 ∈ W i),
    ∃ H : M ≃ₜ M,
      (∀ i, H '' (c i '' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) ⊆ W i) ∧
      (∀ i, H (c i 0) = c i 0) ∧
      (∀ i, H '' (c i '' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2) =
        c i '' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2) ∧
      (∀ x, x ∉ ⋃ i, c i '' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2 → H x = x) : Prop)

-- Exact WHOLE-original-hole output needed by the existing p309 consumer.
#check (∀ {M ι : Type*} [TopologicalSpace M] (b : ι → M) (B : ι → Set M),
    ∃ A : LashofTubeAssembly.AnchoredFlatChartFamily M 3 ι,
      (∀ i, A.p i = b i) ∧ (∀ i, B i ⊆ A.toChartFamilyData.D i) : Prop)

#check DifferentialGeometry.Topology.exists_homeomorph_extension_of_isOpenEmbedding
#check DifferentialGeometry.Topology.extendHomeomorphOpen
#check LashofTubeAssembly.AnchoredFlatChartFamily.center_mem_interior_D
#check LashofTubeAssembly.FlatChartFamily.toGlobalIsotopy
#check Homeomorph.liftClosedCover
#check Homeomorph.unitBall
#check OpenPartialHomeomorph.univBall
