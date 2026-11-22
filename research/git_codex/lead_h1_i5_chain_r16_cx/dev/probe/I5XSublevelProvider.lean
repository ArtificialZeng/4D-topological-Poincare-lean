import I5XSublevelClosedCell

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Metric Function Topology TopologicalSpace
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.I5X

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open NativeComparisonTransport

attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

-- These are the definitional conventions in Topology.Ball.UnitDisk.
private abbrev ReferenceDisk := closedBall (0 : Disk 2) 1

private abbrev referenceSphere : Set ReferenceDisk := Subtype.val ⁻¹' sphere (0 : Disk 2) 1

private def cellFromDisk : ReferenceDisk ≃ₜ ClosedCell 2 :=
  Homeomorph.setCongr (Set.ext fun _ => mem_closedBall_zero_iff)

private theorem cellFromDisk_boundary :
    cellFromDisk '' referenceSphere = range (cellBoundaryInclusion 2) := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z.val,mem_sphere_zero_iff_norm.mp hz⟩,rfl⟩
  · rintro ⟨z,rfl⟩
    let w : ReferenceDisk :=
      ⟨z.val,mem_closedBall_zero_iff.mpr z.property.le⟩
    exact ⟨w,mem_sphere_zero_iff_norm.mpr z.property,rfl⟩

/-- This argument accepts the Euclidean specialization of the library's
sublevel recognition theorem. It converts the smooth field, the differential,
and the two conventions for the reference disk. -/
theorem regularSublevelClosedCellLeaf_of_standardSublevelRecognition
    (recognise :
      ∀ (f : Disk 2 → ℝ), ContMDiff 𝓘(ℝ, Disk 2) 𝓘(ℝ, ℝ) ∞ f →
      ∀ d : ℝ, 0 < d → IsCompact {x | f x ≤ d} →
      ∀ Y : (x : Disk 2) → TangentSpace 𝓘(ℝ, Disk 2) x,
        ContMDiff 𝓘(ℝ, Disk 2) (𝓘(ℝ, Disk 2).prod 𝓘(ℝ, Disk 2)) ∞
          (fun x => (⟨x,Y x⟩ : TangentBundle 𝓘(ℝ, Disk 2) (Disk 2))) →
        (∀ x ∈ f ⁻¹' Icc 0 d, 0 < mvfderiv (I := 𝓘(ℝ, Disk 2)) f x (Y x)) →
        ∀ φ : ReferenceDisk → Disk 2, Continuous φ → Injective φ →
          range φ = {x | f x ≤ 0} → φ '' referenceSphere = {x | f x = 0} →
          ∃ b : ClosedCell 2 → Disk 2, Manifold.IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ b ∧
            range b = {x | f x ≤ 0} ∧ range (b ∘ cellBoundaryInclusion 2) = {x | f x = 0}) :
    regularSublevelClosedCellLeaf := by
  intro f hf d hd hK Y hY hpos ψ hψ hψi hψK hψC
  let φ : ReferenceDisk → Disk 2 := ψ ∘ cellFromDisk
  have hφK : range φ = {x | f x ≤ 0} := by
    rw [show φ = ψ ∘ cellFromDisk from rfl, range_comp, cellFromDisk.surjective.range_eq,
      image_univ, hψK]
  have hφC : φ '' referenceSphere = {x | f x = 0} := by
    rw [show φ = ψ ∘ cellFromDisk from rfl, image_comp, cellFromDisk_boundary, ← range_comp, hψC]
  have hfield : ContMDiff 𝓘(ℝ, Disk 2) (𝓘(ℝ, Disk 2).prod 𝓘(ℝ, Disk 2)) ∞
      (fun x => (⟨x,Y x⟩ : TangentBundle 𝓘(ℝ, Disk 2) (Disk 2))) := by
    intro x
    exact (contMDiffAt_vectorSpace_iff_contDiffAt
      (V := fun y : Disk 2 => (Y y : TangentSpace 𝓘(ℝ, Disk 2) y))).2 hY.contDiffAt
  have ht : ∀ x ∈ f ⁻¹' Icc 0 d, 0 < mvfderiv (I := 𝓘(ℝ, Disk 2)) f x (Y x) := by
    intro x hx
    rw [mvfderiv_eq_fderiv]
    exact hpos x hx
  exact recognise f hf.contMDiff d hd hK Y hfield ht φ (hψ.comp cellFromDisk.continuous)
    (hψi.comp cellFromDisk.injective) hφK hφC

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

theorem i5GeometryW_of_disk_approximation_and_regularSublevelClosedCell
    (R : OriginalRealization U) (hDisks : I5C.TransverseDiskApproximationLeaf U)
    (hCell : regularSublevelClosedCellLeaf) : i5GeometryW R :=
  i5GeometryW_of_disk_approximation_and_regularSublevelDiskCarrier R hDisks
    (regularSublevelDiskCarrierLeaf_of_regularSublevelClosedCell hCell)

end Poincare4D.H1.Handle.I5X
