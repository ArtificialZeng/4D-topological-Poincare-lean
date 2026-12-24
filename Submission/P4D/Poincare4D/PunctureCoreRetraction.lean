import Submission.P4D.Port436
import Submission.P4D.Poincare4D.DiskEmbeddingRetraction
import Submission.P4D.Poincare4D.ChartDiskCore

noncomputable section

/-! Under the exact homotopy-four-sphere manifold assumptions, the actual
chart sphere is filled in the disk exterior and then pasted to its identity
there. No filling, CW type, or whole-manifold retraction is a hypothesis. -/
noncomputable section
open scoped ContinuousMap
set_option autoImplicit false
namespace Poincare4D.PunctureCoreRetraction
open Set Metric Topology DifferentialGeometry.Topology
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]

theorem diskSphereInOutside_nullhomotopic (h : M ≃ₕ Sphere4)
    (d : Disk 4→M) (hd : isChartDisk d) :
    (diskSphereInOutside d hd.isClosedEmbedding).Nullhomotopic :=
  PunctureRadialCore.sphereMap_nullhomotopic_compl_chartDisk h d hd 2
    (diskSphereInOutside d hd.isClosedEmbedding)

/-- The filling of this characteristic sphere is obtained from the already
proved puncture homotopy vanishing, with its exact prescribed boundary. -/
theorem exists_chartDisk_extension (h : M ≃ₕ Sphere4) (d : Disk 4→M) (hd : isChartDisk d) :
    ∃F : C(Disk 4,PunctureRadialCore.Core d),
      ∀x : sphere (0:Euclidean4) 1,
        F ⟨x,sphere_subset_closedBall x.2⟩=diskSphereInOutside d hd.isClosedEmbedding x :=
  Poincare.Topology.exists_disk_extension_of_nullhomotopic
    (diskSphereInOutside d hd.isClosedEmbedding) (diskSphereInOutside_nullhomotopic h d hd)

/-- An actual continuous retraction of the entire benchmark manifold onto
the complement of any chart disk interior. All filling data is derived. -/
theorem exists_chartDisk_core_retraction (h : M ≃ₕ Sphere4)
    (d : Disk 4→M) (hd : isChartDisk d) :
    ∃r : C(M,PunctureRadialCore.Core d),
      ∀x : PunctureRadialCore.Core d, r x=x := by
  obtain ⟨F,hF⟩ := exists_chartDisk_extension h d hd
  exact exists_retraction_of_disk_filling d hd.isClosedEmbedding hd.isOpen_image_diskInterior F hF
end Poincare4D.PunctureCoreRetraction
