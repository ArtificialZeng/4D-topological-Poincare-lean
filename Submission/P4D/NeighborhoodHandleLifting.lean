import Submission.P4D.Port436
import Submission.P4D.PhysicalCoreCompression
import Submission.P4D.FreeAttachingDomainLifting
import Submission.P4D.NeighborhoodLiftTransport

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The four literal local handles now accept any source neighborhood of
the core and any original attaching germ. Compression is proved, not assumed. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open LashofNeighborhoodLiftTransport

namespace LashofNeighborhoodHandles

theorem index_zero (Q : Type*) [TopologicalSpace Q] :
    NeighborhoodLiftOn LashofZeroHandle.Space Q
      LashofZeroHandle.core LashofZeroHandle.attaching := by
  apply of_compression (E := LashofZeroHandle.expanded)
    LashofFreeAttachingDomain.Zero.cubical_extension
    LashofZeroHandle.core_subset_expanded
  · rw [LashofZeroHandle.attaching_eq_empty]
    exact empty_subset _
  · exact LashofPhysicalCoreCompression.index_zero

theorem index_one (Q : Type*) [TopologicalSpace Q] [T2Space Q] :
    NeighborhoodLiftOn Poincare4D.Euclidean4 Q
      LashofHandleContract.handleCore LashofHandleContract.attaching :=
  of_compression LashofFreeAttachingDomain.One.cubical_extension
    LashofHandleContract.core_subset_expanded
    (fun _ hx => ⟨hx.1.le,hx.2⟩) LashofPhysicalCoreCompression.index_one

theorem index_two (Q : Type*) [TopologicalSpace Q] [T2Space Q] :
    NeighborhoodLiftOn LashofTwoHandleGeometry.Space Q
      LashofTwoHandleGeometry.core LashofTwoHandleGeometry.attaching :=
  of_compression LashofFreeAttachingDomain.Two.cubical_extension
    LashofTwoHandleGeometry.core_subset_expanded
    (fun _ hx => ⟨hx.1.le,hx.2⟩) LashofPhysicalCoreCompression.index_two

theorem index_three (Q : Type*) [TopologicalSpace Q] [T2Space Q] :
    NeighborhoodLiftOn LashofThreeHandleGeometry.Space Q
      LashofThreeHandleGeometry.core LashofThreeHandleGeometry.attaching :=
  of_compression LashofFreeAttachingDomain.Three.cubical_extension
    LashofThreeHandleGeometry.core_subset_expanded
    (fun _ hx => ⟨hx.1.le,hx.2⟩) LashofPhysicalCoreCompression.index_three

end LashofNeighborhoodHandles
