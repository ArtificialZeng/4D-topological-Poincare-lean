import OpenChartLiftTransport
import ProtectedHornAdjoining

/-! The original ambient space, old protected neighborhood, whole parameter
horn, and carrier-exterior domain/values are retained in actual partial charts. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open LashofNeighborhoodLiftTransport
open LashofChartHandleAssembly (ProtectedAdjoiningOn ProtectedHornAdjoiningOn)

namespace LashofOpenChartTransfer

variable {E M Q : Type*} [TopologicalSpace E] [TopologicalSpace M]
  [TopologicalSpace Q]

/-- The original ambient front is pulled back only on the actual chart domain.
The final protected spatial adjoining is entirely in the original ambient M. -/
theorem protected_adjoining [RegularSpace M]
    (c : OpenPartialHomeomorph E M) {K X : Set E} (hK : IsCompact K)
    (hlift : NeighborhoodLiftOn E Q K X)
    (hKS : K ⊆ c.source) (hXS : X ⊆ c.source) :
    ProtectedAdjoiningOn (Q := Q) (c '' K) (c '' X) :=
  LashofChartHandleAssembly.protected_adjoining
    (hK.image_of_continuousOn (c.continuousOn.mono hKS))
    (of_openPartialHomeomorph c hlift hKS hXS)

/-- Whole-horn adjoining, genuine old-D neighborhood agreement, and exact
carrier-exterior domain/value preservation on the original ambient M. -/
theorem protected_horn_adjoining [RegularSpace M]
    (c : OpenPartialHomeomorph E M) {K X : Set E} (hK : IsCompact K)
    (hlift : NeighborhoodLiftOn E Q K X)
    (hKS : K ⊆ c.source) (hXS : X ⊆ c.source) :
    ProtectedHornAdjoiningOn (Q := Q) (c '' K) (c '' X) :=
  LashofChartHandleAssembly.horn_of_cubical
    (protected_adjoining c hK hlift hKS hXS)

end LashofOpenChartTransfer

namespace LashofOpenChartHandles

variable {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]

theorem index_zero (c : OpenPartialHomeomorph LashofZeroHandle.Space M)
    (hKS : LashofZeroHandle.core ⊆ c.source) :
    NeighborhoodLiftOn M Q (c '' LashofZeroHandle.core) (c '' LashofZeroHandle.attaching) := by
  apply LashofOpenChartTransfer.of_openPartialHomeomorph c
    (LashofNeighborhoodHandles.index_zero Q) hKS
  rw [LashofZeroHandle.attaching_eq_empty]
  exact empty_subset _

theorem index_one [T2Space Q] (c : OpenPartialHomeomorph Poincare4D.Euclidean4 M)
    (hKS : LashofHandleContract.handleCore ⊆ c.source) :
    NeighborhoodLiftOn M Q (c '' LashofHandleContract.handleCore)
      (c '' LashofHandleContract.attaching) :=
  LashofOpenChartTransfer.of_openPartialHomeomorph c
    (LashofNeighborhoodHandles.index_one Q) hKS
    (fun _ hx => hKS ⟨hx.1.le,hx.2⟩)

theorem index_two [T2Space Q] (c : OpenPartialHomeomorph LashofTwoHandleGeometry.Space M)
    (hKS : LashofTwoHandleGeometry.core ⊆ c.source) :
    NeighborhoodLiftOn M Q (c '' LashofTwoHandleGeometry.core)
      (c '' LashofTwoHandleGeometry.attaching) :=
  LashofOpenChartTransfer.of_openPartialHomeomorph c
    (LashofNeighborhoodHandles.index_two Q) hKS
    (fun _ hx => hKS ⟨hx.1.le,hx.2⟩)

theorem index_three [T2Space Q] (c : OpenPartialHomeomorph LashofThreeHandleGeometry.Space M)
    (hKS : LashofThreeHandleGeometry.core ⊆ c.source) :
    NeighborhoodLiftOn M Q (c '' LashofThreeHandleGeometry.core)
      (c '' LashofThreeHandleGeometry.attaching) :=
  LashofOpenChartTransfer.of_openPartialHomeomorph c
    (LashofNeighborhoodHandles.index_three Q) hKS
    (fun _ hx => hKS ⟨hx.1.le,hx.2⟩)

private theorem compact_zero_core : IsCompact LashofZeroHandle.core := by
  have heq : LashofZeroHandle.core = Metric.closedBall (0 : LashofZeroHandle.Space) 1 := by
    ext x
    simp [LashofZeroHandle.core,Prod.norm_def]
  rw [heq]
  exact isCompact_closedBall _ _

private theorem compact_one_core : IsCompact LashofHandleContract.handleCore := by
  rw [← LashofPhysicalCoreCompression.one_core]
  exact LashofPhysicalCoreCompression.oneCoordinates.isCompact_preimage.mpr
    (isCompact_closedBall _ _)

variable [RegularSpace M]

theorem horn_index_zero (c : OpenPartialHomeomorph LashofZeroHandle.Space M)
    (hKS : LashofZeroHandle.core ⊆ c.source) :
    ProtectedHornAdjoiningOn (Q := Q)
      (c '' LashofZeroHandle.core) (c '' LashofZeroHandle.attaching) :=
  LashofChartHandleAssembly.horn_of_cubical
    (LashofChartHandleAssembly.protected_adjoining
      (compact_zero_core.image_of_continuousOn (c.continuousOn.mono hKS)) (index_zero c hKS))

theorem horn_index_one [T2Space Q] (c : OpenPartialHomeomorph Poincare4D.Euclidean4 M)
    (hKS : LashofHandleContract.handleCore ⊆ c.source) :
    ProtectedHornAdjoiningOn (Q := Q)
      (c '' LashofHandleContract.handleCore) (c '' LashofHandleContract.attaching) :=
  LashofChartHandleAssembly.horn_of_cubical
    (LashofChartHandleAssembly.protected_adjoining
      (compact_one_core.image_of_continuousOn (c.continuousOn.mono hKS)) (index_one c hKS))

theorem horn_index_two [T2Space Q] (c : OpenPartialHomeomorph LashofTwoHandleGeometry.Space M)
    (hKS : LashofTwoHandleGeometry.core ⊆ c.source) :
    ProtectedHornAdjoiningOn (Q := Q)
      (c '' LashofTwoHandleGeometry.core) (c '' LashofTwoHandleGeometry.attaching) :=
  LashofChartHandleAssembly.horn_of_cubical
    (LashofChartHandleAssembly.protected_adjoining
      (LashofTwoHandleGeometry.isCompact_core.image_of_continuousOn (c.continuousOn.mono hKS))
      (index_two c hKS))

theorem horn_index_three [T2Space Q] (c : OpenPartialHomeomorph LashofThreeHandleGeometry.Space M)
    (hKS : LashofThreeHandleGeometry.core ⊆ c.source) :
    ProtectedHornAdjoiningOn (Q := Q)
      (c '' LashofThreeHandleGeometry.core) (c '' LashofThreeHandleGeometry.attaching) :=
  LashofChartHandleAssembly.horn_of_cubical
    (LashofChartHandleAssembly.protected_adjoining
      (LashofThreeHandleGeometry.isCompact_core.image_of_continuousOn (c.continuousOn.mono hKS))
      (index_three c hKS))

end LashofOpenChartHandles
