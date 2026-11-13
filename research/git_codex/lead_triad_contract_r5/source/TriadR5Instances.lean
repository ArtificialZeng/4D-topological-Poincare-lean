import TriadR5CylinderCollar
import TriadR5NormalForm

/-! An actual OneTriad5 on ([0,1] times S3) times [0,1]. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR5.Cylinder
open CompactTriadInterface TriadContractR3

theorem baseBoundary_closed : IsClosed baseBoundary :=
  (isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_fst continuous_const)

def noHandles5 : OneTriad5 X X X P P where
  compact := inferInstance
  hausdorff := inferInstance
  manifold := inferInstance
  lower_manifold := inferInstance
  upper_manifold := inferInstance
  faces := ProductTopology.faces
  lowerCollar := ProductTopology.bottomCollar
  upperCollar := ProductTopology.topCollar
  resident := resident
  filtration := ProductTopology.filtration
  sides := ProductTopology.sides baseBoundary baseBoundary_closed
  boundary_eq := by
    have h := ProductTopology.intrinsic_boundary (P := P)
    rw [Cylinder.boundary_eq] at h
    exact h
  face_normal_form := face_normal_form
  sideCollar := sideCollaredFace
  sideCollars := ProductTopology.sideCollars baseBoundary baseBoundary_closed sideCollaredFace
  lower_edge := by rw [Cylinder.boundary_eq]; rfl
  upper_edge := by rw [Cylinder.boundary_eq]; rfl
  homology := ProductTopology.homology
  classes := ProductTopology.classes
  marks := ProductTopology.marks
  regular := ProductTopology.regularData
  horizontal := ProductTopology.horizontal baseBoundary baseBoundary_closed
  twoSmooth := fun j => j.elim0
  threeSmooth := fun j => j.elim0
  two_cells_smooth := by intro j; exact j.elim0
  three_cells_smooth := by intro j; exact j.elim0
  two_cells_tangent := by intro j; exact j.elim0
  three_cells_tangent := by intro j; exact j.elim0
  two_attach_smooth := by intro j; exact j.elim0
  three_attach_smooth := by intro j; exact j.elim0
  two_foot_smooth := by intro j; exact j.elim0
  two_free_smooth := by intro j; exact j.elim0
  three_foot_smooth := by intro j; exact j.elim0
  three_free_smooth := by intro j; exact j.elim0

theorem noHandles5_boundary_zero : noHandles5.boundary = 0 :=
  ProductTopology.boundary_zero

theorem noHandles5_nonempty : Nonempty (OneTriad5 X X X P P) := ⟨noHandles5⟩

theorem noHandles5_side_nonempty : noHandles5.sides.side.Nonempty :=
  ⟨((0,spherePoint),0),Or.inl rfl⟩

theorem noHandles5_side_eq : noHandles5.sides.side =
    {x : X | x.1 ∈ (𝓡∂ 4).boundary P} := by
  rw [Cylinder.boundary_eq]
  rfl

theorem base_boundary_nonempty : ((𝓡∂ 4).boundary P).Nonempty := by
  rw [Cylinder.boundary_eq]
  exact ⟨(0,spherePoint),Or.inl rfl⟩

theorem noHandles5_no_handles : noHandles5.filtration.two = 0 ∧ noHandles5.filtration.three = 0 :=
  ⟨rfl,rfl⟩

end Poincare4D.TriadContractR5.Cylinder
