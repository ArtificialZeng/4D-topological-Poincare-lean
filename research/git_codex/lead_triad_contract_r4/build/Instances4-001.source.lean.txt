import TriadContractR4Target
import Instances

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR4
open DifferentialGeometry.Topology CompactTriadInterface TriadContractR3
open TriadContractR3.NoHandles TriadContractR3.ProductInstance

def noHandles4 : OneTriad4 X X X Sphere4 Sphere4 where
  compact := noHandles.compact
  hausdorff := noHandles.hausdorff
  manifold := noHandles.manifold
  lower_manifold := noHandles.lower_manifold
  upper_manifold := noHandles.upper_manifold
  faces := noHandles.faces
  boundary_eq := noHandles.boundary_eq
  lowerCollar := noHandles.lowerCollar
  upperCollar := noHandles.upperCollar
  resident := noHandles.resident
  filtration := noHandles.filtration
  homology := noHandles.homology
  classes := noHandles.classes
  marks := noHandles.marks
  regular := noHandles.regular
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

theorem noHandles4_boundary_zero : noHandles4.boundary = 0 := by
  exact noHandles_boundary_zero

theorem noHandles4_nonempty : Nonempty (OneTriad4 X X X Sphere4 Sphere4) :=
  ⟨noHandles4⟩

end Poincare4D.TriadContractR4
