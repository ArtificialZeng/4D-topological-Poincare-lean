import TriadContractR51Target
import TriadR5Instances

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR51
open CompactTriadInterface TriadContractR3
namespace Cylinder
open TriadContractR5.Cylinder

/-- The R5 product side already has normalized bottom coordinates. -/
def sides51 : Sides TriadContractR5.Cylinder.noHandles5.filtration where
  toSides := TriadContractR5.Cylinder.noHandles5.sides
  product_bottom := by
    intro x
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact x.property.2.symm
    · exact x.property.2

/-- The actual cylinder over P = [0,1] × S³, with no handles. -/
def noHandles51 : OneTriad51 X X X P P where
  compact := TriadContractR5.Cylinder.noHandles5.compact
  hausdorff := TriadContractR5.Cylinder.noHandles5.hausdorff
  manifold := TriadContractR5.Cylinder.noHandles5.manifold
  lower_manifold := TriadContractR5.Cylinder.noHandles5.lower_manifold
  upper_manifold := TriadContractR5.Cylinder.noHandles5.upper_manifold
  faces := TriadContractR5.Cylinder.noHandles5.faces
  lowerCollar := TriadContractR5.Cylinder.noHandles5.lowerCollar
  upperCollar := TriadContractR5.Cylinder.noHandles5.upperCollar
  resident := TriadContractR5.Cylinder.noHandles5.resident
  filtration := TriadContractR5.Cylinder.noHandles5.filtration
  sides := sides51
  boundary_eq := TriadContractR5.Cylinder.noHandles5.boundary_eq
  face_normal_form := TriadContractR5.Cylinder.noHandles5.face_normal_form
  sideCollar := TriadContractR5.Cylinder.noHandles5.sideCollar
  sideCollars := TriadContractR5.Cylinder.noHandles5.sideCollars
  lower_edge := TriadContractR5.Cylinder.noHandles5.lower_edge
  upper_edge := TriadContractR5.Cylinder.noHandles5.upper_edge
  homology := TriadContractR5.Cylinder.noHandles5.homology
  classes := TriadContractR5.Cylinder.noHandles5.classes
  marks := TriadContractR5.Cylinder.noHandles5.marks
  regular := TriadContractR5.Cylinder.noHandles5.regular
  horizontal := TriadContractR5.Cylinder.noHandles5.horizontal
  twoSmooth := TriadContractR5.Cylinder.noHandles5.twoSmooth
  threeSmooth := TriadContractR5.Cylinder.noHandles5.threeSmooth
  two_cells_smooth := TriadContractR5.Cylinder.noHandles5.two_cells_smooth
  three_cells_smooth := TriadContractR5.Cylinder.noHandles5.three_cells_smooth
  two_cells_tangent := TriadContractR5.Cylinder.noHandles5.two_cells_tangent
  three_cells_tangent := TriadContractR5.Cylinder.noHandles5.three_cells_tangent
  two_attach_smooth := TriadContractR5.Cylinder.noHandles5.two_attach_smooth
  three_attach_smooth := TriadContractR5.Cylinder.noHandles5.three_attach_smooth
  two_foot_smooth := TriadContractR5.Cylinder.noHandles5.two_foot_smooth
  two_free_smooth := TriadContractR5.Cylinder.noHandles5.two_free_smooth
  three_foot_smooth := TriadContractR5.Cylinder.noHandles5.three_foot_smooth
  three_free_smooth := TriadContractR5.Cylinder.noHandles5.three_free_smooth

theorem noHandles51_boundary_zero : noHandles51.boundary = 0 :=
  TriadContractR5.Cylinder.noHandles5_boundary_zero

theorem noHandles51_side_nonempty : noHandles51.sides.side.Nonempty :=
  TriadContractR5.Cylinder.noHandles5_side_nonempty

theorem noHandles51_nonempty : Nonempty (OneTriad51 X X X P P) := ⟨noHandles51⟩

theorem noHandles51_no_handles :
    noHandles51.filtration.two = 0 ∧ noHandles51.filtration.three = 0 := ⟨rfl,rfl⟩

/-- In this actual product instance M2 holds on the whole initial stage. -/
theorem noHandles51_initialSide_eq :
    noHandles51.sides.initialSide =
      {a : X | (noHandles51.filtration.initialProduct a).1.val ∈
        noHandles51.sides.side} := rfl

end Cylinder
end Poincare4D.TriadContractR51
