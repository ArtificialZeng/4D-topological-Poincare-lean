import RegularBoundaryFamilies
import ClosedSeamHalfspace

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteRegularBoundaryAtlas
open Set Topology GlobalSelfPlumbing
open scoped ContDiff
open ActualClosedSeamHalfspaceNext

def seamPiece (b : Bool) : Set H :=
  {p | if b then portRadius ≤ ‖zOf p‖ else ‖zOf p‖ ≤ portRadius}

theorem seamPiece_closed (b : Bool) : IsClosed (seamPiece b) := by
  cases b <;> dsimp [seamPiece,zOf]
  · exact isClosed_le (by fun_prop) continuous_const
  · exact isClosed_le continuous_const (by fun_prop)

theorem seamPiece_cover (p : H) : ∃ b, p ∈ seamPiece b := by
  rcases le_total ‖zOf p‖ portRadius with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

/-- The fourth original boundary chart family, supplied by Claude's actual seam. -/
def seam {n : ℕ} (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) (c : ℝ) : RegularChart sign where
  domain := ActualClosedSeamHalfspaceNext.domain
  open_domain := ActualClosedSeamHalfspaceProof.isOpen_domain
  map := halfspaceChart sign a c
  open_map := ActualClosedSeamHalfspaceProof.isOpenEmbedding_halfspaceChart sign a c
  boundary_iff := ActualClosedSeamHalfspaceProof.halfspaceChart_mem_boundary_iff sign a c
  piece := seamPiece
  closed_piece := seamPiece_closed
  pieces_cover p _ := seamPiece_cover p
  extension b := if b then highPhysical a c else lowPhysical sign a c
  smooth b := by
    cases b
    · exact ActualClosedSeamHalfspaceProof.contDiff_lowPhysical sign a c
    · exact ActualClosedSeamHalfspaceProof.contDiff_highPhysical a c
  physical b p hp := by
    cases b
    · obtain ⟨q,hq,hr⟩ := ActualClosedSeamHalfspaceProof.low_readout sign a c p hp
      exact Or.inl ⟨a.1,q,hq.symm,hr⟩
    · obtain ⟨q,hq,hr⟩ := ActualClosedSeamHalfspaceProof.high_readout sign a c p hp
      exact Or.inr ⟨q,hq.symm,hr⟩
  rank b p _ := by
    cases b
    · exact ActualClosedSeamHalfspaceProof.injective_fderiv_lowPhysical sign a c p
    · exact ActualClosedSeamHalfspaceProof.injective_fderiv_highPhysical a c p

end Poincare4D.ActualFiniteRegularBoundaryAtlas
