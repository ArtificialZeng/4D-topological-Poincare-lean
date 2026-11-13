import SpineRelative

noncomputable section
set_option autoImplicit false
namespace Poincare4D.BlockSpineInstances
open PlacementContract

/-- The literal zero-kink handle, with normal-projection collapse. -/
def blockSpineZero (s : Fin 0 → Bool) : BlockSpine s :=
  BlockSpineConstruction.blockSpineZero s

/-- Both signs of the literal one-kink block. -/
def blockSpineOne (s : Fin 1 → Bool) : BlockSpine s :=
  BlockSpineConstruction.blockSpineOne s

/-- The same local construction, descended through every actual finite plumbing port. -/
def blockSpine {n : ℕ} (s : Fin n → Bool) : BlockSpine s where
  collapse := BlockSpineConstruction.collapseCandidate s
  cylinder := BlockSpineConstruction.cylinderCandidate s
  core_eq := BlockSpineConstruction.candidate_core_eq s
  boundary_eq := BlockSpineConstruction.candidate_boundary_eq s
  corner_eq := BlockSpineConstruction.corner_eq s
  projection_edge := BlockSpineConstruction.candidate_projection_edge s
  negative_eq := BlockSpineConstruction.candidate_negative_eq s

end Poincare4D.BlockSpineInstances
