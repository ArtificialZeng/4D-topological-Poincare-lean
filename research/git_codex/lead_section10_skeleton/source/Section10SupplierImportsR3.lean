import Section10CanonicalR3
import CollarEndpoint
import ControlledSBPlacementTarget

/-!
R3 imports/aliases of externally authored statements ONLY. Original theorem
INCOMPLETE. No collar normalization, placement or standardness is proved here.
No duplicate implementation of the collar or placement contracts is introduced.
The imported common-Y consumer is elementary and CONDITIONAL; the actual
common-Y producer and review section(d)'s deep whole-H links remain OPEN.
-/
noncomputable section
set_option autoImplicit false
open Topology TopologicalSpace
namespace Poincare4D.Section10SkeletonR3
open ThreadingContract FiniteBranchingPlumbingTower
universe u
variable {N : Type u} [TopologicalSpace N] {Q : LevelTree}

def FullCollarNormalizationTargetR3 {F : FramedTower N Q} {X : Type u} [TopologicalSpace X]
    (P : OpenCassonPlacement F X) (e₀ : X ≃ₜ OpenHandle Q) : Prop :=
  CollarEndpoint.RelativeCollarNormalization P e₀

def ShrunkCollarNormalizationTargetR3 {F : FramedTower N Q} {X : Type u} [TopologicalSpace X]
    (P : OpenCassonPlacement F X) (e₀ : X ≃ₜ OpenHandle Q) (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < GlobalSelfPlumbing.normalRadius) : Prop :=
  CollarEndpoint.ShrunkRelativeCollarNormalization P e₀ ρ hρ

def ControlledPlacementTargetR3 : Prop := PlacementContract.controlledSBPlacementTarget
end Poincare4D.Section10SkeletonR3
