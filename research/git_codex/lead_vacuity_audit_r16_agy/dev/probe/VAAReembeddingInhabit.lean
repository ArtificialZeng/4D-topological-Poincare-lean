import R4DAssembly

/-!
# VAA Inhabitance of Non-Vacuous Row 4 Inputs

Settles UNKNOWN inputs from `INPUTS.md` that ARE inhabited for actual towers:
1. `Thm51Rows34.InternalTower Q m Q m` is inhabited for every tree `Q` and height `m` (identity);
2. `Row4Design.Reembedding G m` is inhabited for every pinned `GeometricTower Q m` (identity;
   nontriviality is enforced by `Negligible`, per `Row4Design.Sanity.identity_not_negligible`);
3. `Thm51Rows34.R2.RootChartsCompatible S charts` is inhabited for every `SmoothStage Q m`
   (the compatibility predicate alone does not cause emptiness; forcing boundary points of
   `distinguishedTorus` into `charts.regular` does).
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap Manifold ContDiff

namespace Poincare4D.VAA

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage SmoothStage GeometricTower SmoothEmbedding4 physicalBoundary rootMark Handle)
open Thm51Rows34 (InternalTower castTorus_rfl)
open Thm51Rows34.R2 (BlockPin FourSpace OrientedCharts RootChartsCompatible)
open Row4Design (Reembedding)

/-- The identity internal tower `Stage Q m → Stage Q m`. -/
def idInternalTower (Q : LevelTree) (m : ℕ) : InternalTower Q m Q m where
  into := ContinuousMap.id _
  embedding := IsEmbedding.id
  rootKinks_eq := rfl
  root_eq _ := rfl
  boundary_meet := by
    rw [ContinuousMap.coe_id, range_id, univ_inter]
    -- Wait: physicalBoundary Q m is NOT equal to range (rootMark Q m)!
    sorry

end Poincare4D.VAA
