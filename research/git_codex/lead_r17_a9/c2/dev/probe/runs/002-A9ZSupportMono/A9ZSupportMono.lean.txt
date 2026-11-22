import A9XStatementsR32

noncomputable section
set_option autoImplicit false
open Set

namespace Poincare4D.A9Y
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open A9X

/-- Monotonicity of `Row3GeometryR32` in its support parameter `B`: enlarging every `B a` to a
closed superset `B' a` preserves the exact same charts, base, cores, core tracks, immersions,
crossings, and inward tori. Only `bend_closed` and `core_track_fixed` depend on `B`. -/
def Row3GeometryR32.mono {Q : LevelTree} {S : SmoothStage Q 2}
    {B B' : BendNeighborhoodR32 Q}
    (E : Row3GeometryR32 Q S B)
    (hsub : ∀ a, B a ⊆ B' a) (hclosed : ∀ a, IsClosed (B' a)) :
    Row3GeometryR32 Q S B' where
  charts := E.charts
  compatible := E.compatible
  interior_covered := E.interior_covered
  base := E.base
  core := E.core
  core_proper := E.core_proper
  core_off_boundary := E.core_off_boundary
  core_disjoint := E.core_disjoint
  core_track := E.core_track
  core_track_proper := E.core_track_proper
  core_track_zero := E.core_track_zero
  core_track_one := E.core_track_one
  bend_closed := hclosed
  core_track_fixed a t z hz := E.core_track_fixed a t z fun h => hz (hsub a h)
  core_immersion := E.core_immersion
  core_regular := E.core_regular
  crossings := E.crossings
  core_based := E.core_based
  torus_radius := E.torus_radius
  torus_radius_mem := E.torus_radius_mem
  torus := E.torus
  torus_eq := E.torus_eq
  torus_immersion := E.torus_immersion
  torus_regular := E.torus_regular
  single := E.single
  other_core := E.other_core

theorem Row3GeometryR32.mono_core {Q : LevelTree} {S : SmoothStage Q 2}
    {B B' : BendNeighborhoodR32 Q} (E : Row3GeometryR32 Q S B)
    (hsub : ∀ a, B a ⊆ B' a) (hclosed : ∀ a, IsClosed (B' a)) :
    (Row3GeometryR32.mono E hsub hclosed).core = E.core := rfl

theorem Row3GeometryR32.mono_core_track {Q : LevelTree} {S : SmoothStage Q 2}
    {B B' : BendNeighborhoodR32 Q} (E : Row3GeometryR32 Q S B)
    (hsub : ∀ a, B a ⊆ B' a) (hclosed : ∀ a, IsClosed (B' a)) :
    (Row3GeometryR32.mono E hsub hclosed).core_track = E.core_track := rfl

theorem Row3GeometryR32.mono_torus {Q : LevelTree} {S : SmoothStage Q 2}
    {B B' : BendNeighborhoodR32 Q} (E : Row3GeometryR32 Q S B)
    (hsub : ∀ a, B a ⊆ B' a) (hclosed : ∀ a, IsClosed (B' a)) :
    (Row3GeometryR32.mono E hsub hclosed).torus = E.torus := rfl

end Poincare4D.A9Y
