import PinnedPantsCircleInversion

/-! Exact pointed composition, including equality casts. These are used only
with the actual scaled surface/radial/Hopf maps below. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
open DifferentialGeometry.Topology
open scoped ContinuousMap
namespace Poincare4D.PreferredFramingPantsBoundaryCell.ReferencePants

theorem mapOfEq_rfl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (x : X) : FundamentalGroup.mapOfEq f (rfl : f x=f x) = FundamentalGroup.map f x := by
  ext a
  rw [FundamentalGroup.mapOfEq_apply]
  change Path.Homotopic.Quotient.cast (Path.Homotopic.Quotient.map a.asHom f) rfl rfl = _
  exact Path.Homotopic.Quotient.cast_rfl_rfl _

theorem markedMap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X,Y)) (g : C(Y,Z)) (x : X) {y : Y} {z : Z}
    (β : Path y (f x)) (γ : Path z (g y)) (a : FundamentalGroup X x) :
    markedMap g y γ (markedMap f x β a) =
      markedMap (g.comp f) x (γ.trans (β.map g.continuous)) a := by
  change fundamentalGroupChangeBasepoint γ
    (FundamentalGroup.map g y (fundamentalGroupChangeBasepoint β (FundamentalGroup.map f x a))) = _
  rw [changeBasepoint_map,←transport_trans]
  change fundamentalGroupChangeBasepoint (γ.trans (β.map g.continuous))
    (FundamentalGroup.map g (f x) (FundamentalGroup.map f x a)) =
    fundamentalGroupChangeBasepoint (γ.trans (β.map g.continuous))
      (FundamentalGroup.map (g.comp f) x a)
  rw [fundamentalGroup_map_comp]
  rfl

theorem markedMap_mapOfEq_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X,Y)) (g : C(Y,Z)) (x : X) (y : Y) (h : f x=y) {z : Z}
    (β : Path z (g y)) (a : FundamentalGroup X x) :
    markedMap g y β (FundamentalGroup.mapOfEq f h a) =
      markedMap (g.comp f) x (β.cast rfl (congrArg g h)) a := by
  cases h
  rw [mapOfEq_rfl]
  change fundamentalGroupChangeBasepoint β
    (FundamentalGroup.map g (f x) (FundamentalGroup.map f x a)) =
    fundamentalGroupChangeBasepoint β (FundamentalGroup.map (g.comp f) x a)
  rw [fundamentalGroup_map_comp]
  rfl

end Poincare4D.PreferredFramingPantsBoundaryCell.ReferencePants
