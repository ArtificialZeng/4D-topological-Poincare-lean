import I5XActualAdjunction
import I5CPi1Sphere

noncomputable section
set_option autoImplicit false

open Set Function Topology TopologicalSpace Metric CategoryTheory
open scoped ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open DifferentialGeometry.Topology

abbrev transport {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) :=
  FundamentalGroup.fundamentalGroupMulEquivOfPath p

theorem group_map_transport {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x y : X} (p : Path x y) (a : FundamentalGroup X x) :
    FundamentalGroup.map f y (transport p a) =
      transport (p.map f.continuous) (FundamentalGroup.map f x a) := by
  let F := FundamentalGroupoid.map f
  let e := (Groupoid.isoEquivHom (FundamentalGroupoid.mk x)
    (FundamentalGroupoid.mk y)).symm (Path.Homotopic.Quotient.mk p)
  change F.mapEnd _ (e.conj a) = (F.mapIso e).conj (F.mapEnd _ a)
  apply CategoryTheory.End.ext
  exact F.map_conj e a

theorem transport_symm_changeBase {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) :
    (fundamentalGroupChangeBasepoint p).symm = transport p := by
  apply MulEquiv.ext
  intro a
  apply (fundamentalGroupChangeBasepoint p).injective
  rw [MulEquiv.apply_symm_apply]
  apply CategoryTheory.End.ext
  let b : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := ⟦p⟧
  let c : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x := a.asHom
  change c = (b ≫ Groupoid.inv b ≫ c ≫ b) ≫ Groupoid.inv b
  simp [Category.assoc]

theorem group_mapOfEq_transport {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x y : X} {z : Y} (p : Path x y) (h : f y = z) (a : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq f h (transport p a) =
      transport ((p.map f.continuous).cast rfl h.symm) (FundamentalGroup.map f x a) := by
  subst z
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  exact group_map_transport f p a

theorem transport_map_comp_eq {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X,Y)) (g : C(Y,Z)) (k : C(X,Z)) (h : g.comp f = k)
    {x : X} {z : Z} (p : Path (k x) z) (a : FundamentalGroup X x) :
    transport (p.cast (congrArg (fun u : C(X,Z) => u x) h) rfl)
      (FundamentalGroup.map g (f x) (FundamentalGroup.map f x a)) =
      transport p (FundamentalGroup.map k x a) := by
  subst k
  rw [← group_map_comp_apply]
  rfl

theorem pathConnectedSpace_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [PathConnectedSpace Y] (e : X ≃ₕ Y) : PathConnectedSpace X := by
  obtain ⟨H⟩ := e.left_inv
  let q (x : X) : Path (e.invFun (e.toFun x)) x :=
    ⟨⟨fun t => H (t, x), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      H.apply_zero x, H.apply_one x⟩
  refine ⟨⟨e.invFun (Classical.choice inferInstance)⟩, fun x y => ?_⟩
  exact ⟨(q x).symm.trans (((PathConnectedSpace.somePath (e x) (e y)).map
    e.invFun.continuous).trans (q y))⟩

end Poincare4D.H1.Handle.I5X
