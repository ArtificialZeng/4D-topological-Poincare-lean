import B7RoofVanKampen
import B7ExteriorVanKampen

/-! Based naturality along actual paths and the exact change between two whiskers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory
open scoped ContinuousMap
namespace Poincare4D.B7RestrictedPort
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private def pathIso {x y : X} (p : Path x y) :
    FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk y :=
  (Groupoid.isoEquivHom ..).symm ⟦p⟧

private theorem pathIso_map (f : C(X,Y)) {x y : X} (p : Path x y) :
    (FundamentalGroupoid.map f).mapIso (pathIso p) = pathIso (p.map f.continuous) := by
  apply Iso.ext
  rfl

/-- Transport a loop along the same path before or after applying a continuous map. -/
theorem map_baseChange (f : C(X,Y)) {x y : X} (p : Path x y) (u : FundamentalGroup X x) :
    FundamentalGroup.map f y (FundamentalGroup.fundamentalGroupMulEquivOfPath p u) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map f.continuous)
        (FundamentalGroup.map f x u) := by
  change (FundamentalGroupoid.map f).mapEnd _ ((pathIso p).conj u) =
    (pathIso (p.map f.continuous)).conj ((FundamentalGroupoid.map f).mapEnd _ u)
  rw [← pathIso_map]
  apply End.ext
  change (FundamentalGroupoid.map f).map ((pathIso p).inv ≫ u.asHom ≫ (pathIso p).hom) =
    (FundamentalGroupoid.map f).map (pathIso p).inv ≫
      (FundamentalGroupoid.map f).map u.asHom ≫ (FundamentalGroupoid.map f).map (pathIso p).hom
  simp only [Functor.map_comp]

private theorem pathIso_trans {x y z : X} (p : Path x y) (q : Path y z) :
    pathIso (p.trans q) = (pathIso p).trans (pathIso q) := by
  apply Iso.ext
  exact Path.Homotopic.Quotient.mk_trans p q

private theorem pathIso_symm {x y : X} (p : Path x y) : pathIso p.symm = (pathIso p).symm := by
  apply Iso.ext
  exact Path.Homotopic.Quotient.mk_symm p

/-- For paths with the same endpoints the explicit loop at the target conjugates the two reads. -/
theorem baseChange_whisker_relation {x y : X} (p q : Path x y) (u : FundamentalGroup X x) :
    let d : FundamentalGroup X y := FundamentalGroup.fromPath ⟦q.symm.trans p⟧
    FundamentalGroup.fundamentalGroupMulEquivOfPath p u =
      d * (FundamentalGroup.fundamentalGroupMulEquivOfPath q u) * d⁻¹ := by
  dsimp only
  let j := pathIso (q.symm.trans p)
  have hj : j = (pathIso q).symm.trans (pathIso p) := by
    rw [show j = pathIso (q.symm.trans p) from rfl, pathIso_trans, pathIso_symm]
  apply End.ext
  change (pathIso p).inv ≫ u.asHom ≫ (pathIso p).hom =
    j.inv ≫ ((pathIso q).inv ≫ u.asHom ≫ (pathIso q).hom) ≫ j.hom
  rw [hj]
  simp [Category.assoc]

private theorem move_along_equal_maps {T : Type} [TopologicalSpace T]
    (k l : C(X,T)) (he : k = l) (x : X) (t : T) (p : Path (l x) t) (u : FundamentalGroup X x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath
        (p.cast (congrArg (fun f : C(X,T) => f x) he) rfl) (FundamentalGroup.map k x u) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath p (FundamentalGroup.map l x u) := by
  subst l
  rfl

/-- The exact comparison of one inclusion leg given a commuting square of continuous maps
and the image of the same original path at the target vertex. -/
theorem leg_baseChange {Z T : Type} [TopologicalSpace Z] [TopologicalSpace T]
    (f : C(X,Y)) (i : C(X,Z)) (j : C(Y,T)) (g : C(Z,T)) (x : X) (z : Z)
    (p : Path (i x) z) (he : j.comp f = g.comp i) (u : FundamentalGroup X x) :
    let e := congrArg (fun k : C(X,T) => k x) he
    FundamentalGroup.fundamentalGroupMulEquivOfPath ((p.map g.continuous).cast e rfl)
      (FundamentalGroup.map j (f x) (FundamentalGroup.map f x u)) =
      FundamentalGroup.map g z
        (FundamentalGroup.fundamentalGroupMulEquivOfPath p (FundamentalGroup.map i x u)) := by
  dsimp only
  calc
    _ = FundamentalGroup.fundamentalGroupMulEquivOfPath ((p.map g.continuous).cast
            (congrArg (fun k : C(X,T) => k x) he) rfl) (FundamentalGroup.map (j.comp f) x u) := by
          have h := DFunLike.congr_fun (B7Exterior.pi1_map_comp f j x) u
          exact congrArg _ h.symm
    _ = FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map g.continuous)
          (FundamentalGroup.map (g.comp i) x u) :=
        move_along_equal_maps _ _ he x (g z) (p.map g.continuous) u
    _ = _ := by
      rw [map_baseChange]
      exact congrArg _ (DFunLike.congr_fun (B7Exterior.pi1_map_comp i g x) u)

theorem mapOfEq_same (f : C(X,Y)) (x : X) (h : f x = f x) :
    FundamentalGroup.mapOfEq f h = FundamentalGroup.map f x := by
  apply MonoidHom.ext
  intro u
  exact eq_of_heq (fundamentalGroup_mapOfEq_heq_map f x (f x) h u)

end Poincare4D.B7RestrictedPort
