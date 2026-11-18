import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Topology
open scoped ContinuousMap
namespace Poincare4D.B7Shared

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev pathArrow {x y : X} (p : Path x y) :
    (FundamentalGroupoid.mk x : FundamentalGroupoid X) ⟶ FundamentalGroupoid.mk y :=
  FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)

abbrev loopClass {x : X} (p : Path x x) : FundamentalGroup X x :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)

def pull {x y : X} (p : Path x y) : FundamentalGroup X y ≃* FundamentalGroup X x :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm

theorem pull_arrow {x y : X} (p : Path x y) (g : FundamentalGroup X y) :
    (pull p g).asHom = pathArrow p ≫ g.asHom ≫ Groupoid.inv (pathArrow p) := rfl

theorem pull_loop {x y : X} (p : Path x y) (l : Path y y) :
    pull p (loopClass l) = loopClass (p.trans (l.trans p.symm)) :=
  End.ext (pull_arrow p _)

theorem pull_refl {x : X} (g : FundamentalGroup X x) :
    pull (Path.refl x) g = g := by
  apply End.ext
  rw [pull_arrow]
  change 𝟙 _ ≫ g.asHom ≫ Groupoid.inv (𝟙 _) = _
  simp [Groupoid.inv_eq_inv]

theorem pull_trans {x y z : X} (p : Path x y) (q : Path y z) (g : FundamentalGroup X z) :
    pull (p.trans q) g = pull p (pull q g) := by
  apply End.ext
  rw [pull_arrow,pull_arrow,pull_arrow]
  change (pathArrow p ≫ pathArrow q) ≫ g.asHom ≫ Groupoid.inv (pathArrow p ≫ pathArrow q) =
    pathArrow p ≫ (pathArrow q ≫ g.asHom ≫ Groupoid.inv (pathArrow q)) ≫ Groupoid.inv (pathArrow p)
  simp [Groupoid.inv_eq_inv]

theorem pull_symm {x y : X} (p : Path x y) (g : FundamentalGroup X y) :
    pull p.symm (pull p g) = g := by
  apply End.ext
  rw [pull_arrow,pull_arrow]
  change Groupoid.inv (pathArrow p) ≫
    (pathArrow p ≫ g.asHom ≫ Groupoid.inv (pathArrow p)) ≫
    Groupoid.inv (Groupoid.inv (pathArrow p)) = _
  simp [Groupoid.inv_eq_inv]

theorem pull_symm' {x y : X} (p : Path x y) (g : FundamentalGroup X x) :
    pull p (pull p.symm g) = g := by
  simpa only [Path.symm_symm] using pull_symm p.symm g

theorem pull_map {x y : X} (p : Path x y) (f : C(X,Y)) (g : FundamentalGroup X y) :
    FundamentalGroup.map f x (pull p g) =
      pull (p.map f.continuous) (FundamentalGroup.map f y g) := by
  apply End.ext
  rw [pull_arrow]
  change (FundamentalGroupoid.map f).map (pull p g).asHom =
    (FundamentalGroupoid.map f).map (pathArrow p) ≫
      (FundamentalGroupoid.map f).map g.asHom ≫
      Groupoid.inv ((FundamentalGroupoid.map f).map (pathArrow p))
  rw [pull_arrow]
  simp only [Functor.map_comp,Groupoid.inv_eq_inv,Functor.map_inv]

def whiskerDifference {x y : X} (p q : Path x y) : FundamentalGroup X x :=
  loopClass (p.trans q.symm)

/-- The two transports differ by the literal loop following the first path
and returning along the second path. The group product reverses path order. -/
theorem pull_differ {x y : X} (p q : Path x y) (g : FundamentalGroup X y) :
    pull p g = (whiskerDifference p q)⁻¹ * pull q g * whiskerDifference p q := by
  apply End.ext
  rw [pull_arrow]
  change pathArrow p ≫ g.asHom ≫ Groupoid.inv (pathArrow p) =
    (pathArrow p ≫ Groupoid.inv (pathArrow q)) ≫
      (pull q g).asHom ≫ Groupoid.inv (pathArrow p ≫ Groupoid.inv (pathArrow q))
  rw [pull_arrow]
  simp [Groupoid.inv_eq_inv]

theorem pull_homotopy {f g : C(X,Y)} (F : f.Homotopy g) {x : X} (p : Path x x) :
    loopClass (p.map f.continuous) =
      pull (F.evalAt x) (loopClass (p.map g.continuous)) := by
  apply End.ext
  rw [pull_arrow]
  have h : pathArrow (p.map f.continuous) ≫ pathArrow (F.evalAt x) =
      pathArrow (F.evalAt x) ≫ pathArrow (p.map g.continuous) :=
    Quotient.sound (Path.Homotopic.map_trans_evalAt F p)
  calc
    pathArrow (p.map f.continuous) =
        (pathArrow (p.map f.continuous) ≫ pathArrow (F.evalAt x)) ≫
          Groupoid.inv (pathArrow (F.evalAt x)) := by simp [Groupoid.inv_eq_inv]
    _ = _ := by rw [h, Category.assoc]

end Poincare4D.B7Shared
