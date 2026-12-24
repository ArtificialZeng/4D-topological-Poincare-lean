import Submission.P4D.Port436
import Submission.P4D.DifferentialGeometry.Topology.Simplex.Coordinates
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

noncomputable section

/-! Official Lean 4.35 coordinate transport for the 4.33 singular-simplex API.
The actual singular simplicial set and singular homology are unchanged.
The coordinate homeomorphism is the already verified reference API, and its
naturality transports the old finite-coordinate geometric arguments. -/

noncomputable section

open Set Topology CategoryTheory Convexity
open scoped Simplicial

universe u

namespace Convexity.StdSimplex

instance coordinateSetUnique (I : Type*) [Fintype I] [Unique I] :
    Unique (coordinateSet ℝ I) := (coordinateEquiv ℝ I).symm.unique

instance coordinateZeroUnique : Unique (coordinateSet ℝ (Fin (⦋0⦌.len + 1))) :=
  (coordinateEquiv ℝ _).symm.unique

theorem coordinate_sum_eq_one {I : Type*} [Fintype I]
    (x : coordinateSet ℝ I) : ∑ i, x i = 1 := x.property.2

@[simp] theorem coordinate_eq_one_of_unique {I : Type*} [Fintype I] [Unique I]
    (x : coordinateSet ℝ I) (i : I) : x i = 1 := by
  change x.val i = 1
  have hi : i = default := Subsingleton.elim _ _
  simpa [hi] using x.property.2

theorem coordinateHomeomorph_symm_map {I J : Type*} [Fintype I] [Fintype J]
    (f : I → J) (q : coordinateSet ℝ I) :
    (coordinateHomeomorph ℝ J).symm (coordinateMap f q) =
      map f ((coordinateHomeomorph ℝ I).symm q) := by
  apply (coordinateHomeomorph ℝ J).injective
  change coordinateEquiv ℝ J ((coordinateEquiv ℝ J).symm _) =
    coordinateEquiv ℝ J (map f ((coordinateEquiv ℝ I).symm q))
  rw [Equiv.apply_symm_apply, coordinateEquiv_map, Equiv.apply_symm_apply]

end Convexity.StdSimplex

namespace TopCat

def legacyToSSetObjEquiv (X : TopCat.{u}) (n : SimplexCategoryᵒᵖ) :
    (toSSet.obj X).obj n ≃ C(StdSimplex.coordinateSet ℝ (Fin (n.unop.len + 1)), X) where
  toFun s := (X.toSSetObjEquiv n s).comp
    ⟨(StdSimplex.coordinateHomeomorph ℝ _).symm,
      (StdSimplex.coordinateHomeomorph ℝ _).symm.continuous⟩
  invFun f := (X.toSSetObjEquiv n).symm
    (f.comp ⟨StdSimplex.coordinateHomeomorph ℝ _,
      (StdSimplex.coordinateHomeomorph ℝ _).continuous⟩)
  left_inv s := by
    apply (X.toSSetObjEquiv n).injective
    ext z
    simp
  right_inv f := by
    ext z
    simp

@[simp] theorem legacyToSSetObjEquiv_symm_naturality {X : TopCat.{u}}
    {n m : SimplexCategory} (f : n ⟶ m)
    (g : C(StdSimplex.coordinateSet ℝ (Fin (m.len + 1)), X)) :
    (toSSet.obj X).map f.op ((X.legacyToSSetObjEquiv _).symm g) =
      (X.legacyToSSetObjEquiv _).symm
        (g.comp ⟨StdSimplex.coordinateMap f, StdSimplex.continuous_coordinateMap f⟩) := by
  apply (X.toSSetObjEquiv _).injective
  ext z
  change g ((StdSimplex.coordinateHomeomorph ℝ _) (StdSimplex.map f z)) =
    g (StdSimplex.coordinateMap f ((StdSimplex.coordinateHomeomorph ℝ _) z))
  exact congrArg g (StdSimplex.coordinateEquiv_map f z)

@[simp] theorem legacyToSSetObjEquiv_naturality_apply {X : TopCat.{u}}
    {n m : SimplexCategory} (f : n ⟶ m) (x : (toSSet.obj X).obj (Opposite.op m))
    (z : StdSimplex.coordinateSet ℝ (Fin (n.len + 1))) :
    X.legacyToSSetObjEquiv _ ((toSSet.obj X).map f.op x) z =
      X.legacyToSSetObjEquiv _ x (StdSimplex.coordinateMap f z) := by
  simp [legacyToSSetObjEquiv, StdSimplex.coordinateHomeomorph_symm_map]

@[simp] theorem legacyToSSetObjEquiv_δ_apply {X : TopCat.{u}} {n : ℕ}
    (x : toSSet.obj X _⦋n + 1⦌) (i : Fin (n + 2))
    (z : StdSimplex.coordinateSet ℝ (Fin (n + 1))) :
    X.legacyToSSetObjEquiv _ ((toSSet.obj X).δ i x) z =
      X.legacyToSSetObjEquiv _ x (StdSimplex.coordinateMap i.succAbove z) := by
  simp [legacyToSSetObjEquiv, StdSimplex.coordinateHomeomorph_symm_map]

@[simp] theorem legacyToSSetObjEquiv_σ_apply {X : TopCat.{u}} {n : ℕ}
    (x : toSSet.obj X _⦋n⦌) (i : Fin (n + 1))
    (z : StdSimplex.coordinateSet ℝ (Fin (n + 2))) :
    X.legacyToSSetObjEquiv _ ((toSSet.obj X).σ i x) z =
      X.legacyToSSetObjEquiv _ x (StdSimplex.coordinateMap i.predAbove z) := by
  simp [legacyToSSetObjEquiv, StdSimplex.coordinateHomeomorph_symm_map]

end TopCat
