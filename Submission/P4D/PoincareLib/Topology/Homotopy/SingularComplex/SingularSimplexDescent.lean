import Submission.P4D.Port436
import Submission.P4D.PoincareLib.Topology.Homotopy.Simplex.LegacySingularInterface
import Submission.P4D.PoincareLib.Topology.Homotopy.Cube.CubeSimplexDescent
import Submission.P4D.PoincareLib.Topology.Homotopy.Simplex.Singular.SimplexFaceHomotopy
import Submission.P4D.PoincareLib.Topology.Homotopy.SingularComplex.PointedHorn

noncomputable section

/-!
# Pointed singular simplices representing cube loops

Quotient descent constructs a singular simplex whose geometric boundary is
constant. The actual constant-face criterion makes it a pointed simplex.
-/

set_option autoImplicit false

open CategoryTheory Simplicial

universe u

namespace Poincare.Topology

/-- Every based cube loop is the exact pullback of a pointed singular simplex. -/
theorem exists_singular_pointedSimplex_of_genLoop (X : TopCat.{u}) (n : Nat)
    (x : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk 0)))
    (q : C((Fin (n + 1) -> unitInterval), Convexity.StdSimplex.coordinateSet Real (Fin (n + 2))))
    (hq0 : forall t, q t 0 = ∏ k : Fin (n + 1), (1 - (t k : Real)))
    (hqs : forall t (j : Fin (n + 1)), q t j.succ =
      (t j : Real) * ∏ k : Fin (n + 1), if j < k then 1 - (t k : Real) else 1)
    (f : GenLoop (Fin (n + 1)) X (TopCat.toSSetObj₀Equiv x)) :
    Exists fun a : (TopCat.toSSet.obj X).PtSimplex (n + 1) x =>
      (X.legacyToSSetObjEquiv _ (SSet.yonedaEquiv a.map)).comp q = f.val := by
  obtain ⟨F, hF, hboundary⟩ := exists_stdSimplex_map_of_cube_boundary (n + 1) q hq0 hqs
    f.val (TopCat.toSSetObj₀Equiv x) f.property
  let G : (Δ[n + 1] : SSet.{u}) ⟶ TopCat.toSSet.obj X :=
    SSet.yonedaEquiv.symm ((X.legacyToSSetObjEquiv _).symm F)
  have hG : X.legacyToSSetObjEquiv _ (SSet.yonedaEquiv G) = F := by
    dsimp only [G]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hface (j : Fin (n + 2)) : SSet.stdSimplex.δ j ≫ G = SSet.const x := by
    apply SSet.yonedaEquiv.injective
    apply (X.legacyToSSetObjEquiv _).injective
    ext z
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, TopCat.legacyToSSetObjEquiv_δ_apply,
      hG, singular_const_apply]
    exact hboundary _ ⟨j, stdSimplex_face_zero n j z⟩
  obtain ⟨a, ha⟩ := exists_pointedSimplex_of_constant_faces (TopCat.toSSet.obj X) n x G hface
  refine ⟨a, ?_⟩
  rw [ha, hG]
  exact hF

end Poincare.Topology
