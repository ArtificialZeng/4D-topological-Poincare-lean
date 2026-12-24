import Submission.P4D.Port436
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra SSet
open scoped Simplicial SSet.modelCategoryQuillen
universe u
namespace RelativeCylinderGuidance
variable {X Y Z : SSet.{u}}

/-- General subcomplex, endpoint-one horn; this does not yet construct the glue map. -/
theorem endpoint_one_union_anodyne (A : X.Subcomplex) :
    SSet.anodyneExtensions (A.unionProd (SSet.horn 1 1)).ι :=
  SSet.anodyneExtensions_unionProd_ι A (SSet.horn 1 1)
    (SSet.anodyneExtensions.horn_ι 1)

/-- Genuine lift once the exact union map and its commuting square are constructed.
This is a helper, not the full relative cylinder theorem. -/
theorem exists_union_lift (A : X.Subcomplex) (p : Y ⟶ Z) [Fibration p]
    (a : (A.unionProd (SSet.horn 1 1) : SSet.{u}) ⟶ Y)
    (b : X ⊗ Δ[1] ⟶ Z) (sq : CommSq a (A.unionProd (SSet.horn 1 1)).ι p b) :
    ∃ t : X ⊗ Δ[1] ⟶ Y,
      (A.unionProd (SSet.horn 1 1)).ι ≫ t = a ∧ t ≫ p = b := by
  haveI : HasLiftingProperty (A.unionProd (SSet.horn 1 1)).ι p :=
    endpoint_one_union_anodyne A p (by rwa [← HomotopicalAlgebra.fibration_iff])
  exact ⟨sq.lift, by simp, by simp⟩

#print axioms endpoint_one_union_anodyne
#print axioms exists_union_lift
end RelativeCylinderGuidance
