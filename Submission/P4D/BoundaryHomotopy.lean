import Submission.P4D.Port436
import Submission.P4D.BoundaryCylinder

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Package the actual boundary cylinder with its original endpoints and prove
stationarity over an arbitrary restricted spatial germ. -/
noncomputable section
open CategoryTheory MonoidalCategory Limits
open CategoryTheory.SemiCartesianMonoidalCategory
open scoped Simplicial ContinuousMap
open LashofRegularGerms LashofRegularGermSSet
open LashofRegularBoundaryPasting LashofBoundaryParameters
open LashofRegularDiskBoundary (atTime)

namespace LashofBoundaryCylinder
variable {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]
  {K X : Set M} {m : ℕ}

/-- The original geometric boundary homotopy yields a genuine simplicial homotopy. -/
def boundaryHomotopy (H : Germ (Boundary m × unitInterval) M Q K) :
    SSet.Homotopy (boundaryMap (reparam H (atTime 0)))
      (boundaryMap (reparam H (atTime 1))) where
  h := cylinderMap H
  h₀ := cylinderMap_start H
  h₁ := cylinderMap_end H
  rel := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.ext_apply
    intro z
    exact False.elim z.1.property

/-- A geometrically constant homotopy is literally constant on the simplicial cylinder. -/
theorem cylinderMap_constant (F : Germ (Boundary m) M Q K) :
    cylinderMap (reparam F (ContinuousMap.fst : C(Boundary m × unitInterval, Boundary m))) =
      fst (SSet.boundary (m + 1) : SSet) Δ[1] ≫ boundaryMap F := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.ext_apply
  intro z
  change reparam (reparam F ContinuousMap.fst)
      ((boundaryParameter z.1).prodMk (LashofPointSimplicialContraction.simplexTime z.2)) =
    reparam F (boundaryParameter z.1)
  rw [reparam_comp]
  rfl

/-- Original spatial stationarity survives the conversion; this is the base
condition required by the relative-cylinder lifting theorem. -/
theorem boundaryHomotopy_over_constant (hXK : X ⊆ K)
    (H : Germ (Boundary m × unitInterval) M Q K)
    (F : Germ (Boundary m) M Q X)
    (hH : LashofLocalGermRestriction.restrict hXK H =
      reparam F (ContinuousMap.fst : C(Boundary m × unitInterval, Boundary m))) :
    (boundaryHomotopy H).h ≫ restriction (Q := Q) hXK =
      fst (SSet.boundary (m + 1) : SSet) Δ[1] ≫ boundaryMap F := by
  change cylinderMap H ≫ restriction hXK = _
  rw [cylinderMap_restrict, hH, cylinderMap_constant]

end LashofBoundaryCylinder
#print axioms LashofBoundaryCylinder.boundaryHomotopy
#print axioms LashofBoundaryCylinder.cylinderMap_constant
#print axioms LashofBoundaryCylinder.boundaryHomotopy_over_constant
