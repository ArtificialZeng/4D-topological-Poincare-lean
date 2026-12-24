import Submission.P4D.Port436
import Submission.P4D.BoundaryParameters
import Submission.P4D.SimplexIntervalTime
import Submission.P4D.RegularDiskBoundaryCompression
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The actual simplicial cylinder of a geometric regular-family boundary homotopy.
Template and producer interfaces: Codex. Initial proof draft: DeepSeek777965f1.
Explicit categorical extensionality and final repair: Codex. -/
noncomputable section
open CategoryTheory Opposite MonoidalCategory
open scoped Simplicial ContinuousMap
open LashofRegularGerms LashofRegularGermSSet
open LashofRegularBoundaryPasting LashofBoundaryParameters
open LashofPointSimplicialContraction (simplexTime simplexTime_natural simplexTime_ι₀ simplexTime_ι₁)
open LashofRegularDiskBoundary (atTime)

namespace LashofBoundaryCylinder
variable {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]
  {K X : Set M} {m : ℕ}

/-- Reparametrize the original geometric boundary germ on every simplex. -/
def boundaryMap (F : Germ (Boundary m) M Q K) :
    (SSet.boundary (m + 1) : SSet) ⟶ regular M Q K where
  app _ := ↾fun θ => reparam F (boundaryParameter θ)
  naturality a b f := by
    apply ConcreteCategory.ext_apply
    intro θ
    change reparam F
        (boundaryParameter ((SSet.boundary (m + 1)).toSSet.map f θ)) =
      reparam (reparam F (boundaryParameter θ)) (parameterMap f.unop)
    rw [reparam_comp]
    exact congrArg (reparam F) (boundaryParameter_natural f.unop θ)

/-- The actual cylinder: affine spatial parameters and the original affine time. -/
def cylinderMap (H : Germ (Boundary m × unitInterval) M Q K) :
    (SSet.boundary (m + 1) : SSet) ⊗ Δ[1] ⟶ regular M Q K where
  app _ := ↾fun z => reparam H ((boundaryParameter z.1).prodMk (simplexTime z.2))
  naturality a b f := by
    apply ConcreteCategory.ext_apply
    intro z
    obtain ⟨θ, τ⟩ := z
    change reparam H
        ((boundaryParameter ((SSet.boundary (m + 1)).toSSet.map f θ)).prodMk
          (simplexTime ((Δ[1] : SSet).map f τ))) =
      reparam (reparam H ((boundaryParameter θ).prodMk (simplexTime τ)))
        (parameterMap f.unop)
    rw [reparam_comp]
    apply congrArg (reparam H)
    apply ContinuousMap.ext
    intro x
    exact Prod.ext
      (congrArg (fun k : C(Parameter b.unop, Boundary m) => k x)
        (boundaryParameter_natural f.unop θ))
      (congrArg (fun k : C(Parameter b.unop, unitInterval) => k x)
        (simplexTime_natural f.unop τ))

theorem cylinderMap_start (H : Germ (Boundary m × unitInterval) M Q K) :
    SSet.ι₀ ≫ cylinderMap H = boundaryMap (reparam H (atTime 0)) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.ext_apply
  intro θ
  change reparam H ((boundaryParameter θ).prodMk
      (simplexTime ((SSet.ι₀.app _ θ).2))) =
    reparam (reparam H (atTime 0)) (boundaryParameter θ)
  rw [simplexTime_ι₀, reparam_comp]
  apply congrArg (reparam H)
  apply ContinuousMap.ext
  intro x
  rfl

theorem cylinderMap_end (H : Germ (Boundary m × unitInterval) M Q K) :
    SSet.ι₁ ≫ cylinderMap H = boundaryMap (reparam H (atTime 1)) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.ext_apply
  intro θ
  change reparam H ((boundaryParameter θ).prodMk
      (simplexTime ((SSet.ι₁.app _ θ).2))) =
    reparam (reparam H (atTime 1)) (boundaryParameter θ)
  rw [simplexTime_ι₁, reparam_comp]
  apply congrArg (reparam H)
  apply ContinuousMap.ext
  intro x
  rfl

theorem cylinderMap_restrict (hXK : X ⊆ K)
    (H : Germ (Boundary m × unitInterval) M Q K) :
    cylinderMap H ≫ restriction (Q := Q) hXK =
      cylinderMap (LashofLocalGermRestriction.restrict hXK H) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.ext_apply
  intro z
  exact LashofLocalStandardFaces.restrict_reparam hXK H
    ((boundaryParameter z.1).prodMk (simplexTime z.2))

end LashofBoundaryCylinder
#print axioms LashofBoundaryCylinder.boundaryMap
#print axioms LashofBoundaryCylinder.cylinderMap
#print axioms LashofBoundaryCylinder.cylinderMap_start
#print axioms LashofBoundaryCylinder.cylinderMap_end
#print axioms LashofBoundaryCylinder.cylinderMap_restrict
