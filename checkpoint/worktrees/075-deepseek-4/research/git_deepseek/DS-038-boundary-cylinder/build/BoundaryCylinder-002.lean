import BoundaryParameters
import SimplexIntervalTime
import RegularDiskBoundaryCompression
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-! WORKING TEMPLATE: unresolved proof blocks intentionally fail compilation.
No result may be claimed before every block is proved. -/
noncomputable section
open CategoryTheory Opposite MonoidalCategory
open scoped Simplicial ContinuousMap
open LashofRegularGerms LashofRegularGermSSet
open LashofRegularBoundaryPasting LashofBoundaryParameters
open LashofPointSimplicialContraction (simplexTime simplexTime_natural simplexTime_ι₀ simplexTime_ι₁)
open LashofRegularDiskBoundary (atTime)

namespace DS038
variable {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]
  {K X : Set M} {m : ℕ}

/-- Reparametrize the original geometric boundary germ on every simplex. -/
def boundaryMap (F : Germ (Boundary m) M Q K) :
    (SSet.boundary (m + 1) : SSet) ⟶ regular M Q K where
  app _ := ↾fun θ => reparam F (boundaryParameter θ)
  naturality _ _ f := by
    ext θ
    change reparam F
        (boundaryParameter ((SSet.boundary (m + 1)).toSSet.map f.unop θ)) =
      reparam (reparam F (boundaryParameter θ)) (parameterMap f.unop)
    rw [boundaryParameter_natural, reparam_comp]

/-- The actual cylinder: affine spatial parameters and the original affine time. -/
def cylinderMap (H : Germ (Boundary m × unitInterval) M Q K) :
    (SSet.boundary (m + 1) : SSet) ⊗ Δ[1] ⟶ regular M Q K where
  app _ := ↾fun z => reparam H ((boundaryParameter z.1).prodMk (simplexTime z.2))
  naturality _ _ f := by
    ext z
    obtain ⟨θ, τ⟩ := z
    change reparam H
        ((boundaryParameter ((SSet.boundary (m + 1)).toSSet.map f.unop θ)).prodMk
          (simplexTime ((Δ[1] : SSet).map f.unop τ))) =
      reparam (reparam H ((boundaryParameter θ).prodMk (simplexTime τ)))
        (parameterMap f.unop)
    rw [boundaryParameter_natural, simplexTime_natural, reparam_comp]

theorem cylinderMap_start (H : Germ (Boundary m × unitInterval) M Q K) :
    SSet.ι₀ ≫ cylinderMap H = boundaryMap (reparam H (atTime 0)) := by
  ext θ
  change reparam H ((boundaryParameter θ).prodMk
      (simplexTime ((SSet.ι₀.app _ θ).2))) =
    reparam (reparam H (atTime 0)) (boundaryParameter θ)
  rw [simplexTime_ι₀, ← reparam_comp]
  apply congrArg (reparam H)
  ext x
  rfl

theorem cylinderMap_end (H : Germ (Boundary m × unitInterval) M Q K) :
    SSet.ι₁ ≫ cylinderMap H = boundaryMap (reparam H (atTime 1)) := by
  ext θ
  change reparam H ((boundaryParameter θ).prodMk
      (simplexTime ((SSet.ι₁.app _ θ).2))) =
    reparam (reparam H (atTime 1)) (boundaryParameter θ)
  rw [simplexTime_ι₁, ← reparam_comp]
  apply congrArg (reparam H)
  ext x
  rfl

theorem cylinderMap_restrict (hXK : X ⊆ K)
    (H : Germ (Boundary m × unitInterval) M Q K) :
    cylinderMap H ≫ restriction (Q := Q) hXK =
      cylinderMap (LashofLocalGermRestriction.restrict hXK H) := by
  ext z
  exact LashofLocalStandardFaces.restrict_reparam hXK H
    ((boundaryParameter z.1).prodMk (simplexTime z.2))

end DS038
#print axioms DS038.boundaryMap
#print axioms DS038.cylinderMap
#print axioms DS038.cylinderMap_start
#print axioms DS038.cylinderMap_end
#print axioms DS038.cylinderMap_restrict
