import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-! The literal mapping simplicial set represents maps and their specified
homotopies, including equality of the projected homotopy itself. -/
noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory MonoidalCategory MonoidalClosed SSet
open scoped Simplicial

namespace LashofMappingParameters

/-- A map with the original parameter object is a vertex of its internal hom. -/
def vertexEquiv (K X : SSet.{u}) : (K ⟶ X) ≃ ((ihom K).obj X) _⦋0⦌ :=
  (Functor.natTransEquiv (F := K) (G := X)).symm.trans
    (SSet.unitHomEquiv ((ihom K).obj X))

@[simp]
theorem vertexEquiv_comp {K X Y : SSet.{u}} (f : K ⟶ X) (q : X ⟶ Y) :
    ((ihom K).map q).app _ (vertexEquiv K X f) = vertexEquiv K Y (f ≫ q) := rfl

private theorem curry_endpoint₀ {K X : SSet.{u}} (h : K ⊗ Δ[1] ⟶ X) :
    ((ihom K).obj X).δ 1 (SSet.yonedaEquiv (curry h)) =
      vertexEquiv K X (SSet.ι₀ ≫ h) := by
  apply Functor.functorHom_ext
  intro n φ
  ext z
  change h.app n (z, _) = h.app n (z, _)
  congr 2
  apply stdSimplex.objEquiv.injective
  ext i
  simp

private theorem curry_endpoint₁ {K X : SSet.{u}} (h : K ⊗ Δ[1] ⟶ X) :
    ((ihom K).obj X).δ 0 (SSet.yonedaEquiv (curry h)) =
      vertexEquiv K X (SSet.ι₁ ≫ h) := by
  apply Functor.functorHom_ext
  intro n φ
  ext z
  change h.app n (z, _) = h.app n (z, _)
  congr 2
  apply stdSimplex.objEquiv.injective
  ext i
  simp

/-- A specified genuine simplicial homotopy gives its actual mapping-space edge. -/
def homotopyEdge {K X : SSet.{u}} {f g : K ⟶ X} (H : SSet.Homotopy f g) :
    SSet.Edge (vertexEquiv K X f) (vertexEquiv K X g) :=
  SSet.Edge.mk (SSet.yonedaEquiv (curry H.h))
    (by rw [curry_endpoint₀, H.h₀]) (by rw [curry_endpoint₁, H.h₁])

end LashofMappingParameters
