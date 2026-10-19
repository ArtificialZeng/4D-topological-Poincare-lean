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
  change h.app n (z, _) = h.app n (SSet.ι₀.app n z)
  apply congrArg (h.app n)
  apply Prod.ext
  · exact (SSet.ι₀_app_fst z).symm
  · change (Δ[1]).map ((SimplexCategory.δ (1 : Fin 2)).op ≫ φ)
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = (SSet.ι₀.app n z).2
    rw [Functor.map_comp]
    simp only [comp_apply]
    have hd : (Δ[1]).map (SimplexCategory.δ (1 : Fin 2)).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 0 := by
      change (Δ[1]).map (SimplexCategory.δ (1 : Fin 2)).op
        (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet))) = _
      rw [SSet.yonedaEquiv_naturality, Category.comp_id]
      change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2)) = _
      rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
    rw [hd]
    have hφ : φ = (SimplexCategory.const n.unop ⦋0⦌ 0).op :=
      congrArg Quiver.Hom.op (Subsingleton.elim φ.unop _)
    rw [hφ]
    exact (congrArg (fun a : K ⟶ Δ[1] => a.app n z) (SSet.ι₀_snd K)).symm

private theorem curry_endpoint₁ {K X : SSet.{u}} (h : K ⊗ Δ[1] ⟶ X) :
    ((ihom K).obj X).δ 0 (SSet.yonedaEquiv (curry h)) =
      vertexEquiv K X (SSet.ι₁ ≫ h) := by
  apply Functor.functorHom_ext
  intro n φ
  ext z
  change h.app n (z, _) = h.app n (SSet.ι₁.app n z)
  apply congrArg (h.app n)
  apply Prod.ext
  · exact (SSet.ι₁_app_fst z).symm
  · change (Δ[1]).map ((SimplexCategory.δ (0 : Fin 2)).op ≫ φ)
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = (SSet.ι₁.app n z).2
    rw [Functor.map_comp]
    simp only [comp_apply]
    have hd : (Δ[1]).map (SimplexCategory.δ (0 : Fin 2)).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 1 := by
      change (Δ[1]).map (SimplexCategory.δ (0 : Fin 2)).op
        (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet))) = _
      rw [SSet.yonedaEquiv_naturality, Category.comp_id]
      change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2)) = _
      rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]
    rw [hd]
    have hφ : φ = (SimplexCategory.const n.unop ⦋0⦌ 0).op :=
      congrArg Quiver.Hom.op (Subsingleton.elim φ.unop _)
    rw [hφ]
    exact (congrArg (fun a : K ⟶ Δ[1] => a.app n z) (SSet.ι₁_snd K)).symm

/-- A specified genuine simplicial homotopy gives its actual mapping-space edge. -/
def homotopyEdge {K X : SSet.{u}} {f g : K ⟶ X} (H : SSet.Homotopy f g) :
    SSet.Edge (vertexEquiv K X f) (vertexEquiv K X g) :=
  SSet.Edge.mk (SSet.yonedaEquiv (curry H.h))
    (by rw [curry_endpoint₀, H.h₀]) (by rw [curry_endpoint₁, H.h₁])

end LashofMappingParameters
