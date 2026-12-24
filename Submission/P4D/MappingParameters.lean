import Submission.P4D.Port436
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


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

/-- A mapping-space edge reconstructs a genuine homotopy on the original K. -/
def edgeHomotopy {K X : SSet.{u}} {f g : K ⟶ X}
    (e : SSet.Edge (vertexEquiv K X f) (vertexEquiv K X g)) :
    SSet.Homotopy f g where
  h := uncurry (SSet.yonedaEquiv.symm e.edge)
  h₀ := by
    apply (vertexEquiv K X).injective
    have ht := curry_endpoint₀ (uncurry (SSet.yonedaEquiv.symm e.edge))
    rw [curry_uncurry, Equiv.apply_symm_apply] at ht
    exact ht.symm.trans e.src_eq
  h₁ := by
    apply (vertexEquiv K X).injective
    have ht := curry_endpoint₁ (uncurry (SSet.yonedaEquiv.symm e.edge))
    rw [curry_uncurry, Equiv.apply_symm_apply] at ht
    exact ht.symm.trans e.tgt_eq
  rel := by
    ext n x
    exact (show False from x.1.property).elim

@[simp]
theorem edgeHomotopy_homotopyEdge {K X : SSet.{u}} {f g : K ⟶ X}
    (H : SSet.Homotopy f g) : edgeHomotopy (homotopyEdge H) = H := by
  apply SSet.RelativeMorphism.Homotopy.ext
  change uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry H.h))) = H.h
  rw [Equiv.symm_apply_apply, uncurry_curry]

@[simp]
theorem homotopyEdge_edgeHomotopy {K X : SSet.{u}} {f g : K ⟶ X}
    (e : SSet.Edge (vertexEquiv K X f) (vertexEquiv K X g)) :
    homotopyEdge (edgeHomotopy e) = e := by
  apply SSet.Edge.ext
  change SSet.yonedaEquiv (curry (uncurry (SSet.yonedaEquiv.symm e.edge))) = e.edge
  rw [curry_uncurry, Equiv.apply_symm_apply]

/-- Specified homotopies and specified edges correspond, without quotienting. -/
def homotopyEdgeEquiv {K X : SSet.{u}} (f g : K ⟶ X) :
    SSet.Homotopy f g ≃ SSet.Edge (vertexEquiv K X f) (vertexEquiv K X g) where
  toFun := homotopyEdge
  invFun := edgeHomotopy
  left_inv := edgeHomotopy_homotopyEdge
  right_inv := homotopyEdge_edgeHomotopy

/-- Projected edge equality is equality of the original specified homotopy,
not merely equality of its class. Underlying simplices avoid endpoint casts. -/
theorem homotopyEdge_map_edge_eq_iff {K X Y : SSet.{u}}
    {f₁ g₁ : K ⟶ X} {f₂ g₂ : K ⟶ Y}
    (H₁ : SSet.Homotopy f₁ g₁) (H₂ : SSet.Homotopy f₂ g₂) (q : X ⟶ Y) :
    ((homotopyEdge H₁).map ((ihom K).map q)).edge = (homotopyEdge H₂).edge ↔
      H₁.h ≫ q = H₂.h := by
  change ((ihom K).map q).app _ (SSet.yonedaEquiv (curry H₁.h)) =
    SSet.yonedaEquiv (curry H₂.h) ↔ _
  rw [← SSet.yonedaEquiv_comp, ← curry_natural_right]
  exact SSet.yonedaEquiv.injective.eq_iff.trans curry_injective.eq_iff

end LashofMappingParameters
