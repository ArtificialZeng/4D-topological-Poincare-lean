import Submission.P4D.Port436
import Submission.P4D.KanPointComparison
import Submission.P4D.InternalHomHomotopy
import Submission.P4D.MappingParameters
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Exact comparison lifting for an arbitrary original parameter simplicial set.
The chosen base homotopy is preserved as a map, rather than only up to homotopy.
This is the abstract comparison in Lashof, Aarhus notes, printed p.306; its
application to actual regular/formal germ complexes is a separate obligation. -/

noncomputable section
open CategoryTheory MonoidalClosed SSet HomotopicalAlgebra
open scoped Simplicial
open SSet.modelCategoryQuillen
open LashofMappingParameters

namespace LashofComparison
universe u

/-- Exact comparison with the original arbitrary parameter and original chosen
homotopy. Both horizontal equivalences are given by genuine simplicial inverse
homotopies, and the vertical maps are genuine Kan fibrations. -/
theorem exists_comparison_of_homotopy_equivalences
    {A₁ A₂ B₁ B₂ : SSet.{u}} [KanComplex B₁] [KanComplex B₂]
    (p : A₁ ⟶ A₂) (q : B₁ ⟶ B₂) [Fibration p] [Fibration q]
    (d₁ : A₁ ⟶ B₁) (r₁ : B₁ ⟶ A₁)
    (H₁ : SSet.Homotopy (d₁ ≫ r₁) (𝟙 A₁))
    (G₁ : SSet.Homotopy (r₁ ≫ d₁) (𝟙 B₁))
    (d₂ : A₂ ⟶ B₂) (r₂ : B₂ ⟶ A₂)
    (H₂ : SSet.Homotopy (d₂ ≫ r₂) (𝟙 A₂))
    (G₂ : SSet.Homotopy (r₂ ≫ d₂) (𝟙 B₂))
    (square : p ≫ d₂ = d₁ ≫ q)
    (K : SSet.{u}) (f₂ : K ⟶ A₂) (φ₁ : K ⟶ B₁)
    (h₂ : SSet.Homotopy (f₂ ≫ d₂) (φ₁ ≫ q)) :
    ∃ (f₁ : K ⟶ A₁), f₁ ≫ p = f₂ ∧
      ∃ (h₁ : SSet.Homotopy (f₁ ≫ d₁) φ₁), h₁.h ≫ q = h₂.h := by
  let F := ihom K
  have square' : F.map p ≫ F.map d₂ = F.map d₁ ≫ F.map q := by
    rw [← F.map_comp, ← F.map_comp, square]
  have hH₁ : SSet.Homotopy (F.map d₁ ≫ F.map r₁) (𝟙 (F.obj A₁)) := by
    simpa only [F, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] using
      LashofSimplicialHomotopy.mapInternalHom K H₁
  have hG₁ : SSet.Homotopy (F.map r₁ ≫ F.map d₁) (𝟙 (F.obj B₁)) := by
    simpa only [F, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] using
      LashofSimplicialHomotopy.mapInternalHom K G₁
  have hH₂ : SSet.Homotopy (F.map d₂ ≫ F.map r₂) (𝟙 (F.obj A₂)) := by
    simpa only [F, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] using
      LashofSimplicialHomotopy.mapInternalHom K H₂
  have hG₂ : SSet.Homotopy (F.map r₂ ≫ F.map d₂) (𝟙 (F.obj B₂)) := by
    simpa only [F, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] using
      LashofSimplicialHomotopy.mapInternalHom K G₂
  let e₂ := (homotopyEdge h₂).ofEq (vertexEquiv_comp f₂ d₂).symm
    (vertexEquiv_comp φ₁ q).symm
  obtain ⟨a₁, ha₁, e₁, he₁⟩ := exists_point_comparison_of_homotopy_equivalences
    (F.map p) (F.map q) (F.map d₁) (F.map r₁) hH₁ hG₁
    (F.map d₂) (F.map r₂) hH₂ hG₂ square'
    (vertexEquiv K A₂ f₂) (vertexEquiv K B₁ φ₁) e₂
  let f₁ := (vertexEquiv K A₁).symm a₁
  have hf₁ : vertexEquiv K A₁ f₁ = a₁ := (vertexEquiv K A₁).apply_symm_apply a₁
  have hp : f₁ ≫ p = f₂ := by
    apply (vertexEquiv K A₂).injective
    rw [← vertexEquiv_comp, hf₁]
    exact ha₁
  have hd₁ : (F.map d₁).app _ a₁ = vertexEquiv K B₁ (f₁ ≫ d₁) := by
    rw [← hf₁]
    exact vertexEquiv_comp f₁ d₁
  let e := e₁.ofEq hd₁ rfl
  let h₁ := edgeHomotopy e
  refine ⟨f₁, hp, h₁, ?_⟩
  apply (homotopyEdge_map_edge_eq_iff h₁ h₂ q).mp
  change ((homotopyEdge (edgeHomotopy e)).map (F.map q)).edge = _
  rw [homotopyEdge_edgeHomotopy]
  exact he₁

end LashofComparison

#print axioms LashofComparison.exists_comparison_of_homotopy_equivalences
