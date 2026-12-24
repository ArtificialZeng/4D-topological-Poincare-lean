import Submission.P4D.Port436
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Basic
import Mathlib.CategoryTheory.Equivalence

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-!
A genuine simplicial homotopy induces a natural isomorphism on fundamental groupoids.
No Kan condition is needed: the two triangles in each edge prism give naturality,
and the fundamental-groupoid induction principle extends it to all arrows.
-/

open CategoryTheory Opposite
open scoped Simplicial

universe u

noncomputable section

namespace LashofSimplicialHomotopy

variable {X Y Z : SSet.{u}}

/-- The identity law for the actual fundamental-groupoid functor. -/
lemma mapFundamentalGroupoid_id (X : SSet.{u}) :
    SSet.mapFundamentalGroupoid (𝟙 X) = 𝟭 (SSet.FundamentalGroupoid X) := by
  change SSet.Truncated.mapFundamentalGroupoid ((SSet.truncation 2).map (𝟙 X)) = _
  rw [(SSet.truncation 2).map_id]
  exact SSet.Truncated.mapFundamentalGroupoid_id _

/-- The composition law for the actual fundamental-groupoid functor. -/
lemma mapFundamentalGroupoid_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    SSet.mapFundamentalGroupoid (f ≫ g) =
      SSet.mapFundamentalGroupoid f ⋙ SSet.mapFundamentalGroupoid g := by
  simpa only [SSet.mapFundamentalGroupoid, Functor.map_comp] using
    SSet.Truncated.mapFundamentalGroupoid_comp
      ((SSet.truncation 2).map f) ((SSet.truncation 2).map g)

variable {f g : X ⟶ Y}

private def vertexEdge (H : SimplicialObject.Homotopy f g) (x : X _⦋0⦌) :
    Y.Edge (f.app _ x) (g.app _ x) where
  edge := H.h (n := 0) 0 x
  src_eq := by
    change Y.δ 1 (H.h (n := 0) 0 x) = f.app _ x
    exact ConcreteCategory.congr_hom (H.h_last_comp_δ_last 0) x
  tgt_eq := by
    change Y.δ 0 (H.h (n := 0) 0 x) = g.app _ x
    exact ConcreteCategory.congr_hom (H.h_zero_comp_δ_zero 0) x

private lemma edge_naturality (H : SimplicialObject.Homotopy f g)
    {x y : X _⦋0⦌} (e : X.Edge x y) :
    SSet.FundamentalGroupoid.homMk (e.map f) ≫
        SSet.FundamentalGroupoid.homMk (vertexEdge H y) =
      SSet.FundamentalGroupoid.homMk (vertexEdge H x) ≫
        SSet.FundamentalGroupoid.homMk (e.map g) := by
  let t₀ := H.h (n := 1) 0 e.edge
  let t₁ := H.h (n := 1) 1 e.edge
  have h₀₀ : Y.δ 0 t₀ = (e.map g).edge := by
    exact ConcreteCategory.congr_hom (H.h_zero_comp_δ_zero 1) e.edge
  have h₁₂ : Y.δ 2 t₁ = (e.map f).edge := by
    simpa [t₁] using ConcreteCategory.congr_hom (H.h_last_comp_δ_last 1) e.edge
  have h₀₂ : Y.δ 2 t₀ = (vertexEdge H x).edge := by
    change Y.δ 2 t₀ = H.h (n := 0) 0 x
    simpa [t₀, vertexEdge, e.src_eq] using
      ConcreteCategory.congr_hom (H.h_castSucc_comp_δ_succ_of_lt
        (n := 0) (1 : Fin 2) (0 : Fin 1) (by decide)) e.edge
  have h₁₀ : Y.δ 0 t₁ = (vertexEdge H y).edge := by
    change Y.δ 0 t₁ = H.h (n := 0) 0 y
    simpa [t₁, vertexEdge, e.tgt_eq] using
      ConcreteCategory.congr_hom (H.h_succ_comp_δ_castSucc_of_lt
        (n := 0) (0 : Fin 2) (0 : Fin 1) (by decide)) e.edge
  have h₁₁ : Y.δ 1 t₁ = Y.δ 1 t₀ := by
    simpa [t₀, t₁] using
      ConcreteCategory.congr_hom (H.h_succ_comp_δ_castSucc_succ (n := 0) (0 : Fin 1)) e.edge
  let d : Y.Edge (f.app _ x) (g.app _ y) :=
    { edge := Y.δ 1 t₁
      src_eq := by
        change Y.δ 1 (Y.δ 1 t₁) = f.app _ x
        rw [dsimp% Y.δ_comp_δ_self_apply (i := (1 : Fin 2)), h₁₂]
        exact (e.map f).src_eq
      tgt_eq := by
        change Y.δ 0 (Y.δ 1 t₁) = g.app _ y
        rw [dsimp% Y.δ_comp_δ_apply
          (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide), h₁₀]
        exact (vertexEdge H y).tgt_eq }
  have T₁ : SSet.Edge.CompStruct (e.map f) (vertexEdge H y) d :=
    ⟨t₁, h₁₂, h₁₀, rfl⟩
  have T₀ : SSet.Edge.CompStruct (vertexEdge H x) (e.map g) d :=
    ⟨t₀, h₀₂, h₀₀, h₁₁.symm⟩
  exact T₁.homMk_comp.trans T₀.homMk_comp.symm

private def component (H : SimplicialObject.Homotopy f g)
    (x : SSet.FundamentalGroupoid X) :
    (SSet.mapFundamentalGroupoid f).obj x ⟶
      (SSet.mapFundamentalGroupoid g).obj x :=
  SSet.FundamentalGroupoid.homMk (vertexEdge H x.pt)

private lemma naturality (H : SimplicialObject.Homotopy f g)
    {x y : SSet.FundamentalGroupoid X} (a : x ⟶ y) :
    (SSet.mapFundamentalGroupoid f).map a ≫ component H y =
      component H x ≫ (SSet.mapFundamentalGroupoid g).map a := by
  induction a using SSet.FundamentalGroupoid.hom_rec with
  | homMk e =>
    change SSet.FundamentalGroupoid.homMk (e.map f) ≫
        SSet.FundamentalGroupoid.homMk (vertexEdge H _) =
      SSet.FundamentalGroupoid.homMk (vertexEdge H _) ≫
        SSet.FundamentalGroupoid.homMk (e.map g)
    exact edge_naturality H e
  | @inv x y a ih =>
    apply (cancel_epi ((SSet.mapFundamentalGroupoid f).map a)).mp
    simp only [Functor.map_inv, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    rw [ih]
    simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  | @comp x y z a b ia ib =>
    simp only [Functor.map_comp, Category.assoc]
    rw [ib, ← Category.assoc, ia, Category.assoc]

/-- A combinatorial simplicial homotopy gives an actual natural isomorphism. -/
def ofCombinatorialHomotopy (H : SimplicialObject.Homotopy f g) :
    SSet.mapFundamentalGroupoid f ≅ SSet.mapFundamentalGroupoid g :=
  NatIso.ofComponents (fun x => asIso (component H x)) (fun a => naturality H a)

/-- A homotopy using the genuine simplicial interval gives a natural isomorphism. -/
def ofHomotopy (H : SSet.Homotopy f g) :
    SSet.mapFundamentalGroupoid f ≅ SSet.mapFundamentalGroupoid g :=
  ofCombinatorialHomotopy H.toSimplicialObjectHomotopy

/-- Supplied simplicial homotopy inverses yield an actual equivalence of groupoids. -/
def equivalenceOfHomotopies (f : X ⟶ Y) (g : Y ⟶ X)
    (Hfg : SSet.Homotopy (f ≫ g) (𝟙 X))
    (Hgf : SSet.Homotopy (g ≫ f) (𝟙 Y)) :
    SSet.FundamentalGroupoid X ≌ SSet.FundamentalGroupoid Y :=
  CategoryTheory.Equivalence.mk
    (SSet.mapFundamentalGroupoid f) (SSet.mapFundamentalGroupoid g)
    ((eqToIso (mapFundamentalGroupoid_id X)).symm ≪≫
      (ofHomotopy Hfg).symm ≪≫ eqToIso (mapFundamentalGroupoid_comp f g))
    ((eqToIso (mapFundamentalGroupoid_comp g f)).symm ≪≫
      ofHomotopy Hgf ≪≫ eqToIso (mapFundamentalGroupoid_id Y))

/-- The forward functor of the preceding explicit equivalence is the original map. -/
theorem isEquivalence_map_of_homotopies (f : X ⟶ Y) (g : Y ⟶ X)
    (Hfg : SSet.Homotopy (f ≫ g) (𝟙 X))
    (Hgf : SSet.Homotopy (g ≫ f) (𝟙 Y)) :
    (SSet.mapFundamentalGroupoid f).IsEquivalence :=
  (equivalenceOfHomotopies f g Hfg Hgf).isEquivalence_functor

end LashofSimplicialHomotopy
