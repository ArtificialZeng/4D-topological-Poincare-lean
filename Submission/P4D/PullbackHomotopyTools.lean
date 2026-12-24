import Submission.P4D.Port436
import Submission.P4D.PullbackComparisonContract

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits MonoidalClosed SSet HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped Simplicial
namespace LashofKanPullbackComparison

variable {W X Y Z : SSet.{u}}

/-- Postcompose an actual interval homotopy. -/
def post {f g : X ⟶ Y} (H : SSet.Homotopy f g) (q : Y ⟶ Z) :
    SSet.Homotopy (f ≫ q) (g ≫ q) where
  h := H.h ≫ q
  h₀ := by rw [← Category.assoc,H.h₀]; rfl
  h₁ := by rw [← Category.assoc,H.h₁]; rfl
  rel := by ext n x; exact (show False from x.1.property).elim

/-- Transport inverse data through the actual internal-Hom functor. -/
def InverseData.mapInternalHom {f : X ⟶ Y} (H : InverseData f) (K : SSet.{u}) :
    InverseData ((ihom K).map f) where
  inv := (ihom K).map H.inv
  hom_inv := by
    simpa only [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_id] using
      LashofSimplicialHomotopy.mapInternalHom K H.hom_inv
  inv_hom := by
    simpa only [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_id] using
      LashofSimplicialHomotopy.mapInternalHom K H.inv_hom

/-- The original map, after taking the actual mapping fundamental groupoid,
is an equivalence whenever actual inverse homotopies were supplied. -/
theorem InverseData.mappingGroupoid_isEquivalence {f : X ⟶ Y}
    (H : InverseData f) (K : SSet.{u}) :
    (mapFundamentalGroupoid ((ihom K).map f)).IsEquivalence := by
  let D := H.mapInternalHom K
  exact LashofSimplicialHomotopy.isEquivalence_map_of_homotopies
    ((ihom K).map f) D.inv D.hom_inv D.inv_hom

/-- Two strictly compatible original component homotopies paste into the
actual strict pullback, with the original endpoints. -/
def pullbackHomotopy {A B C : SSet.{u}} (p : A ⟶ C) (g : B ⟶ C)
    {K : SSet.{u}} {f₀ f₁ : K ⟶ pullback p g}
    (HA : SSet.Homotopy (f₀ ≫ pullback.fst p g) (f₁ ≫ pullback.fst p g))
    (HB : SSet.Homotopy (f₀ ≫ pullback.snd p g) (f₁ ≫ pullback.snd p g))
    (h : HA.h ≫ p = HB.h ≫ g) : SSet.Homotopy f₀ f₁ where
  h := pullback.lift HA.h HB.h h
  h₀ := by apply pullback.hom_ext <;> simp
  h₁ := by apply pullback.hom_ext <;> simp
  rel := by ext n x <;> exact (show False from x.1.property).elim

open LashofMappingParameters

/-- Postcomposition takes the actual mapping edge to the actual mapping edge.
The endpoints are definitionally the original postcomposed endpoints. -/
theorem homotopyEdge_post {K : SSet.{u}} {f g : K ⟶ X}
    (H : SSet.Homotopy f g) (q : X ⟶ Y) :
    (homotopyEdge H).map ((ihom K).map q) = homotopyEdge (post H q) := by
  apply Edge.ext
  exact (homotopyEdge_map_edge_eq_iff H (post H q) q).mpr rfl

/-- Fullness on mapping groupoids realizes a prescribed image homotopy class
by an actual original source homotopy, without an extra lifting premise. -/
theorem exists_homotopy_preimage_class {K : SSet.{u}} [KanComplex X]
    (a : X ⟶ Y) (ha : InverseData a) {f g : K ⟶ X}
    (H : SSet.Homotopy (f ≫ a) (g ≫ a)) :
    ∃ G : SSet.Homotopy f g,
      (mapFundamentalGroupoid ((ihom K).map a)).map
        (FundamentalGroupoid.homMk (homotopyEdge G)) =
      FundamentalGroupoid.homMk (homotopyEdge H) := by
  let F := mapFundamentalGroupoid ((ihom K).map a)
  let : F.IsEquivalence := ha.mappingGroupoid_isEquivalence K
  let α : FundamentalGroupoid.mk (vertexEquiv K X f) ⟶
      FundamentalGroupoid.mk (vertexEquiv K X g) :=
    F.preimage (FundamentalGroupoid.homMk (homotopyEdge H))
  obtain ⟨e,he⟩ := LashofKanRepresentatives.homMk_surjective α
  refine ⟨edgeHomotopy e,?_⟩
  rw [homotopyEdge_edgeHomotopy,he]
  exact F.map_preimage _

/-- Put a path class into the ordinary arrow category so endpoint equalities
can be tracked without pretending different endpoint terms are definitional. -/
def pathArrow {K : SSet.{u}} {f g : K ⟶ X} (H : SSet.Homotopy f g) :
    Arrow (FundamentalGroupoid ((ihom K).obj X)) :=
  Arrow.mk (FundamentalGroupoid.homMk (homotopyEdge H))

/-- Literal whole-homotopy equality implies equality of path arrows, including
both endpoints. No quotient equality is used to assert a literal equality. -/
theorem pathArrow_eq_of_hom_eq {K : SSet.{u}} {f g f' g' : K ⟶ X}
    (H : SSet.Homotopy f g) (G : SSet.Homotopy f' g') (h : H.h = G.h) :
    pathArrow H = pathArrow G := by
  have hf : f = f' := H.h₀.symm.trans ((congrArg (fun k => SSet.ι₀ ≫ k) h).trans G.h₀)
  have hg : g = g' := H.h₁.symm.trans ((congrArg (fun k => SSet.ι₁ ≫ k) h).trans G.h₁)
  subst f'
  subst g'
  have he : H = G := SSet.RelativeMorphism.Homotopy.ext h
  rw [he]

/-- Naturality of the original path arrow under postcomposition. -/
theorem pathArrow_post {K : SSet.{u}} {f g : K ⟶ X}
    (H : SSet.Homotopy f g) (q : X ⟶ Y) :
    (mapFundamentalGroupoid ((ihom K).map q)).mapArrow.obj (pathArrow H) =
      pathArrow (post H q) := by
  change Arrow.mk ((mapFundamentalGroupoid ((ihom K).map q)).map
    (FundamentalGroupoid.homMk (homotopyEdge H))) = _
  rw [mapFundamentalGroupoid_map_homMk,homotopyEdge_post]
  rfl

/-- Composition on the actual mapping fundamental groupoid arrow objects. -/
theorem mapArrow_comp (K : SSet.{u}) (p : X ⟶ Y) (q : Y ⟶ Z)
    (T : Arrow (FundamentalGroupoid ((ihom K).obj X))) :
    (mapFundamentalGroupoid ((ihom K).map q)).mapArrow.obj
      ((mapFundamentalGroupoid ((ihom K).map p)).mapArrow.obj T) =
    (mapFundamentalGroupoid ((ihom K).map (p ≫ q))).mapArrow.obj T := by
  rw [(ihom K).map_comp,LashofSimplicialHomotopy.mapFundamentalGroupoid_comp]
  rfl

#print axioms exists_homotopy_preimage_class
#print axioms pathArrow_eq_of_hom_eq
#print axioms pathArrow_post
#print axioms mapArrow_comp
#print axioms post
#print axioms InverseData.mapInternalHom
#print axioms InverseData.mappingGroupoid_isEquivalence
#print axioms pullbackHomotopy
#print axioms homotopyEdge_post
end LashofKanPullbackComparison
