import Submission.P4D.Port436
import Submission.P4D.ComparisonGroupoid
import Submission.P4D.KanPathLifting
import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Basic

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The ordinary isofibration input to the categorical comparison is produced
from actual Kan edge lifts. Arbitrary fundamental-groupoid arrows are handled
by their existing induction principle; no chosen single-edge representative or
unproved comparison theorem is assumed. -/

noncomputable section
open CategoryTheory SSet HomotopicalAlgebra
open scoped Simplicial
open SSet.modelCategoryQuillen

namespace LashofComparison

universe u

private def ArrowLifts {A B : Type*} [Groupoid A] [Groupoid B]
    (p : A ⥤ B) {y z : B} (f : y ⟶ z) : Prop :=
  ∀ (a : A) (ha : p.obj a = y),
    ∃ (b : A) (hb : p.obj b = z) (g : a ⟶ b),
      p.map g = eqToHom ha ≫ f ≫ eqToHom hb.symm

private theorem arrowLifts_comp {A B : Type*} [Groupoid A] [Groupoid B]
    (p : A ⥤ B) {x y z : B} (f : x ⟶ y) (g : y ⟶ z)
    (hf : ArrowLifts p f) (hg : ArrowLifts p g) : ArrowLifts p (f ≫ g) := by
  intro a ha
  obtain ⟨b,hb,u,hu⟩ := hf a ha
  obtain ⟨c,hc,v,hv⟩ := hg b hb
  exact ⟨c,hc,u ≫ v,by simp [p.map_comp,hu,hv,Category.assoc]⟩

private theorem edge_lifts_source {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    {x y : B _⦋0⦌} (e : Edge x y) :
    ArrowLifts (mapFundamentalGroupoid p) (FundamentalGroupoid.homMk e) := by
  intro a ha
  obtain ⟨a,rfl⟩ := FundamentalGroupoid.mk_surjective a
  have hx : p.app _ a = x := congrArg SSet.Truncated.FundamentalGroupoid.pt ha
  subst x
  have hs : SSet.yonedaEquiv.symm a ≫ p = stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm e.edge := by
    apply SSet.yonedaEquiv.injective
    simp
  obtain ⟨l,hl,hp⟩ := LashofKanPathLifting.exists_edge_lift p
    (SSet.yonedaEquiv.symm e.edge) 1 (SSet.yonedaEquiv.symm a) hs
  have hsrc : E.δ 1 (SSet.yonedaEquiv l) = a := by
    simpa only [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] using congrArg SSet.yonedaEquiv hl
  have hmap : p.app _ (SSet.yonedaEquiv l) = e.edge := by
    simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using
      congrArg SSet.yonedaEquiv hp
  let b := E.δ 0 (SSet.yonedaEquiv l)
  let el : Edge a b := Edge.mk (SSet.yonedaEquiv l) hsrc rfl
  have hb : p.app _ b = y := by
    dsimp [b]
    rw [SSet.δ_naturality_apply, hmap, e.tgt_eq]
  subst y
  have hel : el.map p = e := Edge.ext hmap
  refine ⟨FundamentalGroupoid.mk b,rfl,FundamentalGroupoid.homMk el,?_⟩
  simpa using congrArg FundamentalGroupoid.homMk hel

private theorem edge_lifts_target {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    {x y : B _⦋0⦌} (e : Edge x y) :
    ArrowLifts (mapFundamentalGroupoid p) (inv (FundamentalGroupoid.homMk e)) := by
  intro a ha
  obtain ⟨a,rfl⟩ := FundamentalGroupoid.mk_surjective a
  have hy : p.app _ a = y := congrArg SSet.Truncated.FundamentalGroupoid.pt ha
  subst y
  have ht : SSet.yonedaEquiv.symm a ≫ p = stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm e.edge := by
    apply SSet.yonedaEquiv.injective
    simp
  obtain ⟨l,hl,hp⟩ := LashofKanPathLifting.exists_edge_lift p
    (SSet.yonedaEquiv.symm e.edge) 0 (SSet.yonedaEquiv.symm a) ht
  have htgt : E.δ 0 (SSet.yonedaEquiv l) = a := by
    simpa only [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] using congrArg SSet.yonedaEquiv hl
  have hmap : p.app _ (SSet.yonedaEquiv l) = e.edge := by
    simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using
      congrArg SSet.yonedaEquiv hp
  let b := E.δ 1 (SSet.yonedaEquiv l)
  let el : Edge b a := Edge.mk (SSet.yonedaEquiv l) rfl htgt
  have hb : p.app _ b = x := by
    dsimp [b]
    rw [SSet.δ_naturality_apply, hmap, e.src_eq]
  subst x
  have hel : el.map p = e := Edge.ext hmap
  refine ⟨FundamentalGroupoid.mk b,rfl,inv (FundamentalGroupoid.homMk el),?_⟩
  simpa using congrArg (fun f => inv (FundamentalGroupoid.homMk f)) hel

/-- A Kan fibration supplies the actual isomorphism-lifting condition used in
`exists_comparison_lift` on fundamental groupoids. The given arrow is preserved
as a groupoid arrow, not merely its connected component. -/
theorem kan_hasIsoLifting {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] :
    HasIsoLifting (mapFundamentalGroupoid p) := by
  have lifts {x y : FundamentalGroupoid B} (f : x ⟶ y) :
      ArrowLifts (mapFundamentalGroupoid p) f ∧
      ArrowLifts (mapFundamentalGroupoid p) (inv f) := by
    induction f using FundamentalGroupoid.hom_rec with
    | homMk e => exact ⟨edge_lifts_source p e,edge_lifts_target p e⟩
    | inv f hf => simpa using And.intro hf.2 hf.1
    | comp f g hf hg =>
      refine ⟨arrowLifts_comp _ f g hf.1 hg.1, ?_⟩
      simpa using arrowLifts_comp (mapFundamentalGroupoid p) (inv g) (inv f) hg.2 hf.2
  intro a b e
  obtain ⟨a',ha,g,hg⟩ := (lifts e.hom).1 a rfl
  refine ⟨a',ha,asIso g,?_⟩
  apply Iso.ext
  simp [hg]

end LashofComparison

#print axioms LashofComparison.kan_hasIsoLifting
