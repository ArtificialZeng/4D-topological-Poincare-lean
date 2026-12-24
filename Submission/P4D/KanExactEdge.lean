import Submission.P4D.Port436
import Submission.P4D.KanSingleEdge
import Submission.P4D.KanPathLifting
import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! A prescribed base edge is lifted EXACTLY from equality of fundamental
-groupoid classes. We first map the free-groupoid construction to the actual
edge-homotopy quotient, then lift its genuine triangular homotopy. -/
noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory SSet HomotopicalAlgebra
open scoped Simplicial
open SSet.modelCategoryQuillen

namespace LashofKanExactEdge

private abbrev HC (X : SSet.{u}) :=
  SSet.Truncated.HomotopyCategory₂ ((truncation 2).obj X)

private theorem hc_right_inverse (X : SSet.{u}) [KanComplex X]
    {a b : HC X} (f : a ⟶ b) : ∃ g : b ⟶ a, f ≫ g = 𝟙 a := by
  obtain ⟨x,rfl⟩ := SSet.Truncated.HomotopyCategory₂.mk_surjective a
  obtain ⟨y,rfl⟩ := SSet.Truncated.HomotopyCategory₂.mk_surjective b
  obtain ⟨e,rfl⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective f
  obtain ⟨r,⟨h⟩⟩ := LashofKanRepresentatives.exists_right_inverse_triangle
    (Edge.ofTruncated e)
  refine ⟨SSet.Truncated.HomotopyCategory₂.homMk r.toTruncated,?_⟩
  have ht := h.toTruncated.homotopyCategory₂_fac
  change SSet.Truncated.HomotopyCategory₂.homMk e ≫
    SSet.Truncated.HomotopyCategory₂.homMk r.toTruncated =
    SSet.Truncated.HomotopyCategory₂.homMk
      (SSet.Truncated.Edge.id (X := (truncation 2).obj X) x) at ht
  exact ht.trans (SSet.Truncated.HomotopyCategory₂.homMk_id
    (SSet.Truncated.HomotopyCategory₂.mk x))

private theorem hc_isIso (X : SSet.{u}) [KanComplex X]
    {a b : HC X} (f : a ⟶ b) : IsIso f := by
  obtain ⟨g,hfg⟩ := hc_right_inverse X f
  obtain ⟨h,hgh⟩ := hc_right_inverse X g
  have hh : h = f := by
    calc
      h = 𝟙 a ≫ h := by simp
      _ = (f ≫ g) ≫ h := by rw [hfg]
      _ = f ≫ (g ≫ h) := Category.assoc _ _ _
      _ = f := by rw [hgh]; simp
  exact ⟨⟨g,hfg,by simpa [hh] using hgh⟩⟩

@[instance_reducible]
private def hcGroupoid (X : SSet.{u}) [KanComplex X] : Groupoid (HC X) :=
  Groupoid.ofIsIso (fun f => hc_isIso X f)

private noncomputable instance (X : SSet.{u}) [KanComplex X] : Groupoid (HC X) :=
  hcGroupoid X

/-- Equality in Mathlib's free-groupoid construction yields an actual triangle
between the original two edges, with the common TARGET edge degenerate. -/
theorem exists_homotopy_triangle_of_homMk_eq {X : SSet.{u}} [KanComplex X]
    {x y : X _⦋0⦌} (e b : Edge x y)
    (h : FundamentalGroupoid.homMk e = FundamentalGroupoid.homMk b) :
    Nonempty (Edge.CompStruct e (Edge.id y) b) := by
  let F : FundamentalGroupoid X ⥤ HC X :=
    FundamentalGroupoid.desc
      (fun x => SSet.Truncated.HomotopyCategory₂.mk x)
      (fun e => SSet.Truncated.HomotopyCategory₂.homMk e.toTruncated)
      (fun t => t.toTruncated.homotopyCategory₂_fac)
  have he : SSet.Truncated.HomotopyCategory₂.homMk e.toTruncated =
      SSet.Truncated.HomotopyCategory₂.homMk b.toTruncated := by
    simpa only [F,FundamentalGroupoid.desc_map_homMk] using congrArg F.map h
  have ht : SSet.Truncated.HomotopicL e.toTruncated b.toTruncated :=
    Quotient.exact he
  exact ⟨Edge.CompStruct.ofTruncated ht.some⟩

/-- The chosen base edge is preserved literally, not only as a fundamental
-groupoid arrow. Both original endpoints and the original lifted edge class
are retained. No representative or triangular-homotopy premise is added. -/
theorem exists_exact_edge_lift {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    [KanComplex B] {x y : E _⦋0⦌} (e : Edge x y)
    (b : Edge (p.app _ x) (p.app _ y))
    (h : FundamentalGroupoid.homMk (e.map p) = FundamentalGroupoid.homMk b) :
    ∃ e' : Edge x y, e'.map p = b ∧
      FundamentalGroupoid.homMk e' = FundamentalGroupoid.homMk e := by
  obtain ⟨s⟩ := exists_homotopy_triangle_of_homMk_eq (e.map p) b h
  let a : Δ[1] ⟶ E := SSet.yonedaEquiv.symm e.edge
  let t : Δ[2] ⟶ B := SSet.yonedaEquiv.symm s.simplex
  have h₂ : a ≫ p = stdSimplex.δ 2 ≫ t := by
    apply SSet.yonedaEquiv.injective
    simp only [stdSimplex.yonedaEquiv_δ_comp]
    simp only [a,t,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
    exact s.d₂.symm
  have h₀ : stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ a ≫ p =
      stdSimplex.δ 0 ≫ t := by
    apply SSet.yonedaEquiv.injective
    simp only [stdSimplex.yonedaEquiv_σ_comp,stdSimplex.yonedaEquiv_δ_comp]
    simp only [a,t,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
    rw [← SSet.δ_naturality_apply p 0 e.edge,e.tgt_eq]
    exact s.d₀.symm
  obtain ⟨a',t',hmap,hsrc,htgt,ht₂,ht₀,ht₁,_htp⟩ :=
    LashofKanPathLifting.exists_right_homotopy_lift p a t h₂ h₀
  have hs : E.δ 1 (SSet.yonedaEquiv a') = x := by
    simpa only [stdSimplex.yonedaEquiv_δ_comp,a,Equiv.apply_symm_apply,e.src_eq] using congrArg SSet.yonedaEquiv hsrc
  have hd : E.δ 0 (SSet.yonedaEquiv a') = y := by
    simpa only [stdSimplex.yonedaEquiv_δ_comp,a,Equiv.apply_symm_apply,e.tgt_eq] using congrArg SSet.yonedaEquiv htgt
  let e' : Edge x y := Edge.mk (SSet.yonedaEquiv a') hs hd
  have hm : e'.map p = b := by
    apply Edge.ext
    change p.app _ (SSet.yonedaEquiv a') = b.edge
    have hh := congrArg SSet.yonedaEquiv hmap
    rw [SSet.yonedaEquiv_comp,stdSimplex.yonedaEquiv_δ_comp] at hh
    simpa only [t,Equiv.apply_symm_apply,s.d₁] using hh
  have hcomp : Edge.CompStruct e (Edge.id y) e' :=
    Edge.CompStruct.mk (SSet.yonedaEquiv t')
      (by simpa only [stdSimplex.yonedaEquiv_δ_comp,a,Equiv.apply_symm_apply] using congrArg SSet.yonedaEquiv ht₂)
      (by simpa only [stdSimplex.yonedaEquiv_δ_comp,stdSimplex.yonedaEquiv_σ_comp,a,Equiv.apply_symm_apply,e.tgt_eq,Edge.id_edge] using congrArg SSet.yonedaEquiv ht₀)
      (by simpa only [stdSimplex.yonedaEquiv_δ_comp,e',Edge.mk_edge] using congrArg SSet.yonedaEquiv ht₁)
  refine ⟨e',hm,?_⟩
  simpa using hcomp.homMk_comp.symm

end LashofKanExactEdge

#print axioms LashofKanExactEdge.exists_homotopy_triangle_of_homMk_eq

#print axioms LashofKanExactEdge.exists_exact_edge_lift
