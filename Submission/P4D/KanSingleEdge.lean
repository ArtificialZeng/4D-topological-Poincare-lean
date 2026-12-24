import Submission.P4D.Port436
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Basic

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual edge representatives for fundamental-groupoid arrows in Kan complexes.
The outer horn supplies an inverse edge; the inner horn composes two edges.
No chosen representative or inverse-filler assumption is added. -/

noncomputable section
open CategoryTheory SSet
open scoped Simplicial

namespace LashofKanRepresentatives

universe u
variable {X : SSet.{u}} [KanComplex X]

/-- The outer 2-horn constructs an edge whose composite with the original edge
is witnessed by an actual triangle to the constant source edge. -/
theorem exists_right_inverse_triangle {x y : X _⦋0⦌} (e : Edge x y) :
    ∃ r : Edge y x, Nonempty (Edge.CompStruct e r (Edge.id x)) := by
  obtain ⟨h,hh₂,hh₁⟩ := horn₂₀.isPushout.exists_desc
    (yonedaEquiv.symm e.edge) (yonedaEquiv.symm (Edge.id x).edge) (by
      apply yonedaEquiv.injective
      simpa only [stdSimplex.yonedaEquiv_δ_comp,Equiv.apply_symm_apply] using
        e.src_eq.trans (Edge.src_eq (Edge.id x)).symm)
  obtain ⟨s,hs⟩ := KanComplex.hornFilling h
  have hs₂ : stdSimplex.δ 2 ≫ s = yonedaEquiv.symm e.edge := by simp [← hh₂,hs]
  have hs₁ : stdSimplex.δ 1 ≫ s = yonedaEquiv.symm (Edge.id x).edge := by
    rw [← hh₁,hs]
    simp only [← Category.assoc,horn.ι_ι]
  obtain ⟨s,rfl⟩ := yonedaEquiv.symm.surjective s
  refine ⟨Edge.mk (X.δ 0 s) (yonedaEquiv.symm.injective ?_)
    (yonedaEquiv.symm.injective ?_), ⟨Edge.CompStruct.mk s
      (yonedaEquiv.symm.injective (by simp [← hs₂,stdSimplex.δ_comp_yonedaEquiv_symm]))
      rfl
      (by simpa only [stdSimplex.yonedaEquiv_δ_comp,Equiv.apply_symm_apply] using
        congrArg yonedaEquiv hs₁)⟩⟩
  · simp [← stdSimplex.δ_comp_yonedaEquiv_symm,
      ← dsimp% stdSimplex.δ_comp_δ_assoc (n := 0) (i := 0) (j := 1) (by decide),hs₂]
  · rw [← stdSimplex.δ_comp_yonedaEquiv_symm,
      ← stdSimplex.δ_comp_yonedaEquiv_symm,
      dsimp% stdSimplex.δ_comp_δ_self_assoc (i := (0 : Fin 2)),hs₁,
      stdSimplex.δ_comp_yonedaEquiv_symm,(Edge.id x).tgt_eq]

/-- The inner 2-horn constructs a single edge representing a composite. -/
theorem exists_composite_triangle {x y z : X _⦋0⦌}
    (e : Edge x y) (f : Edge y z) :
    ∃ g : Edge x z, Nonempty (Edge.CompStruct e f g) := by
  obtain ⟨h,hh₂,hh₀⟩ := horn₂₁.isPushout.exists_desc
    (yonedaEquiv.symm e.edge) (yonedaEquiv.symm f.edge) (by simp)
  obtain ⟨s,hs⟩ := KanComplex.hornFilling h
  have hs₂ : stdSimplex.δ 2 ≫ s = yonedaEquiv.symm e.edge := by simp [← hh₂,hs]
  have hs₀ : stdSimplex.δ 0 ≫ s = yonedaEquiv.symm f.edge := by simp [← hh₀,hs]
  obtain ⟨s,rfl⟩ := yonedaEquiv.symm.surjective s
  refine ⟨Edge.mk (X.δ 1 s) (yonedaEquiv.symm.injective ?_)
    (yonedaEquiv.symm.injective ?_), ⟨Edge.CompStruct.mk s
      (yonedaEquiv.symm.injective (by simp [← hs₂,stdSimplex.δ_comp_yonedaEquiv_symm]))
      (yonedaEquiv.symm.injective (by simp [← hs₀,stdSimplex.δ_comp_yonedaEquiv_symm])) rfl⟩⟩
  · simp [← stdSimplex.δ_comp_yonedaEquiv_symm,
      dsimp% stdSimplex.δ_comp_δ_self_assoc (i := (1 : Fin 2)),hs₂]
  · simp [← stdSimplex.δ_comp_yonedaEquiv_symm,
      dsimp% stdSimplex.δ_comp_δ_assoc (n := 0) (i := 0) (j := 0) (by decide),hs₀]

/-- Every arrow in the actual Mathlib fundamental groupoid of a Kan complex
has a single-edge representative. Inverses and composites are filled here. -/
theorem homMk_surjective {x y : X _⦋0⦌} :
    Function.Surjective (FundamentalGroupoid.homMk : Edge x y → _) := by
  have rep {a b : FundamentalGroupoid X} (f : a ⟶ b) :
      ∃ e : Edge a.pt b.pt, FundamentalGroupoid.homMk e = f := by
    induction f using FundamentalGroupoid.hom_rec with
    | homMk e => exact ⟨e,rfl⟩
    | inv f hf =>
      obtain ⟨e,he⟩ := hf
      obtain ⟨r,⟨hr⟩⟩ := exists_right_inverse_triangle e
      refine ⟨r,?_⟩
      rw [← he]
      exact IsIso.eq_inv_of_hom_inv_id (by simpa using hr.homMk_comp)
    | comp f g hf hg =>
      obtain ⟨e,he⟩ := hf
      obtain ⟨r,hr⟩ := hg
      obtain ⟨c,⟨hc⟩⟩ := exists_composite_triangle e r
      exact ⟨c,by rw [← hc.homMk_comp,he,hr]⟩
  exact fun f => rep f

end LashofKanRepresentatives

#print axioms LashofKanRepresentatives.exists_right_inverse_triangle
#print axioms LashofKanRepresentatives.exists_composite_triangle
#print axioms LashofKanRepresentatives.homMk_surjective
