import Submission.P4D.Port436
import Submission.P4D.CubicalIncomingFaces
import Submission.P4D.GenericIndexOneFixedChartExtension

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Extension in a fixed factorization chart from the entire actual incoming
lower-facet union. All source and parameter changes are restored. -/

noncomputable section
set_option autoImplicit false
open Set Topology Function Poincare4D LashofHandleContract
open LashofHandleContract (RegularFamily Cube AgreeNear front)
open LashofCubicalIncoming
open scoped ContinuousMap

namespace LashofGenericIndexOneChartIncoming

/-- The given regular incoming data extend over the whole parameter cell,
with equality on every incoming facet and the original common attaching germ.
The fixed chart is not reselected and no zero-vertex condition is imposed. -/
theorem exists_fixed_chart_incoming_extension
    {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    (g : RegularFamily P collar Q)
    (V : TopologicalSpace.Opens P)
    (τ : collar → Q) (hτ : IsLocalHomeomorph τ)
    (R : V → (collar ≃ₜ collar))
    (hR : Continuous (fun z : V × collar => R z.1 z.2))
    (hRi : Continuous (fun z : V × collar => (R z.1).symm z.2))
    (L : TopologicalSpace.Opens Euclidean4)
    (hXL : attaching ⊆ L) (hLC : L ≤ collar)
    (hfactor : ∀ (v : V) (x : L),
      τ (R v ⟨x.val,hLC x.property⟩) =
        g.eval (v.val,⟨x.val,hLC x.property⟩))
    (k : ℕ) (J : Finset (Fin k))
    (a : C(Cube k × unitInterval,V))
    (D A : TopologicalSpace.Opens Euclidean4)
    (hMD : handleCore ⊆ D) (hDE : D ≤ expanded)
    (hXA : attaching ⊆ A) (hAD : A ≤ D) (hAC : A ≤ collar)
    (f : RegularFamily (lowerFaces J) D Q)
    (hmatch : ∀ (u : lowerFaces J) (x : A),
      f.eval (u,⟨x.val,hAD x.property⟩) =
        g.eval ((a u.val).val,⟨x.val,hAC x.property⟩)) :
    ∃ (N : TopologicalSpace.Opens Euclidean4) (_hMN : handleCore ⊆ N)
      (hND : N ≤ D)
      (F : RegularFamily (Cube k × unitInterval) N Q),
      (∀ (u : lowerFaces J) (x : N),
        F.eval (u.val,x) = f.eval (u,⟨x.val,hND x.property⟩)) ∧
      AgreeNear attaching F.eval
        (g.along ⟨fun u => (a u).val,
          continuous_subtype_val.comp a.continuous⟩) := by
  obtain ⟨e,he⟩ := exists_front_to_lower_face_union k J
  have hb (p : Cube k) : e (front k p) ∈ lowerFaces J := by
    change e (front k p) ∈ {u | u.2 = 0 ∨ ∃ j ∈ J, u.1 j = 0}
    rw [←he]
    exact ⟨front k p,⟨p,rfl⟩,rfl⟩
  let b : C(Cube k,lowerFaces J) :=
    ⟨fun p => ⟨e (front k p),hb p⟩,
      (e.continuous.comp (front k).continuous).subtype_mk _⟩
  let ae : C(Cube k × unitInterval,V) := a.comp ⟨e,e.continuous⟩
  let fm : RegularFamily (Cube k) D Q := f.reparam b
  have hfront (p : Cube k) (x : A) :
      fm.eval (p,⟨x.val,hAD x.property⟩) =
        g.eval ((ae (p,0)).val,⟨x.val,hAC x.property⟩) := hmatch (b p) x
  obtain ⟨N,hMN,hND,H,hHfront,hHgerm⟩ :=
    LashofGenericIndexOneChartExtension.exists_extension_in_fixed_factorization_chart
      g V τ hτ R hR hRi L hXL hLC hfactor k ae D A hMD hDE
      hXA hAD hAC fm hfront
  let ei : C(Cube k × unitInterval,Cube k × unitInterval) :=
    ⟨e.symm,e.symm.continuous⟩
  let F : RegularFamily (Cube k × unitInterval) N Q := H.reparam ei
  refine ⟨N,hMN,hND,F,?_,?_⟩
  · intro u x
    have hu : u.val ∈ e '' Set.range (front k) := by
      rw [he]
      exact u.property
    obtain ⟨y,⟨p,rfl⟩,hp⟩ := hu
    have hi : e.symm u.val = (p,0) := by
      rw [←hp,e.symm_apply_apply]
      rfl
    have hbp : b p = u := Subtype.ext hp
    change H.eval (e.symm u.val,x) = f.eval (u,⟨x.val,hND x.property⟩)
    rw [hi]
    simpa only [fm,RegularFamily.reparam_eval,hbp] using hHfront p x
  · obtain ⟨B,hXB,hBN,hBC,hB⟩ := hHgerm
    refine ⟨B,hXB,hBN,hBC,?_⟩
    intro u x
    have hh := hB (e.symm u) x
    change H.eval (e.symm u,⟨x.val,hBN x.property⟩) =
      g.eval ((a u).val,⟨x.val,hBC x.property⟩)
    change H.eval (e.symm u,⟨x.val,hBN x.property⟩) =
      g.eval ((a (e (e.symm u))).val,⟨x.val,hBC x.property⟩) at hh
    simpa only [e.apply_symm_apply] using hh

end LashofGenericIndexOneChartIncoming
