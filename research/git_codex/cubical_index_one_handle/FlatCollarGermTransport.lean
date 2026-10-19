import FlatSourceOpenTransport
import FlatCollarGermCompression

/-!
# The actual spatial germ reduction for the index-one handle

Lashof, Aarhus 1970, pp.312–315. The original `AgreeNear` witness may be
arbitrarily thin. We produce a source homeomorphism that places the whole
model collar in that witness, with true regularity on both pulled-back
families. We also restore any subsequently constructed extension to the
original source. Parameter subdivision and the construction of that extension
are separate obligations; neither is asserted here.
-/

noncomputable section
set_option autoImplicit false
open Set Topology Poincare4D LashofHandleContract LashofSourceTransport
open scoped ContinuousMap

namespace LashofCollarGermTransport

/-- An arbitrary common attaching germ gives literal equality on the whole
fixed collar after a genuine source change. Both families remain regular. -/
theorem exists_straightened_front (k : ℕ)
    (U : TopologicalSpace.Opens Euclidean4)
    (f : RegularFamily (Cube k) expanded Euclidean4)
    (g : RegularFamily (Cube k × unitInterval) U Euclidean4)
    (hfg : AgreeNear attaching f.eval (g.along (front k))) :
    ∃ e : Euclidean4 ≃ₜ Euclidean4,
      e '' handleCore = handleCore ∧
      (∀ x ∈ attaching, e x = x) ∧
      ∃ hE : MapsTo e expanded expanded,
      ∃ hU : MapsTo e collar U,
      ∀ (p : Cube k) (x : collar),
        (pullOpen e expanded expanded hE f).eval
          (p,⟨x.val,collar_subset_expanded x.property⟩) =
        (pullOpen e collar U hU g).eval ((p,0),x) := by
  obtain ⟨A,hA,hAE,hAU,hag⟩ := hfg
  obtain ⟨e,hcore,hfix,hE,hcollar⟩ :=
    LashofCollarCompression.exists_collar_compression A hA
  let hU : MapsTo e collar U := fun x hx => hAU (hcollar hx)
  refine ⟨e,hcore,hfix,hE,hU,?_⟩
  intro p x
  exact hag p ⟨e x.val,hcollar x.property⟩

def imageOpen {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) (U : TopologicalSpace.Opens M) : TopologicalSpace.Opens N :=
  ⟨e '' (U : Set M), e.isOpenMap _ U.isOpen⟩

theorem symm_mapsTo_imageOpen {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) (U : TopologicalSpace.Opens M) :
    MapsTo e.symm (imageOpen e U) U := by
  rintro y ⟨x,hx,rfl⟩
  simpa only [e.symm_apply_apply] using hx

/-- Restoring coordinates preserves the full original front and one common
attaching germ. Its source contains the entire original handle core. -/
theorem restore_handle_extension (k : ℕ)
    (U : TopologicalSpace.Opens Euclidean4)
    (f : RegularFamily (Cube k) expanded Euclidean4)
    (g : RegularFamily (Cube k × unitInterval) U Euclidean4)
    (e : Euclidean4 ≃ₜ Euclidean4)
    (hcore : e '' handleCore = handleCore)
    (hfix : ∀ x ∈ attaching, e x = x)
    (hE : MapsTo e expanded expanded) (hU : MapsTo e collar U)
    (N : TopologicalSpace.Opens Euclidean4)
    (hcoreN : handleCore ⊆ N) (hNE : N ≤ expanded)
    (F : RegularFamily (Cube k × unitInterval) N Euclidean4)
    (hfront : ∀ (p : Cube k) (x : N), F.eval ((p,0),x) =
      (pullOpen e expanded expanded hE f).eval (p,⟨x.val,hNE x.property⟩))
    (hgerm : AgreeNear attaching F.eval (pullOpen e collar U hU g).eval) :
    ∃ (V : TopologicalSpace.Opens Euclidean4) (_ : handleCore ⊆ V)
      (hVE : V ≤ expanded) (H : RegularFamily (Cube k × unitInterval) V Euclidean4),
      (∀ (p : Cube k) (x : V), H.eval ((p,0),x) =
        f.eval (p,⟨x.val,hVE x.property⟩)) ∧ AgreeNear attaching H.eval g.eval := by
  let V := imageOpen e N
  have hV : handleCore ⊆ V := by
    intro x hx
    rw [← hcore] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨y,hcoreN hy,rfl⟩
  have hVE : V ≤ expanded := by
    rintro x ⟨y,hy,rfl⟩
    exact hE (hNE hy)
  let H := pullOpen e.symm V N (symm_mapsTo_imageOpen e N) F
  refine ⟨V,hV,hVE,H,?_,?_⟩
  · intro p x
    simpa only [H,pullOpen_eval,e.apply_symm_apply] using
      hfront p ⟨e.symm x.val,symm_mapsTo_imageOpen e N x.property⟩
  · obtain ⟨A,hA,hAN,hAcollar,heq⟩ := hgerm
    let B := imageOpen e A
    have hB : attaching ⊆ B := by
      intro x hx
      exact ⟨x,hA hx,hfix x hx⟩
    have hBV : B ≤ V := by
      rintro x ⟨y,hy,rfl⟩
      exact ⟨y,hAN hy,rfl⟩
    have hBU : B ≤ U := by
      rintro x ⟨y,hy,rfl⟩
      exact hU (hAcollar hy)
    refine ⟨B,hB,hBV,hBU,?_⟩
    rintro p ⟨x,y,hy,rfl⟩
    simpa only [H,pullOpen_eval,e.symm_apply_apply] using heq p ⟨y,hy⟩

end LashofCollarGermTransport
