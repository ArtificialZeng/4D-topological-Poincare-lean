import Submission.P4D.Port436
import Submission.P4D.FlatSourceOpenTransport
import Submission.P4D.FlatCollarGermCompression

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-!
# Actual arbitrary attaching-germ transport on the original index-one handle

Lashof, Aarhus 1970, pp.312–317. The source is the literal original Euclidean4 x0/transverse geometry.
Only spatial compression/restoration is proved; no family extension is assumed
proved. Total regularity is preserved by the actual spatial open embeddings.
-/

noncomputable section
set_option autoImplicit false
open Set Topology Poincare4D LashofSourceTransport
open LashofHandleContract (RegularFamily Cube front AgreeNear)
open LashofHandleContract
open scoped ContinuousMap

namespace LashofGenericIndexOneGermTransport

variable {Q : Type*} [TopologicalSpace Q]

/-- The same source compression makes the entire model front agree literally. -/
theorem exists_straightened_front (k : ℕ) (U : TopologicalSpace.Opens Euclidean4)
    (f : RegularFamily (Cube k) expanded Q)
    (g : RegularFamily (Cube k × unitInterval) U Q)
    (hfg : AgreeNear attaching f.eval (g.along (front k))) :
    ∃ e : Euclidean4 ≃ₜ Euclidean4,
      e '' handleCore = handleCore ∧ (∀ x ∈ attaching, e x = x) ∧
      ∃ hE : MapsTo e expanded expanded, ∃ hU : MapsTo e collar U,
      ∀ (p : Cube k) (x : collar),
        (pullOpen e expanded expanded hE f).eval (p,⟨x.val,x.property.2⟩) =
        (pullOpen e collar U hU g).eval ((p,0),x) := by
  obtain ⟨A,hA,hAE,hAU,hag⟩ := hfg
  obtain ⟨e,hcore,hfix,hE,hcollar⟩ :=
    LashofCollarCompression.exists_collar_compression A hA
  let hU : MapsTo e collar U := fun x hx => hAU (hcollar hx)
  refine ⟨e,hcore,hfix,hE,hU,?_⟩
  intro p x
  exact hag p ⟨e x.val,hcollar x.property⟩

/-- The actual image open, rather than a presumed expanded-source equivalence. -/
def imageOpen (e : Euclidean4 ≃ₜ Euclidean4) (N : TopologicalSpace.Opens Euclidean4) :
    TopologicalSpace.Opens Euclidean4 := ⟨e '' (N : Set Euclidean4), e.isOpenMap _ N.isOpen⟩

theorem symm_mapsTo_imageOpen (e : Euclidean4 ≃ₜ Euclidean4) (N : TopologicalSpace.Opens Euclidean4) :
    MapsTo e.symm (imageOpen e N) N := by
  rintro y ⟨x,hx,rfl⟩
  simpa only [e.symm_apply_apply] using hx

/-- Restore all front values and a genuine common germ of the SAME original g. -/
theorem restore_handle_extension (k : ℕ) (U : TopologicalSpace.Opens Euclidean4)
    (f : RegularFamily (Cube k) expanded Q)
    (g : RegularFamily (Cube k × unitInterval) U Q) (e : Euclidean4 ≃ₜ Euclidean4)
    (hcore : e '' handleCore = handleCore) (hfix : ∀ x ∈ attaching, e x = x)
    (hE : MapsTo e expanded expanded) (hU : MapsTo e collar U)
    (N : TopologicalSpace.Opens Euclidean4) (hMN : handleCore ⊆ N) (hNE : N ≤ expanded)
    (F : RegularFamily (Cube k × unitInterval) N Q)
    (hfront : ∀ (p : Cube k) (x : N), F.eval ((p,0),x) =
      (pullOpen e expanded expanded hE f).eval (p,⟨x.val,hNE x.property⟩))
    (hgerm : AgreeNear attaching F.eval (pullOpen e collar U hU g).eval) :
    ∃ (V : TopologicalSpace.Opens Euclidean4) (_ : handleCore ⊆ V) (hVE : V ≤ expanded)
      (H : RegularFamily (Cube k × unitInterval) V Q),
      (∀ (p : Cube k) (x : V), H.eval ((p,0),x) =
        f.eval (p,⟨x.val,hVE x.property⟩)) ∧ AgreeNear attaching H.eval g.eval := by
  let V := imageOpen e N
  have hV : handleCore ⊆ V := by
    intro x hx
    rw [← hcore] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨y,hMN hy,rfl⟩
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

end LashofGenericIndexOneGermTransport
