import Submission.P4D.Port436
import Submission.P4D.ModelWindowSelfCompression
import Submission.P4D.GenericIndexOneGermTransport
import Submission.P4D.NormalizedHandleExtension

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! A preselected factorization chart accepts later, smaller front domains and
germs. The chart itself is not reselected after spatial compression. -/
noncomputable section
set_option autoImplicit false
open Set Topology Function Poincare4D LashofHandleContract LashofInitialPatch
open LashofHandleContract (RegularFamily Cube AgreeNear)
open LashofParameterLocalGerm LashofSourceTransport LashofGenericIndexOneGermTransport
open LashofModelWindowSelfCompression
open scoped ContinuousMap

namespace LashofGenericIndexOneChartExtension

private theorem core_subset_M₁ : handleCore ⊆ M₁ := by
  intro x hx
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

/-- A fixed, genuinely produced whole-collar factorization chart extends any
matching current front, even when its handleCore neighborhood and germ have shrunk.
No center condition on the new cubical parameter map is required. -/
theorem exists_extension_in_fixed_factorization_chart
    {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    (g : RegularFamily P collar Q)
    (V : TopologicalSpace.Opens P)
    (τ : collar → Q) (hτ : IsLocalHomeomorph τ)
    (R : V → (collar ≃ₜ collar))
    (hR : Continuous (fun z : V × collar => R z.1 z.2))
    (_hRi : Continuous (fun z : V × collar => (R z.1).symm z.2))
    (L : TopologicalSpace.Opens Euclidean4)
    (hXL : attaching ⊆ L) (hLC : L ≤ collar)
    (hfactor : ∀ (v : V) (x : L),
      τ (R v ⟨x.val,hLC x.property⟩) =
        g.eval (v.val,⟨x.val,hLC x.property⟩))
    (k : ℕ) (a : C(Cube k × unitInterval,V))
    (D A : TopologicalSpace.Opens Euclidean4)
    (hMD : handleCore ⊆ D) (_hDE : D ≤ expanded)
    (hXA : attaching ⊆ A) (hAD : A ≤ D) (hAC : A ≤ collar)
    (f : RegularFamily (Cube k) D Q)
    (hfront : ∀ (p : Cube k) (x : A),
      f.eval (p,⟨x.val,hAD x.property⟩) =
        g.eval ((a (p,0)).val,⟨x.val,hAC x.property⟩)) :
    ∃ (N : TopologicalSpace.Opens Euclidean4) (_hMN : handleCore ⊆ N)
      (hND : N ≤ D)
      (F : RegularFamily (Cube k × unitInterval) N Q),
      (∀ (p : Cube k) (x : N), F.eval ((p,0),x) =
        f.eval (p,⟨x.val,hND x.property⟩)) ∧
      AgreeNear attaching F.eval
        (g.along ⟨fun u => (a u).val,
          continuous_subtype_val.comp a.continuous⟩) := by
  obtain ⟨d,hcore,hfix,_hE,hC,hM,hW⟩ :=
    exists_model_window_self_compression D (A ⊓ L) hMD
      (fun x hx => ⟨hXA hx,hXL hx⟩)
  let dc : collar ≃ₜ collar :=
    (d.image (collar : Set Euclidean4)).trans (Homeomorph.setCongr hC)
  have hdc (x : collar) : (dc x).val = d x.val := rfl
  let j : C(W₀,collar) :=
    ⟨fun x => ⟨x.val,W₀_le_collar x.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  let r₀ : collar ≃ₜ collar := R (a (0,0))
  let τnew : collar → Q := fun x => τ (r₀ (dc x))
  have hτnew : IsLocalHomeomorph τnew :=
    hτ.comp (r₀.isLocalHomeomorph.comp dc.isLocalHomeomorph)
  let h : C(((Cube k × unitInterval) × W₀),Euclidean4) :=
    ⟨fun z => (dc.symm (r₀.symm (R (a z.1) (dc (j z.2))))).val,
      continuous_subtype_val.comp (dc.symm.continuous.comp (r₀.symm.continuous.comp
        (hR.comp ((a.continuous.comp continuous_fst).prodMk
          (dc.continuous.comp (j.continuous.comp continuous_snd))))))⟩
  have hinj (u : Cube k × unitInterval) : Injective (fun x : W₀ => h (u,x)) := by
    intro x y he
    have he' : dc.symm (r₀.symm (R (a u) (dc (j x)))) =
        dc.symm (r₀.symm (R (a u) (dc (j y)))) := Subtype.ext he
    have hj : j x = j y := dc.injective ((R (a u)).injective
      (r₀.symm.injective (dc.symm.injective he')))
    exact Subtype.ext (congrArg (fun z : collar => z.val) hj)
  have hland (u : Cube k × unitInterval) (x : W₀) : h (u,x) ∈ collar :=
    (dc.symm (r₀.symm (R (a u) (dc (j x))))).property
  have hzero (x : W₀) : h ((0,0),x) = x.val := by
    change (dc.symm (r₀.symm (r₀ (dc (j x))))).val = x.val
    rw [r₀.symm_apply_apply,dc.symm_apply_apply]
    rfl
  let ar : C(Cube k × unitInterval,P) :=
    ⟨fun u => (a u).val,continuous_subtype_val.comp a.continuous⟩
  have hdW (x : W₀) : d x.val ∈ A ⊓ L := hW (subset_closure x.property)
  have hfac (u : Cube k × unitInterval) (x : W₀) :
      τnew ⟨h (u,x),hland u x⟩ =
        g.eval (ar u,⟨d x.val,hLC (hdW x).2⟩) := by
    change τ (r₀ (dc (dc.symm (r₀.symm (R (a u) (dc (j x))))))) = _
    rw [dc.apply_symm_apply,r₀.apply_symm_apply]
    exact hfactor (a u) ⟨d x.val,(hdW x).2⟩
  have hM' : MapsTo d M₁ D := fun x hx => hM (subset_closure hx)
  let fm : RegularFamily (Cube k) M₁ Q := pullOpen d M₁ D hM' f
  have hsample (p : Cube k) (x : W₀) (hx : x.val ∈ M₁) :
      fm.eval (p,⟨x.val,hx⟩) = τnew ⟨h ((p,0),x),hland (p,0) x⟩ := by
    exact (hfront p ⟨d x.val,(hdW x).1⟩).trans (hfac (p,0) x).symm
  obtain ⟨B,hXB,hBM,hBW,H,hHfront,hHgerm⟩ :=
    LashofNormalizedHandleExtension.exists_normalized_sample_handle_extension
      k W₀ W₀_le_collar closure_D₂_subset_W₀ fm τnew hτnew
      h hinj hland hzero hsample
  let N := imageOpen d M₁
  have hMN : handleCore ⊆ N := by
    intro x hx
    rw [←hcore] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨y,core_subset_M₁ hy,rfl⟩
  have hND : N ≤ D := by
    rintro x ⟨y,hy,rfl⟩
    exact hM' hy
  let F : RegularFamily (Cube k × unitInterval) N Q :=
    pullOpen d.symm N M₁ (symm_mapsTo_imageOpen d M₁) H
  refine ⟨N,hMN,hND,F,?_,?_⟩
  · intro p x
    simpa only [F,fm,pullOpen_eval,d.apply_symm_apply] using
      hHfront p ⟨d.symm x.val,symm_mapsTo_imageOpen d M₁ x.property⟩
  · let B' := imageOpen d B
    have hXB' : attaching ⊆ B' := fun x hx => ⟨x,hXB hx,hfix x hx⟩
    have hBN : B' ≤ N := by
      rintro x ⟨y,hy,rfl⟩
      exact ⟨y,hBM hy,rfl⟩
    have hBC : B' ≤ collar := by
      rintro x ⟨y,hy,rfl⟩
      change d y ∈ (collar : Set Euclidean4)
      rw [←hC]
      exact ⟨y,W₀_le_collar (hBW hy),rfl⟩
    refine ⟨B',hXB',hBN,hBC,?_⟩
    rintro u ⟨x,y,hy,rfl⟩
    have he := (hHgerm u.1 u.2 ⟨y,hy⟩).trans (hfac u ⟨y,hBW hy⟩)
    change H.eval (u,⟨d.symm (d y),symm_mapsTo_imageOpen d M₁ (hBN ⟨y,hy,rfl⟩)⟩) =
      g.eval (ar u,⟨d y,hBC ⟨y,hy,rfl⟩⟩)
    simpa only [d.symm_apply_apply] using he

end LashofGenericIndexOneChartExtension
