import ActualBoundaryPsiFloorCorr

/-!
# E2.8a: the return map and the level stretches are homeomorphisms of the page

Same task (CL-ACTUAL-BOUNDARY-PSI), source isotopies. The window ceiling is read through the return map
`τ = flow (2π)` and the ceiling stretch `pageStr θC`. Both have to be inverted.

* **`pageTauHomeo`**: `τ` is a homeomorphism of the page, with inverse `flow (-2π)`.
* `levelStr_strictMono`: for `θ` in the level range, the level stretch is strictly increasing on all of `ℝ`. It is
  affine with positive slope on `[-ρ, ρ]` and strictly increasing beyond (receipt 51).
* `levelStr_surjOn`: it maps the real tube strip `(-2ρ, 2ρ)` onto itself. It is the identity for `|x| ≥ ρ₁`.
* **`pageStrHomeo θ`**: the level-`θ` page stretch is a homeomorphism of the page, a continuous bijection of a compact
  Hausdorff space.

Not claimed: any isotopy, the ceiling correspondence, E2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology
open DifferentialGeometry.Topology
open Poincare4D.CoreFramedTubeBridge

variable (s : Bool)

/-! ### The return map -/

theorem boundaryAction_zero' (x : GlobalPlumbingBoundaryDefs.BoundarySpace s) :
    CassonNormalProduct.boundaryAction s (0, x) = x :=
  Subtype.ext (CassonNormalProduct.parentAction_zero s _)

theorem tauInv_mem (p : Page s) :
    (CassonNormalProduct.boundaryAction s (-(2 * Real.pi), (p : GlobalPlumbingBoundaryDefs.BoundarySpace s)) :
      GlobalSelfPlumbing.Space s) ∈ GeneratorSeifertSurface.surfaceSet s :=
  (CassonNormalProduct.parentAction_surface_iff s (-(2 * Real.pi)) _ p.2).2
    (by rw [Circle.exp_neg, Circle.exp_two_pi, inv_one])

/-- The inverse return map `flow (-2π)`. -/
def pageTauInv (p : Page s) : Page s :=
  ⟨CassonNormalProduct.boundaryAction s (-(2 * Real.pi), (p : GlobalPlumbingBoundaryDefs.BoundarySpace s)),
    tauInv_mem s p⟩

theorem pageTau_pageTauInv (p : Page s) : pageTau s (pageTauInv s p) = p := by
  apply Subtype.ext
  rw [pageTau_val]
  show CassonNormalProduct.boundaryAction s (2 * Real.pi, CassonNormalProduct.boundaryAction s
    (-(2 * Real.pi), (p : GlobalPlumbingBoundaryDefs.BoundarySpace s))) = _
  rw [boundaryAction_add, add_neg_cancel, boundaryAction_zero']

theorem pageTauInv_pageTau (p : Page s) : pageTauInv s (pageTau s p) = p := by
  apply Subtype.ext
  show CassonNormalProduct.boundaryAction s (-(2 * Real.pi), ((pageTau s p : Page s) :
    GlobalPlumbingBoundaryDefs.BoundarySpace s)) = _
  rw [pageTau_val, boundaryAction_add, neg_add_cancel, boundaryAction_zero']

/-- **The return map is a homeomorphism of the page.** -/
def pageTauHomeo : Page s ≃ₜ Page s where
  toFun := pageTau s
  invFun := pageTauInv s
  left_inv := pageTauInv_pageTau s
  right_inv := pageTau_pageTauInv s
  continuous_toFun := continuous_pageTau s
  continuous_invFun := ((CassonNormalProduct.boundaryAction s).continuous.comp
    (continuous_const.prodMk continuous_subtype_val)).subtype_mk _

theorem pageTauHomeo_apply (p : Page s) : pageTauHomeo s p = pageTau s p := rfl

/-! ### The level stretch is a bijection of the strip -/

theorem eL_lt_eR {θ : ℝ} (hθ : θ ∈ levelRange) : eL s θ < eR s θ := by
  have := eR_ge s hθ; have := eL_le s hθ; have := rho_pos s; linarith

theorem levelStr_strictMonoOn_middle {θ : ℝ} (hθ : θ ∈ levelRange) :
    StrictMonoOn (levelStr s θ) (Icc (-rho s) (rho s)) := by
  intro x hx y hy hxy
  have hρ := rho_pos s
  have he := eL_lt_eR s hθ
  rw [levelStr_of_middle s θ (abs_le.mpr ⟨hx.1, hx.2⟩), levelStr_of_middle s θ (abs_le.mpr ⟨hy.1, hy.2⟩)]
  apply div_lt_div_of_pos_right _ (by linarith)
  nlinarith

/-- **The level stretch is strictly increasing.** -/
theorem levelStr_strictMono {θ : ℝ} (hθ : θ ∈ levelRange) : StrictMono (levelStr s θ) := by
  have hρ := rho_pos s
  have hMR : StrictMonoOn (levelStr s θ) (Icc (-rho s) (rho s) ∪ Ici (rho s)) :=
    (levelStr_strictMonoOn_middle s hθ).union (levelStr_strictMonoOn_right s θ)
      ⟨⟨by linarith, le_rfl⟩, fun _ hx => hx.2⟩ ⟨(Set.mem_Ici.mpr le_rfl), fun _ hx => hx⟩
  have hMR' : Icc (-rho s) (rho s) ∪ Ici (rho s) = Ici (-rho s) := by
    ext x; simp only [mem_union, mem_Icc, mem_Ici]
    constructor
    · rintro (⟨h1, -⟩ | h1)
      · exact h1
      · linarith
    · intro h1
      rcases le_total x (rho s) with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr h2
  rw [hMR'] at hMR
  have hall := (levelStr_strictMonoOn_left s θ).union hMR ⟨(Set.mem_Iic.mpr le_rfl), fun _ hx => hx⟩
    ⟨(Set.mem_Ici.mpr le_rfl), fun _ hx => hx⟩
  rw [Iic_union_Ici] at hall
  exact strictMonoOn_univ.mp hall

theorem continuous_levelStr_θ (θ : ℝ) : Continuous (levelStr s θ) :=
  (continuous_levelStr s).comp (continuous_const.prodMk continuous_id)

theorem rhoOne_lt_rhoTwo : rhoOne s < rhoTwo s := by
  have := rhoOne_sub_rho s; have := rho_pos s; unfold rhoTwo; linarith

/-- **The level stretch maps the strip onto itself.** -/
theorem levelStr_surjOn (θ : ℝ) (y : Strip s) : ∃ x : Strip s, levelStr s θ x = y := by
  have h1 := rhoOne_lt_rhoTwo s
  have hρ := rho_pos s
  have hρ1 := rho_lt_rhoOne s
  obtain ⟨y, hy1, hy2⟩ := y
  by_cases hr : rhoOne s ≤ |y|
  · exact ⟨⟨y, hy1, hy2⟩, levelStr_of_abs_ge s θ hr⟩
  · have hr' := abs_lt.mp (not_le.mp hr)
    have hiv := intermediate_value_Icc (show -rhoOne s ≤ rhoOne s by linarith) (continuous_levelStr_θ s θ).continuousOn
    rw [levelStr_of_le s θ le_rfl, levelStr_of_ge s θ le_rfl] at hiv
    obtain ⟨x, hx, hxe⟩ := hiv ⟨hr'.1.le, hr'.2.le⟩
    exact ⟨⟨x, by linarith [hx.1], by linarith [hx.2]⟩, hxe⟩

/-! ### The level stretch is a homeomorphism of the page -/

theorem stripStr_injective {θ : ℝ} (hθ : θ ∈ levelRange) : Function.Injective (stripStr s θ) := by
  intro x y h
  exact Subtype.ext ((levelStr_strictMono s hθ).injective (congrArg Subtype.val h))

theorem pageStr_injective {θ : ℝ} (hθ : θ ∈ levelRange) : Function.Injective (pageStr s θ) := by
  intro p p' h
  by_cases hr : p ∈ range (pageChart s)
  · obtain ⟨y, rfl⟩ := hr
    have hr' : p' ∈ range (pageChart s) := (pageStr_mem_range_iff s θ p').1 (h ▸ ⟨_, (pageStr_chart s θ y).symm⟩)
    obtain ⟨y', rfl⟩ := hr'
    rw [pageStr_chart, pageStr_chart] at h
    have he := Prod.ext_iff.1 (pageChart_injective s h)
    rw [show y = y' from Prod.ext he.1 (stripStr_injective s hθ he.2)]
  · have hr' : p' ∉ range (pageChart s) := by
      intro hm
      have := (pageStr_mem_range_iff s θ p').2 hm
      rw [← h, pageStr_of_not_mem s θ hr] at this
      exact hr this
    rw [pageStr_of_not_mem s θ hr, pageStr_of_not_mem s θ hr'] at h
    exact h

theorem pageStr_surjective (θ : ℝ) : Function.Surjective (pageStr s θ) := by
  intro p
  by_cases hr : p ∈ range (pageChart s)
  · obtain ⟨⟨ℓ, y⟩, rfl⟩ := hr
    obtain ⟨x, hx⟩ := levelStr_surjOn s θ y
    exact ⟨pageChart s (ℓ, x), by rw [pageStr_chart]; congr 2; exact Subtype.ext hx⟩
  · exact ⟨p, pageStr_of_not_mem s θ hr⟩

/-- **The level-`θ` page stretch is a homeomorphism of the page.** -/
def pageStrHomeo {θ : ℝ} (hθ : θ ∈ levelRange) : Page s ≃ₜ Page s :=
  ((continuous_pageStr s).comp (continuous_const.prodMk continuous_id)).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (pageStr s θ) ⟨pageStr_injective s hθ, pageStr_surjective s θ⟩)

theorem pageStrHomeo_apply {θ : ℝ} (hθ : θ ∈ levelRange) (p : Page s) : pageStrHomeo s hθ p = pageStr s θ p := rfl

/-! ### Isotopies -/

/-- **An isotopy** of a space: a jointly continuous family of homeomorphisms over `[0, 1]`, with jointly continuous
inverses. -/
structure Iso (X : Type*) [TopologicalSpace X] where
  H : unitInterval → X ≃ₜ X
  cont : Continuous (fun q : unitInterval × X => H q.1 q.2)
  cont_symm : Continuous (fun q : unitInterval × X => (H q.1).symm q.2)

namespace Iso

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Conjugation of an isotopy by a homeomorphism `e : X ≃ₜ Y`. -/
def conj (A : Iso X) (e : X ≃ₜ Y) : Iso Y where
  H t := (e.symm.trans (A.H t)).trans e
  cont := e.continuous.comp (A.cont.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  cont_symm := e.continuous.comp (A.cont_symm.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))

theorem conj_apply (A : Iso X) (e : X ≃ₜ Y) (t : unitInterval) (y : Y) : (A.conj e).H t y = e (A.H t (e.symm y)) := rfl

/-- Composition at every time: first `A`, then the fixed homeomorphism `f`. -/
def compRight (A : Iso X) (f : X ≃ₜ X) : Iso X where
  H t := (A.H t).trans f
  cont := f.continuous.comp A.cont
  cont_symm := A.cont_symm.comp (continuous_fst.prodMk (f.symm.continuous.comp continuous_snd))

/-- Composition at every time: first the fixed homeomorphism `f`, then `A`. -/
def compLeft (f : X ≃ₜ X) (A : Iso X) : Iso X where
  H t := f.trans (A.H t)
  cont := A.cont.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))
  cont_symm := f.symm.continuous.comp A.cont_symm

end Iso

/-! ### The stretch isotopy -/

/-- The level of the stretch isotopy at time `t`: from `θF` (`t = 0`) to `θC` (`t = 1`). -/
def strLev (t : unitInterval) : ℝ := thF + (t : ℝ) * (thC - thF)

theorem strLev_eq (t : unitInterval) : strLev t = 2 * Real.pi - 1 / 4 - (t : ℝ) * (2 * Real.pi - 1 / 2) := by
  unfold strLev; rw [thF_eq, thC_eq]; ring

theorem strLev_mem (t : unitInterval) : strLev t ∈ levelRange := by
  have h0 := t.2.1; have h1 := t.2.2; have hπ := Real.two_le_pi
  rw [strLev_eq]
  constructor <;> nlinarith

theorem strLev_zero : strLev 0 = thF := by unfold strLev; simp
theorem strLev_one : strLev 1 = thC := by unfold strLev; simp

theorem continuous_strLev : Continuous strLev := by unfold strLev; fun_prop

/-- The joint stretch on the level path. -/
def jointStr (q : unitInterval × Page s) : unitInterval × Page s := (q.1, pageStr s (strLev q.1) q.2)

theorem continuous_jointStr : Continuous (jointStr s) := by
  have hs : Continuous (fun q : unitInterval × Page s => strLev q.1) := continuous_strLev.comp continuous_fst
  have hp : Continuous (fun q : unitInterval × Page s => q.2) := continuous_snd
  have hg : Continuous (fun q : unitInterval × Page s => ((strLev q.1, q.2) : ℝ × Page s)) := hs.prodMk hp
  have h2 := (continuous_pageStr s).comp hg
  have h1 : Continuous (fun q : unitInterval × Page s => q.1) := continuous_fst
  have h3 := h1.prodMk h2
  exact h3

theorem jointStr_bijective : Function.Bijective (jointStr s) := by
  constructor
  · rintro ⟨t, p⟩ ⟨t', p'⟩ h
    have h1 : t = t' := congrArg Prod.fst h
    subst h1
    have h2 : pageStr s (strLev t) p = pageStr s (strLev t) p' := congrArg Prod.snd h
    rw [pageStr_injective s (strLev_mem t) h2]
  · rintro ⟨t, p⟩
    obtain ⟨p', hp'⟩ := pageStr_surjective s (strLev t) p
    exact ⟨(t, p'), by rw [jointStr, hp']⟩

/-- The joint stretch is a homeomorphism of `[0, 1] × Page`. -/
def jointStrHomeo : unitInterval × Page s ≃ₜ unitInterval × Page s :=
  (continuous_jointStr s).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (jointStr_bijective s))

theorem jointStrHomeo_symm_fst (q : unitInterval × Page s) : ((jointStrHomeo s).symm q).1 = q.1 := by
  have h := (jointStrHomeo s).apply_symm_apply q
  have h1 : ((jointStrHomeo s) ((jointStrHomeo s).symm q)).1 = ((jointStrHomeo s).symm q).1 := rfl
  rw [← h1, h]

theorem jointStrHomeo_symm_snd (t : unitInterval) (p : Page s) :
    ((jointStrHomeo s).symm (t, p)).2 = (pageStrHomeo s (strLev_mem t)).symm p := by
  rw [Homeomorph.eq_symm_apply]
  have h := (jointStrHomeo s).apply_symm_apply (t, p)
  have h2 : ((jointStrHomeo s) ((jointStrHomeo s).symm (t, p))).2 =
      pageStr s (strLev ((jointStrHomeo s).symm (t, p)).1) ((jointStrHomeo s).symm (t, p)).2 := rfl
  rw [jointStrHomeo_symm_fst] at h2
  rw [pageStrHomeo_apply, ← h2, h]

/-- **The stretch isotopy** `P_t = pageStr (strLev t) ∘ pageStr θF⁻¹`: the identity at `t = 0`, and
`pageStr θC ∘ pageStr θF⁻¹` at `t = 1`. -/
def strIso : Iso (Page s) where
  H t := (pageStrHomeo s thF_mem).symm.trans (pageStrHomeo s (strLev_mem t))
  cont := by
    have hs : Continuous (fun q : unitInterval × Page s => strLev q.1) := continuous_strLev.comp continuous_fst
    have hp : Continuous (fun q : unitInterval × Page s => (pageStrHomeo s thF_mem).symm q.2) :=
      (pageStrHomeo s thF_mem).symm.continuous.comp continuous_snd
    have hg : Continuous (fun q : unitInterval × Page s =>
        ((strLev q.1, (pageStrHomeo s thF_mem).symm q.2) : ℝ × Page s)) := hs.prodMk hp
    have h := (continuous_pageStr s).comp hg
    exact h
  cont_symm := by
    have h : (fun q : unitInterval × Page s => ((pageStrHomeo s thF_mem).symm.trans (pageStrHomeo s (strLev_mem q.1))).symm q.2) =
        fun q => pageStr s thF ((jointStrHomeo s).symm q).2 := by
      funext q
      rw [Homeomorph.symm_trans_apply, Homeomorph.symm_symm, pageStrHomeo_apply, ← jointStrHomeo_symm_snd]
    rw [h]
    have h1 : Continuous (fun p : Page s => pageStr s thF p) := by
      have hc : Continuous (fun p : Page s => ((thF, p) : ℝ × Page s)) := continuous_const.prodMk continuous_id
      have h0 := (continuous_pageStr s).comp hc
      exact h0
    have h2 := h1.comp (continuous_snd.comp (jointStrHomeo s).symm.continuous)
    exact h2

theorem strIso_zero (p : Page s) : (strIso s).H 0 p = p := by
  show pageStrHomeo s (strLev_mem 0) ((pageStrHomeo s thF_mem).symm p) = p
  rw [pageStrHomeo_apply]
  have := (pageStrHomeo s thF_mem).apply_symm_apply p
  rw [pageStrHomeo_apply] at this
  rw [strLev_zero]; exact this

theorem strIso_one (p : Page s) :
    (strIso s).H 1 p = pageStr s thC ((pageStrHomeo s thF_mem).symm p) := by
  show pageStr s (strLev 1) _ = _
  rw [strLev_one]; rfl

/-- The stretch isotopy is the identity off the support of the chart formulas. -/
theorem strIso_of_not_mem_support (t : unitInterval) {p : Page s} (hp : p ∉ pageChart s '' supportSet s) :
    (strIso s).H t p = p := by
  have h1 : (pageStrHomeo s thF_mem).symm p = p := by
    rw [Homeomorph.symm_apply_eq, pageStrHomeo_apply, pageStr_of_not_mem_support s thF hp]
  show pageStr s (strLev t) ((pageStrHomeo s thF_mem).symm p) = p
  rw [h1, pageStr_of_not_mem_support s _ hp]

end Poincare4D.ActualBoundaryPsi
