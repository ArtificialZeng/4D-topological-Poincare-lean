import I3CContourCompact
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

noncomputable section
set_option autoImplicit false
open Set Function Metric Filter Topology TopologicalSpace
open scoped ContDiff

namespace Poincare4D.H1.Handle.I3C

private def levelPair (g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (z.1,g z)

private theorem levelPair_local_change {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hg : ContDiffAt ℝ ∞ g p) (hTangent : fderiv ℝ g p (0,1) ≠ 0) :
    ∃ H : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), p ∈ H.source ∧
      (H : ℝ × ℝ → ℝ × ℝ) = levelPair g := by
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ g p)
  have hInj : Injective L := by
    apply L.toLinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot'] 
    intro z hz
    have hz₁ : z.1 = 0 := congrArg Prod.fst hz
    have hDecomp : z = z.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp [hz₁]
    have hL₂ : fderiv ℝ g p z = 0 := congrArg Prod.snd hz
    rw [hDecomp, map_smul, smul_eq_mul] at hL₂
    have h₂ : z.2 = 0 := (mul_eq_zero.mp hL₂).resolve_right hTangent
    exact Prod.ext hz₁ h₂
  have hSurj : Surjective L := LinearMap.surjective_of_injective hInj
  let e := (LinearEquiv.ofBijective L.toLinearMap ⟨hInj,hSurj⟩).toContinuousLinearEquiv
  have hF : HasStrictFDerivAt (levelPair g) (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt.prodMk
      (hg.hasStrictFDerivAt (by simp))
  exact ⟨hF.toOpenPartialHomeomorph (levelPair g),hF.mem_toOpenPartialHomeomorph_source,rfl⟩

/-- At a regular tangential zero, the level in a half plane has an open
neighborhood basis whose intersections with the level are connected. -/
theorem half_level_connected_patch {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {c : ℝ}
    (hg : ContDiffAt ℝ ∞ g p) (hTangent : fderiv ℝ g p (0,1) ≠ 0)
    (hFirst : p.1 = 0) (hLevel : g p = c) {V : Set (ℝ × ℝ)}
    (hV : IsOpen V) (hpV : p ∈ V) :
    ∃ O : Set (ℝ × ℝ), IsOpen O ∧ p ∈ O ∧ O ⊆ V ∧
      IsPreconnected (O ∩ {z | 0 ≤ z.1 ∧ g z = c}) := by
  obtain ⟨H,hpH,hH⟩ := levelPair_local_change hg hTangent
  let W := V ∩ H.source
  have hW : IsOpen W := hV.inter H.open_source
  have hpW : p ∈ W := ⟨hpV,hpH⟩
  have hImg := H.isOpen_image_of_subset_source hW inter_subset_right
  have hCenter : H p = (0,c) := by rw [show H p = levelPair g p from congrFun hH p]; simp [levelPair,hFirst,hLevel]
  obtain ⟨ε,hε,hεW⟩ := Metric.isOpen_iff.mp hImg (H p) (mem_image_of_mem H hpW)
  let box : Set (ℝ × ℝ) := Ioo (-ε) ε ×ˢ Ioo (c-ε) (c+ε)
  have hBox : box ⊆ H '' W := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    apply hεW
    rw [hCenter,mem_ball,Prod.dist_eq,max_lt_iff]
    change |x - 0| < ε ∧ |y - c| < ε
    exact ⟨abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩,
      abs_lt.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩⟩
  have hBoxT : box ⊆ H.target := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hBox hz
    exact H.map_source hw.2
  let O := H.symm '' box
  have hO : IsOpen O := H.symm.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) hBoxT
  have hOV : O ⊆ V := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,rfl⟩ := hBox hz
    rw [H.left_inv hw.2]
    exact hw.1
  have hpO : p ∈ O := by
    refine ⟨H p,?_,H.left_inv hpH⟩
    rw [hCenter]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  let seg : Set (ℝ × ℝ) := Ico 0 ε ×ˢ {c}
  have hSegBox : seg ⊆ box := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have he : y = c := hy
    subst y
    exact ⟨⟨by linarith [hx.1],hx.2⟩,⟨by linarith,by linarith⟩⟩
  have hE : O ∩ {z | 0 ≤ z.1 ∧ g z = c} = H.symm '' seg := by
    ext w
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,hw⟩
      have hEq : levelPair g (H.symm z) = z :=
        (congrFun hH (H.symm z)).symm.trans (H.right_inv (hBoxT hz))
      exact ⟨z,⟨⟨(congrArg Prod.fst hEq) ▸ hw.1,hz.1.2⟩,(congrArg Prod.snd hEq).symm.trans hw.2⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      have hb := hSegBox hz
      have hEq : levelPair g (H.symm z) = z :=
        (congrFun hH (H.symm z)).symm.trans (H.right_inv (hBoxT hb))
      exact ⟨⟨z,hb,rfl⟩,⟨(congrArg Prod.fst hEq).symm ▸ hz.1.1,
        (congrArg Prod.snd hEq).trans hz.2⟩⟩
  refine ⟨O,hO,hpO,hOV,?_⟩
  rw [hE]
  exact (isPreconnected_Ico.prod isPreconnected_singleton).image _ (H.symm.continuousOn.mono (hSegBox.trans hBoxT))

end Poincare4D.H1.Handle.I3C
