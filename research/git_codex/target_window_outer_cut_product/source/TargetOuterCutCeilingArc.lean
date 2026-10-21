import TargetOuterCutFloorArc

/-! Original positive-real floor branch and the actual prescribed ceiling arc. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Poincare4D.ActualPuncturedTorusQuadrant
open Poincare4D.BingShrinking.Whitehead

theorem floor_inverse_of_page_lift (s : Bool) {q : ℂ} (hq : q ∈ pageQ)
    (w : quarterLift) (he : quadLift q = (w : ℂ)) :
    ((floorSurfHomeo (xor s true)).symm (quarterMap w) : ℝ × ℂ) = (thF',q) := by
  have hqf : q ∈ floorQ false false := pageQ_eq_floorQ ▸ hq
  have hx : (thF',q) ∈ pagePart := ⟨rfl,hqf.1⟩
  have hf : floorSurfHomeo (xor s true) ⟨(thF',q),Or.inl hx⟩ = quarterMap w := by
    apply Subtype.ext
    rw [floorSurfHomeo_apply,surfChart_page hx,floorChart_eq hqf,refl_ff,refl_ff,he]
    rfl
  rw [← hf,(floorSurfHomeo (xor s true)).symm_apply_apply]

theorem floor_inverse_of_band_lift (s : Bool) {p : ℝ × ℂ} (hp : p ∈ Bpar)
    (w : quarterLift) (he : bandChart (xor s true) p = π (w : ℂ)) :
    ((floorSurfHomeo (xor s true)).symm (quarterMap w) : ℝ × ℂ) = bandPt (xor s true) p := by
  have hf : floorSurfHomeo (xor s true) ⟨bandPt (xor s true) p,Or.inr ⟨p,hp,rfl⟩⟩ = quarterMap w := by
    apply Subtype.ext
    rw [floorSurfHomeo_apply,surfChart_band (xor s true) hp]
    exact he
  rw [← hf,(floorSurfHomeo (xor s true)).symm_apply_apply]

theorem band_left_arch_radius (c : Bool) {σ : ℝ} {ζ : ℂ}
    (h1 : sI ≤ σ) (h2 : σ ≤ cA) (hn : ‖ζ‖ ≤ 2) :
    archARadius (bandPt c (σ,ζ)) = 1+ζ.re/64 := by
  have hζ := (abs_le.mp (Complex.abs_re_le_norm ζ)).1
  have hζ2 : -2 ≤ ζ.re := by linarith
  rcases lt_or_ge σ sW1 with hi | hh
  · have he := bandPt_arcI c h1 hi ζ
    have hθ : ΘI σ ≤ 2*Real.pi+θA := by
      rw [← Poincare4D.BingShrinking.Whitehead.ΘI_sW1]
      unfold ΘI
      linarith
    have hm : max (128*((bandPt c (σ,ζ)).1-(2*Real.pi+θA))) 0 = 0 := by
      apply max_eq_right
      rw [he]
      dsimp
      linarith
    have hr : (bandPt c (σ,ζ)).2.re = 1+ζ.re/64 := by
      rw [bandPt_snd_arcI c ζ h1 hi]
      cases c <;> simp [bconj] <;> ring
    have hr0 : 0 ≤ (bandPt c (σ,ζ)).2.re := by rw [hr]; linarith
    simp only [archARadius,hm,zero_pow (by norm_num : 2 ≠ 0),add_zero,Real.sqrt_sq hr0]
    exact hr
  · have hσ2 : σ ≤ sW2 := h2.trans cA_lt_sW2.le
    rw [bandPt_hook c hh hσ2]
    have hθ : 0 ≤ 128*((hookAPoint c σ ζ).1-(2*Real.pi+θA)) := by
      rw [hookAPoint_height]
      exact mul_nonneg (by unfold wtr; linarith : 0 ≤ 4*(1/4+wtr*ζ.re)) (cos_φA_nonneg hh hσ2)
    have hr : archARadius (hookAPoint c σ ζ) = hookARadius (hookAPoint c σ ζ) := by
      simp only [archARadius,hookARadius,max_eq_left hθ]
    rw [hr,hookAPoint_radius_closed c σ hn]

theorem floor_inverse_bottom_edge (s : Bool) (w : quarterLift) (hw : (w : ℂ).im = 0) :
    ((floorSurfHomeo (xor s true)).symm (quarterMap w) : ℝ × ℂ).2.im = 0 ∧
    1+grooveRadius ≤ archARadius
      ((floorSurfHomeo (xor s true)).symm (quarterMap w) : ℝ × ℂ) := by
  rcases quarterLift_subset_union w.property with hp | hb
  · obtain ⟨q,hq,he⟩ := surjOn_quadLift hp
    obtain ⟨hqi,hqlo,_⟩ := a1_of_quadLift hq (by rw [he]; exact hw)
    rw [floor_inverse_of_page_lift s hq w he]
    refine ⟨hqi,?_⟩
    have hm : max (128*(thF'-(2*Real.pi+θA))) 0 = 0 := by
      apply max_eq_right
      unfold thF' θA
      linarith
    have hr : archARadius (thF',q) = q.re := by
      simp only [archARadius,hm,zero_pow (by norm_num : 2 ≠ 0),add_zero,
        Real.sqrt_sq (by linarith : 0 ≤ q.re)]
    rw [hr]
    norm_num [grooveRadius] at *
    exact hqlo
  · let σ := bandXinv (w : ℂ).re
    have hσ1 : sI ≤ σ := by dsimp [σ,bandXinv]; nlinarith [hb.1,sI_lt_sIII]
    have hσ2 : σ ≤ cA := by
      apply bandX_le_half_iff.mp
      dsimp [σ]
      rw [bandX_bandXinv]
      exact hb.2.1
    have hp : (σ,(2:ℂ)) ∈ Bpar := ⟨hσ1,hσ2.trans cA_mem_Icc.2,by norm_num⟩
    have hchart : bandChart (xor s true) (σ,(2:ℂ)) = π (w : ℂ) := by
      rw [bandChart_eq_π]
      have hc : bconj (xor s true) (2:ℂ) = 2 := by cases s <;> apply Complex.ext <;> norm_num [bconj]
      rw [hc]
      have ha : Complex.arg (2:ℂ) = 0 := by norm_num
      rw [ha]
      apply congrArg π
      apply Complex.ext
      · simpa [σ] using bandX_bandXinv (w : ℂ).re
      · simp [hw]
    rw [floor_inverse_of_band_lift s hp w hchart]
    refine ⟨?_,?_⟩
    · rw [bandPt_snd_im (xor s true) hp]
      cases s <;> norm_num [bconj]
    · rw [band_left_arch_radius (xor s true) hσ1 hσ2 (by norm_num : ‖(2:ℂ)‖ ≤ 2)]
      norm_num [grooveRadius]

theorem positive_real_outer_floor_has_bottom_lift (c : Bool) {x : ℝ × ℂ}
    (hx : x ∈ floorSurf c) (hq : x ∈ quadrant false false) (hqi : x.2.im=0)
    (hR : 1+grooveRadius ≤ archARadius x) :
    ∃ w ∈ quarterLift, w.im=0 ∧ surfChart c x=π w := by
  rcases hx with hp | hb
  · have hqp : x.2 ∈ pageQ := pageQ_eq_floorQ.symm ▸ (show x.2 ∈ floorQ false false from ⟨hp.2,hq⟩)
    have hq0 : 0 ≤ x.2.re := hqp.1
    have hθ : max (128*(x.1-(2*Real.pi+θA))) 0 = 0 := by
      apply max_eq_right
      rw [hp.1]
      unfold thF' θA
      linarith
    have hr : archARadius x=x.2.re := by
      simp only [archARadius,hθ,zero_pow (by norm_num : 2 ≠ 0),add_zero,Real.sqrt_sq hq0]
    have hqa : 33/32 ≤ x.2.re := by rw [hr] at hR; norm_num [grooveRadius] at hR; exact hR
    have hqb : x.2.re ≤ 8 := (Complex.re_le_norm _).trans hp.2.1
    have he : x.2 = (x.2.re : ℂ) := by apply Complex.ext <;> simp [hqi]
    have hwi : (quadLift x.2).im=0 := by rw [he]; exact (quadLift_a1 hqa hqb).2
    refine ⟨quadLift x.2,liftQ_subset_quarterLift (mapsTo_quadLift hqp),hwi,?_⟩
    rw [surfChart_page hp c,floorChart_eq (show x.2 ∈ floorQ false false from ⟨hp.2,hq⟩),refl_ff,refl_ff]
  · obtain ⟨⟨σ,ζ⟩,hp,rfl⟩ := hb
    have hσ := ((bandPt_quadrant_iff c hp).mp hq).1
    rw [band_left_arch_radius c hp.1 hσ hp.2.2.le] at hR
    have hζ := Complex.re_le_norm ζ
    rw [hp.2.2] at hζ
    have hζr : ζ.re=2 := by norm_num [grooveRadius] at hR; linarith
    have hζi : ζ.im=0 := by
      have hn := nsq ζ
      rw [hp.2.2,hζr] at hn
      nlinarith [sq_nonneg ζ.im]
    have hζe : ζ=(2:ℂ) := Complex.ext (by simpa using hζr) (by simpa using hζi)
    let w : ℂ := ((bandX σ : ℝ) : ℂ)
    have hw : w ∈ bandHalf := by
      refine ⟨?_,?_,?_,?_⟩
      · exact (bandX_mem_Icc hp.1 hp.2.1).1
      · exact bandX_le_half_iff.mpr hσ
      · simp [w]
      · simp [w]
    refine ⟨w,bandHalf_subset_quarterLift hw,by simp [w],?_⟩
    rw [surfChart_band c hp,bandChart_eq_π,hζe]
    have hc : bconj c (2:ℂ)=2 := by cases c <;> apply Complex.ext <;> norm_num [bconj]
    rw [hc]
    have ha : Complex.arg (2:ℂ)=0 := by norm_num
    rw [ha]
    simp [w]

/-- The original prescribed ceiling, restricted to the original left edge,
lands in the literal outer component of the real cut. -/
def leftCeilingArc (s : Bool) : C(leftLiftEdge,realOuterCut s) where
  toFun w := ⟨⟨windowR s ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w.val)) : ℝ × ℂ),
    quarter_ceiling_mem_same_cell s w.val⟩,by
      change (windowR s ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w.val)) : ℝ × ℂ)).2.re = 0
      rw [quarter_ceiling_eq_mirror_floor]
      simp only [mirror_re]
      exact (floor_inverse_bottom_edge s (quarterSwapHomeomorph w.val) (by
        change (swapLift (w.val : ℂ)).im=0
        rw [swapLift_im,w.property]
        simp)).1,
    by
      change 1+grooveRadius ≤ archBRadius (windowR s ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w.val)) : ℝ × ℂ))
      rw [quarter_ceiling_eq_mirror_floor,archBRadius_mirror]
      exact (floor_inverse_bottom_edge s (quarterSwapHomeomorph w.val) (by
        change (swapLift (w.val : ℂ)).im=0
        rw [swapLift_im,w.property]
        simp)).2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have he : (fun w : leftLiftEdge => windowR s
        ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w.val)) : ℝ × ℂ)) =
        fun w : leftLiftEdge => mirror
          ((floorSurfHomeo (xor s true)).symm (quarterMap (quarterSwapHomeomorph w.val)) : ℝ × ℂ) :=
      funext (fun w => quarter_ceiling_eq_mirror_floor s w.val)
    rw [he]
    exact continuous_mirror.comp (continuous_subtype_val.comp
      ((floorSurfHomeo (xor s true)).symm.continuous.comp
        (quarterMap.continuous.comp (quarterSwapHomeomorph.continuous.comp continuous_subtype_val))))


end Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
