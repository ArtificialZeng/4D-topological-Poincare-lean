import TargetInnerFloorHeight
import TargetOuterCutCeilingArc

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
open Poincare4D.ActualPuncturedTorusQuadrant
open Poincare4D.BingShrinking.Whitehead

theorem pi_real_half : -Real.pi/(2*Real.pi)=-(1/2 : ℝ) := by
  field_simp

/-- The other original real trace, with the actual negative half-period lift. -/
theorem floor_inverse_minus_half_edge (s : Bool) (w : quarterLift) (hw : (w : ℂ).im=-(1/2)) :
    ((floorSurfHomeo (xor s true)).symm (quarterMap w) : ℝ × ℂ).2.im=0 ∧
    archARadius ((floorSurfHomeo (xor s true)).symm (quarterMap w) : ℝ × ℂ) ≤ 1-grooveRadius := by
  rcases quarterLift_subset_union w.property with hp | hb
  · obtain ⟨q,hq,he⟩ := surjOn_quadLift hp
    obtain ⟨hqi,hqlo,hqhi⟩ := c1_of_quadLift hq (by rw [he]; exact hw)
    rw [floor_inverse_of_page_lift s hq w he]
    refine ⟨hqi,?_⟩
    have hm : max (128*(thF'-(2*Real.pi+θA))) 0=0 := by
      apply max_eq_right
      unfold thF' θA
      linarith
    have hr : archARadius (thF',q)=q.re := by
      simp only [archARadius,hm,zero_pow (by norm_num : 2≠0),add_zero,Real.sqrt_sq hqlo]
    rw [hr]
    norm_num [grooveRadius] at *
    exact hqhi
  · let σ := bandXinv (w : ℂ).re
    have hσ1 : sI ≤ σ := by dsimp [σ,bandXinv]; nlinarith [hb.1,sI_lt_sIII]
    have hσ2 : σ ≤ cA := by
      apply bandX_le_half_iff.mp
      dsimp [σ]
      rw [bandX_bandXinv]
      exact hb.2.1
    have hp : (σ,(-2:ℂ)) ∈ Bpar := ⟨hσ1,hσ2.trans cA_mem_Icc.2,by norm_num⟩
    have hchart : bandChart (xor s true) (σ,(-2:ℂ))=π (w : ℂ) := by
      rw [bandChart_eq_π]
      have hc : bconj (xor s true) (-2:ℂ)=-2 := by cases s <;> apply Complex.ext <;> norm_num [bconj]
      rw [hc]
      have ha : Complex.arg (-2:ℂ)=Real.pi := by
        simpa using Complex.arg_ofReal_of_neg (by norm_num : (-2:ℝ)<0)
      rw [ha, pi_real_half]
      apply congrArg π
      apply Complex.ext
      · simpa [σ] using bandX_bandXinv (w : ℂ).re
      · simp only [Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,Complex.I_im,mul_one,zero_add]
        rw [hw]
    rw [floor_inverse_of_band_lift s hp w hchart]
    refine ⟨?_,?_⟩
    · rw [bandPt_snd_im (xor s true) hp]
      cases s <;> norm_num [bconj]
    · rw [band_left_arch_radius (xor s true) hσ1 hσ2 (by norm_num : ‖(-2:ℂ)‖ ≤ 2)]
      norm_num [grooveRadius]

theorem positive_real_inner_floor_has_minus_half_lift (c : Bool) {x : ℝ × ℂ}
    (hx : x ∈ floorSurf c) (hq : x ∈ quadrant false false) (hqi : x.2.im=0)
    (hR : archARadius x ≤ 1-grooveRadius) :
    ∃ w ∈ quarterLift, w.im=-(1/2) ∧ surfChart c x=π w := by
  rcases hx with hp | hb
  · have hqp : x.2 ∈ pageQ := pageQ_eq_floorQ.symm ▸ (show x.2 ∈ floorQ false false from ⟨hp.2,hq⟩)
    have hq0 : 0 ≤ x.2.re := hqp.1
    have hθ : max (128*(x.1-(2*Real.pi+θA))) 0=0 := by
      apply max_eq_right
      rw [hp.1]
      unfold thF' θA
      linarith
    have hr : archARadius x=x.2.re := by
      simp only [archARadius,hθ,zero_pow (by norm_num : 2≠0),add_zero,Real.sqrt_sq hq0]
    have hqa : x.2.re ≤ 31/32 := by rw [hr] at hR; norm_num [grooveRadius] at hR; exact hR
    have he : x.2=(x.2.re : ℂ) := by apply Complex.ext <;> simp [hqi]
    have hwi : (quadLift x.2).im=-(1/2) := by rw [he]; exact (quadLift_c1 hq0 hqa).2
    refine ⟨quadLift x.2,liftQ_subset_quarterLift (mapsTo_quadLift hqp),hwi,?_⟩
    rw [surfChart_page hp c,floorChart_eq (show x.2 ∈ floorQ false false from ⟨hp.2,hq⟩),refl_ff,refl_ff]
  · obtain ⟨⟨σ,ζ⟩,hp,rfl⟩ := hb
    have hσ := ((bandPt_quadrant_iff c hp).mp hq).1
    rw [band_left_arch_radius c hp.1 hσ hp.2.2.le] at hR
    have hζ := (abs_le.mp (Complex.abs_re_le_norm ζ)).1
    rw [hp.2.2] at hζ
    have hζr : ζ.re=-2 := by norm_num [grooveRadius] at hR; linarith
    have hζi : ζ.im=0 := by
      have hn := nsq ζ
      rw [hp.2.2,hζr] at hn
      nlinarith [sq_nonneg ζ.im]
    have hζe : ζ=(-2:ℂ) := Complex.ext (by simpa using hζr) (by simpa using hζi)
    let w : ℂ := ((bandX σ : ℝ) : ℂ)+((-(1/2):ℝ):ℂ)*I
    have hw : w ∈ bandHalf := by
      refine ⟨?_,?_,?_,?_⟩
      · simpa [w] using (bandX_mem_Icc hp.1 hp.2.1).1
      · simpa [w] using bandX_le_half_iff.mpr hσ
      · simp [w]
      · norm_num [w]
    refine ⟨w,bandHalf_subset_quarterLift hw,by simp [w],?_⟩
    rw [surfChart_band c hp,bandChart_eq_π,hζe]
    have hc : bconj c (-2:ℂ)=-2 := by cases c <;> apply Complex.ext <;> norm_num [bconj]
    rw [hc]
    have ha : Complex.arg (-2:ℂ)=Real.pi := by
      simpa using Complex.arg_ofReal_of_neg (by norm_num : (-2:ℝ)<0)
    rw [ha, pi_real_half]

/-- The original prescribed ceiling restricted to the original inner edge. -/
def innerCeilingArc (s : Bool) : C(innerLiftEdge,realInnerCut s) where
  toFun w := ⟨windowR s ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w.val)) : ℝ × ℂ),
    quarter_ceiling_mem_same_cell s w.val,by
      rw [quarter_ceiling_eq_mirror_floor]
      simp only [mirror_re]
      exact (floor_inverse_minus_half_edge s (quarterSwapHomeomorph w.val) (by
        change (swapLift (w.val : ℂ)).im=-(1/2)
        rw [swapLift_im,w.property])).1,by
      rw [quarter_ceiling_eq_mirror_floor,archBRadius_mirror]
      exact (floor_inverse_minus_half_edge s (quarterSwapHomeomorph w.val) (by
        change (swapLift (w.val : ℂ)).im=-(1/2)
        rw [swapLift_im,w.property])).2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have he : (fun w : innerLiftEdge => windowR s
        ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w.val)) : ℝ × ℂ))=
        fun w : innerLiftEdge => mirror
          ((floorSurfHomeo (xor s true)).symm (quarterMap (quarterSwapHomeomorph w.val)) : ℝ × ℂ) :=
      funext (fun w => quarter_ceiling_eq_mirror_floor s w.val)
    rw [he]
    exact continuous_mirror.comp (continuous_subtype_val.comp
      ((floorSurfHomeo (xor s true)).symm.continuous.comp
        (quarterMap.continuous.comp (quarterSwapHomeomorph.continuous.comp continuous_subtype_val))))

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
