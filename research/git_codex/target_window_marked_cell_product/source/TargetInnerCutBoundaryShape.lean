import TargetInnerCutCeilingImage
import UnitSquareFourEdges

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.BingShrinking.Whitehead

/-- On this literal component, the inner B rim is exactly its inner radius level. -/
theorem bRim_inner_iff {z : ℝ × ℂ} (hx : z.2.re=0) (hb : archBRadius z ≤ innerRadius) :
    bRim z ↔ archBRadius z=innerRadius := by
  unfold bRim
  rw [hx]
  norm_num only [zero_pow, add_zero]
  dsimp [innerRadius] at *
  norm_num [grooveRadius] at *
  constructor <;> intro h <;> nlinarith

theorem innerCut_bRim_push_iff (s : Bool) (z : realInnerCut s) :
    bRim (aPush z) ↔ bRim z.val := by
  have hp := (innerCutFlattening s z).property
  have hy : 0 ≤ z.val.2.im := by simpa [quadrant, sgn] using z.property.1.2.2
  constructor
  · intro h
    have he : aPush (aPush z)=aPush z :=
      aPush_fixed_bRim (by rw [aPush_re,z.property.2.1]) hp.2.2.1 h
    have hz : z.val=aPush z := aPushHomeomorph.injective he.symm
    rw [hz]
    exact h
  · intro h
    rw [aPush_fixed_bRim (by rw [z.property.2.1]) hy h]
    exact h

theorem innerPoint_roof_iff (p : unitInterval × unitInterval) :
    (innerPoint p).1=innerRoof ↔ p.2=1 := by
  have hd := innerRoof_sub_lower_pos (innerRadius*p.1.val)
  constructor
  · intro h
    apply Subtype.ext
    have he : p.2.val*(innerRoof-innerLower (innerRadius*p.1.val))=
        1*(innerRoof-innerLower (innerRadius*p.1.val)) := by
      rw [innerPoint_fst] at h
      linarith
    exact mul_right_cancel₀ (ne_of_gt hd) he
  · intro h
    rw [innerPoint_fst,h]
    simp

/-- The B rim is precisely the two graph-boundary sides of the true rectangle. -/
theorem innerPoint_radius_iff (p : unitInterval × unitInterval) :
    archBRadius (innerPoint p)=innerRadius ↔ p.1=1 ∨ p.2=0 := by
  let y := innerRadius*p.1.val
  let D := Real.sqrt (innerRadius^2-y^2)
  let M := max (128*((2*Real.pi+θB)-(innerPoint p).1)) 0
  have hy0 : 0 ≤ y := mul_nonneg innerRadius_pos.le p.1.property.1
  have hy1 : y ≤ innerRadius := by
    dsimp [y]
    have h := mul_le_mul_of_nonneg_left p.1.property.2 innerRadius_pos.le
    simpa using h
  have hd0 : 0 ≤ D := Real.sqrt_nonneg _
  have hd2 : D^2=innerRadius^2-y^2 := Real.sq_sqrt (by nlinarith [innerRadius_pos])
  have hm0 : 0 ≤ M := le_max_right _ _
  have hb0 : 0 ≤ archBRadius (innerPoint p) := Real.sqrt_nonneg _
  have hb2 : (archBRadius (innerPoint p))^2=y^2+M^2 := by
    unfold archBRadius
    rw [innerPoint_im]
    exact Real.sq_sqrt (add_nonneg (sq_nonneg y) (sq_nonneg M))
  have hb1 : archBRadius (innerPoint p) ≤ innerRadius := (innerPoint_mem p).2.2.2
  constructor
  · intro hb
    by_cases hu : p.1=1
    · exact Or.inl hu
    · right
      have hu1 : p.1.val < 1 := lt_of_le_of_ne p.1.property.2 (by intro h; exact hu (Subtype.ext h))
      have hylt : y < innerRadius := by dsimp [y]; nlinarith [innerRadius_pos]
      have hdpos : 0 < D := by nlinarith [innerRadius_pos]
      have hmd : M=D := by rw [hb] at hb2; nlinarith
      have ht : 128*((2*Real.pi+θB)-(innerPoint p).1)=D := by
        have hmpos : 0 < M := by rw [hmd]; exact hdpos
        have he : M=128*((2*Real.pi+θB)-(innerPoint p).1) := by
          dsimp [M] at hmpos ⊢
          exact max_eq_left (((lt_max_iff.mp hmpos).resolve_right (lt_irrefl 0)).le)
        exact he.symm.trans hmd
      have hθ : (innerPoint p).1=innerLower y := by dsimp [innerLower,D,y] at ht ⊢; linarith
      apply Subtype.ext
      have he : p.2.val*(innerRoof-innerLower y)=0*(innerRoof-innerLower y) := by
        change innerLower y+p.2.val*(innerRoof-innerLower y)=innerLower y at hθ
        linarith
      exact mul_right_cancel₀ (ne_of_gt (innerRoof_sub_lower_pos y)) he
  · rintro (hu | hv)
    · have hy : y=innerRadius := by dsimp [y]; rw [hu]; simp
      rw [hy] at hb2
      nlinarith [sq_nonneg M,innerRadius_pos]
    · have ht : (innerPoint p).1=innerLower y := by rw [innerPoint_fst,hv]; simp [y]
      have hm : M=D := by
        change max (128*((2*Real.pi+θB)-(innerPoint p).1)) 0=D
        rw [ht]
        have he : 128*((2*Real.pi+θB)-innerLower y)=D := by dsimp [innerLower,D]; ring
        rw [he,max_eq_left hd0]
      rw [hm] at hb2
      nlinarith [innerRadius_pos]

theorem realInnerCutRectangle_ceiling_iff (s : Bool) (p : unitInterval × unitInterval) :
    realInnerCutRectangle s p ∈ innerCeilingBoundary s ↔ p.1=1 ∨ p.2=0 ∨ p.2=1 := by
  let z := realInnerCutRectangle s p
  have hp : aPush z.val=innerPoint p := by
    change aPush (aPull (innerPoint p))=innerPoint p
    exact aPush_aPull _
  have hf : z.val.1=(innerPoint p).1 := rfl
  change (z.val.1=innerRoof ∨ bRim z.val) ↔ _
  rw [hf, ← innerCut_bRim_push_iff s z, hp,
    bRim_inner_iff (by simp [innerPoint]) (innerPoint_mem p).2.2.2,
    innerPoint_roof_iff, innerPoint_radius_iff]
  tauto

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
