import TargetCentralAxisEdges

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.BingShrinking.Whitehead

theorem not_bRim_at_floor {z : ℝ × ℂ} (hθ : z.1 = thF') : ¬ bRim z := by
  intro hb
  have hm : max (128*((2*Real.pi+θB)-z.1)) 0 = 17 := by
    rw [hθ]
    norm_num [thF',θB]
  have hs : archBRadius z^2 = z.2.im^2+17^2 := by
    unfold archBRadius
    rw [hm]
    exact Real.sq_sqrt (by positivity)
  have hR : 2 ≤ archBRadius z := by
    nlinarith [Real.sqrt_nonneg (z.2.im^2+(17:ℝ)^2),sq_nonneg z.2.im,
      show 0 ≤ archBRadius z from Real.sqrt_nonneg _]
  norm_num [bRim,grooveRadius] at hb
  nlinarith [sq_nonneg z.2.re]

theorem not_aRim_at_ceiling {z : ℝ × ℂ} (hθ : z.1 = 2*Real.pi+1/4) : ¬ aRim z := by
  intro ha
  have hm : max (128*(z.1-(2*Real.pi+θA))) 0 = 17 := by
    rw [hθ]
    norm_num [θA]
  have hs : archARadius z^2 = z.2.re^2+17^2 := by
    unfold archARadius
    rw [hm]
    exact Real.sq_sqrt (by positivity)
  have hR : 2 ≤ archARadius z := by
    nlinarith [sq_nonneg z.2.re,show 0 ≤ archARadius z from Real.sqrt_nonneg _]
  norm_num [aRim,grooveRadius] at ha
  nlinarith [sq_nonneg z.2.im]

theorem aRim_not_bRim {z : ℝ × ℂ} (hq : z ∈ quadrant false false)
    (ha : aRim z) : ¬ bRim z := by
  intro hb
  have hq' : 0 ≤ z.2.re ∧ 0 ≤ z.2.im := by simpa [quadrant,sgn] using hq
  by_cases hθ : z.1 ≤ 2*Real.pi+θA
  · have hm : max (128*(z.1-(2*Real.pi+θA))) 0 = 0 := max_eq_right (by linarith)
    have hR : archARadius z = z.2.re := by simp [archARadius,hm,Real.sqrt_sq hq'.1]
    norm_num [aRim,hR,grooveRadius] at ha
    norm_num [bRim,grooveRadius] at hb
    nlinarith [sq_nonneg z.2.im,sq_nonneg (archBRadius z-1),sq_nonneg (z.2.re-1/4)]
  · have hm : max (128*((2*Real.pi+θB)-z.1)) 0 = 0 := by
      apply max_eq_right
      unfold θA θB at *
      linarith
    have hR : archBRadius z = z.2.im := by simp [archBRadius,hm,Real.sqrt_sq hq'.2]
    norm_num [aRim,grooveRadius] at ha
    norm_num [bRim,hR,grooveRadius] at hb
    nlinarith [sq_nonneg z.2.re,sq_nonneg (archARadius z-1),sq_nonneg (z.2.im-1/4)]

/-- The two original marked end surfaces are disjoint in the literal cell. -/
theorem floor_not_ceiling_in_cell (s : Bool) {z : ℝ × ℂ}
    (hz : z ∈ cell s false false) (hf : z ∈ floorSurf (xor s true)) :
    z ∉ windowR s '' floorSurf (xor s true) := by
  intro hc
  obtain (hfl | hA) := (full_floor_iff s (xor s true) hz.1).mp hf
  · obtain (hcl | hB) := (full_ceiling_iff s hz.1).mp hc
    · unfold thF' at hfl
      linarith
    · exact not_bRim_at_floor hfl hB
  · obtain (hcl | hB) := (full_ceiling_iff s hz.1).mp hc
    · exact not_aRim_at_ceiling hcl hA
    · exact aRim_not_bRim hz.2 hA hB

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
