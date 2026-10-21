import TargetCentralAxisEdges
import TargetMarkedCellCeiling

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.BingShrinking.Whitehead

/-- The second genuine component of the old real cut. -/
def realInnerCut (s : Bool) : Set (ℝ × ℂ) :=
  {z | z ∈ cell s false false ∧ z.2.re=0 ∧ archBRadius z ≤ 1-grooveRadius}

def innerCutAfterA : Set (ℝ × ℂ) :=
  {z | z.1 ∈ windowInterval ∧ z.2.re=0 ∧ 0≤z.2.im ∧ archBRadius z ≤ 1-grooveRadius}

theorem bRadius_eq_im_of_active_real_cut {z : ℝ × ℂ} (hx : z.2.re=0)
    (hy : 0≤z.2.im) (hg : 0<aClearance z) : archBRadius z=z.2.im := by
  have hA := (aClearance_pos_iff z).mp hg
  have hθ : 2*Real.pi+θA < z.1 := by
    by_contra hn
    have hm : max (128*(z.1-(2*Real.pi+θA))) 0=0 := max_eq_right (by linarith)
    have hR : archARadius z=0 := by simp [archARadius, hx, hm]
    rw [hR] at hA
    norm_num [grooveRadius] at hA
  have hm : max (128*((2*Real.pi+θB)-z.1)) 0=0 := by
    apply max_eq_right
    unfold θA at hθ
    unfold θB
    linarith
  simp only [archBRadius, hm, zero_pow (by norm_num : 2≠0), add_zero, Real.sqrt_sq hy]

theorem innerB_aPush_iff {z : ℝ × ℂ} (hx : z.2.re=0) (hy : 0≤z.2.im)
    (ha : aOutside z) :
    archBRadius (aPush z) ≤ 1-grooveRadius ↔ archBRadius z ≤ 1-grooveRadius := by
  by_cases hh : cutoff≤z.2.im
  · rw [aPush_eq_self_of_high hh]
  by_cases hz : aClearance z=0
  · rw [aPush_eq_self_of_zero hz]
  have hg : 0<aClearance z := lt_of_le_of_ne (aClearance_nonneg z) (Ne.symm hz)
  have hp0 := (aPush_nonneg_iff z).mpr ((aOutside_iff_clearance hy).mp ha)
  have hp1 := aPush_le_cut (not_le.mp hh).le
  rw [bRadius_eq_im_of_active_real_cut hx hy hg,
    bRadius_eq_im_of_active_real_cut (by simpa using hx) hp0 (by simpa using hg)]
  apply iff_of_true <;> norm_num [grooveRadius, cutoff] at * <;> linarith

theorem innerCutAfterA_iff (z : ℝ × ℂ) :
    z ∈ innerCutAfterA ↔ z ∈ afterA ∧ z.2.re=0 ∧ archBRadius z≤1-grooveRadius := by
  constructor
  · rintro ⟨hw, hx, hy, hb⟩
    have hs : (archBRadius z)^2 = z.2.im^2+(max (128*((2*Real.pi+θB)-z.1)) 0)^2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hnorm := nsq z.2
    rw [hx] at hnorm
    have hn : ‖z.2‖≤8 := by
      have hR := Real.sqrt_nonneg (z.2.im^2+(max (128*((2*Real.pi+θB)-z.1)) 0)^2)
      change 0≤archBRadius z at hR
      norm_num [grooveRadius] at hb
      nlinarith [sq_nonneg (max (128*((2*Real.pi+θB)-z.1)) 0), norm_nonneg z.2]
    have hB : bOutside z := by
      have hs := (square_outside_unit (archBRadius z)).mpr (Or.inl hb)
      unfold bOutside
      nlinarith [sq_nonneg z.2.re]
    exact ⟨⟨hw, hn, by rw [hx], hy, hB⟩, hx, hb⟩
  · rintro ⟨hz, hx, hb⟩
    exact ⟨hz.1, hx, hz.2.2.2.1, hb⟩

theorem realInnerCut_iff_push (s : Bool) (z : ℝ × ℂ) :
    z ∈ realInnerCut s ↔ aPush z ∈ innerCutAfterA := by
  rw [innerCutAfterA_iff]
  constructor
  · rintro ⟨hc, hx, hb⟩
    have hy : 0≤z.2.im := by simpa [quadrant, sgn] using hc.2.2
    have ha : aOutside z := (targetWindowCoord_iff_two_grooves s z).mp hc.1 |>.2.2.1
    exact ⟨(cell_iff_afterA_push s z).mp hc, by simpa using hx, (innerB_aPush_iff hx hy ha).mpr hb⟩
  · rintro ⟨hp, hx, hb⟩
    have hc := (cell_iff_afterA_push s z).mpr hp
    have hx' : z.2.re=0 := by simpa using hx
    have hy : 0≤z.2.im := by simpa [quadrant, sgn] using hc.2.2
    have ha : aOutside z := (targetWindowCoord_iff_two_grooves s z).mp hc.1 |>.2.2.1
    exact ⟨hc, hx', (innerB_aPush_iff hx' hy ha).mp hb⟩

/-- Actual A-push restriction; both the source and target are literal sets. -/
def innerCutFlattening (s : Bool) : realInnerCut s ≃ₜ innerCutAfterA where
  toFun z := ⟨aPush z, (realInnerCut_iff_push s z).mp z.property⟩
  invFun z := ⟨aPull z, (realInnerCut_iff_push s (aPull z)).mpr (by simpa only [aPush_aPull] using z.property)⟩
  left_inv z := by apply Subtype.ext; exact aPull_aPush z
  right_inv z := by apply Subtype.ext; exact aPush_aPull z
  continuous_toFun := (continuous_aPush.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_aPull.comp continuous_subtype_val).subtype_mk _

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
