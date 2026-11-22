import R3CRadialTrack

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R31
open Thm51Rows34 Thm51Rows34.R2
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (gap leftParameter rightParameter longitudinal localCoordinates polarMap)

/-- Literal coordinates of the local half of the periodic generator. -/
def topGeneratorCoordinates (b : Bool) (t : unitInterval) :
    GlobalSelfPlumbing.Ambient := polarMap (localCoordinates b (longitudinal b t,0,0))

private def contactParam (b : Bool) : ℝ :=
  if b then 3 * Real.pi / 2 + gap / 2 else gap / 2

private theorem contactParam_mem (b : Bool) : contactParam b ∈ Icc (leftParameter b) (rightParameter b) := by
  cases b <;> simp only [contactParam,leftParameter,rightParameter,Bool.false_eq_true,ite_false,
    ite_true,mem_Icc] <;> constructor <;> linarith [BoundaryPeriodicLocal.gap_pos,Real.pi_pos]

def topContactTime (b : Bool) : unitInterval :=
  ⟨(contactParam b - leftParameter b) / (rightParameter b - leftParameter b),
    div_nonneg (sub_nonneg.mpr (contactParam_mem b).1)
      (sub_nonneg.mpr (BoundaryPeriodicLocal.left_lt_right b).le),
    (div_le_one (sub_pos.mpr (BoundaryPeriodicLocal.left_lt_right b))).mpr
      (by linarith [(contactParam_mem b).2])⟩

private theorem contactTime_read (b : Bool) : longitudinal b (topContactTime b) = contactParam b := by
  have hn := (sub_pos.mpr (BoundaryPeriodicLocal.left_lt_right b)).ne'
  simp only [longitudinal,AffineMap.lineMap_apply_ring',topContactTime]
  field_simp
  ring

private theorem injective_longitudinal (b : Bool) : Function.Injective (longitudinal b) := by
  intro x y h
  apply Subtype.ext
  simp only [longitudinal,AffineMap.lineMap_apply_ring'] at h
  have hprod : ((x : ℝ) - (y : ℝ)) * (rightParameter b - leftParameter b) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right
    (sub_pos.mpr (BoundaryPeriodicLocal.left_lt_right b)).ne')

private theorem sigma_iff (b : Bool) (l : ℝ) :
    (localCoordinates b (l,0,0)).1 = -gap / 2 ↔ l = contactParam b := by
  cases b
  · change -l = -gap / 2 ↔ l = gap / 2
    constructor <;> intro h <;> linarith
  · change (BoundaryLocalFlowbox.graph (l + 0 / 2) - l + 0 / 2) / 2 = -gap / 2 ↔
      l = 3 * Real.pi / 2 + gap / 2
    simp only [zero_div,add_zero]
    by_cases hl : l ≤ Real.pi / 2
    · rw [BoundaryLocalFlowbox.graph_left hl]
      constructor <;> intro h <;> linarith [BoundaryPeriodicLocal.gap_pos,Real.pi_pos]
    · by_cases hr : l ≤ 3 * Real.pi / 2
      · rw [BoundaryLocalFlowbox.graph_middle (le_of_not_ge hl) hr]
        constructor <;> intro h <;> linarith [BoundaryPeriodicLocal.gap_pos]
      · rw [BoundaryLocalFlowbox.graph_right (le_of_not_ge hr)]
        constructor <;> intro h <;> linarith

def topContactAngle (b : Bool) : S1 × S1 :=
  let x := localCoordinates b (contactParam b,0,0)
  (Circle.exp x.2.1,Circle.exp x.2.2)

private theorem injective_torusAmbient : Function.Injective torusAmbient := by
  intro p q h
  have h₁ : normalRadius • (p.1 : ℂ) = normalRadius • (q.1 : ℂ) := congrArg Prod.fst h
  have h₂ : ThreeStageMeridian.faceRadius • (p.2 : ℂ) =
    ThreeStageMeridian.faceRadius • (q.2 : ℂ) := congrArg Prod.snd h
  exact Prod.ext (Subtype.ext (smul_right_injective ℂ
    (by norm_num [normalRadius] : normalRadius ≠ 0) h₁)) (Subtype.ext
    (smul_right_injective ℂ (by norm_num [ThreeStageMeridian.faceRadius,gap,normalRadius,portRadius]
      : ThreeStageMeridian.faceRadius ≠ 0) h₂))

theorem topGenerator_coordinates_unique (b : Bool) (t : unitInterval) (p : S1 × S1) :
    topGeneratorCoordinates b t = torusAmbient p ↔ t = topContactTime b ∧ p = topContactAngle b := by
  let x := localCoordinates b (longitudinal b t,0,0)
  have H (hx : x.1 = -gap / 2) :
      topGeneratorCoordinates b t = torusAmbient (Circle.exp x.2.1,Circle.exp x.2.2) := by
    change polarMap x = _
    simp only [polarMap,torusAmbient,hx,LocalPlumbingBoundary.firstRadius,LocalPlumbingBoundary.secondRadius]
    have hg := BoundaryPeriodicLocal.gap_pos
    rw [max_eq_right (by linarith : -gap / 2 ≤ 0),add_zero,
      max_eq_left (by linarith : 0 ≤ -(-gap / 2))]
    congr 2
    unfold ThreeStageMeridian.faceRadius
    ring
  constructor
  · intro h
    have hsnd := congrArg (fun v : GlobalSelfPlumbing.Ambient => ‖v.2‖) h
    change ‖LocalPlumbingBoundary.secondRadius normalRadius x.1 • (Circle.exp x.2.2 : ℂ)‖ =
      ‖ThreeStageMeridian.faceRadius • (p.2 : ℂ)‖ at hsnd
    have hr : 0 ≤ LocalPlumbingBoundary.secondRadius normalRadius x.1 := by
      unfold LocalPlumbingBoundary.secondRadius
      linarith [le_max_right (-x.1) 0, (by norm_num [normalRadius] : (0 : ℝ) < normalRadius)]
    have hf : 0 ≤ ThreeStageMeridian.faceRadius := by
      norm_num [ThreeStageMeridian.faceRadius,gap,normalRadius,portRadius]
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hr,Real.norm_of_nonneg hf,Circle.norm_coe,
      mem_sphere_zero_iff_norm.mp p.2.property,mul_one,mul_one] at hsnd
    unfold LocalPlumbingBoundary.secondRadius ThreeStageMeridian.faceRadius at hsnd
    have hx : x.1 = -gap / 2 := by
      by_cases hn : 0 ≤ -x.1
      · rw [max_eq_left hn] at hsnd
        linarith
      · rw [max_eq_right (le_of_not_ge hn)] at hsnd
        linarith [BoundaryPeriodicLocal.gap_pos]
    have hl := (sigma_iff b _).mp hx
    have ht := injective_longitudinal b (hl.trans (contactTime_read b).symm)
    refine ⟨ht,injective_torusAmbient (h.symm.trans ((H hx).trans ?_))⟩
    change torusAmbient (Circle.exp x.2.1,Circle.exp x.2.2) = _
    dsimp only [x,topContactAngle]
    rw [hl]
  · rintro ⟨rfl,rfl⟩
    have hx : (localCoordinates b (longitudinal b (topContactTime b),0,0)).1 = -gap / 2 :=
      (sigma_iff b _).2 (contactTime_read b)
    simpa only [x,contactTime_read,topContactAngle] using H hx

end Poincare4D.Row34R31
