import R3CB8TopCoordinates
import BlockSpineInstances

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff

namespace Poincare4D.Row34R31
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (gap leftParameter rightParameter longitudinal localCoordinates polarMap)
open Thm51Rows34.R2 (FourSpace)

def rightArmAngle (b : Bool) : ℝ := if b then 3 * Real.pi / 2 else Real.pi / 2
def rightArmParameter (b : Bool) (x : ℝ) : ℝ := (if b then 3 * Real.pi / 2 else 0) + x

private theorem rightArm_in_bounds (b : Bool) (x : ℝ) (hx : x ∈ Icc 0 gap) :
    rightArmParameter b x ∈ Icc (leftParameter b) (rightParameter b) := by
  have h₀ := hx.1
  have h₁ := hx.2
  cases b <;> simp only [rightArmParameter,leftParameter,rightParameter,Bool.false_eq_true,
    ite_false,ite_true,zero_add,mem_Icc] <;>
    constructor <;> linarith [BoundaryPeriodicLocal.gap_pos, Real.pi_pos]

def rightArmTime (b : Bool) (x : ℝ) (hx : x ∈ Icc 0 gap) : unitInterval :=
  ⟨(rightArmParameter b x - leftParameter b) / (rightParameter b - leftParameter b),
    div_nonneg (sub_nonneg.mpr (rightArm_in_bounds b x hx).1)
      (sub_nonneg.mpr (BoundaryPeriodicLocal.left_lt_right b).le),
    (div_le_one (sub_pos.mpr (BoundaryPeriodicLocal.left_lt_right b))).mpr
      (by linarith [(rightArm_in_bounds b x hx).2])⟩

theorem rightArmTime_read (b : Bool) (x : ℝ) (hx : x ∈ Icc 0 gap) :
    longitudinal b (rightArmTime b x hx) = rightArmParameter b x := by
  have hn := (sub_pos.mpr (BoundaryPeriodicLocal.left_lt_right b)).ne'
  simp only [longitudinal,AffineMap.lineMap_apply_ring',rightArmTime]
  field_simp
  ring

private theorem local_rightArm (b : Bool) (x : ℝ) (hx : 0 ≤ x) :
    localCoordinates b (rightArmParameter b x,0,0) =
      (-x,rightArmAngle b,rightArmAngle b) := by
  cases b
  · simp only [rightArmParameter,rightArmAngle,Bool.false_eq_true,ite_false,zero_add]
    change (-x,Real.pi/2 + 0/2 + (1:ℝ)*BoundaryPeriodicLocal.weight (-x)*0,
      -(1:ℝ)*(Real.pi/2+0/2)+Real.pi+(1-BoundaryPeriodicLocal.weight (-x))*0) =
      (-x,Real.pi/2,Real.pi/2)
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  · let l := (3*Real.pi/2)+x
    let σ := (BoundaryLocalFlowbox.graph (l+0/2)-l+0/2)/2
    let φ := (BoundaryLocalFlowbox.graph (l+0/2)+l+3*0/2)/2
    have h : 3 * Real.pi / 2 ≤ l+0/2 := by dsimp [l]; linarith
    change (σ,φ + (-1:ℝ)*BoundaryPeriodicLocal.weight σ*0,
      -(-1:ℝ)*φ+0+(1-BoundaryPeriodicLocal.weight σ)*0) =
      (-x,3*Real.pi/2,3*Real.pi/2)
    dsimp only [σ,φ]
    rw [BoundaryLocalFlowbox.graph_right h]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [l] <;> ring

/-- The actual generator on the transverse face, with its literal phase
for either sign. -/
theorem topGenerator_rightArm (b : Bool) (x : ℝ) (hx : x ∈ Icc 0 gap) :
    topGeneratorCoordinates b (rightArmTime b x hx) =
      (normalRadius • (Circle.exp (rightArmAngle b) : ℂ),
        (normalRadius+x) • (Circle.exp (rightArmAngle b) : ℂ)) := by
  rw [topGeneratorCoordinates,rightArmTime_read,local_rightArm b x hx.1]
  simp [polarMap,LocalPlumbingBoundary.firstRadius,LocalPlumbingBoundary.secondRadius,
    max_eq_right (neg_nonpos.mpr hx.1),max_eq_left hx.1]

theorem rightArmFlow (b : Bool) (x : ℝ) (hx : x ∈ Icc 0 gap) (u : unitInterval) :
    BlockSpineConstruction.localCylinder u (topGeneratorCoordinates b (rightArmTime b x hx)) =
      (((u : ℝ)*normalRadius) • (Circle.exp (rightArmAngle b) : ℂ),
        ((u : ℝ)*normalRadius + (2-(u : ℝ))*x) • (Circle.exp (rightArmAngle b) : ℂ)) := by
  let e := (Circle.exp (rightArmAngle b) : ℂ)
  let v : FourSpace := (normalRadius • e, (normalRadius+x) • e)
  have hread : topGeneratorCoordinates b (rightArmTime b x hx) = v := topGenerator_rightArm b x hx
  have hN : 0 < normalRadius := by norm_num [normalRadius]
  have hR : 0 < normalRadius + x := hN.trans_le (le_add_of_nonneg_right hx.1)
  have h₁ : ‖v.1‖ = normalRadius := by
    change ‖normalRadius • e‖ = _
    rw [norm_smul,Real.norm_of_nonneg hN.le,Circle.norm_coe,mul_one]
  have h₂ : ‖v.2‖ = normalRadius + x := by
    change ‖(normalRadius+x) • e‖ = _
    rw [norm_smul,Real.norm_of_nonneg hR.le,Circle.norm_coe,mul_one]
  have hp : normalRadius + x ≤ portRadius := by
    have h := hx.2
    unfold gap at h
    linarith
  have hv : v.swap ∈ BlockSpineConstruction.localRim := by
    exact ⟨(le_add_of_nonneg_right hx.1).trans_eq h₂.symm,h₁.ge,Or.inl
      ⟨h₂.trans_le hp,h₁⟩⟩
  have ho : ‖v.swap.2‖ ≤ ‖v.swap.1‖ := by
    change ‖v.1‖ ≤ ‖v.2‖
    rw [h₁,h₂]
    exact le_add_of_nonneg_right hx.1
  have H : BlockSpineConstruction.localCylinder u v.swap =
      (((u : ℝ)*normalRadius + (2-(u : ℝ))*x) • e,((u : ℝ)*normalRadius) • e) := by
    rw [BlockSpineConstruction.localCylinder_arm _ _ hv ho]
    change _ = _
    rw [show ‖v.swap.1‖ = normalRadius + x from h₂]
    dsimp only [v,Prod.swap,Prod.fst,Prod.snd]
    rw [smul_smul,smul_smul]
    apply Prod.ext
    · apply congrArg (fun r : ℝ => r • e)
      calc
        _ = (u : ℝ)*(normalRadius+x) + (1-(u : ℝ)) *
          ((2*x/(normalRadius+x))*(normalRadius+x)) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hR.ne']; ring
    · rfl
  rw [hread]
  rw [BlockSpineConstruction.localCylinder_swap] at H
  exact congrArg Prod.swap H

def rightArmRadial (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * normalRadius,p.1 * normalRadius + (2 - p.1) * p.2)

def inwardContactOffset (u : ℝ) : ℝ := (ThreeStageMeridian.faceRadius - u*normalRadius)/(2-u)

theorem inwardContactOffset_bounds {u : ℝ} (_hu : 0 < u) (hu' : u ≤ 1) :
    inwardContactOffset u ∈ Ioo 0 gap := by
  have hg : gap = normalRadius := by norm_num [gap,normalRadius,portRadius]
  have hf : ThreeStageMeridian.faceRadius = normalRadius + gap/2 := rfl
  have hn : 0 < normalRadius := by norm_num [normalRadius]
  have hd : 0 < 2-u := by linarith
  constructor
  · apply div_pos _ hd
    rw [hf,hg]
    nlinarith
  · apply (div_lt_iff₀ hd).2
    rw [hf,hg]
    linarith

theorem radialContact_iff {u x : ℝ} (hu : u ≤ 1) :
    (rightArmRadial (u,x)).2 = ThreeStageMeridian.faceRadius ↔ x = inwardContactOffset u := by
  have hd : 2-u ≠ 0 := by linarith
  change u*normalRadius+(2-u)*x = ThreeStageMeridian.faceRadius ↔
    x = (ThreeStageMeridian.faceRadius-u*normalRadius)/(2-u)
  rw [eq_div_iff hd]
  constructor <;> intro h <;> nlinarith

theorem rightArmRadial_injective_of_first {u v x y : ℝ} (hu : u ≤ 1)
    (H : rightArmRadial (u,x) = rightArmRadial (v,y)) : u = v ∧ x = y := by
  have hd : normalRadius ≠ 0 := by norm_num [normalRadius]
  have H₁ : u * normalRadius = v * normalRadius := congrArg Prod.fst H
  have e := mul_right_cancel₀ hd H₁
  subst v
  have H₂ : u * normalRadius + (2-u)*x = u*normalRadius+(2-u)*y := congrArg Prod.snd H
  exact ⟨rfl,mul_left_cancel₀ (by linarith : 2-u ≠ 0) (add_left_cancel H₂)⟩

/-- At the contact the radial derivatives of the shadow are independent of
the two angular derivatives of the pushed torus. -/
theorem radial_angular_independent (e : ℂ) (he : e ≠ 0) (u x : ℝ) (hu : 0 < u)
    (hu' : u < 1) (v w θ ψ : ℝ)
    (H : (((normalRadius*v : ℝ) : ℂ) + ((u*normalRadius*θ : ℝ) : ℂ)*Complex.I) * e = 0 ∧
      ((((normalRadius-x)*v+(2-u)*w : ℝ) : ℂ) +
        ((ThreeStageMeridian.faceRadius*ψ : ℝ) : ℂ)*Complex.I) * e = 0) :
    v = 0 ∧ w = 0 ∧ θ = 0 ∧ ψ = 0 := by
  have hn : normalRadius ≠ 0 := by norm_num [normalRadius]
  have hf : ThreeStageMeridian.faceRadius ≠ 0 := by norm_num
    [ThreeStageMeridian.faceRadius,gap,normalRadius,portRadius]
  have h₁ := (mul_eq_zero.mp H.1).resolve_right he
  have h₂ := (mul_eq_zero.mp H.2).resolve_right he
  have hv : normalRadius*v = 0 := by
    simpa using congrArg Complex.re h₁
  have hθ : u*normalRadius*θ = 0 := by
    simpa using congrArg Complex.im h₁
  have hw : (normalRadius-x)*v+(2-u)*w = 0 := by
    simpa using congrArg Complex.re h₂
  have hψ : ThreeStageMeridian.faceRadius*ψ = 0 := by
    simpa using congrArg Complex.im h₂
  have ev := (mul_eq_zero.mp hv).resolve_left hn
  rw [ev,mul_zero,zero_add] at hw
  exact ⟨ev,(mul_eq_zero.mp hw).resolve_left (by linarith : 2-u ≠ 0),
    (mul_eq_zero.mp hθ).resolve_left (mul_ne_zero hu.ne' hn),
    (mul_eq_zero.mp hψ).resolve_left hf⟩

end Poincare4D.Row34R31
