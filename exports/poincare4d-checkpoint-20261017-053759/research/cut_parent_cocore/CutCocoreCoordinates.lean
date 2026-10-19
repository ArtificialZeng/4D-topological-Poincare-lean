import Poincare4D.CutParentBall
import Poincare4D.ClosedCrossBoundary

/-! Literal images of both complete cut co-core copies. The cut line is
the actual roof face in each half-outside collar; no standard-foot or
framing identification is used. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutParentCocore
open Set Metric Topology
open GlobalSelfPlumbing ActualParentKirbyBridge ParentHalfOutsideCollar

/-- Reaching the actual cut half-plane forces the roof endpoint. -/
theorem radialTime_one_of_cut (b : Bool) (z : sphere (0 : Plane) portRadius)
    (t : unitInterval)
    (hp : (GlobalSelfPlumbing.center b + rayScale b (z,t) • (z : Plane)).re = 0) :
    t = 1 := by
  have hlo := one_le_rayScale b (z,t)
  have hhi := rayScale_le_roof b (z,t)
  have htop := ((mem_shiftedHalf b _).mp
    ((ray_mem_shiftedHalf_iff b z (roof b z) (roof_pos b z).le).mpr le_rfl)).2
  have he : rayScale b (z,t) = roof b z := by
    cases b
    · change (1 + rayScale false (z,t) • (z : Plane)).re = 0 at hp
      change 0 ≤ (1 + roof false z • (z : Plane)).re at htop
      simp only [Complex.add_re,Complex.one_re,Complex.smul_re,smul_eq_mul] at hp htop
      have hz : (z : Plane).re < 0 := by nlinarith
      exact le_antisymm hhi (by nlinarith)
    · change (-1 + rayScale true (z,t) • (z : Plane)).re = 0 at hp
      change (-1 + roof true z • (z : Plane)).re ≤ 0 at htop
      simp only [Complex.add_re,Complex.neg_re,Complex.one_re,Complex.smul_re,smul_eq_mul] at hp htop
      have hz : 0 < (z : Plane).re := by nlinarith
      exact le_antisymm hhi (by nlinarith)
  apply Subtype.ext
  change (t : ℝ) = 1
  have hr := roof_gt_one b z
  dsimp [rayScale] at he
  nlinarith

def halfCocore (b : Bool) (p : Cocore) : halfOutside b := (cocoreHalf b p).2

@[simp] theorem halfCocore_base (b : Bool) (p : Cocore) :
    ((halfCocore b p).val.1 : Plane) = imaginaryPoint p.1 := rfl

@[simp] theorem halfCocore_normal (b : Bool) (p : Cocore) :
    (halfCocore b p).val.2 = p.2 := rfl

theorem halfInverse_cocore_time (b : Bool) (p : Cocore) :
    ((halfCollarHomeomorph b).symm (halfCocore b p)).2 = 1 := by
  apply radialTime_one_of_cut b _ _
  have hb := halfCollarHomeomorph_base b
    ((halfCollarHomeomorph b).symm (halfCocore b p)).1.1
    ((halfCollarHomeomorph b).symm (halfCocore b p)).1.2
    ((halfCollarHomeomorph b).symm (halfCocore b p)).2
  rw [Homeomorph.apply_symm_apply] at hb
  change ((GlobalSelfPlumbing.center b +
    (1+(((halfCollarHomeomorph b).symm (halfCocore b p)).2:ℝ)*
      (roof b ((halfCollarHomeomorph b).symm (halfCocore b p)).1.1-1)) •
      (((halfCollarHomeomorph b).symm (halfCocore b p)).1.1:Plane))).re = 0
  rw [← hb,halfCocore_base,imaginaryPoint_re]

def normalZero : closedBall (0 : Plane) normalRadius := ⟨0,by simp [normalRadius]⟩

/-- Original radius-R phase of the actual vector from the selected port
center to the cut line. It depends on the cut height, not on the normal disk. -/
def cocoreDirection (b : Bool) (y : Icc (-3:ℝ) 3) : sphere (0 : Plane) portRadius :=
  ((halfCollarHomeomorph b).symm (halfCocore b (y,normalZero))).1.1

theorem cocoreDirection_formula (b : Bool) (y : Icc (-3:ℝ) 3) :
    (cocoreDirection b y : Plane) =
      (portRadius / ‖imaginaryPoint y-GlobalSelfPlumbing.center b‖) •
        (imaginaryPoint y-GlobalSelfPlumbing.center b) :=
  halfCollarHomeomorph_symm_base b (halfCocore b (y,normalZero))

theorem halfInverse_cocore (b : Bool) (p : Cocore) :
    (halfCollarHomeomorph b).symm (halfCocore b p) = ((cocoreDirection b p.1,p.2),1) := by
  apply Prod.ext
  · apply Prod.ext
    · apply Subtype.ext
      rw [halfCollarHomeomorph_symm_base,cocoreDirection_formula]
      rfl
    · exact halfCollarHomeomorph_symm_normal b (halfCocore b p)
  · exact halfInverse_cocore_time b p

theorem halfCocore_roof (b : Bool) (p : Cocore) :
    halfCocore b p = halfCollarHomeomorph b ((cocoreDirection b p.1,p.2),1) := by
  rw [← halfInverse_cocore,Homeomorph.apply_symm_apply]

theorem cutCocore_cross_coordinates (negative b : Bool) (p : Cocore) :
    (CutParentCross.cutCrossHomeomorph negative (cutCocore negative b p) : KinkyPlumbing.Ambient) =
      if b then KinkyPlumbing.signedSwap negative
        ((4:ℝ) • (cocoreDirection b p.1 : Plane),(p.2 : Plane))
      else ((4:ℝ) • (cocoreDirection b p.1 : Plane),(p.2 : Plane)) := by
  have hp : cutCocore negative b p =
      cutLower negative ⟨b,halfCollarHomeomorph b ((cocoreDirection b p.1,p.2),1)⟩ :=
    congrArg (cutLower negative) (congrArg (Sigma.mk b) (halfCocore_roof b p))
  rw [hp,CutParentCross.cutCrossHomeomorph_collar_coordinates]
  norm_num

theorem norm_cocoreDirection_scaled (b : Bool) (y : Icc (-3:ℝ) 3) :
    ‖(4:ℝ) • (cocoreDirection b y : Plane)‖ = 1 := by
  rw [norm_smul,Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp (cocoreDirection b y).property]
  norm_num [portRadius]

/-- Literal extended-cross location of a complete cut co-core copy. -/
def crossCocore (negative b : Bool) (p : Cocore) : KinkyPlumbing.Ambient :=
  if b then KinkyPlumbing.signedSwap negative
    ((4:ℝ) • (cocoreDirection b p.1 : Plane),(p.2 : Plane))
  else ((4:ℝ) • (cocoreDirection b p.1 : Plane),(p.2 : Plane))

theorem cutCrossHomeomorph_cocore (negative b : Bool) (p : Cocore) :
    (CutParentCross.cutCrossHomeomorph negative (cutCocore negative b p) : KinkyPlumbing.Ambient) =
      crossCocore negative b p := by
  exact cutCocore_cross_coordinates negative b p

theorem crossCocore_frontier (negative b : Bool) (p : Cocore) :
    crossCocore negative b p ∈ frontier (KinkyPlumbing.closedCrossSet normalRadius 1) := by
  rw [ClosedCrossBall.mem_frontier_closedCrossSet_iff
    (by norm_num : 0 < normalRadius) (by norm_num : normalRadius ≤ 1)]
  have hg := ClosedCrossBall.crossGauge_outer_left
    (by norm_num : 0 < normalRadius) (by norm_num : normalRadius ≤ 1)
    (((4:ℝ) • (cocoreDirection b p.1 : Plane)),(p.2 : Plane))
    (norm_cocoreDirection_scaled b p.1) (mem_closedBall_zero_iff.mp p.2.property)
  cases b
  · exact hg
  · exact (ClosedCrossBall.crossGauge_signedSwap normalRadius 1 negative _).trans hg

theorem norm_coordinates_crossCocore_sq (negative b : Bool) (p : Cocore) :
    ‖ClosedCrossBall.coordinates (crossCocore negative b p)‖^2 = 1+‖(p.2:Plane)‖^2 := by
  rw [ClosedCrossBall.norm_coordinates_sq]
  cases b <;> simp only [crossCocore, Bool.false_eq_true, ↓reduceIte,
    KinkyPlumbing.signedSwap_apply,KinkyPlumbing.norm_planeTwist]
  · rw [norm_cocoreDirection_scaled]
    ring
  · rw [norm_cocoreDirection_scaled]
    ring

theorem norm_coordinates_crossCocore (negative b : Bool) (p : Cocore) :
    ‖ClosedCrossBall.coordinates (crossCocore negative b p)‖ = Real.sqrt (1+‖(p.2:Plane)‖^2) := by
  calc
    _ = Real.sqrt (‖ClosedCrossBall.coordinates (crossCocore negative b p)‖^2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ = _ := congrArg Real.sqrt (norm_coordinates_crossCocore_sq negative b p)

/-- Complete ball coordinates, including both closed normal-disk edges. -/
theorem ballCocore_formula (negative b : Bool) (p : Cocore) :
    (CutParentBall.ballCocore negative b p : ClosedCrossBall.E4) =
      ‖ClosedCrossBall.coordinates (crossCocore negative b p)‖⁻¹ •
        ClosedCrossBall.coordinates (crossCocore negative b p) := by
  have hfront : (CutParentCross.cutCrossHomeomorph negative (cutCocore negative b p) : KinkyPlumbing.Ambient) ∈
      frontier (KinkyPlumbing.closedCrossSet normalRadius 1) := by
    rw [cutCrossHomeomorph_cocore]
    exact crossCocore_frontier negative b p
  exact (ClosedCrossBall.homeomorph_boundary_formula
    (by norm_num : 0 < normalRadius) (by norm_num : normalRadius ≤ 1)
    (CutParentCross.cutCrossHomeomorph negative (cutCocore negative b p)) hfront).trans
      (congrArg (fun q : KinkyPlumbing.Ambient =>
        ‖ClosedCrossBall.coordinates q‖⁻¹ • ClosedCrossBall.coordinates q)
        (cutCrossHomeomorph_cocore negative b p))

theorem ballCocore_formula_sqrt (negative b : Bool) (p : Cocore) :
    (CutParentBall.ballCocore negative b p : ClosedCrossBall.E4) =
      (Real.sqrt (1+‖(p.2:Plane)‖^2))⁻¹ •
        ClosedCrossBall.coordinates (crossCocore negative b p) := by
  rw [ballCocore_formula,norm_coordinates_crossCocore]

theorem ballCocore_mem_sphere (negative b : Bool) (p : Cocore) :
    (CutParentBall.ballCocore negative b p : ClosedCrossBall.E4) ∈
      sphere (0 : ClosedCrossBall.E4) 1 := by
  exact (ClosedCrossBall.homeomorph_mem_sphere_iff
    (by norm_num : 0 < normalRadius) (by norm_num : normalRadius ≤ 1)
    (CutParentCross.cutCrossHomeomorph negative (cutCocore negative b p))).mpr (by
      rw [cutCrossHomeomorph_cocore]
      exact crossCocore_frontier negative b p)

def sphereCocore (negative b : Bool) : C(Cocore,sphere (0 : ClosedCrossBall.E4) 1) where
  toFun p := ⟨CutParentBall.ballCocore negative b p,
    ballCocore_mem_sphere negative b p⟩
  continuous_toFun :=
    (continuous_subtype_val.comp (CutParentBall.ballCocore negative b).continuous).subtype_mk _

theorem isClosedEmbedding_sphereCocore (negative b : Bool) :
    IsClosedEmbedding (sphereCocore negative b) := by
  apply (sphereCocore negative b).continuous.isClosedEmbedding
  intro p q h
  apply (CutParentBall.isClosedEmbedding_ballCocore negative b).injective
  exact Subtype.ext (congrArg (fun x : sphere (0 : ClosedCrossBall.E4) 1 =>
    (x : ClosedCrossBall.E4)) h)

theorem disjoint_sphereCocore (negative : Bool) :
    Disjoint (range (sphereCocore negative false)) (range (sphereCocore negative true)) := by
  rw [disjoint_left]
  rintro _ ⟨p,rfl⟩ ⟨q,hq⟩
  have he : CutParentBall.ballCocore negative true q = CutParentBall.ballCocore negative false p :=
    Subtype.ext (congrArg (fun x : sphere (0 : ClosedCrossBall.E4) 1 =>
      (x : ClosedCrossBall.E4)) hq)
  exact disjoint_left.mp (CutParentBall.disjoint_ballCocore negative) (mem_range_self p) ⟨q,he⟩

end Poincare4D.CutParentCocore
