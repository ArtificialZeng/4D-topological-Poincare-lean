import Poincare4D.BoundaryPeriodicLocal
import Poincare4D.BoundaryPeriodicOutside
import Poincare4D.ParametricCirclePasting

/-! An actual jointly continuous periodic transverse family in the actual
plumbing boundary. Both entire port faces agree, including both transverse
parameters. Its construction is not yet a uniform injective solid torus. -/

noncomputable section

namespace Poincare4D.BoundaryPeriodicFamily

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing GlobalPlumbingBoundaryDefs

def outsideWidth : ℝ := BoundaryPeriodicOutside.exists_uniform_strip_strict.choose

theorem outsideWidth_pos : 0 < outsideWidth :=
  BoundaryPeriodicOutside.exists_uniform_strip_strict.choose_spec.1

def width : ℝ := min (BoundaryPeriodicLocal.gap / 2) (outsideWidth / 2)

theorem width_pos : 0 < width :=
  lt_min (half_pos BoundaryPeriodicLocal.gap_pos) (half_pos outsideWidth_pos)

theorem width_lt_local : width < BoundaryPeriodicLocal.gap :=
  (min_le_left _ _).trans_lt (half_lt_self BoundaryPeriodicLocal.gap_pos)

theorem width_lt_outside : width < outsideWidth :=
  (min_le_right _ _).trans_lt (half_lt_self outsideWidth_pos)

abbrev Transverse := Ioo (-width) width × ℝ

def localTransverse (q : Transverse) : BoundaryPeriodicLocal.Transverse :=
  (⟨(q.1 : ℝ), (neg_lt_neg width_lt_local).trans q.1.2.1,
    q.1.2.2.trans width_lt_local⟩, q.2)

theorem continuous_localTransverse : Continuous localTransverse :=
  ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd

theorem abs_u_lt_outside (q : Transverse) : |(q.1 : ℝ)| < outsideWidth :=
  (abs_lt.mpr q.1.2).trans width_lt_outside

def localFamilyBase (negative : Bool) : C(I × BoundaryPeriodicLocal.Transverse, BoundarySpace negative) :=
  ⟨fun p => BoundaryPeriodicLocal.closedArcPoint negative p.1 p.2,
    BoundaryPeriodicLocal.continuous_closedArcPoint negative⟩

def localFamily (negative : Bool) : C(I × Transverse, BoundarySpace negative) :=
  (localFamilyBase negative).comp
    ⟨fun p => (p.1, localTransverse p.2),
      continuous_fst.prodMk (continuous_localTransverse.comp continuous_snd)⟩

def normalAngle (negative : Bool) (t : ℝ) (u v : ℝ) : ℝ :=
  Real.pi / 2 - BoundaryPeriodicLocal.epsilon negative *
    (1 - 2 * BoundaryPeriodicOutside.smoothstep t) * u / 2 + v

def outsidePoint (negative : Bool) (t : I) (q : Transverse) : Outside :=
  (⟨BoundaryPeriodicOutside.gamma t q.1,
    (BoundaryPeriodicOutside.exists_uniform_strip_strict.choose_spec.2.1 t t.2 q.1
      (abs_u_lt_outside q)).1⟩,
   ⟨normalRadius • (Circle.exp (normalAngle negative t q.1 q.2) : Plane),
    mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < normalRadius),
        Circle.norm_coe, mul_one])⟩)

theorem continuous_outsidePoint (negative : Bool) :
    Continuous (fun p : I × Transverse => outsidePoint negative p.1 p.2) := by
  apply Continuous.prodMk
  · exact (BoundaryPeriodicOutside.continuous_gamma.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((continuous_subtype_val.comp continuous_fst).comp continuous_snd))).subtype_mk _
  · apply Continuous.subtype_mk
    unfold normalAngle BoundaryPeriodicOutside.smoothstep
    fun_prop

theorem outsidePoint_normal_norm (negative : Bool) (t : I) (q : Transverse) :
    ‖((outsidePoint negative t q).2 : Plane)‖ = normalRadius := by
  change ‖normalRadius • (Circle.exp _ : Plane)‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < normalRadius),
    Circle.norm_coe, mul_one]

theorem outsidePoint_mem_boundary (negative : Bool) (t : I) (q : Transverse) :
    outsideInclusion negative (outsidePoint negative t q) ∈ boundarySet negative := by
  rw [outsideInclusion_mem_iff]
  intro h
  exact (not_lt_of_ge (outsidePoint_normal_norm negative t q).ge) h.2

def outsideFamily (negative : Bool) : C(I × Transverse, BoundarySpace negative) :=
  ⟨fun p => ⟨outsideInclusion negative (outsidePoint negative p.1 p.2),
      outsidePoint_mem_boundary negative p.1 p.2⟩,
    (((isClosedEmbedding_outsideInclusion negative).continuous).comp
      (continuous_outsidePoint negative)).subtype_mk _⟩

theorem normalAngle_zero (negative : Bool) (u v : ℝ) :
    normalAngle negative 0 u v = BoundaryPeriodicLocal.normalAngle negative false u v := by
  dsimp [normalAngle, BoundaryPeriodicOutside.smoothstep, BoundaryPeriodicLocal.normalAngle]
  ring

theorem normalAngle_one (negative : Bool) (u v : ℝ) :
    normalAngle negative 1 u v = BoundaryPeriodicLocal.normalAngle negative true u v := by
  dsimp [normalAngle, BoundaryPeriodicOutside.smoothstep, BoundaryPeriodicLocal.normalAngle]
  ring

theorem outsidePoint_zero (negative : Bool) (q : Transverse) :
    outsidePoint negative 0 q = outsidePort false
      (BoundaryPeriodicLocal.endPort negative false q.1 q.2) := by
  apply Prod.ext
  · apply Subtype.ext
    change BoundaryPeriodicOutside.gamma 0 q.1 =
      center false + ((BoundaryPeriodicLocal.endPort negative false q.1 q.2).1 : Plane)
    rw [BoundaryPeriodicOutside.gamma_zero, BoundaryPeriodicLocal.endPort_base_formula]
    simp only [GlobalSelfPlumbing.center, Bool.false_eq_true, ite_false]
    simp only [BoundaryPeriodicOutside.direction, Complex.real_smul]
    ring
  · apply Subtype.ext
    change normalRadius • (Circle.exp (normalAngle negative 0 q.1 q.2) : Plane) =
      normalRadius • (Circle.exp (BoundaryPeriodicLocal.normalAngle negative false q.1 q.2) : Plane)
    rw [normalAngle_zero]

theorem outsidePoint_one (negative : Bool) (q : Transverse) :
    outsidePoint negative 1 q = outsidePort true
      (BoundaryPeriodicLocal.endPort negative true q.1 q.2) := by
  apply Prod.ext
  · apply Subtype.ext
    change BoundaryPeriodicOutside.gamma 1 q.1 =
      center true + ((BoundaryPeriodicLocal.endPort negative true q.1 q.2).1 : Plane)
    rw [BoundaryPeriodicOutside.gamma_one, BoundaryPeriodicLocal.endPort_base_formula]
    simp only [GlobalSelfPlumbing.center, ite_true]
    simp only [BoundaryPeriodicOutside.direction, Complex.real_smul]
    congr 1
    rw [show -(q.1 : ℝ) / 2 = -((q.1 : ℝ) / 2) by ring]
    ring
  · apply Subtype.ext
    change normalRadius • (Circle.exp (normalAngle negative 1 q.1 q.2) : Plane) =
      normalRadius • (Circle.exp (BoundaryPeriodicLocal.normalAngle negative true q.1 q.2) : Plane)
    rw [normalAngle_one]

theorem faces_zero (negative : Bool) (q : Transverse) :
    localFamily negative (0, q) = outsideFamily negative (0, q) := by
  apply Subtype.ext
  change (BoundaryPeriodicLocal.closedArcPoint negative 0 (localTransverse q) : Space negative) =
    outsideInclusion negative (outsidePoint negative 0 q)
  rw [BoundaryPeriodicLocal.closedArcPoint_zero_outside, outsidePoint_zero]
  rfl

theorem faces_one (negative : Bool) (q : Transverse) :
    localFamily negative (1, q) = outsideFamily negative (1, q) := by
  apply Subtype.ext
  change (BoundaryPeriodicLocal.closedArcPoint negative 1 (localTransverse q) : Space negative) =
    outsideInclusion negative (outsidePoint negative 1 q)
  rw [BoundaryPeriodicLocal.closedArcPoint_one_outside, outsidePoint_one]
  rfl

/-- The actual full-face pasting descends jointly, including all transverse
parameters. Local injectivity and framing are not inputs to this map. -/
def periodicFamily (negative : Bool) : C(loopCircle × Transverse, BoundarySpace negative) :=
  ParametricCirclePasting.circleMap (localFamily negative) (outsideFamily negative)
    (faces_zero negative) (faces_one negative)

theorem periodicFamily_interval (negative : Bool) (t : I) (q : Transverse) :
    periodicFamily negative (((t : ℝ) : loopCircle), q) =
      ParametricCirclePasting.closedPath (localFamily negative) (outsideFamily negative)
        (faces_zero negative) (faces_one negative) q t :=
  ParametricCirclePasting.circleMap_interval _ _ _ _ _ _

theorem periodicFamily_zero (negative : Bool) (q : Transverse) :
    periodicFamily negative (0, q) =
      BoundaryPeriodicLocal.portBoundaryPoint negative false q.1 q.2 := by
  change ParametricCirclePasting.circleMap _ _ _ _ _ = _
  rw [ParametricCirclePasting.circleMap_zero]
  exact BoundaryPeriodicLocal.closedArcPoint_zero negative (localTransverse q)

def zeroTransverse : Transverse :=
  (⟨0, by constructor <;> linarith [width_pos]⟩, 0)

def coreCircle (negative : Bool) : C(loopCircle, BoundarySpace negative) :=
  (periodicFamily negative).comp ⟨fun z => (z, zeroTransverse), continuous_id.prodMk continuous_const⟩

theorem coreCircle_apply (negative : Bool) (z : loopCircle) :
    coreCircle negative z = periodicFamily negative (z, zeroTransverse) := rfl

end Poincare4D.BoundaryPeriodicFamily
