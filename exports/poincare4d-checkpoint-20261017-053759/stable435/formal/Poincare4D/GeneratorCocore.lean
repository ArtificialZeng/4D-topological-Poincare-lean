import Poincare4D.ParentCocore
import Poincare4D.ExplicitPeriodicTube

/-! Exact whole-tube intersection with the actual co-core. The entire
transverse disk, not just the zero section, is retained. The cut-open parent
has not yet been identified with a four-ball or an independent Kirby model. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualParentKirbyBridge
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open BoundaryPeriodicFamily

abbrev halfTime : I := ⟨1/2,by norm_num⟩
abbrev crossingTime : loopCircle := ((3/4 : ℝ) : loopCircle)

theorem gamma_re_eq_zero_iff {t : ℝ} (ht : t ∈ Icc 0 1) (u : ℝ) :
    (BoundaryPeriodicOutside.gamma t u).re = 0 ↔ t = 1/2 := by
  have hh := BoundaryPeriodicOutside.hump_nonneg ht
  have hc : 0 < 1 + 2 * BoundaryPeriodicOutside.hump t -
      (portRadius + 5 * portRadius * BoundaryPeriodicOutside.hump t) * Real.sin (u/2) := by
    have h := mul_le_mul_of_nonneg_left (Real.sin_le_one (u/2))
      (show 0 ≤ portRadius + 5 * portRadius * BoundaryPeriodicOutside.hump t by positivity)
    norm_num [portRadius] at h ⊢
    nlinarith
  rw [BoundaryPeriodicOutside.gamma_re, BoundaryPeriodicOutside.gammaX, mul_eq_zero]
  constructor
  · rintro (h | h)
    · linarith
    · exact (ne_of_gt hc h).elim
  · intro h
    left
    linarith

theorem localFamily_not_mem_cutSet (negative : Bool) (t : I) (q : Transverse) :
    (localFamily negative (t,q) : Space negative) ∉ cutSet negative :=
  localInclusion_not_mem_cutSet negative _

theorem outsideFamily_mem_cutSet_iff (negative : Bool) (t : I) (q : Transverse) :
    (outsideFamily negative (t,q) : Space negative) ∈ cutSet negative ↔ (t : ℝ) = 1/2 := by
  change outsideInclusion negative (outsidePoint negative t q) ∈ cutSet negative ↔ _
  rw [outsideInclusion_mem_cutSet_iff]
  exact gamma_re_eq_zero_iff t.property q.1

theorem intervalTime_eq_crossingTime (t : I) :
    ((t : ℝ) : loopCircle) = crossingTime ↔ (t : ℝ) = 3/4 := by
  by_cases h0 : (t : ℝ) = 0
  · rw [h0]
    exact AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (by norm_num) (by norm_num)
  · exact AddCircle.coe_eq_coe_iff_of_mem_Ioc (a := (0 : ℝ))
      ⟨lt_of_le_of_ne t.property.1 (Ne.symm h0),by simpa using t.property.2⟩ (by norm_num)

/-- Exactly one base-circle time meets the co-core, for every full
transverse parameter in the actual periodic family. -/
theorem periodicFamily_mem_cutSet_iff (negative : Bool) (θ : loopCircle) (q : Transverse) :
    (periodicFamily negative (θ,q) : Space negative) ∈ cutSet negative ↔ θ = crossingTime := by
  obtain ⟨t,rfl⟩ := unitInterval_to_loopCircle_surjective θ
  rw [intervalTime_eq_crossingTime]
  by_cases ht : (t : ℝ) ≤ 1/2
  · rw [BoundaryPeriodicInteriorInjectivity.periodicFamily_first negative t q ht]
    exact iff_of_false (localFamily_not_mem_cutSet negative _ q) (by linarith)
  · rw [BoundaryPeriodicInteriorInjectivity.periodicFamily_second negative t q (lt_of_not_ge ht),
      outsideFamily_mem_cutSet_iff]
    change 2-2*(t:ℝ) = 1/2 ↔ (t:ℝ) = 3/4
    constructor <;> intro h <;> linarith

def middleCocore (negative : Bool) (q : Transverse) : Cocore :=
  let p := outsidePoint negative halfTime q
  (⟨(p.1 : Plane).im,abs_le.mp ((Complex.abs_im_le_norm _).trans
    (mem_closedBall_zero_iff.mp p.1.property.1))⟩,p.2)

theorem middleCocore_height (negative : Bool) (q : Transverse) :
    ((middleCocore negative q).1 : ℝ) =
      (7/16 : ℝ)*Real.cos ((q.1:ℝ)/2) - (q.1:ℝ)/4 := by
  change (BoundaryPeriodicOutside.gamma (1/2) q.1).im = _
  simp only [BoundaryPeriodicOutside.gamma_im,BoundaryPeriodicOutside.gammaY,
    BoundaryPeriodicOutside.hump]
  norm_num [portRadius]
  ring

theorem middleCocore_normal (negative : Bool) (q : Transverse) :
    ((middleCocore negative q).2 : Plane) =
      normalRadius • (Circle.exp (Real.pi/2+q.2) : Plane) := by
  change normalRadius • (Circle.exp (normalAngle negative (1/2) q.1 q.2) : Plane) = _
  have he : normalAngle negative (1/2) q.1 q.2 = Real.pi/2+q.2 := by
    unfold normalAngle BoundaryPeriodicOutside.smoothstep
    ring
  rw [he]

theorem cocore_middle_eq_outside (negative : Bool) (q : Transverse) :
    cocore negative (middleCocore negative q) = (outsideFamily negative (halfTime,q) : Space negative) := by
  apply congrArg (outsideInclusion negative)
  apply Prod.ext
  · apply Subtype.ext
    apply Complex.ext
    · change (imaginaryPoint _).re = (BoundaryPeriodicOutside.gamma (1/2) q.1).re
      rw [imaginaryPoint_re]
      exact (gamma_re_eq_zero_iff (by norm_num) q.1).mpr rfl |>.symm
    · exact imaginaryPoint_im _
  · rfl

theorem periodicFamily_crossingTime (negative : Bool) (q : Transverse) :
    (periodicFamily negative (crossingTime,q) : Space negative) =
      cocore negative (middleCocore negative q) := by
  have h := BoundaryPeriodicSeamInjectivity.periodicFamily_outside_time negative halfTime q
  have he : ((1-(halfTime:ℝ)/2:ℝ):loopCircle) = crossingTime := by congr 1; norm_num
  rw [he] at h
  exact (congrArg Subtype.val h).trans (cocore_middle_eq_outside negative q).symm

theorem continuous_middleCocore (negative : Bool) : Continuous (middleCocore negative) := by
  have h : Continuous (fun q : Transverse => outsidePoint negative halfTime q) :=
    (continuous_outsidePoint negative).comp (continuous_const.prodMk continuous_id)
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact Complex.continuous_im.comp (continuous_subtype_val.comp (continuous_fst.comp h))
  · exact continuous_snd.comp h

/-- Every point of the full closed normal disk meets the co-core at the
same base time, with no assumption on its real or imaginary part. -/
theorem tube_mem_cutSet_iff (negative : Bool) (θ : loopCircle)
    (w : closedBall (0 : Plane) (ExplicitPeriodicTube.radius negative)) :
    (ExplicitPeriodicTube.tube negative (θ,w) : Space negative) ∈ cutSet negative ↔ θ = crossingTime := by
  rw [ExplicitPeriodicTube.tube_apply]
  exact periodicFamily_mem_cutSet_iff negative θ _

def tubeCutDisk (negative : Bool) :
    C(closedBall (0 : Plane) (ExplicitPeriodicTube.radius negative),Cocore) :=
  ⟨fun w => middleCocore negative
      (ExplicitPeriodicTube.transverseCoordinates (ExplicitPeriodicTube.radius_lt_width negative) w),
    (continuous_middleCocore negative).comp
      (ExplicitPeriodicTube.continuous_transverseCoordinates (ExplicitPeriodicTube.radius_lt_width negative))⟩

theorem tube_crossingTime (negative : Bool)
    (w : closedBall (0 : Plane) (ExplicitPeriodicTube.radius negative)) :
    (ExplicitPeriodicTube.tube negative (crossingTime,w) : Space negative) =
      cocore negative (tubeCutDisk negative w) := by
  rw [ExplicitPeriodicTube.tube_apply]
  exact periodicFamily_crossingTime negative _

theorem isClosedEmbedding_tubeCutDisk (negative : Bool) : IsClosedEmbedding (tubeCutDisk negative) := by
  apply (tubeCutDisk negative).continuous.isClosedEmbedding
  intro w v h
  have he : ExplicitPeriodicTube.tube negative (crossingTime,w) =
      ExplicitPeriodicTube.tube negative (crossingTime,v) := by
    apply Subtype.ext
    rw [tube_crossingTime, tube_crossingTime, h]
  exact congrArg Prod.snd ((ExplicitPeriodicTube.isClosedEmbedding_tube negative).injective he)

theorem tubeCutDisk_height (negative : Bool)
    (w : closedBall (0 : Plane) (ExplicitPeriodicTube.radius negative)) :
    ((tubeCutDisk negative w).1 : ℝ) =
      (7/16 : ℝ)*Real.cos ((w:Plane).re/2) - (w:Plane).re/4 :=
  middleCocore_height negative _

theorem tubeCutDisk_normal (negative : Bool)
    (w : closedBall (0 : Plane) (ExplicitPeriodicTube.radius negative)) :
    ((tubeCutDisk negative w).2 : Plane) =
      normalRadius • (Circle.exp (Real.pi/2+(w:Plane).im) : Plane) :=
  middleCocore_normal negative _

theorem tubeCutDisk_mem_boundary (negative : Bool)
    (w : closedBall (0 : Plane) (ExplicitPeriodicTube.radius negative)) :
    cocore negative (tubeCutDisk negative w) ∈ boundarySet negative := by
  rw [← tube_crossingTime]
  exact (ExplicitPeriodicTube.tube negative (crossingTime,w)).property

/-- Exact intersection of the entire closed solid torus with the co-core. -/
theorem tube_intersection_cutSet (negative : Bool) :
    range (fun p : ExplicitPeriodicTube.SolidTorus negative =>
      (ExplicitPeriodicTube.tube negative p : Space negative)) ∩ cutSet negative =
      range (fun w => cocore negative (tubeCutDisk negative w)) := by
  ext p
  constructor
  · rintro ⟨⟨⟨θ,w⟩,rfl⟩,h⟩
    have ht := (tube_mem_cutSet_iff negative θ w).mp h
    subst θ
    exact ⟨w,(tube_crossingTime negative w).symm⟩
  · rintro ⟨w,rfl⟩
    refine ⟨⟨(crossingTime,w),tube_crossingTime negative w⟩,?_⟩
    exact ⟨tubeCutDisk negative w,rfl⟩

/-- Actual first-order readings in the same coordinates, not assigned signs. -/
theorem hasDerivAt_cut_height : HasDerivAt
    (fun u => (BoundaryPeriodicOutside.gamma (1/2) u).im) (-1/4) 0 := by
  convert BoundaryPeriodicOutside.hasDerivAt_transverse_y (1/2) using 1; norm_num [BoundaryPeriodicOutside.hump]

theorem hasDerivAt_core_crossing : HasDerivAt
    (fun t => (BoundaryPeriodicOutside.gamma t 0).re) (-3) (1/2) := by
  convert BoundaryPeriodicOutside.hasDerivAt_core_x (1/2) using 1; norm_num [BoundaryPeriodicOutside.hump]

/-- The actual positively parametrized second circle arc reverses the
outside arc: its real co-orientation derivative is +6, not -3. -/
theorem hasDerivAt_positive_circle_crossing : HasDerivAt
    (fun θ => (BoundaryPeriodicOutside.gamma (2-2*θ) 0).re) 6 (3/4) := by
  have hg := (hasDerivAt_const (3/4 : ℝ) 2).sub ((hasDerivAt_id (3/4 : ℝ)).const_mul 2)
  have h := (BoundaryPeriodicOutside.hasDerivAt_core_x (2-2*(3/4 : ℝ))).comp (3/4) hg
  convert h using 1
  · rfl
  · norm_num [BoundaryPeriodicOutside.hump]

end Poincare4D.ActualParentKirbyBridge
