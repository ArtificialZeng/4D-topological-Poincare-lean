import Poincare4D.CutParentBall

/-! The complete original outer marking in the explicit cut-cross ball.
This records actual normalized long-axis bands before any unspecified sphere
straightening. It does not assert that the cancelled outer marking is unknotted. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CoreExplicitCancellation
open Set Metric Topology
open GlobalSelfPlumbing ActualParentKirbyBridge ParentHalfOutsideCollar

abbrev OuterHalf (b : Bool) :=
  {a : OuterTorus // sideCondition b (a.1 : Plane)}

def outerHalfOutside (b : Bool) : C(OuterHalf b, halfOutside b) where
  toFun a := ⟨outerMarkOutside a.val, a.property⟩
  continuous_toFun :=
    (continuous_outerMarkOutside.comp continuous_subtype_val).subtype_mk _

def cutOuterHalf (negative b : Bool) : C(OuterHalf b, CutSpace negative) :=
  (cutLower negative).comp
    ⟨fun a => ⟨b, outerHalfOutside b a⟩,
      continuous_sigmaMk.comp (outerHalfOutside b).continuous⟩

theorem fold_cutOuterHalf (negative b : Bool) (a : OuterHalf b) :
    fold negative (cutOuterHalf negative b a) = outerMark negative a.val := rfl

/-- On the actual outside circular boundary, the translated point is on
the frontier of the shifted half-disk, including both cut-plane endpoints. -/
theorem outer_vector_mem_frontier (b : Bool) (a : OuterHalf b) :
    (a.val.1 : Plane) - GlobalSelfPlumbing.center b ∈ frontier (shiftedHalf b) := by
  rw [(isClosed_shiftedHalf b).frontier_eq]
  have he : GlobalSelfPlumbing.center b +
      ((a.val.1 : Plane) - GlobalSelfPlumbing.center b) = (a.val.1 : Plane) := by abel
  refine ⟨(mem_shiftedHalf b _).mpr ?_, ?_⟩
  · rw [he]
    exact ⟨(mem_sphere_zero_iff_norm.mp a.val.1.property).le, a.property⟩
  · intro hi
    have hsub : shiftedHalf b ⊆ closedBall (-GlobalSelfPlumbing.center b) 3 :=
      fun _ h => h.1
    have hh := interior_mono hsub hi
    rw [interior_closedBall _ (by norm_num : (3 : ℝ) ≠ 0), mem_ball] at hh
    have hd : dist ((a.val.1 : Plane) - GlobalSelfPlumbing.center b)
        (-GlobalSelfPlumbing.center b) = 3 := by
      rw [dist_eq_norm, sub_neg_eq_add,
        show (a.val.1 : Plane) - GlobalSelfPlumbing.center b +
          GlobalSelfPlumbing.center b = (a.val.1 : Plane) by abel]
      exact mem_sphere_zero_iff_norm.mp a.val.1.property
    exact (ne_of_lt hh) hd

theorem gauge_outer_vector (b : Bool) (a : OuterHalf b) :
    gauge (shiftedHalf b) ((a.val.1 : Plane) - GlobalSelfPlumbing.center b) = 1 :=
  (gauge_eq_one_iff_mem_frontier (convex_shiftedHalf b)
    (shiftedHalf_mem_nhds b)).mpr (outer_vector_mem_frontier b a)

theorem outer_vector_norm_pos (b : Bool) (a : OuterHalf b) :
    0 < ‖(a.val.1 : Plane) - GlobalSelfPlumbing.center b‖ := by
  apply (by norm_num : 0 < portRadius).trans_le
  simpa only [dist_eq_norm, outerMarkOutside] using
    outsideBase_dist_center (outerMarkOutside a.val).1 b

/-- The entire circular outer boundary, not merely its center line, is
the outer time-one face of the same actual half-outside collar. -/
theorem halfInverse_outer_time (b : Bool) (a : OuterHalf b) :
    ((halfCollarHomeomorph b).symm (outerHalfOutside b a)).2 = 1 := by
  apply Subtype.ext
  rw [halfCollarHomeomorph_symm_time]
  have hg : gauge (shiftedHalf b)
      (((halfCollarHomeomorph b).symm (outerHalfOutside b a)).1.1 : Plane) =
        portRadius / ‖(a.val.1 : Plane) - GlobalSelfPlumbing.center b‖ := by
    rw [halfCollarHomeomorph_symm_base]
    change gauge (shiftedHalf b)
      ((portRadius / ‖(a.val.1 : Plane) - GlobalSelfPlumbing.center b‖) •
        ((a.val.1 : Plane) - GlobalSelfPlumbing.center b)) = _
    rw [gauge_smul_of_nonneg (by positivity), gauge_outer_vector, smul_eq_mul, mul_one]
  have hr : roof b ((halfCollarHomeomorph b).symm (outerHalfOutside b a)).1.1 =
      ‖(a.val.1 : Plane) - GlobalSelfPlumbing.center b‖ / portRadius := by
    rw [roof, hg, inv_div]
  rw [hr]
  change (‖(a.val.1 : Plane) - GlobalSelfPlumbing.center b‖ / portRadius - 1) /
    (‖(a.val.1 : Plane) - GlobalSelfPlumbing.center b‖ / portRadius - 1) = 1
  exact div_self (by
    have h := roof_gt_one b
      ((halfCollarHomeomorph b).symm (outerHalfOutside b a)).1.1
    rw [hr] at h
    linarith)

def outerBandVector (negative b : Bool) (a : OuterHalf b) : KinkyPlumbing.Ambient :=
  let v := (a.val.1 : Plane) - GlobalSelfPlumbing.center b
  let q := (‖v‖⁻¹ • v, (a.val.2 : Plane))
  if b then KinkyPlumbing.signedSwap negative q else q

/-- Explicit whole-band coordinates in the same cut crossing. Both half
labels, every base angle, and every closed normal parameter are retained. -/
theorem cutCross_outerHalf (negative b : Bool) (a : OuterHalf b) :
    (CutParentCross.cutCrossHomeomorph negative (cutOuterHalf negative b a) :
      KinkyPlumbing.Ambient) = outerBandVector negative b a := by
  let p := (halfCollarHomeomorph b).symm (outerHalfOutside b a)
  have he : outerHalfOutside b a = halfCollarHomeomorph b p :=
    ((halfCollarHomeomorph b).apply_symm_apply _).symm
  change (CutParentCross.cutCrossHomeomorph negative
    (cutLower negative ⟨b, outerHalfOutside b a⟩) : KinkyPlumbing.Ambient) = _
  rw [he, CutParentCross.cutCrossHomeomorph_collar_coordinates]
  have ht : (p.2 : ℝ) = 1 := congrArg Subtype.val (halfInverse_outer_time b a)
  have hp : (p.1.1 : Plane) =
      (portRadius / ‖(a.val.1 : Plane) - GlobalSelfPlumbing.center b‖) •
        ((a.val.1 : Plane) - GlobalSelfPlumbing.center b) :=
    halfCollarHomeomorph_symm_base b (outerHalfOutside b a)
  have hn : p.1.2 = a.val.2 :=
    halfCollarHomeomorph_symm_normal b (outerHalfOutside b a)
  rw [ht, hp, hn]
  have hs : (1 + 3 * (1 : ℝ)) *
      (portRadius / ‖(a.val.1 : Plane) - GlobalSelfPlumbing.center b‖) =
        ‖(a.val.1 : Plane) - GlobalSelfPlumbing.center b‖⁻¹ := by
    norm_num [portRadius, div_eq_mul_inv]
    ring
  simp only [outerBandVector, smul_smul, hs]

theorem crossGauge_outerBandVector (negative b : Bool) (a : OuterHalf b) :
    ClosedCrossBall.crossGauge normalRadius 1 (outerBandVector negative b a) = 1 := by
  have hl : ‖‖(a.val.1 : Plane) - GlobalSelfPlumbing.center b‖⁻¹ •
      ((a.val.1 : Plane) - GlobalSelfPlumbing.center b)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (outer_vector_norm_pos b a).ne']
  have hg := ClosedCrossBall.crossGauge_outer_left
    (by norm_num : 0 < normalRadius) (by norm_num : normalRadius ≤ (1 : ℝ))
    (‖(a.val.1 : Plane) - GlobalSelfPlumbing.center b‖⁻¹ •
      ((a.val.1 : Plane) - GlobalSelfPlumbing.center b), (a.val.2 : Plane))
    hl (mem_closedBall_zero_iff.mp a.val.2.property)
  cases b
  · exact hg
  · exact (ClosedCrossBall.crossGauge_signedSwap normalRadius 1 negative _).trans hg

/-- A fully explicit whole-band formula on the SAME original cut four-ball.
It precedes the later ambient dumbbell straightening and hence contains no
uncomputed ambient-homeomorphism image of the outer marking. -/
theorem cutBall_outerHalf (negative b : Bool) (a : OuterHalf b) :
    (CutParentBall.homeomorph negative (cutOuterHalf negative b a) : CutParentBall.E4) =
      ‖ClosedCrossBall.coordinates (outerBandVector negative b a)‖⁻¹ •
        ClosedCrossBall.coordinates (outerBandVector negative b a) := by
  rw [CutParentBall.homeomorph_apply, cutCross_outerHalf]
  exact ClosedCrossBall.radialMap_boundary_formula normalRadius 1 _
    (crossGauge_outerBandVector negative b a)

def outerEnd (upper : Bool) (w : closedBall (0 : Plane) normalRadius) : OuterTorus :=
  (⟨imaginaryPoint (if upper then 3 else -3), by
    rw [mem_sphere_zero_iff_norm, norm_imaginaryPoint]
    cases upper <;> norm_num⟩, w)

def outerHalfEnd (b upper : Bool) (w : closedBall (0 : Plane) normalRadius) :
    OuterHalf b :=
  ⟨outerEnd upper w, by
    change sideCondition b (imaginaryPoint _)
    cases b <;> simp [sideCondition, imaginaryPoint_re]⟩

/-- Both whole normal disks at the ends of each outer band are the actual
height ±3 disks of the corresponding complete co-core, with unchanged w. -/
theorem cutOuterHalf_end (negative b upper : Bool)
    (w : closedBall (0 : Plane) normalRadius) :
    cutOuterHalf negative b (outerHalfEnd b upper w) =
      cutCocore negative b
        (⟨if upper then 3 else -3, by cases upper <;> norm_num⟩, w) := rfl

theorem cutOuterHalf_mem_ownCocore_iff (negative b : Bool) (a : OuterHalf b) :
    cutOuterHalf negative b a ∈ range (cutCocore negative b) ↔
      (a.val.1 : Plane).re = 0 := by
  constructor
  · rintro ⟨q, hq⟩
    have hf := congrArg (fold negative) hq
    rw [fold_cutCocore, fold_cutOuterHalf] at hf
    exact (outsideInclusion_mem_cutSet_iff negative (outerMarkOutside a.val)).mp ⟨q, hf⟩
  · intro hz
    obtain ⟨q, hq⟩ := (show outerMarkOutside a.val ∈ range cocoreOutside by
      rw [range_cocoreOutside]
      exact hz)
    refine ⟨q, ?_⟩
    apply congrArg (cutLower negative)
    apply congrArg (Sigma.mk b)
    apply Subtype.ext
    exact hq

end Poincare4D.CoreExplicitCancellation
