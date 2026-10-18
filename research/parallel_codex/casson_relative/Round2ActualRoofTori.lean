import Round2ActualOuterLift

/-!
Immediate geometric consumer: unknotting the full outer torus after the actual
one-kink filling. The statements here expose the two whole coordinate solid
tori made from the ORIGINAL bands and their ORIGINAL complete co-core feet.
No replacement quotient, seam model, or assumed ambient comparison is used.
The filled full setwise pair remains unproved.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.Round2ActualRoofTori
open Set Metric Topology
open DifferentialGeometry.Topology
open GlobalSelfPlumbing ActualParentKirbyBridge ParentHalfOutsideCollar
open CoreExplicitCancellation

/- Immediate consumer: `range_roofBand`.
On the literal convex half-disk, its roof consists exactly of the original
outer circle and original cutting diameter. -/
private theorem frontier_split (b : Bool) (v : Plane)
    (hv : v ∈ frontier (shiftedHalf b)) :
    ‖GlobalSelfPlumbing.center b + v‖ = 3 ∨
      (GlobalSelfPlumbing.center b + v).re = 0 := by
  have hm : v ∈ shiftedHalf b := (isClosed_shiftedHalf b).frontier_subset hv
  have hmem := (mem_shiftedHalf b v).mp hm
  by_contra h
  push Not at h
  have hn : ‖GlobalSelfPlumbing.center b + v‖ < 3 := lt_of_le_of_ne hmem.1 h.1
  have hi : v ∈ interior (shiftedHalf b) := by
    cases b
    · have hr : 0 < (GlobalSelfPlumbing.center false + v).re :=
        lt_of_le_of_ne hmem.2 (Ne.symm h.2)
      apply mem_interior.mpr
      refine ⟨{z : Plane | ‖GlobalSelfPlumbing.center false + z‖ < 3 ∧
        0 < (GlobalSelfPlumbing.center false + z).re}, ?_, ?_, hn, hr⟩
      · intro z hz
        exact (mem_shiftedHalf false z).mpr ⟨hz.1.le, hz.2.le⟩
      · exact (isOpen_lt (continuous_const.add continuous_id).norm continuous_const).inter
          (isOpen_lt continuous_const
            (Complex.continuous_re.comp (continuous_const.add continuous_id)))
    · have hr : (GlobalSelfPlumbing.center true + v).re < 0 :=
        lt_of_le_of_ne hmem.2 h.2
      apply mem_interior.mpr
      refine ⟨{z : Plane | ‖GlobalSelfPlumbing.center true + z‖ < 3 ∧
        (GlobalSelfPlumbing.center true + z).re < 0}, ?_, ?_, hn, hr⟩
      · intro z hz
        exact (mem_shiftedHalf true z).mpr ⟨hz.1.le, hz.2.le⟩
      · exact (isOpen_lt (continuous_const.add continuous_id).norm continuous_const).inter
          (isOpen_lt (Complex.continuous_re.comp (continuous_const.add continuous_id))
            continuous_const)
  exact hv.2 hi

/- Immediate consumer: `range_roofBand`.
The whole co-core foot, including its normal disk edge, is a roof face. -/
private theorem cocore_vector_frontier (b : Bool) (p : Cocore) :
    imaginaryPoint p.1 - GlobalSelfPlumbing.center b ∈ frontier (shiftedHalf b) := by
  rw [(isClosed_shiftedHalf b).frontier_eq]
  refine ⟨?_, ?_⟩
  · apply (mem_shiftedHalf b _).mpr
    rw [add_sub_cancel]
    refine ⟨?_, ?_⟩
    · rw [norm_imaginaryPoint, abs_le]
      exact p.1.property
    · cases b <;> simp [sideCondition, imaginaryPoint_re]
  · intro hi
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hi
    let d : ℝ := if b then ε / 2 else -(ε / 2)
    have hd : dist (imaginaryPoint p.1 - GlobalSelfPlumbing.center b + (d : ℂ))
        (imaginaryPoint p.1 - GlobalSelfPlumbing.center b) < ε := by
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
      dsimp [d]
      cases b <;> simp [abs_of_pos (half_pos hε)] <;> linarith
    have hx := (mem_shiftedHalf b _).mp (interior_subset (hball hd))
    have hr := hx.2
    have he : GlobalSelfPlumbing.center b +
        (imaginaryPoint p.1 - GlobalSelfPlumbing.center b + (d : ℂ)) =
          imaginaryPoint p.1 + (d : ℂ) := by abel
    rw [he] at hr
    cases b <;> simp [sideCondition, imaginaryPoint_re, d] at hr <;> linarith

/- Immediate consumer: `range_roofBand`.
The actual inverse radial time is one on the full literal roof. -/
private theorem inverse_time_of_frontier (b : Bool) (p : halfOutside b)
    (hp : (p.val.1 : Plane) - GlobalSelfPlumbing.center b ∈ frontier (shiftedHalf b)) :
    ((halfCollarHomeomorph b).symm p).2 = 1 := by
  apply Subtype.ext
  rw [halfCollarHomeomorph_symm_time]
  have hg0 : gauge (shiftedHalf b) ((p.val.1 : Plane) - GlobalSelfPlumbing.center b) = 1 :=
    (gauge_eq_one_iff_mem_frontier (convex_shiftedHalf b)
      (shiftedHalf_mem_nhds b)).mpr hp
  have hg : gauge (shiftedHalf b)
      (((halfCollarHomeomorph b).symm p).1.1 : Plane) =
        portRadius / ‖(p.val.1 : Plane) - GlobalSelfPlumbing.center b‖ := by
    rw [halfCollarHomeomorph_symm_base]
    rw [gauge_smul_of_nonneg (by positivity), hg0, smul_eq_mul, mul_one]
  have hr : roof b ((halfCollarHomeomorph b).symm p).1.1 =
      ‖(p.val.1 : Plane) - GlobalSelfPlumbing.center b‖ / portRadius := by
    rw [roof, hg, inv_div]
  rw [hr]
  exact div_self (by
    have h := roof_gt_one b ((halfCollarHomeomorph b).symm p).1.1
    rw [hr] at h
    linarith)

/- Immediate consumers: `range_roofBand`, `roofBand_coordinates`.
The time-one face of the EXISTING actual half-outside collar. -/
def roofBand (negative b : Bool) : C(Torus, CutSpace negative) :=
  (cutLower negative).comp
    ⟨fun p => ⟨b, halfCollarHomeomorph b (p, 1)⟩,
      continuous_sigmaMk.comp ((halfCollarHomeomorph b).continuous.comp
        (continuous_id.prodMk continuous_const))⟩

/- Immediate consumer: `whole_roof_torus_coordinates`.
Every port angle and every closed normal parameter have the literal long-axis
solid-torus value in the same actual cut crossing. -/
theorem roofBand_coordinates (negative b : Bool) (p : Torus) :
    (CutParentCross.cutCrossHomeomorph negative (roofBand negative b p) :
      KinkyPlumbing.Ambient) =
        if b then KinkyPlumbing.signedSwap negative ((4 : ℝ) • (p.1 : Plane), (p.2 : Plane))
        else ((4 : ℝ) • (p.1 : Plane), (p.2 : Plane)) := by
  change (CutParentCross.cutCrossHomeomorph negative
    (cutLower negative ⟨b, halfCollarHomeomorph b (p, 1)⟩) : KinkyPlumbing.Ambient) = _
  rw [CutParentCross.cutCrossHomeomorph_collar_coordinates]
  norm_num

/- Immediate consumer: `whole_roof_torus_coordinates`.
This proves that the original full band together with its entire original
co-core foot is exactly the entire collar roof, with nothing else included. -/
theorem range_roofBand (negative b : Bool) :
    range (roofBand negative b) =
      range (cutOuterHalf negative b) ∪ range (cutCocore negative b) := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    let y := halfCollarHomeomorph b (p, 1)
    have hf : (y.val.1 : Plane) - GlobalSelfPlumbing.center b ∈ frontier (shiftedHalf b) := by
      apply (gauge_eq_one_iff_mem_frontier (convex_shiftedHalf b)
        (shiftedHalf_mem_nhds b)).mp
      rw [show (y.val.1 : Plane) = GlobalSelfPlumbing.center b + roof b p.1 • (p.1 : Plane)
        from halfCollarHomeomorph_one b p.1 p.2]
      rw [add_sub_cancel_left, gauge_smul_of_nonneg (roof_pos b p.1).le]
      change (gauge (shiftedHalf b) (p.1 : Plane))⁻¹ *
        gauge (shiftedHalf b) (p.1 : Plane) = 1
      exact inv_mul_cancel₀ (inv_pos.mp (roof_pos b p.1)).ne'
    have hs := frontier_split b _ hf
    rw [add_sub_cancel] at hs
    rcases hs with ho | hc
    · left
      let a : OuterTorus := (⟨y.val.1, mem_sphere_zero_iff_norm.mpr ho⟩, y.val.2)
      refine ⟨⟨a, y.property⟩, ?_⟩
      rfl
    · right
      obtain ⟨q, hq⟩ := (show y.val ∈ range cocoreOutside by
        rw [range_cocoreOutside]
        exact hc)
      refine ⟨q, ?_⟩
      apply congrArg (cutLower negative)
      apply congrArg (Sigma.mk b)
      exact Subtype.ext hq
  · rintro (⟨a, rfl⟩ | ⟨q, rfl⟩)
    · let y := outerHalfOutside b a
      let p := (halfCollarHomeomorph b).symm y
      have ht : p.2 = 1 := halfInverse_outer_time b a
      refine ⟨p.1, ?_⟩
      change cutLower negative ⟨b, halfCollarHomeomorph b (p.1, 1)⟩ =
        cutLower negative ⟨b, y⟩
      rw [← ht]
      exact congrArg (fun z => cutLower negative ⟨b, z⟩)
        ((halfCollarHomeomorph b).apply_symm_apply y)
    · let y : halfOutside b := (cocoreHalf b q).2
      let p := (halfCollarHomeomorph b).symm y
      have ht : p.2 = 1 := inverse_time_of_frontier b y (cocore_vector_frontier b q)
      refine ⟨p.1, ?_⟩
      change cutLower negative ⟨b, halfCollarHomeomorph b (p.1, 1)⟩ =
        cutLower negative ⟨b, y⟩
      rw [← ht]
      exact congrArg (fun z => cutLower negative ⟨b, z⟩)
        ((halfCollarHomeomorph b).apply_symm_apply y)

/-- Positive actual geometric prerequisite for the full filled-pair target:
each ORIGINAL outer band plus its complete original paired foot is literally
one of the two coordinate solid tori of the same cut crossing. The scale four
sends the complete port circle of radius one quarter to the unit circle.
This does not yet control the generator's framed band surgery between them. -/
theorem whole_roof_torus_coordinates (negative b : Bool) :
    (fun x : CutSpace negative =>
      (CutParentCross.cutCrossHomeomorph negative x : KinkyPlumbing.Ambient)) ''
        (range (cutOuterHalf negative b) ∪ range (cutCocore negative b)) =
      range (fun p : Torus => if b then
        KinkyPlumbing.signedSwap negative ((4 : ℝ) • (p.1 : Plane), (p.2 : Plane))
        else ((4 : ℝ) • (p.1 : Plane), (p.2 : Plane))) := by
  rw [← range_roofBand]
  rw [← range_comp]
  congr 1
  funext p
  exact roofBand_coordinates negative b p

/-- The full corrected torus of the SAME actual filled quotient, lifted into
the actual cut ball and completed by the two full paired feet, is exactly the
two literal coordinate solid tori. This is a concrete positive prerequisite
for the remaining framed band surgery, not a ball-pair recognition result. -/
theorem actual_filled_torus_coordinate_completion (sign : Fin 1 → Bool) :
    (fun x : CutSpace (sign 0) =>
      (CutParentCross.cutCrossHomeomorph (sign 0) x : KinkyPlumbing.Ambient)) ''
        ((Round2ActualOuterLift.cutToFilled sign ⁻¹'
          range (fun a : FiniteKinkPorts.OuterTorus 1 =>
            CoreFramedTubeBridge.parentInclusion sign
              FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns
              (FiniteCorrectedOuterMark.correctedMark sign a))) ∪
          range (cutCocore (sign 0) false) ∪ range (cutCocore (sign 0) true)) =
      range (fun p : Torus => ((4 : ℝ) • (p.1 : Plane), (p.2 : Plane))) ∪
        range (fun p : Torus => KinkyPlumbing.signedSwap (sign 0)
          ((4 : ℝ) • (p.1 : Plane), (p.2 : Plane))) := by
  rw [Round2ActualOuterLift.filled_full_outer_preimage]
  have hs : (range (cutOuterHalf (sign 0) false) ∪ range (cutOuterHalf (sign 0) true)) ∪
      range (cutCocore (sign 0) false) ∪ range (cutCocore (sign 0) true) =
      (range (cutOuterHalf (sign 0) false) ∪ range (cutCocore (sign 0) false)) ∪
        (range (cutOuterHalf (sign 0) true) ∪ range (cutCocore (sign 0) true)) := by
    ext x
    simp only [mem_union]
    tauto
  rw [hs, image_union, whole_roof_torus_coordinates, whole_roof_torus_coordinates]
  rfl

end Poincare4D.Round2ActualRoofTori
