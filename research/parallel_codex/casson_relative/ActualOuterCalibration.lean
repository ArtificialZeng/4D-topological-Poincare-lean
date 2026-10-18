import FiniteSingleCancellation

/-!
Immediate consuming target: `no_realLinear_base_normalization` below.
This investigates the existing cancellation on the actual quotient. It does
not assert that the complete outer pair is unknotted or that it is knotted.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualOuterCalibration
open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open ActualParentKirbyBridge ReferenceCancellation

/- Immediate consumer: `parentCoordinates_cocore`.
The foot identification already fixes the entire co-core parameter. -/
theorem parentComparison_cocore (negative : Bool) (p : Cocore) :
    SingleKinkCancellation.parentComparison negative (cocore negative p) =
      StandardSliceCut.fold (by norm_num : (0 : ℝ) < 1 / 2)
        (StandardSliceCut.feet (1 / 2) false
          ((CoreExplicitCancellation.footCoordinates negative
            (by norm_num) (by norm_num)
            (SingleKinkCancellation.reference_margin negative)).symm
              (CocoreStandardAttachment.normalized negative p))) := by
  change CoreExplicitCancellation.foldHomeomorph negative _ _ _
    (StandardFoldComparison.actualHomeomorph negative (cocore negative p)) = _
  rw [StandardFoldComparison.actualHomeomorph_cocore,
    CoreExplicitCancellation.foldHomeomorph_projection]
  rw [SliceFoldComparison.symm_feet
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (ExplicitPeriodicTube.radius_pos negative)
    (CoreExplicitCancellation.cutBallHomeomorph negative
      (by norm_num) (by norm_num) (SingleKinkCancellation.reference_margin negative))
    (CoreExplicitCancellation.footCoordinates negative
      (by norm_num) (by norm_num) (SingleKinkCancellation.reference_margin negative))
    (CoreExplicitCancellation.cutBallHomeomorph_feet negative
      (by norm_num) (by norm_num) (SingleKinkCancellation.reference_margin negative))]
  exact StandardSliceCut.ballFold_feet _ _ _ _

/- Immediate consumer: `cancellation_cocore_base`.
The reference coordinates of the image retain the normalized whole foot. -/
theorem parentCoordinates_cocore (negative : Bool) (p : Cocore) :
    parentCoordinates (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (ExplicitPeriodicTube.radius_pos negative)
      (SingleKinkCancellation.reference_margin negative)
      (SingleKinkCancellation.parentComparison negative (cocore negative p)) =
        ((1, (CocoreStandardAttachment.normalized negative p).1),
          (CocoreStandardAttachment.normalized negative p).2) := by
  rw [parentComparison_cocore]
  simp only [parentCoordinates, Homeomorph.trans_apply, StandardSliceCut.coordinates_fold,
    StandardSliceCut.feet, ContinuousMap.coe_mk]
  change ((StandardSliceCut.phaseTime 0,
    ((CoreExplicitCancellation.footCoordinates negative
      (by norm_num) (by norm_num)
      (SingleKinkCancellation.reference_margin negative))
        ((CoreExplicitCancellation.footCoordinates negative
          (by norm_num) (by norm_num)
          (SingleKinkCancellation.reference_margin negative)).symm
            (CocoreStandardAttachment.normalized negative p))).1),
    ((CoreExplicitCancellation.footCoordinates negative
      (by norm_num) (by norm_num)
      (SingleKinkCancellation.reference_margin negative))
        ((CoreExplicitCancellation.footCoordinates negative
          (by norm_num) (by norm_num)
          (SingleKinkCancellation.reference_margin negative)).symm
            (CocoreStandardAttachment.normalized negative p))).2) = _
  rw [Homeomorph.apply_symm_apply]
  apply Prod.ext
  · apply Prod.ext
    · change StandardSliceCut.phaseTime 0 = 1
      simp [StandardSliceCut.phaseTime, FiniteOuterTorusTwist.phaseCoordinate_real]
    · rfl
  · rfl

/- Immediate consumer: `cancellation_outerEnd_base`.
This is a formula on the original co-core,
including every normal parameter. -/
theorem cancellation_cocore_base (negative : Bool) {r : ℝ} (hr : 0 < r)
    (hle : r ≤ ExplicitPeriodicTube.radius negative) (p : Cocore) :
    ((SingleKinkCancellation.cancellation negative
      hr hle
      (adjunctionLower (i := attachingInclusion r)
        (SingleKinkCancellation.restrictedTube negative hle)
        (cocore negative p))).1 : ℂ) =
      ((2 - ((parentCoordinates (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        hr (SingleKinkCancellation.restricted_reference_margin negative hr hle)
        (SingleKinkCancellation.parentComparison negative (cocore negative p))).1.2 : ℝ) : ℝ) : ℂ) := by
  rw [SingleKinkCancellation.cancellation_parent,
    ReferenceCancellation.referenceCancellation_parent]
  have hphase := congrArg (fun q => q.1.1) (parentCoordinates_cocore negative p)
  have hphase' : (parentCoordinates (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      hr (SingleKinkCancellation.restricted_reference_margin negative hr hle)
      (SingleKinkCancellation.parentComparison negative (cocore negative p))).1.1 = 1 :=
    hphase
  change (((2 - _ : ℝ) : ℂ) *
    ((parentCoordinates _ _ hr _
      (SingleKinkCancellation.parentComparison negative (cocore negative p))).1.1 : ℂ)) = _
  rw [hphase']
  simp

/- Immediate consumer: `correctedEnd_to_cocore`.
Both complete end disks of the same outer solid torus are retained. -/
def finiteOuterEnd (upper : Bool)
    (w : closedBall (0 : GlobalSelfPlumbing.Plane) GlobalSelfPlumbing.normalRadius) :
    FiniteKinkPorts.OuterTorus 1 :=
  (⟨imaginaryPoint (if upper then 8 else -8), by
    rw [mem_sphere_zero_iff_norm, norm_imaginaryPoint]
    cases upper <;> norm_num [FiniteKinkPorts.outerRadius]⟩, w)

/- Immediate consumer: `cancellation_outerEnd_base`.
No normal twist has been discarded, including on the boundary circle. -/
theorem correctedEnd_to_cocore (sign : Fin 1 → Bool) (upper : Bool)
    (w : closedBall (0 : GlobalSelfPlumbing.Plane) GlobalSelfPlumbing.normalRadius) :
    CoreFramedTubeBridge.SingleKink.homeomorph sign
      (FiniteCorrectedOuterMark.correctedMark sign (finiteOuterEnd upper w)) =
        cocore (sign 0)
          (⟨if upper then 3 else -3, by cases upper <;> norm_num⟩,
            (FiniteCorrectedOuterMark.markingTwist sign (finiteOuterEnd upper w)).2) := by
  rw [FiniteSingleCancellation.homeomorph_correctedMark]
  apply congrArg (GlobalSelfPlumbing.outsideInclusion (sign 0))
  apply Prod.ext
  · apply Subtype.ext
    change ((FiniteSingleCancellation.outerCoordinates
      (FiniteCorrectedOuterMark.markingTwist sign (finiteOuterEnd upper w))).1 : ℂ) = _
    rw [FiniteSingleCancellation.outerCoordinates_base,
      FiniteCorrectedOuterMark.markingTwist_base]
    cases upper <;> simp [finiteOuterEnd, cocoreOutside, imaginaryPoint] <;> ring
  · rfl

/- Immediate consumer: `no_realLinear_base_normalization`.
This formula applies to every point in BOTH whole end disks, in the exact
finite filled quotient used by `FiniteSingleCancellation.cancellationBall`.
-/
theorem cancellation_outerEnd_base (sign : Fin 1 → Bool) (upper : Bool)
    (w : closedBall (0 : GlobalSelfPlumbing.Plane) GlobalSelfPlumbing.normalRadius) :
    let z : ℂ := ((FiniteSingleCancellation.cancellation sign
      (CoreFramedTubeBridge.parentInclusion sign
        FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns
        (FiniteCorrectedOuterMark.correctedMark sign (finiteOuterEnd upper w)))).1 : ℂ)
    z.im = 0 ∧ 1 ≤ z.re := by
  dsimp only
  rw [FiniteSingleCancellation.cancellation_parent, correctedEnd_to_cocore,
    cancellation_cocore_base]
  simp only [Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨trivial, by
    have ht := (parentCoordinates (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (FiniteSingleCancellation.tubeRadius_pos sign)
      (SingleKinkCancellation.restricted_reference_margin (sign 0)
        (FiniteSingleCancellation.tubeRadius_pos sign)
        (FiniteSingleCancellation.tubeRadius_le sign))
      (SingleKinkCancellation.parentComparison (sign 0)
        (cocore (sign 0)
          (⟨if upper then 3 else -3, by cases upper <;> norm_num⟩,
            (FiniteCorrectedOuterMark.markingTwist sign (finiteOuterEnd upper w)).2)))).1.2.property.2
    linarith⟩

/-- A concrete obstruction to finishing the existing cancellation by any
real-linear base-coordinate normalization (and any choice of normal map).
This does NOT obstruct an arbitrary ambient four-ball homeomorphism. -/
theorem no_realLinear_base_normalization (sign : Fin 1 → Bool) :
    ¬ ∃ L : ℂ →ₗ[ℝ] ℂ, ∀ a : FiniteKinkPorts.OuterTorus 1,
      L ((FiniteSingleCancellation.cancellation sign
        (CoreFramedTubeBridge.parentInclusion sign
          FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns
          (FiniteCorrectedOuterMark.correctedMark sign a))).1 : ℂ) = (a.1 : ℂ) := by
  rintro ⟨L, hL⟩
  let w := GlobalPlumbingCore.normalZero
  let zp : ℂ := ((FiniteSingleCancellation.cancellation sign
    (CoreFramedTubeBridge.parentInclusion sign
      FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns
      (FiniteCorrectedOuterMark.correctedMark sign (finiteOuterEnd true w)))).1 : ℂ)
  let zm : ℂ := ((FiniteSingleCancellation.cancellation sign
    (CoreFramedTubeBridge.parentInclusion sign
      FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns
      (FiniteCorrectedOuterMark.correctedMark sign (finiteOuterEnd false w)))).1 : ℂ)
  have hp : zp.im = 0 ∧ 1 ≤ zp.re := cancellation_outerEnd_base sign true w
  have hm : zm.im = 0 ∧ 1 ≤ zm.re := cancellation_outerEnd_base sign false w
  have hzp : zp = zp.re • (1 : ℂ) := by
    apply Complex.ext <;> simp [hp.1]
  have hzm : zm = zm.re • (1 : ℂ) := by
    apply Complex.ext <;> simp [hm.1]
  have hep : zp.re * (L 1).im = 8 := by
    have h := congrArg Complex.im (hL (finiteOuterEnd true w))
    change (L zp).im = (imaginaryPoint 8).im at h
    rw [imaginaryPoint_im] at h
    rw [hzp, map_smul] at h
    simpa using h
  have hem : zm.re * (L 1).im = -8 := by
    have h := congrArg Complex.im (hL (finiteOuterEnd false w))
    change (L zm).im = (imaginaryPoint (-8)).im at h
    rw [imaginaryPoint_im] at h
    rw [hzm, map_smul] at h
    simpa using h
  have hc : 0 < (L 1).im := by
    by_contra h
    have hn := mul_nonpos_of_nonneg_of_nonpos (by linarith [hp.2] : 0 ≤ zp.re)
      (le_of_not_gt h)
    linarith
  have hpos := mul_pos (by linarith [hm.2] : 0 < zm.re) hc
  linarith

/- Immediate consumer: `rescaledCancellation_not_marked`.
This is the concrete first attempted extension of the existing ball map:
rescale the two already constructed bidisk factors to the target radii. -/
def rescaledCancellation (sign : Fin 1 → Bool) :
    FiniteSingleCancellation.Filled sign ≃ₜ
      closedBall (0 : GlobalSelfPlumbing.Plane) (FiniteKinkPorts.outerRadius 1) ×
        closedBall (0 : GlobalSelfPlumbing.Plane) GlobalSelfPlumbing.normalRadius :=
  (FiniteSingleCancellation.cancellation sign).trans
    ((BoundaryTubeMarking.diskScale 2 (FiniteKinkPorts.outerRadius 1)
      (by norm_num) (FiniteKinkPorts.outerRadius_pos 1)).prodCongr
        (BoundaryTubeMarking.diskScale (FiniteSingleCancellation.tubeRadius sign)
          GlobalSelfPlumbing.normalRadius
          (FiniteSingleCancellation.tubeRadius_pos sign) (by norm_num)))

/-- The concrete rescaled whole-space homeomorphism fails the requested
complete corrected marking. This is a failed map, not a counterexample to
existence of some other relative pair homeomorphism. -/
theorem rescaledCancellation_not_marked (sign : Fin 1 → Bool) :
    ¬ ∀ a : FiniteKinkPorts.OuterTorus 1,
      rescaledCancellation sign
        (CoreFramedTubeBridge.parentInclusion sign
          FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns
          (FiniteCorrectedOuterMark.correctedMark sign a)) =
        (⟨a.1.val, sphere_subset_closedBall a.1.property⟩, a.2) := by
  intro h
  apply no_realLinear_base_normalization sign
  refine ⟨(FiniteKinkPorts.outerRadius 1 / 2 : ℝ) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ), ?_⟩
  intro a
  have he := congrArg (fun p => (p.1 : ℂ)) (h a)
  exact he

end Poincare4D.ActualOuterCalibration
