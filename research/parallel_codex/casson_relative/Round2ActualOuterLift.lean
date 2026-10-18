import FiniteSingleCancellation
import OuterCutBands

/-!
Consumer: the still-unproved full setwise pair homeomorphism on
`FiniteSingleCancellation.Filled sign`.

This source identifies the entire actual lifted outer solid torus, including
its closed normal-disk edge, on the existing cut ball. It supplies actual
geometric data for a boundary-map construction; no ambient unknotting map is
assumed or concluded here.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.Round2ActualOuterLift
open Set Metric Topology
open DifferentialGeometry.Topology
open GlobalSelfPlumbing ActualParentKirbyBridge CoreExplicitCancellation

/- Immediate consumer: `full_outer_preimage`.
This checks the full parameter, including points on the normal disk edge. -/
theorem fold_outer_iff (negative : Bool) (x : CutSpace negative) (a : OuterTorus) :
    fold negative x = outerMark negative a ↔
      ∃ b : Bool, ∃ h : sideCondition b (a.1 : Plane),
        x = cutOuterHalf negative b ⟨a, h⟩ := by
  constructor
  · intro hx
    induction x using Quot.ind with
    | mk x =>
      cases x with
      | inl p =>
        exact (disjoint_left.mp (disjoint_outerMark_localInclusion negative)
          ⟨a, rfl⟩ ⟨p, hx⟩).elim
      | inr p =>
        have he : forgetHalf p = outerMarkOutside a :=
          (isClosedEmbedding_outsideInclusion negative).injective hx
        refine ⟨p.1, ?_, ?_⟩
        · have hp := p.2.property
          change sideCondition p.1 ((forgetHalf p).1 : Plane) at hp
          simpa only [he, outerMarkOutside] using hp
        · apply congrArg (cutLower negative)
          rcases p with ⟨b, p⟩
          apply congrArg (Sigma.mk b)
          exact Subtype.ext he
  · rintro ⟨b, h, rfl⟩
    exact fold_cutOuterHalf negative b ⟨a, h⟩

/- Immediate consumer: `filled_full_outer_preimage`.
No other cut-ball point is a representative of the retained outer torus. -/
theorem full_outer_preimage (negative : Bool) :
    fold negative ⁻¹' range (outerMark negative) =
      range (cutOuterHalf negative false) ∪ range (cutOuterHalf negative true) := by
  ext x
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, h, hx⟩ := (fold_outer_iff negative x a).mp ha.symm
    cases b
    · exact Or.inl ⟨⟨a, h⟩, hx.symm⟩
    · exact Or.inr ⟨⟨a, h⟩, hx.symm⟩
  · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
    all_goals exact ⟨a.val, (fold_cutOuterHalf negative _ a).symm⟩

/- Immediate consumer: `filled_outer_rim_preimage`.
The same statement keeps the entire boundary torus of the solid torus. -/
theorem outer_rim_preimage (negative : Bool) :
    fold negative ⁻¹'
      (outerMark negative '' {a : OuterTorus | ‖(a.2 : Plane)‖ = normalRadius}) =
      cutOuterHalf negative false ''
        {a : OuterHalf false | ‖(a.val.2 : Plane)‖ = normalRadius} ∪
      cutOuterHalf negative true ''
        {a : OuterHalf true | ‖(a.val.2 : Plane)‖ = normalRadius} := by
  ext x
  constructor
  · rintro ⟨a, ha, he⟩
    obtain ⟨b, h, hx⟩ := (fold_outer_iff negative x a).mp he.symm
    cases b
    · exact Or.inl ⟨⟨a, h⟩, ha, hx.symm⟩
    · exact Or.inr ⟨⟨a, h⟩, ha, hx.symm⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    all_goals exact ⟨a.val, ha, (fold_cutOuterHalf negative _ a).symm⟩

/- Immediate consumer: `sphereOuterHalf`.
Both whole solid bands, with their disk edges, lie in this same cut S³. -/
theorem outerHalf_mem_sphere (negative b : Bool) (a : OuterHalf b) :
    (CutParentBall.homeomorph negative (cutOuterHalf negative b a) : CutParentBall.E4) ∈
      sphere (0 : CutParentBall.E4) 1 := by
  rw [mem_sphere_zero_iff_norm, CutParentBall.homeomorph_apply,
    ClosedCrossBall.norm_radialMap (by norm_num : 0 < normalRadius) (by norm_num),
    cutCross_outerHalf]
  exact crossGauge_outerBandVector negative b a

/- Immediate consumer: `sphereOuterHalf_gluing`.
An actual boundary map into the existing cut ball's S³, without an unknown
ambient-homeomorphism image of the outer band. -/
def sphereOuterHalf (negative b : Bool) :
    C(OuterHalf b, sphere (0 : CutParentBall.E4) 1) :=
  ⟨fun a => ⟨CutParentBall.homeomorph negative (cutOuterHalf negative b a),
      outerHalf_mem_sphere negative b a⟩,
    (continuous_subtype_val.comp ((CutParentBall.homeomorph negative).continuous.comp
      (cutOuterHalf negative b).continuous)).subtype_mk _⟩

/- Immediate consumer: the boundary-map construction for the full pair.
The only cross-band identifications after actual folding are identical whole
outer parameters on the cut plane, not just their center-circle points. -/
theorem sphereOuterHalf_gluing (negative : Bool) (a : OuterHalf false)
    (c : OuterHalf true) :
    CutParentBall.ballFold negative
        ⟨sphereOuterHalf negative false a,
          sphere_subset_closedBall (sphereOuterHalf negative false a).property⟩ =
      CutParentBall.ballFold negative
        ⟨sphereOuterHalf negative true c,
          sphere_subset_closedBall (sphereOuterHalf negative true c).property⟩ ↔
      a.val = c.val := by
  change fold negative ((CutParentBall.homeomorph negative).symm
      (CutParentBall.homeomorph negative (cutOuterHalf negative false a))) =
    fold negative ((CutParentBall.homeomorph negative).symm
      (CutParentBall.homeomorph negative (cutOuterHalf negative true c))) ↔ _
  rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply,
    fold_cutOuterHalf, fold_cutOuterHalf]
  exact (isClosedEmbedding_outerMark negative).injective.eq_iff

/- Immediate consumer: `filled_full_outer_preimage`.
The map is the actual ball-fold, transported back to the finite parent and
then into the already cancelled explicit-tube filling. -/
def cutToFilled (sign : Fin 1 → Bool) :
    C(CutSpace (sign 0), FiniteSingleCancellation.Filled sign) :=
  (CoreFramedTubeBridge.parentInclusion sign
    FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns).comp
      ((⟨(CoreFramedTubeBridge.SingleKink.homeomorph sign).symm,
        (CoreFramedTubeBridge.SingleKink.homeomorph sign).symm.continuous⟩ :
          C(Space (sign 0), FiniteKinkPlumbing.Space sign)).comp
          (fold (sign 0)))

/- Immediate consumer: the actual full setwise pair target on `Filled sign`.
This is a positive whole-torus identification prerequisite, not a standardness
or a pointwise marking theorem. -/
theorem filled_full_outer_preimage (sign : Fin 1 → Bool) :
    cutToFilled sign ⁻¹'
      range (fun a : FiniteKinkPorts.OuterTorus 1 =>
        CoreFramedTubeBridge.parentInclusion sign
          FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns
          (FiniteCorrectedOuterMark.correctedMark sign a)) =
      range (cutOuterHalf (sign 0) false) ∪ range (cutOuterHalf (sign 0) true) := by
  rw [← full_outer_preimage]
  ext x
  constructor
  · rintro ⟨a, ha⟩
    have h := (CoreFramedTubeBridge.isClosedEmbedding_parentInclusion sign
      FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns).injective ha
    have h' := congrArg (CoreFramedTubeBridge.SingleKink.homeomorph sign) h
    change CoreFramedTubeBridge.SingleKink.homeomorph sign
      (FiniteCorrectedOuterMark.correctedMark sign a) =
        (CoreFramedTubeBridge.SingleKink.homeomorph sign)
          ((CoreFramedTubeBridge.SingleKink.homeomorph sign).symm (fold (sign 0) x)) at h'
    rw [Homeomorph.apply_symm_apply, FiniteSingleCancellation.homeomorph_correctedMark] at h'
    exact ⟨_, h'⟩
  · rintro ⟨a, ha⟩
    let b := (FiniteCorrectedOuterMark.markingTwist sign).symm
      (FiniteSingleCancellation.outerCoordinates.symm a)
    refine ⟨b, ?_⟩
    apply congrArg (CoreFramedTubeBridge.parentInclusion sign
      FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns)
    apply (CoreFramedTubeBridge.SingleKink.homeomorph sign).injective
    rw [FiniteSingleCancellation.homeomorph_correctedMark]
    change outerMark (sign 0)
      (FiniteSingleCancellation.outerCoordinates
        (FiniteCorrectedOuterMark.markingTwist sign
          ((FiniteCorrectedOuterMark.markingTwist sign).symm
            (FiniteSingleCancellation.outerCoordinates.symm a)))) =
      (CoreFramedTubeBridge.SingleKink.homeomorph sign)
        ((CoreFramedTubeBridge.SingleKink.homeomorph sign).symm (fold (sign 0) x))
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply,
      Homeomorph.apply_symm_apply]
    exact ha

/- Immediate consumer: the full setwise pair target and the subsequent
question whether its corrected marking extends. This records its actual
closed-disk edge after filling; no parameter is silently removed. -/
theorem filled_outer_rim_preimage (sign : Fin 1 → Bool) :
    cutToFilled sign ⁻¹'
      ((fun a : FiniteKinkPorts.OuterTorus 1 =>
        CoreFramedTubeBridge.parentInclusion sign
          FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns
          (FiniteCorrectedOuterMark.correctedMark sign a)) ''
            {a | ‖(a.2 : Plane)‖ = normalRadius}) =
      cutOuterHalf (sign 0) false ''
        {a : OuterHalf false | ‖(a.val.2 : Plane)‖ = normalRadius} ∪
      cutOuterHalf (sign 0) true ''
        {a : OuterHalf true | ‖(a.val.2 : Plane)‖ = normalRadius} := by
  rw [← outer_rim_preimage]
  ext x
  constructor
  · rintro ⟨a, ha, he⟩
    have h := (CoreFramedTubeBridge.isClosedEmbedding_parentInclusion sign
      FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns).injective he
    have h' := congrArg (CoreFramedTubeBridge.SingleKink.homeomorph sign) h
    change CoreFramedTubeBridge.SingleKink.homeomorph sign
      (FiniteCorrectedOuterMark.correctedMark sign a) =
        (CoreFramedTubeBridge.SingleKink.homeomorph sign)
          ((CoreFramedTubeBridge.SingleKink.homeomorph sign).symm (fold (sign 0) x)) at h'
    rw [Homeomorph.apply_symm_apply, FiniteSingleCancellation.homeomorph_correctedMark] at h'
    refine ⟨_, ?_, h'⟩
    change ‖((FiniteCorrectedOuterMark.markingTwist sign a).2 : Plane)‖ = normalRadius
    rw [FiniteCorrectedOuterMark.markingTwist_norm]
    exact ha
  · rintro ⟨a, ha, he⟩
    let b := (FiniteCorrectedOuterMark.markingTwist sign).symm
      (FiniteSingleCancellation.outerCoordinates.symm a)
    have hb : FiniteSingleCancellation.outerCoordinates
        (FiniteCorrectedOuterMark.markingTwist sign b) = a := by
      dsimp only [b]
      rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    refine ⟨b, ?_, ?_⟩
    · have hn := congrArg (fun c : OuterTorus => ‖(c.2 : Plane)‖) hb
      change ‖((FiniteCorrectedOuterMark.markingTwist sign b).2 : Plane)‖ =
        ‖(a.2 : Plane)‖ at hn
      rw [FiniteCorrectedOuterMark.markingTwist_norm] at hn
      exact hn.trans ha
    · apply congrArg (CoreFramedTubeBridge.parentInclusion sign
        FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns)
      apply (CoreFramedTubeBridge.SingleKink.homeomorph sign).injective
      rw [FiniteSingleCancellation.homeomorph_correctedMark, hb]
      change outerMark (sign 0) a =
        (CoreFramedTubeBridge.SingleKink.homeomorph sign)
          ((CoreFramedTubeBridge.SingleKink.homeomorph sign).symm (fold (sign 0) x))
      rw [Homeomorph.apply_symm_apply]
      exact he

end Poincare4D.Round2ActualOuterLift
