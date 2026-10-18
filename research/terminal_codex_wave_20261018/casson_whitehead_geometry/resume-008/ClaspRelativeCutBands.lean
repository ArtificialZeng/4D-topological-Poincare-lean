import ReverseClaspZeroFraming
import Poincare4D.StandardSliceCut

/-! Actual cut-open full retained bands on the original parent and the frozen
independent target. The normal disk is never replaced by its center. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Poincare4D.ClaspRelativeCut
open Set Metric Topology ContinuousMap
open IndependentSignedClasp DifferentialGeometry.Topology

abbrev K := StandardDottedComplement.Space (1/2)
abbrev O := FiniteKinkPorts.OuterTorus 1

def originalMark (b : Bool) (a : O) : GlobalSelfPlumbing.Space b :=
  GlobalSelfPlumbing.outerMark b (FiniteSingleCancellation.outerCoordinates
    (FiniteCorrectedOuterMark.markingTwist (oneSign b) a))

def rawOriginal (b : Bool) : C(Torus,GlobalSelfPlumbing.Space b) :=
  ⟨fun p => GlobalSelfPlumbing.outerMark b
    (FiniteSingleCancellation.outerCoordinates (parameterCoordinates.symm p)),
    (GlobalSelfPlumbing.isClosedEmbedding_outerMark b).continuous.comp
      (FiniteSingleCancellation.outerCoordinates.continuous.comp parameterCoordinates.symm.continuous)⟩

/-- The SAME reparameterization is used for source and target. -/
theorem rawOriginal_corrected (b : Bool) (a : O) :
    rawOriginal b (correctedParameter b a)=originalMark b a := by
  change GlobalSelfPlumbing.outerMark b (FiniteSingleCancellation.outerCoordinates
    (parameterCoordinates.symm (parameterCoordinates (FiniteCorrectedOuterMark.markingTwist (oneSign b) a))))=_
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem original_base (p : Torus) :
    ((FiniteSingleCancellation.outerCoordinates (parameterCoordinates.symm p)).1:ℂ)=3*(p.1:ℂ) := by
  let a := parameterCoordinates.symm p
  have hc := congrArg Prod.fst (parameterCoordinates.apply_symm_apply p)
  change FiniteOuterTorusTwist.phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 1 a.1)=p.1 at hc
  have he := congrArg (fun z : sphere (0:ℂ) (FiniteKinkPorts.outerRadius 1) => (z:ℂ))
    ((FiniteOuterCoordinates.circleCoordinate 1).symm_apply_apply a.1)
  rw [FiniteOuterCoordinates.circleCoordinate_symm_coe] at he
  change FiniteKinkPorts.outerRadius 1 • (FiniteOuterTorusTwist.phaseCoordinate
    (FiniteOuterCoordinates.circleCoordinate 1 a.1):ℂ)=(a.1:ℂ) at he
  rw [hc] at he
  rw [FiniteSingleCancellation.outerCoordinates_base]
  change (3/8:ℝ) • (a.1:ℂ)=_
  rw [←he]
  norm_num [FiniteKinkPorts.outerRadius,Complex.real_smul]
  ring

theorem original_normal (p : Torus) :
    ((FiniteSingleCancellation.outerCoordinates (parameterCoordinates.symm p)).2:ℂ)=
      (25/2:ℂ)*(p.2:ℂ) := by
  have he := congrArg (fun p : Torus => (p.2:ℂ)) (parameterCoordinates.apply_symm_apply p)
  rw [parameterCoordinates_normal,Complex.real_smul] at he
  change ((parameterCoordinates.symm p).2:ℂ)=_
  rw [←he]
  norm_num
  ring

def halfCircle (side : Bool) : Set Circle :=
  {q | ActualParentKirbyBridge.sideCondition side (q:ℂ)}
abbrev Band (side : Bool) := halfCircle side × Disk

def bandParameters (side : Bool) : C(Band side,Torus) :=
  ⟨fun p => (p.1.val,p.2),(continuous_subtype_val.comp continuous_fst).prodMk continuous_snd⟩

theorem halfCircle_closed (side : Bool) : IsClosed (halfCircle side) := by
  cases side
  · exact isClosed_le continuous_const (Complex.continuous_re.comp continuous_subtype_val)
  · exact isClosed_le (Complex.continuous_re.comp continuous_subtype_val) continuous_const

instance halfCircle_compact (side : Bool) : CompactSpace (halfCircle side) :=
  isCompact_iff_compactSpace.mp (halfCircle_closed side).isCompact

def originalBand (b side : Bool) : C(Band side,ActualParentKirbyBridge.CutSpace b) :=
  (ActualParentKirbyBridge.cutLower b).comp
    ⟨fun p => ⟨side,⟨GlobalSelfPlumbing.outerMarkOutside
      (FiniteSingleCancellation.outerCoordinates (parameterCoordinates.symm (bandParameters side p))),by
        change ActualParentKirbyBridge.sideCondition side
          ((FiniteSingleCancellation.outerCoordinates (parameterCoordinates.symm (bandParameters side p))).1:ℂ)
        rw [original_base]
        have h := p.1.property
        cases side <;> change _ at h ⊢
        · change 0≤(3*(p.1.val:ℂ)).re
          change 0≤(p.1.val:ℂ).re at h
          simpa using mul_nonneg (by norm_num : (0:ℝ)≤3) h
        · change (3*(p.1.val:ℂ)).re≤0
          change (p.1.val:ℂ).re≤0 at h
          simpa using mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ)≤3) h⟩⟩,by
      apply continuous_sigmaMk.comp
      apply Continuous.subtype_mk
      exact GlobalSelfPlumbing.continuous_outerMarkOutside.comp
        (FiniteSingleCancellation.outerCoordinates.continuous.comp
          (parameterCoordinates.symm.continuous.comp (bandParameters side).continuous))⟩

theorem originalBand_fold (b side : Bool) (p : Band side) :
    ActualParentKirbyBridge.fold b (originalBand b side p)=
      rawOriginal b (bandParameters side p) := rfl

def originalBallBand (b side : Bool) : C(Band side,StandardFoldComparison.Ball4) :=
  ⟨fun p => CutParentBall.homeomorph b (originalBand b side p),
    (CutParentBall.homeomorph b).continuous.comp (originalBand b side).continuous⟩

theorem originalBallBand_parentComparison (b side : Bool) (p : Band side) :
    SingleKinkCancellation.parentComparison b (rawOriginal b (bandParameters side p))=
      StandardSliceCut.ballFold (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
        ((CoreExplicitCancellation.cutBallHomeomorph b (by norm_num) (by norm_num)
          (SingleKinkCancellation.reference_margin b)).symm
          (StandardFoldComparison.actualBallExtension b (originalBallBand b side p))) := by
  have h := CoreExplicitCancellation.parentHomeomorph_ballFold b
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
    (SingleKinkCancellation.reference_margin b) (originalBallBand b side p)
  change SingleKinkCancellation.parentComparison b
    (ActualParentKirbyBridge.fold b ((CutParentBall.homeomorph b).symm
      (CutParentBall.homeomorph b (originalBand b side p))))=_ at h
  rw [Homeomorph.symm_apply_apply,originalBand_fold] at h
  exact h

/-- The independent target's longitude in the original complement chart. -/
theorem target_phase (b : Bool) (p : Torus) :
    (StandardDottedComplement.coordinates (by norm_num : (0:ℝ)<1/2) (orientedTube b p)).1=
      tubeLongitude p := by
  apply Subtype.ext
  change ((StandardKirbyReference.height (tubeNormal b (orientedParameters p)):ℂ)*
      (tubeLongitude (orientedParameters p):ℂ))/
      (‖(StandardKirbyReference.height (tubeNormal b (orientedParameters p)):ℂ)*
        (tubeLongitude (orientedParameters p):ℂ)‖:ℂ)=(tubeLongitude p:ℂ)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (StandardKirbyReference.height_pos (tubeNormal_mem_unit_ball b _)),Circle.norm_coe,mul_one,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr
      (StandardKirbyReference.height_pos (tubeNormal_mem_unit_ball b _)).ne')]
  change (Circle.exp (3*Real.pi/2*(base (orientedParameters p)).re):ℂ)=_
  rw [ReverseClasp.base_orientedParameters]
  rfl

def bandTime (side : Bool) (p : Band side) : unitInterval :=
  ⟨(if side then 1 else 0)+(3/4:ℝ)*(base (bandParameters side p)).re,by
    have hb := abs_le.mp (base_re_bound (bandParameters side p))
    have hp := radial_pos (bandParameters side p)
    have hs := p.1.property
    have he : (base (bandParameters side p)).re=
        radial (bandParameters side p)*(p.1.val:ℂ).re := by simp [base,bandParameters]
    cases side
    · change 0≤(p.1.val:ℂ).re at hs
      have hh : 0≤(base (bandParameters false p)).re := by rw [he]; positivity
      constructor <;> norm_num <;> linarith [hb.2]
    · change (p.1.val:ℂ).re≤0 at hs
      have hh : (base (bandParameters true p)).re≤0 := by rw [he]; exact mul_nonpos_of_nonneg_of_nonpos hp.le hs
      constructor <;> norm_num <;> linarith [hb.1]⟩

def targetBand (b side : Bool) : C(Band side,StandardSliceCut.CutSpace (1/2)) :=
  ⟨fun p => (bandTime side p,
    (StandardDottedComplement.coordinates (by norm_num : (0:ℝ)<1/2)
      (orientedTube b (bandParameters side p))).2),by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      unfold base radial bandParameters
      fun_prop
    · exact continuous_snd.comp
        ((StandardDottedComplement.coordinates (by norm_num : (0:ℝ)<1/2)).continuous.comp
          ((orientedTube b).continuous.comp (bandParameters side).continuous))⟩

theorem bandTime_phase (side : Bool) (p : Band side) :
    StandardSliceCut.phaseTime (bandTime side p)=tubeLongitude (bandParameters side p) := by
  change FiniteOuterTorusTwist.phaseCoordinate
    (((if side then 1 else 0)+(3/4:ℝ)*(base (bandParameters side p)).re:ℝ):loopCircle)=_
  have he (x : ℝ) : FiniteOuterTorusTwist.phaseCoordinate ((x:ℝ):loopCircle)=Circle.exp (2*Real.pi*x) := by
    apply Subtype.ext
    simp [FiniteOuterTorusTwist.phaseCoordinate,AddCircle.homeomorphCircle_apply,AddCircle.toCircle]
  rw [he]
  unfold tubeLongitude
  apply Circle.exp_eq_exp.mpr
  cases side
  · refine ⟨0,?_⟩; norm_num; ring
  · refine ⟨1,?_⟩; norm_num; ring

/-- Full retained torus points fold to the SAME frozen target, including all
normal centers and rims; this is not a core-loop homotopy. -/
theorem targetBand_fold (b side : Bool) (p : Band side) :
    StandardSliceCut.fold (by norm_num : (0:ℝ)<1/2) (targetBand b side p)=
      orientedTube b (bandParameters side p) := by
  apply (StandardDottedComplement.coordinates (by norm_num : (0:ℝ)<1/2)).injective
  rw [StandardSliceCut.coordinates_fold]
  apply Prod.ext
  · exact (bandTime_phase side p).trans (target_phase b _).symm
  · rfl

theorem bandParameters_injective (side : Bool) : Function.Injective (bandParameters side) := by
  intro p q he
  exact Prod.ext (Subtype.ext (congrArg (fun t : Torus => t.1) he))
    (congrArg (fun t : Torus => t.2) he)

theorem rawOriginal_injective (b : Bool) : Function.Injective (rawOriginal b) :=
  (GlobalSelfPlumbing.isClosedEmbedding_outerMark b).injective.comp
    (FiniteSingleCancellation.outerCoordinates.injective.comp parameterCoordinates.symm.injective)

theorem originalBand_embedding (b side : Bool) : IsClosedEmbedding (originalBand b side) := by
  apply (originalBand b side).continuous.isClosedEmbedding
  intro p q he
  have hh := congrArg (ActualParentKirbyBridge.fold b) he
  rw [originalBand_fold,originalBand_fold] at hh
  exact bandParameters_injective side (rawOriginal_injective b hh)

theorem targetBand_embedding (b side : Bool) : IsClosedEmbedding (targetBand b side) := by
  apply (targetBand b side).continuous.isClosedEmbedding
  intro p q he
  have hh := congrArg (StandardSliceCut.fold (by norm_num : (0:ℝ)<1/2)) he
  rw [targetBand_fold,targetBand_fold] at hh
  exact bandParameters_injective side ((isClosedEmbedding_orientedTube b).injective hh)

/-- Every original retained parameter is covered on BOTH sides of the desired
comparison by the SAME band parameter. No comparison homeomorphism is assumed. -/
theorem both_marks_cut_decomposition (b : Bool) (a : O) :
    ∃ (side : Bool) (p : Band side),
      correctedParameter b a=bandParameters side p ∧
      ActualParentKirbyBridge.fold b (originalBand b side p)=originalMark b a ∧
      StandardSliceCut.fold (by norm_num : (0:ℝ)<1/2) (targetBand b side p)=correctedCandidate b a := by
  let u := correctedParameter b a
  have he (side : Bool) (hu : u.1∈halfCircle side) :
      ∃ p : Band side, correctedParameter b a=bandParameters side p ∧
        ActualParentKirbyBridge.fold b (originalBand b side p)=originalMark b a ∧
        StandardSliceCut.fold (by norm_num : (0:ℝ)<1/2) (targetBand b side p)=correctedCandidate b a := by
    refine ⟨(⟨u.1,hu⟩,u.2),rfl,?_,?_⟩
    · exact (originalBand_fold b side _).trans (rawOriginal_corrected b a)
    · exact targetBand_fold b side _
  by_cases h : 0≤(u.1:ℂ).re
  · exact ⟨false,he false h⟩
  · exact ⟨true,he true (le_of_not_ge h)⟩

theorem targetBand_sphereFace (b side : Bool) (p : Band side) :
    StandardSliceCut.fold (by norm_num : (0:ℝ)<1/2) (targetBand b side p)∈
      StandardDottedComplement.sphereFace (1/2) := by
  rw [targetBand_fold]
  exact tubeValue_sphere b (orientedParameters (bandParameters side p))

/-- The whole target bands avoid the WHOLE actual finite generator cylinder;
this is stronger than disjointness of the two central curves. -/
theorem targetBand_disjoint_generator (b side : Bool) :
    Disjoint (range (targetBand b side))
      (range (StandardSliceCut.tubeLift (by norm_num : (0:ℝ)<1/2)
        (FiniteSingleCancellation.tubeRadius_pos (oneSign b))
        ((FiniteSingleCancellation.tubeRadius_le (oneSign b)).trans_lt (SingleKinkCancellation.radius_lt_one b))
        (SingleKinkCancellation.restricted_reference_margin b
          (FiniteSingleCancellation.tubeRadius_pos (oneSign b))
          (FiniteSingleCancellation.tubeRadius_le (oneSign b))).le)) := by
  rw [disjoint_left]
  rintro _ ⟨p,rfl⟩ ⟨u,hu⟩
  have hh := congrArg (StandardSliceCut.fold (by norm_num : (0:ℝ)<1/2)) hu
  rw [StandardSliceCut.fold_tubeLift,targetBand_fold] at hh
  apply disjoint_left.mp (correctedCandidate_disjoint_actual_generator b)
  · exact ⟨(correctedParameter b).symm (bandParameters side p),by
      change orientedTube b (correctedParameter b ((correctedParameter b).symm _))=_
      rw [Homeomorph.apply_symm_apply]⟩
  · exact ⟨(((u.1:ℝ):loopCircle),u.2),hh⟩

end Poincare4D.ClaspRelativeCut
