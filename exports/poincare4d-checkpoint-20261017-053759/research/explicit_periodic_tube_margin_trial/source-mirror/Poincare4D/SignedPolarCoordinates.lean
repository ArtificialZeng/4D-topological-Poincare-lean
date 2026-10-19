import Poincare4D.ActualCollarAdjunction

/-! Actual signed radial coordinates across the attaching disk edge. Their
nonnegative part agrees, in every transverse coordinate, with the child's
outer-corner coordinates and the actual marked attaching map. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualAttachmentEdge

open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing BoundaryPhaseCoordinates PlumbingCorner
open LocalPlumbingInwardCollar (Time zeroTime)

def signedRadius (r : ℝ) : Iio r ≃ₜ Ioi (0:ℝ) where
  toFun x := ⟨r-(x:ℝ),by change 0 < r-(x:ℝ); exact sub_pos.mpr x.2⟩
  invFun a := ⟨r-(a:ℝ),by change r-(a:ℝ)<r; have h : 0 < (a:ℝ) := a.2; linarith⟩
  left_inv x := Subtype.ext (by simp)
  right_inv a := Subtype.ext (by simp)
  continuous_toFun := (continuous_const.sub continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.sub continuous_subtype_val).subtype_mk _

def signedRadialWindow (r c : ℝ) (p : Iio r × AngleWindow) : Plane :=
  (r-(p.1:ℝ)) • (phaseWindow c p.2 : Plane)

theorem norm_signedRadialWindow (r c : ℝ) (p : Iio r × AngleWindow) :
    ‖signedRadialWindow r c p‖ = r-(p.1:ℝ) := by
  rw [signedRadialWindow,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr p.1.2),
    mem_sphere_zero_iff_norm.mp (phaseWindow c p.2).2,mul_one]

theorem isOpenEmbedding_signedRadialWindow (r c : ℝ) :
    IsOpenEmbedding (signedRadialWindow r c) := by
  have hswap : IsOpenEmbedding (fun p : Iio r × AngleWindow =>
      (phaseWindow c p.2,signedRadius r p.1)) :=
    ((isOpenEmbedding_phaseWindow c).prodMap (signedRadius r).isOpenEmbedding).comp
      (Homeomorph.prodComm _ _).isOpenEmbedding
  have h := isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    ((homeomorphUnitSphereProd Plane).symm.isOpenEmbedding.comp hswap)
  convert h using 1
  funext p
  simp [signedRadialWindow,signedRadius,Function.comp_def]

def baseCircleWindow (c : ℝ) : AngleWindow → loopCircle :=
  BoundaryTubeMarking.circleCoordinate ∘ radiusWindow 3 (by norm_num) c

theorem isOpenEmbedding_baseCircleWindow (c : ℝ) : IsOpenEmbedding (baseCircleWindow c) :=
  BoundaryTubeMarking.circleCoordinate.isOpenEmbedding.comp (isOpenEmbedding_radiusWindow 3 (by norm_num) c)

abbrev PolarTrace := AngleWindow × (Deficit (normalRadius/2) × AngleWindow)

def polarMark (c d : ℝ) (a : PolarTrace) : OuterTorus :=
  (radiusWindow 3 (by norm_num) c a.1,
    radialWindow normalRadius (normalRadius/2) (by norm_num) d a.2)

def cornerTrace (a : PolarTrace) : OuterCornerSource :=
  ((⟨0,le_rfl,by norm_num⟩,a.1),a.2)

theorem outerCorner_trace (negative : Bool) (c d : ℝ) (a : PolarTrace) :
    outerCornerMap negative c d (cornerTrace a) = outerMark negative (polarMark c d a) := by
  apply congrArg (outsideInclusion negative)
  apply Prod.ext
  · apply Subtype.ext
    change (3-(0:ℝ)) • (phaseWindow c a.1:Plane) = 3 • (phaseWindow c a.1:Plane)
    rw [sub_zero]
  · rfl

theorem scaledNormal_polarMark (negative : Bool) (c d : ℝ) (a : PolarTrace) :
    (scaledNormal negative (polarMark c d a) : Plane) =
      (BoundaryProtectedTube.radius negative/normalRadius) •
        ((normalRadius-(a.2.1:ℝ)) • (phaseWindow d a.2.2:Plane)) := rfl

theorem normal_deficit_polarMark (c d : ℝ) (a : PolarTrace) :
    normalRadius-‖((polarMark c d a).2:Plane)‖ = (a.2.1:ℝ) := by
  change normalRadius-‖(radialWindow normalRadius (normalRadius/2) (by norm_num) d a.2:Plane)‖ = _
  rw [norm_radialWindow]
  ring

theorem actual_polar_seam (parentNegative childNegative : Bool) (c d : ℝ) (a : PolarTrace) :
    ActualPlumbingAttachment.childInclusion parentNegative childNegative
      (outerCornerMap childNegative c d (cornerTrace a)) =
    ActualPlumbingAttachment.parentInclusion parentNegative childNegative
      (parentCoordinates parentNegative (parentMark parentNegative (polarMark c d a))) := by
  rw [outerCorner_trace,parentCoordinates_mark]
  exact ActualPlumbingAttachment.attaching_coherence parentNegative childNegative (polarMark c d a)

def planeScale (k : ℝ) (hk : k ≠ 0) : Plane ≃ₜ Plane where
  toFun z := k • z
  invFun z := k⁻¹ • z
  left_inv z := by change k⁻¹ • (k • z) = z; rw [smul_smul,inv_mul_cancel₀ hk,one_smul]
  right_inv z := by change k • (k⁻¹ • z) = z; rw [smul_smul,mul_inv_cancel₀ hk,one_smul]
  continuous_toFun := continuous_id.const_smul k
  continuous_invFun := continuous_id.const_smul k⁻¹

abbrev RawPolarSource := AngleWindow × (Iio normalRadius × AngleWindow)

def rawParentPolar (negative : Bool) (c d : ℝ) (q : RawPolarSource) : loopCircle × Plane :=
  (baseCircleWindow c q.1,(BoundaryProtectedTube.radius negative/normalRadius) •
    signedRadialWindow normalRadius d q.2)

theorem isOpenEmbedding_rawParentPolar (negative : Bool) (c d : ℝ) :
    IsOpenEmbedding (rawParentPolar negative c d) :=
  (isOpenEmbedding_baseCircleWindow c).prodMap
    ((planeScale (BoundaryProtectedTube.radius negative/normalRadius)
      (div_ne_zero (BoundaryProtectedTube.radius_pos negative).ne' (by norm_num))).isOpenEmbedding.comp
        (isOpenEmbedding_signedRadialWindow normalRadius d))

def polarBallSet (negative : Bool) (c d : ℝ) : Set RawPolarSource :=
  {q | (rawParentPolar negative c d q).2 ∈ ball (0:Plane) (BoundaryPeriodicTube.radius negative)}

theorem isOpen_polarBallSet (negative : Bool) (c d : ℝ) :
    IsOpen (polarBallSet negative c d) :=
  isOpen_ball.preimage (continuous_snd.comp (isOpenEmbedding_rawParentPolar negative c d).continuous)

def polarToTube (negative : Bool) (c d : ℝ) (q : polarBallSet negative c d) : RawTubeSource negative :=
  ((rawParentPolar negative c d q.1).1,⟨(rawParentPolar negative c d q.1).2,q.2⟩)

theorem isOpenEmbedding_polarToTube (negative : Bool) (c d : ℝ) :
    IsOpenEmbedding (polarToTube negative c d) := by
  apply IsOpenEmbedding.of_comp _ (IsOpenEmbedding.id.prodMap isOpen_ball.isOpenEmbedding_subtypeVal)
  exact (isOpenEmbedding_rawParentPolar negative c d).comp
    (isOpen_polarBallSet negative c d).isOpenEmbedding_subtypeVal

def polarSideSet (negative : Bool) (c d : ℝ) : Set (polarBallSet negative c d) :=
  polarToTube negative c d ⁻¹' tubeSideSet negative

theorem isOpen_polarSideSet (negative : Bool) (c d : ℝ) :
    IsOpen (polarSideSet negative c d) :=
  (isOpen_tubeSideSet negative).preimage (isOpenEmbedding_polarToTube negative c d).continuous

abbrev PolarTubeSource (negative : Bool) (c d : ℝ) := polarSideSet negative c d

def polarTubeCoordinates (negative : Bool) (c d : ℝ) (q : PolarTubeSource negative c d) :
    TubeSource negative := ⟨polarToTube negative c d q.1,q.2⟩

theorem isOpenEmbedding_polarTubeCoordinates (negative : Bool) (c d : ℝ) :
    IsOpenEmbedding (polarTubeCoordinates negative c d) := by
  apply IsOpenEmbedding.of_comp _ (isOpen_tubeSideSet negative).isOpenEmbedding_subtypeVal
  exact (isOpenEmbedding_polarToTube negative c d).comp
    (isOpen_polarSideSet negative c d).isOpenEmbedding_subtypeVal

abbrev PolarParentSource (negative : Bool) (c d : ℝ) := PolarTubeSource negative c d × Time

def parentPolarCoordinates (negative : Bool) (c d : ℝ) : PolarParentSource negative c d → Space negative :=
  parentCoordinates negative ∘ Prod.map (polarTubeCoordinates negative c d) id

theorem isOpenEmbedding_parentPolarCoordinates (negative : Bool) (c d : ℝ) :
    IsOpenEmbedding (parentPolarCoordinates negative c d) :=
  (isOpenEmbedding_parentCoordinates negative).comp
    ((isOpenEmbedding_polarTubeCoordinates negative c d).prodMap IsOpenEmbedding.id)

def rawPolarTrace (a : PolarTrace) : RawPolarSource :=
  (a.1,(⟨a.2.1,by have h := a.2.1.2.2; change (a.2.1:ℝ)<normalRadius; norm_num [normalRadius] at *; linarith⟩,a.2.2))

def polarBallTrace (negative : Bool) (c d : ℝ) (a : PolarTrace) : polarBallSet negative c d :=
  ⟨rawPolarTrace a,(scaledNormal negative (polarMark c d a)).2⟩

def polarTubeTrace (negative : Bool) (c d : ℝ) (a : PolarTrace) : PolarTubeSource negative c d :=
  ⟨polarBallTrace negative c d a,(tubeMark negative (polarMark c d a)).2⟩

theorem polarTubeCoordinates_trace (negative : Bool) (c d : ℝ) (a : PolarTrace) :
    polarTubeCoordinates negative c d (polarTubeTrace negative c d a) =
      tubeMark negative (polarMark c d a) := rfl

theorem parentPolarCoordinates_trace (negative : Bool) (c d : ℝ) (a : PolarTrace) :
    parentPolarCoordinates negative c d (polarTubeTrace negative c d a,zeroTime) =
      BoundaryTubeMarking.attachMap negative (polarMark c d a) :=
  parentCoordinates_mark negative (polarMark c d a)

theorem actual_polar_coordinate_seam (parentNegative childNegative : Bool) (c d : ℝ) (a : PolarTrace) :
    ActualPlumbingAttachment.childInclusion parentNegative childNegative
      (outerCornerMap childNegative c d (cornerTrace a)) =
    ActualPlumbingAttachment.parentInclusion parentNegative childNegative
      (parentPolarCoordinates parentNegative c d (polarTubeTrace parentNegative c d a,zeroTime)) := by
  rw [outerCorner_trace,parentPolarCoordinates_trace]
  exact ActualPlumbingAttachment.attaching_coherence parentNegative childNegative (polarMark c d a)

end Poincare4D.ActualAttachmentEdge
