import Poincare4D.StandardFoldModel
import Poincare4D.CutParentBall
import Poincare4D.DumbbellBall

/-! Whole-ball marked ambient straightening transports the actual complete
fold to the independently defined standard foot-identification quotient.
The hypothesis is the actual sphere homeomorphism and its full pointwise
ball formula, not a desired quotient comparison or Kirby field. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.StandardFoldComparison
open Set Metric Topology unitInterval
open DifferentialGeometry.Topology ActualParentKirbyBridge

/-- The genuine radial Alexander extension of the given sphere homeomorphism. -/
def ballExtension (H:S3≃ₜS3) : Ball4≃ₜBall4 := (alexander_trick H).choose

theorem ballExtension_boundary (H:S3≃ₜS3) (x:S3) :
    ballExtension H (boundaryInclusion x)=boundaryInclusion (H x) :=
  (alexander_trick H).choose_spec x

variable (negative:Bool) (H:S3≃ₜS3)
    (hwhole:∀d:closedBall (0:CocoreBall.E3) 1,
      H (CutDumbbell.sphereBall negative d)=lowerHemisphere 2 d)

include hwhole in
theorem sphereHomeomorph_feet (b:Bool) (p:Cocore) :
    H (CutParentCocore.sphereCocore negative b p)=
      lowerHemisphere 2 (CocoreCylinderCoordinates.longCylinderBall
        (ExplicitPeriodicTube.radius_pos negative)
          (StandardJoiningCylinder.feetMap (NormalDisk (ExplicitPeriodicTube.radius negative))
            (b,CocoreStandardAttachment.normalized negative p))) := by
  rw [←CutDumbbell.sphereBall_feet negative b p,hwhole,CutDumbbell.ballHomeomorph_feet]
  rfl

include hwhole in
theorem sphereHomeomorph_tube (q:I×NormalDisk (ExplicitPeriodicTube.radius negative)) :
    H (CutTubeBoundary.sphereTube negative q)=
      lowerHemisphere 2 (CocoreCylinderCoordinates.longCylinderBall
        (ExplicitPeriodicTube.radius_pos negative)
          (StandardJoiningCylinder.tubeMap (NormalDisk (ExplicitPeriodicTube.radius negative)) q)) := by
  rw [←CutDumbbell.sphereBall_tube negative q,hwhole,CutDumbbell.ballHomeomorph_tube]

include hwhole in
theorem ballExtension_feet (b:Bool) (p:Cocore) :
    ballExtension H (CutParentBall.ballCocore negative b p)=
      standardFoot (ExplicitPeriodicTube.radius_pos negative) b
        (CocoreStandardAttachment.normalized negative p) := by
  have h:=ballExtension_boundary H (CutParentCocore.sphereCocore negative b p)
  change ballExtension H (CutParentBall.ballCocore negative b p)=_ at h
  rw [h]
  apply Subtype.ext
  exact congrArg (fun z:S3=>(z:E4)) (sphereHomeomorph_feet negative H hwhole b p)

include hwhole in
theorem ballExtension_tube (q:I×NormalDisk (ExplicitPeriodicTube.radius negative)) :
    ballExtension H (CutParentBall.ballTube negative q)=
      standardTube (ExplicitPeriodicTube.radius_pos negative) q := by
  have h:=ballExtension_boundary H (CutTubeBoundary.sphereTube negative q)
  change ballExtension H (CutParentBall.ballTube negative q)=_ at h
  rw [h]
  apply Subtype.ext
  exact congrArg (fun z:S3=>(z:E4)) (sphereHomeomorph_tube negative H hwhole q)

include hwhole in
theorem ballExtension_symm_feet (b:Bool)
    (q:FootParameters (ExplicitPeriodicTube.radius negative)) :
    (ballExtension H).symm (standardFoot (ExplicitPeriodicTube.radius_pos negative) b q)=
      CutParentBall.ballCocore negative b ((CocoreStandardAttachment.normalized negative).symm q) := by
  apply (ballExtension H).injective
  rw [Homeomorph.apply_symm_apply,ballExtension_feet negative H hwhole,
    Homeomorph.apply_symm_apply]

def comparisonRepresentative : C(Ball4,GlobalSelfPlumbing.Space negative) :=
  (CutParentBall.ballFold negative).comp
    ⟨(ballExtension H).symm,(ballExtension H).symm.continuous⟩

include hwhole in
private theorem comparisonRepresentative_relation (x y:Ball4)
    (h:foldRelation (ExplicitPeriodicTube.radius_pos negative) x y) :
    comparisonRepresentative negative H x=comparisonRepresentative negative H y := by
  rcases h with ⟨q,rfl,rfl⟩
  change CutParentBall.ballFold negative ((ballExtension H).symm _)=
    CutParentBall.ballFold negative ((ballExtension H).symm _)
  rw [ballExtension_symm_feet negative H hwhole,ballExtension_symm_feet negative H hwhole,
    CutParentBall.ballFold_ballCocore,CutParentBall.ballFold_ballCocore]

def comparisonMap : C(Space (ExplicitPeriodicTube.radius_pos negative),GlobalSelfPlumbing.Space negative) :=
  ⟨Quot.lift (comparisonRepresentative negative H)
      (comparisonRepresentative_relation negative H hwhole),
    continuous_quot_lift _ (comparisonRepresentative negative H).continuous⟩

@[simp] theorem comparisonMap_projection (x:Ball4) :
    comparisonMap negative H hwhole (projection (ExplicitPeriodicTube.radius_pos negative) x)=
      CutParentBall.ballFold negative ((ballExtension H).symm x) := rfl

theorem injective_comparisonMap : Function.Injective (comparisonMap negative H hwhole) := by
  intro x y h
  obtain ⟨a,rfl⟩:=Quot.exists_rep x
  obtain ⟨b,rfl⟩:=Quot.exists_rep y
  change CutParentBall.ballFold negative ((ballExtension H).symm a)=
    CutParentBall.ballFold negative ((ballExtension H).symm b) at h
  rcases (CutParentBall.ballFold_eq_iff negative _ _).mp h with he|⟨p,he|he⟩
  · exact congrArg (projection (ExplicitPeriodicTube.radius_pos negative))
      ((ballExtension H).symm.injective he)
  · have ha:a=standardFoot (ExplicitPeriodicTube.radius_pos negative) false
        (CocoreStandardAttachment.normalized negative p) := by
      rw [←ballExtension_feet negative H hwhole]
      exact (ballExtension H).symm.injective (he.1.trans (Homeomorph.symm_apply_apply _ _).symm)
    have hb:b=standardFoot (ExplicitPeriodicTube.radius_pos negative) true
        (CocoreStandardAttachment.normalized negative p) := by
      rw [←ballExtension_feet negative H hwhole]
      exact (ballExtension H).symm.injective (he.2.trans (Homeomorph.symm_apply_apply _ _).symm)
    exact Quot.sound ⟨_,ha,hb⟩
  · have ha:a=standardFoot (ExplicitPeriodicTube.radius_pos negative) true
        (CocoreStandardAttachment.normalized negative p) := by
      rw [←ballExtension_feet negative H hwhole]
      exact (ballExtension H).symm.injective (he.1.trans (Homeomorph.symm_apply_apply _ _).symm)
    have hb:b=standardFoot (ExplicitPeriodicTube.radius_pos negative) false
        (CocoreStandardAttachment.normalized negative p) := by
      rw [←ballExtension_feet negative H hwhole]
      exact (ballExtension H).symm.injective (he.2.trans (Homeomorph.symm_apply_apply _ _).symm)
    exact (Quot.sound ⟨_,hb,ha⟩).symm

theorem isQuotientMap_comparisonMap : IsQuotientMap (comparisonMap negative H hwhole) :=
  (isQuotientMap_projection (ExplicitPeriodicTube.radius_pos negative)).of_comp_isQuotientMap
    ((CutParentBall.isQuotientMap_ballFold negative).comp (ballExtension H).symm.isQuotientMap)

/-- The inverse direction is constructed first using the complete actual
fold fibers, so no separation of the standard quotient is assumed. -/
def quotientHomeomorph : Space (ExplicitPeriodicTube.radius_pos negative)≃ₜ
    GlobalSelfPlumbing.Space negative :=
  IsHomeomorph.homeomorph (comparisonMap negative H hwhole)
    ((isHomeomorph_iff_isQuotientMap_injective).mpr
      ⟨isQuotientMap_comparisonMap negative H hwhole,injective_comparisonMap negative H hwhole⟩)

@[simp] theorem quotientHomeomorph_projection (x:Ball4) :
    quotientHomeomorph negative H hwhole (projection (ExplicitPeriodicTube.radius_pos negative) x)=
      CutParentBall.ballFold negative ((ballExtension H).symm x) := rfl

def homeomorph : GlobalSelfPlumbing.Space negative≃ₜSpace (ExplicitPeriodicTube.radius_pos negative) :=
  (quotientHomeomorph negative H hwhole).symm

theorem homeomorph_ballFold (x:Ball4) :
    homeomorph negative H hwhole (CutParentBall.ballFold negative x)=
      projection (ExplicitPeriodicTube.radius_pos negative) (ballExtension H x) := by
  apply (quotientHomeomorph negative H hwhole).injective
  change (quotientHomeomorph negative H hwhole)
    ((quotientHomeomorph negative H hwhole).symm (CutParentBall.ballFold negative x))=_
  rw [Homeomorph.apply_symm_apply,quotientHomeomorph_projection,Homeomorph.symm_apply_apply]

theorem homeomorph_cocore (p:Cocore) :
    homeomorph negative H hwhole (cocore negative p)=
      projection (ExplicitPeriodicTube.radius_pos negative)
        (standardFoot (ExplicitPeriodicTube.radius_pos negative) false
          (CocoreStandardAttachment.normalized negative p)) := by
  rw [←CutParentBall.ballFold_ballCocore negative false p,homeomorph_ballFold,
    ballExtension_feet negative H hwhole]

/-- Complete tube parameters and the positive cut time are retained.
The original circle parameter here is exactly 3/4+t. -/
theorem homeomorph_tube (t:I) (w:NormalDisk (ExplicitPeriodicTube.radius negative)) :
    homeomorph negative H hwhole
      (ExplicitPeriodicTube.tube negative ((((3/4+(t:ℝ)):ℝ):loopCircle),w):GlobalSelfPlumbing.Space negative)=
      modelTube (ExplicitPeriodicTube.radius_pos negative) (t,w) := by
  rw [←CutParentBall.ballFold_ballTube negative t w,homeomorph_ballFold,
    ballExtension_tube negative H hwhole]
  rfl


/-- In the full circle parameter, the calibrated standard angle is exactly
θ−3/4. All transverse complex parameters are unchanged. -/
theorem homeomorph_periodicTube (θ:loopCircle)
    (w:NormalDisk (ExplicitPeriodicTube.radius negative)) :
    homeomorph negative H hwhole
      (ExplicitPeriodicTube.tube negative (θ,w):GlobalSelfPlumbing.Space negative)=
      modelCircleTube (ExplicitPeriodicTube.radius_pos negative)
        (θ-((3/4:ℝ):loopCircle),w) := by
  obtain ⟨t,ht⟩:=unitInterval_to_loopCircle_surjective (θ-((3/4:ℝ):loopCircle))
  change ((t:ℝ):loopCircle)=θ-((3/4:ℝ):loopCircle) at ht
  have ha:(((3/4+(t:ℝ)):ℝ):loopCircle)=θ := by
    rw [AddCircle.coe_add,ht]
    abel
  rw [←ha,homeomorph_tube negative H hwhole]
  have hb:((((3/4+(t:ℝ)):ℝ):loopCircle)-((3/4:ℝ):loopCircle))=((t:ℝ):loopCircle) := by
    rw [AddCircle.coe_add]
    abel
  rw [hb,modelCircleTube_interval]

end Poincare4D.StandardFoldComparison
