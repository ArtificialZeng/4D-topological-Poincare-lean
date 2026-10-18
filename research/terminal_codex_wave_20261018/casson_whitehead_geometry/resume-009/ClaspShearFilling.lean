import ClaspPeriodicShear

/-! Actual quotient descent and both whole attachment equations for the
constructed periodic preprocessing shear. This is NOT relative recognition
of the source retained torus with the frozen independent target. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Poincare4D.ClaspBandShear
open Set Metric Topology ContinuousMap
open IndependentSignedClasp ClaspRelativeCut DifferentialGeometry.Topology

abbrev fold := StandardSliceCut.fold (by norm_num : (0:ℝ)<1/2)

def directionCut (b backward : Bool) := if backward then (periodicCut b).symm else periodicCut b

theorem directionCut_feet (b backward side : Bool) (p : RBody) :
    directionCut b backward (StandardSliceCut.feet (1/2) side p)=StandardSliceCut.feet (1/2) side p := by
  cases backward
  · exact periodicCut_feet b side p
  · exact periodicCut_symm_feet b side p

theorem directionCut_fibers (b backward : Bool) (p q : StandardSliceCut.CutSpace (1/2))
    (h : fold p=fold q) : fold (directionCut b backward p)=fold (directionCut b backward q) := by
  rcases (StandardSliceCut.fold_eq_iff (by norm_num : (0:ℝ)<1/2) p q).mp h with ⟨hr,ht⟩
  rcases ht with ht|⟨hp,hq⟩|⟨hp,hq⟩
  · rw [Prod.ext ht hr]
  · have ep : p=StandardSliceCut.feet (1/2) false p.2 := Prod.ext hp rfl
    have eq : q=StandardSliceCut.feet (1/2) true p.2 := Prod.ext hq hr.symm
    rw [ep,eq,directionCut_feet,directionCut_feet]
    exact StandardSliceCut.fold_feet _ _
  · have ep : p=StandardSliceCut.feet (1/2) true p.2 := Prod.ext hp rfl
    have eq : q=StandardSliceCut.feet (1/2) false p.2 := Prod.ext hq hr.symm
    rw [ep,eq,directionCut_feet,directionCut_feet]
    exact (StandardSliceCut.fold_feet _ _).symm

def liftValue (b backward : Bool) (x : K) : K :=
  fold (directionCut b backward ((StandardSliceCut.fold_surjective (by norm_num : (0:ℝ)<1/2) x).choose))

theorem liftValue_fold (b backward : Bool) (p : StandardSliceCut.CutSpace (1/2)) :
    liftValue b backward (fold p)=fold (directionCut b backward p) :=
  directionCut_fibers b backward _ p
    (StandardSliceCut.fold_surjective (by norm_num : (0:ℝ)<1/2) (fold p)).choose_spec

theorem continuous_liftValue (b backward : Bool) : Continuous (liftValue b backward) := by
  apply (StandardSliceCut.isQuotientMap_fold (by norm_num : (0:ℝ)<1/2)).continuous_iff.mpr
  have he : (liftValue b backward) ∘ fold=fold ∘ (directionCut b backward) :=
    funext (liftValue_fold b backward)
  rw [he]
  exact fold.continuous.comp (directionCut b backward).continuous

/-- An actual ambient homeomorphism of the SAME original dotted complement.
It is constructed for preprocessing; no source/target recognition is claimed. -/
def ambient (b : Bool) : K ≃ₜ K where
  toFun := liftValue b false
  invFun := liftValue b true
  left_inv x := by
    obtain ⟨p,rfl⟩:=StandardSliceCut.fold_surjective (by norm_num : (0:ℝ)<1/2) x
    rw [liftValue_fold,liftValue_fold]
    change fold ((periodicCut b).symm (periodicCut b p))=fold p
    rw [Homeomorph.symm_apply_apply]
  right_inv x := by
    obtain ⟨p,rfl⟩:=StandardSliceCut.fold_surjective (by norm_num : (0:ℝ)<1/2) x
    rw [liftValue_fold,liftValue_fold]
    change fold (periodicCut b ((periodicCut b).symm p))=fold p
    rw [Homeomorph.apply_symm_apply]
  continuous_toFun := continuous_liftValue b false
  continuous_invFun := continuous_liftValue b true

theorem ambient_fold (b : Bool) (p : StandardSliceCut.CutSpace (1/2)) :
    ambient b (fold p)=fold (periodicCut b p) := liftValue_fold b false p

/-- The complete actual generator is pointwise fixed after quotient descent. -/
theorem ambient_generator (b : Bool)
    (p : loopCircle × ReferenceCancellation.NormalDisk (FiniteSingleCancellation.tubeRadius (oneSign b))) :
    ambient b (actualReferenceGenerator b p)=actualReferenceGenerator b p := by
  obtain ⟨t,ht⟩:=unitInterval_to_loopCircle_surjective p.1
  have he : fold (actualGeneratorLift b (t,p.2))=actualReferenceGenerator b p := by
    change StandardSliceCut.fold (by norm_num : (0:ℝ)<1/2)
      (StandardSliceCut.tubeLift _ _ _ _ (t,p.2))=_
    rw [StandardSliceCut.fold_tubeLift]
    change actualReferenceGenerator b (((t:ℝ):loopCircle),p.2)=_
    rw [show ((t:ℝ):loopCircle)=p.1 from ht]
  rw [←he,ambient_fold,periodicCut_generator]

theorem ambient_central_band (b side : Bool) (p : Band side)
    (hlo : 1/8≤(bandTime side p:ℝ)) (hhi : (bandTime side p:ℝ)≤7/8) :
    ambient b (orientedTube b (bandParameters side p))=fold (straightBand b side p) := by
  rw [←targetBand_fold b side p,ambient_fold,periodicCut_central_band b side p hlo hhi]

/-- All frozen target parameters have a literal image under the ACTUAL
ambient preprocessing, including both end disks and every normal rim. -/
theorem ambient_targetBand (b side : Bool) (p : Band side) :
    ambient b (orientedTube b (bandParameters side p))=fold (mixedBand b side p) := by
  rw [←targetBand_fold b side p,ambient_fold,periodicCut_targetBand]

/-- Actual original retained parameter coverage for the frozen independent
target; no point, center, or rim is excluded from the preprocessing formula. -/
theorem ambient_correctedCandidate (b : Bool) (a : O) :
    ∃ (side : Bool) (p : Band side), correctedParameter b a=bandParameters side p ∧
      ambient b (correctedCandidate b a)=fold (mixedBand b side p) := by
  obtain ⟨side,p,hp,_,ht⟩:=both_marks_cut_decomposition b a
  refine ⟨side,p,hp,?_⟩
  rw [←ht,ambient_fold,periodicCut_targetBand]

/-- Concrete reason the first fully linearizing cut shear cannot itself be
descended: it separates two actual identified endpoint centers. This is not
an obstruction to the original recognition problem or to the periodic map. -/
theorem full_cut_shear_not_fold_compatible (b : Bool) :
    ∃ p q : StandardSliceCut.CutSpace (1/2), fold p=fold q ∧
      fold (cutHomeomorph b p)≠fold (cutHomeomorph b q) := by
  let v : Disk:=⟨0,by norm_num⟩
  refine ⟨targetBand b false (bandEnd false true v),targetBand b true (bandEnd true true v),?_,?_⟩
  · exact (targetBand_fold b false (bandEnd false true v)).trans
      (targetBand_fold b true (bandEnd true true v)).symm
  · intro h
    rw [cutHomeomorph_targetBand,cutHomeomorph_targetBand] at h
    have hi:=congrArg (fun x : K => x.val.2.im) h
    change (flatNormal b false (bandEnd false true v)).im=
      (flatNormal b true (bandEnd true true v)).im at hi
    cases b <;> norm_num [flatNormal,bandParameters,bandEnd,base,radial,pole,v] at hi

abbrev RefFilled (b : Bool) :=
  ReferenceCancellation.Filled (by norm_num : (0:ℝ)<1/2)
    (FiniteSingleCancellation.tubeRadius_pos (oneSign b))
    ((FiniteSingleCancellation.tubeRadius_le (oneSign b)).trans_lt (SingleKinkCancellation.radius_lt_one b))
    (SingleKinkCancellation.restricted_reference_margin b
      (FiniteSingleCancellation.tubeRadius_pos (oneSign b))
      (FiniteSingleCancellation.tubeRadius_le (oneSign b)))

/-- Both COMPLETE seam equations are proved for this actual preprocessing.
The seam and attached-handle maps are identities, genuinely extending it. -/
def fillingHomeomorph (b : Bool) : RefFilled b ≃ₜ RefFilled b :=
  adjunctionHomeomorph (ReferenceCancellation.attachingInclusion (FiniteSingleCancellation.tubeRadius (oneSign b)))
    (actualReferenceGenerator b)
    (ReferenceCancellation.attachingInclusion (FiniteSingleCancellation.tubeRadius (oneSign b)))
    (actualReferenceGenerator b) (Equiv.refl _) (Homeomorph.refl _) (ambient b)
    (fun _ => rfl) (ambient_generator b)

/-- The same original finite-radius filling, composed with the existing
filledToReference. The retained-source recognition is still a separate gap. -/
def originalFilledHomeomorph (b : Bool) :
    SingleKinkCancellation.RestrictedFilled b (FiniteSingleCancellation.tubeRadius_le (oneSign b)) ≃ₜ RefFilled b :=
  (SingleKinkCancellation.filledToReference b
    (FiniteSingleCancellation.tubeRadius_pos (oneSign b))
    (FiniteSingleCancellation.tubeRadius_le (oneSign b))).trans (fillingHomeomorph b)

theorem originalFilledHomeomorph_parent (b : Bool) (x : GlobalSelfPlumbing.Space b) :
    originalFilledHomeomorph b
      (adjunctionLower (SingleKinkCancellation.restrictedTube b (FiniteSingleCancellation.tubeRadius_le (oneSign b))) x)=
      adjunctionLower (actualReferenceGenerator b) (ambient b (SingleKinkCancellation.parentComparison b x)) := rfl

theorem originalFilledHomeomorph_cell (b : Bool)
    (p : ReferenceCancellation.Disk × ReferenceCancellation.NormalDisk (FiniteSingleCancellation.tubeRadius (oneSign b))) :
    originalFilledHomeomorph b
      (adjunctionCell (ReferenceCancellation.attachingInclusion (FiniteSingleCancellation.tubeRadius (oneSign b)))
        (SingleKinkCancellation.restrictedTube b (FiniteSingleCancellation.tubeRadius_le (oneSign b))) p)=
      adjunctionCell (ReferenceCancellation.attachingInclusion (FiniteSingleCancellation.tubeRadius (oneSign b)))
        (actualReferenceGenerator b) (SingleKinkCancellation.diskShift p.1,p.2) := rfl

end Poincare4D.ClaspBandShear
