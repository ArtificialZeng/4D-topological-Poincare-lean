import B7ActualLeftLongitudeRelator
import DifferentialGeometry.Topology.Algebra.Group.FreeProduct

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory
namespace Poincare4D.B7RoofCover

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open DifferentialGeometry.Topology (loopCircle)
open DifferentialGeometry.Algebra.Group (coprodIMulEquiv coprodIMulEquiv_comp_of)

variable {Q : LevelTree} {J : Input Q} (D : Radii J)
variable (F : Set (PortIndex Q 0)) (a : PortIndex Q 0)

def rootLongitudeClass : FundamentalGroup ↥(B7Roof.positiveFace Q) (parentLongitudeAnchor D a) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (rootMarkedLongitudeLoop D a))

theorem stepLongitudeClass_in_face :
    FundamentalGroup.mapOfEq (stepRootFaceIn D F a) (stepRootFaceIn_anchor D F a)
      (rootLongitudeClass D a) = stepLongitudeClass D F a := by
  rw [rootLongitudeClass, mapOfEq_fromLoop, stepLongitudeClass]
  apply congrArg (fun p : Path (stepLeftBase D F a) (stepLeftBase D F a) =>
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
  apply Path.ext
  rfl

theorem stepLeftArrow_throughRootFace (ha : a ∉ F) :
    (stepLeftArrow D F a).hom =
      (FundamentalGroup.mapOfEq (stepRootFaceIn D F a) (stepRootFaceIn_anchor D F a)).comp
        ((FundamentalGroup.mapOfEq (rootMarkedLongitude D a) (rootMarkedLongitude_zero D a)).comp
          (stepPhasePi1 D F a ha)) := by
  rw [stepLeftArrow_throughLongitude D F a ha]
  have he := fundamentalGroup_mapOfEq_comp (rootMarkedLongitude D a) (stepRootFaceIn D F a)
    (rootMarkedLongitude_zero D a) (stepRootFaceIn_anchor D F a)
  exact congrArg (fun g : FundamentalGroup loopCircle 0 →* StepLeftGroup D F a =>
    g.comp (stepPhasePi1 D F a ha)) he

abbrev LongitudeLeftQuotient :=
  StepLeftGroup D F a ⧸ Subgroup.normalClosure ({stepLongitudeClass D F a} : Set (StepLeftGroup D F a))

abbrev LongitudeFactors (b : Bool) : Type :=
  match b with
  | false => LongitudeLeftQuotient D F a
  | true => ChildGroup D a

instance longitudeFactorsGroup (b : Bool) : Group (LongitudeFactors D F a b) := by
  cases b <;> dsimp only [LongitudeFactors] <;> infer_instance

variable (ha : a ∉ F)

def longitudeFactorEquiv (b : Bool) :
    QuotientFactors (stepLeftArrow D F a).hom (ChildGroup D a) b ≃* LongitudeFactors D F a b := by
  cases b
  · exact QuotientGroup.quotientMulEquivOfEq (stepLeftNormalClosure_eq_longitude D F a ha)
  · exact MulEquiv.refl _

def actualSingleLongitudeEquiv :
    StepGroup D F a ≃* Monoid.CoprodI (LongitudeFactors D F a) :=
  (actualStepQuotientEquiv D F a ha).trans (coprodIMulEquiv _ _ (longitudeFactorEquiv D F a ha))

theorem actualSingleLongitude_left (x : StepLeftGroup D F a) :
    actualSingleLongitudeEquiv D F a ha ((stepLeftAmbient D F a).hom x) =
      Monoid.CoprodI.of (M := LongitudeFactors D F a) (i := false)
        (QuotientGroup.mk' (Subgroup.normalClosure ({stepLongitudeClass D F a} : Set (StepLeftGroup D F a))) x) := by
  change coprodIMulEquiv _ _ (longitudeFactorEquiv D F a ha)
    (actualStepQuotientEquiv D F a ha ((stepLeftAmbient D F a).hom x)) = _
  rw [actualStepQuotient_left D F a ha x]
  have h := DFunLike.congr_fun (coprodIMulEquiv_comp_of _ _ (longitudeFactorEquiv D F a ha) false)
    (QuotientGroup.mk' (Subgroup.normalClosure (range (stepLeftArrow D F a).hom)) x)
  exact h

theorem actualSingleLongitude_right (x : StepRightGroup D F a) :
    actualSingleLongitudeEquiv D F a ha ((stepRightAmbient D F a).hom x) =
      Monoid.CoprodI.of (M := LongitudeFactors D F a) (i := true) (actualChildFactor D F a x) := by
  change coprodIMulEquiv _ _ (longitudeFactorEquiv D F a ha)
    (actualStepQuotientEquiv D F a ha ((stepRightAmbient D F a).hom x)) = _
  rw [actualStepQuotient_right D F a ha x]
  have h := DFunLike.congr_fun (coprodIMulEquiv_comp_of _ _ (longitudeFactorEquiv D F a ha) true)
    (actualChildFactor D F a x)
  exact h

end Poincare4D.B7RoofCover
