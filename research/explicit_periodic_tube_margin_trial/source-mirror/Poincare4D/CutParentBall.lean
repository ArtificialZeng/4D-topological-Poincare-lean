import Poincare4D.CutParentCross
import Poincare4D.CutGeneratorTube
import Poincare4D.ClosedCrossBoundary

/-! The actual cut-open one-kink parent is a closed Euclidean four-ball.
The full two co-core products and the cut generator cylinder are transported
by that same homeomorphism. Their standard ambient placement and Kirby zero
framing are not asserted. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutParentBall
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open ActualParentKirbyBridge

abbrev E4 := ClosedCrossBall.E4

def homeomorph (negative : Bool) : CutSpace negative ≃ₜ closedBall (0:E4) 1 :=
  (CutParentCross.cutCrossHomeomorph negative).trans
    (ClosedCrossBall.homeomorph (by norm_num : 0<normalRadius) (by norm_num : normalRadius≤(1:ℝ)))

theorem homeomorph_apply (negative : Bool) (p : CutSpace negative) :
    (homeomorph negative p:E4) =
      ClosedCrossBall.radialMap normalRadius 1 (CutParentCross.cutCrossHomeomorph negative p) := rfl

def ballCocore (negative b : Bool) : C(Cocore,closedBall (0:E4) 1) :=
  ⟨fun p => homeomorph negative (cutCocore negative b p),
    (homeomorph negative).continuous.comp (cutCocore negative b).continuous⟩

theorem isClosedEmbedding_ballCocore (negative b : Bool) : IsClosedEmbedding (ballCocore negative b) :=
  (homeomorph negative).isClosedEmbedding.comp (isClosedEmbedding_cutCocore negative b)

theorem disjoint_ballCocore (negative : Bool) :
    Disjoint (range (ballCocore negative false)) (range (ballCocore negative true)) := by
  rw [disjoint_left]
  rintro _ ⟨p,rfl⟩ ⟨q,hq⟩
  have h := (homeomorph negative).injective hq
  exact (Set.disjoint_left.mp (disjoint_cutCocore negative)) ⟨p,rfl⟩ ⟨q,h⟩

def ballTube (negative : Bool) :
    C(I × CutGeneratorLift.NormalDisk negative,closedBall (0:E4) 1) :=
  ⟨fun p => homeomorph negative (CutGeneratorLift.cutTube negative p),
    (homeomorph negative).continuous.comp (CutGeneratorLift.cutTube negative).continuous⟩

theorem isClosedEmbedding_ballTube (negative : Bool) : IsClosedEmbedding (ballTube negative) :=
  (homeomorph negative).isClosedEmbedding.comp (CutGeneratorLift.isClosedEmbedding_cutTube negative)

theorem ballTube_zero (negative : Bool) (w : CutGeneratorLift.NormalDisk negative) :
    ballTube negative (0,w) = ballCocore negative false (tubeCutDisk negative w) :=
  congrArg (homeomorph negative) (CutGeneratorLift.cutTube_zero negative w)

theorem ballTube_one (negative : Bool) (w : CutGeneratorLift.NormalDisk negative) :
    ballTube negative (1,w) = ballCocore negative true (tubeCutDisk negative w) :=
  congrArg (homeomorph negative) (CutGeneratorLift.cutTube_one negative w)

theorem ballTube_mem_ballCocore_iff (negative b : Bool) (t : I)
    (w : CutGeneratorLift.NormalDisk negative) :
    ballTube negative (t,w) ∈ range (ballCocore negative b) ↔ t=(if b then 1 else 0) := by
  rw [←CutGeneratorLift.cutTube_mem_cutCocore_iff negative b t w]
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p,(homeomorph negative).injective hp⟩
  · rintro ⟨p,hp⟩
    exact ⟨p,congrArg (homeomorph negative) hp⟩

theorem ballTube_intersection_ballCocore (negative b : Bool) :
    range (ballTube negative) ∩ range (ballCocore negative b) =
      range (fun w : CutGeneratorLift.NormalDisk negative =>
        ballCocore negative b (tubeCutDisk negative w)) := by
  ext x
  constructor
  · rintro ⟨⟨⟨t,w⟩,rfl⟩,hm⟩
    have ht := (ballTube_mem_ballCocore_iff negative b t w).mp hm
    subst t
    refine ⟨w,?_⟩
    cases b
    · exact (ballTube_zero negative w).symm
    · exact (ballTube_one negative w).symm
  · rintro ⟨w,rfl⟩
    refine ⟨?_,⟨tubeCutDisk negative w,rfl⟩⟩
    cases b
    · exact ⟨(0,w),ballTube_zero negative w⟩
    · exact ⟨(1,w),ballTube_one negative w⟩


/-- The original parent is recovered from this same actual ball by folding
its two complete co-core products. -/
def ballFold (negative : Bool) : C(closedBall (0:E4) 1,Space negative) :=
  (fold negative).comp ⟨(homeomorph negative).symm,(homeomorph negative).symm.continuous⟩

theorem isQuotientMap_ballFold (negative : Bool) : IsQuotientMap (ballFold negative) :=
  IsQuotientMap.of_surjective_continuous
    ((surjective_fold negative).comp (homeomorph negative).symm.surjective)
    (ballFold negative).continuous

theorem ballFold_ballCocore (negative b : Bool) (p : Cocore) :
    ballFold negative (ballCocore negative b p) = cocore negative p := by
  change fold negative ((homeomorph negative).symm (homeomorph negative (cutCocore negative b p))) = _
  rw [Homeomorph.symm_apply_apply,fold_cutCocore]

theorem ballFold_ballTube (negative : Bool) (t : I) (w : CutGeneratorLift.NormalDisk negative) :
    ballFold negative (ballTube negative (t,w)) =
      (ExplicitPeriodicTube.tube negative ((((3/4+(t:ℝ)):ℝ):loopCircle),w) : Space negative) := by
  change fold negative ((homeomorph negative).symm
    (homeomorph negative (CutGeneratorLift.cutTube negative (t,w)))) = _
  rw [Homeomorph.symm_apply_apply,CutGeneratorLift.fold_cutTube]

/-- Complete actual ball-fold fibers, preserving the entire three-dimensional
co-core parameter. Standard placement of those two products is not assumed. -/
theorem ballFold_eq_iff (negative : Bool) (x y : closedBall (0:E4) 1) :
    ballFold negative x = ballFold negative y ↔ x=y ∨ ∃ p : Cocore,
      (x=ballCocore negative false p ∧ y=ballCocore negative true p) ∨
      (x=ballCocore negative true p ∧ y=ballCocore negative false p) := by
  constructor
  · intro h
    rcases (fold_eq_iff negative ((homeomorph negative).symm x)
      ((homeomorph negative).symm y)).mp h with he | ⟨p,he|he⟩
    · exact Or.inl ((homeomorph negative).symm.injective he)
    · exact Or.inr ⟨p,Or.inl ⟨
        (homeomorph negative).apply_symm_apply x |>.symm.trans (congrArg (homeomorph negative) he.1),
        (homeomorph negative).apply_symm_apply y |>.symm.trans (congrArg (homeomorph negative) he.2)⟩⟩
    · exact Or.inr ⟨p,Or.inr ⟨
        (homeomorph negative).apply_symm_apply x |>.symm.trans (congrArg (homeomorph negative) he.1),
        (homeomorph negative).apply_symm_apply y |>.symm.trans (congrArg (homeomorph negative) he.2)⟩⟩
  · rintro (rfl|⟨p,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩)
    · rfl
    · rw [ballFold_ballCocore,ballFold_ballCocore]
    · rw [ballFold_ballCocore,ballFold_ballCocore]

end Poincare4D.CutParentBall
