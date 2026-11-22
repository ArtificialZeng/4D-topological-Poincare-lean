import B7ActualLeftLongitudeStep

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory
open scoped ContinuousMap
namespace Poincare4D.B7RoofCover

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open DifferentialGeometry.Topology (loopCircle)
open DifferentialGeometry.Topology.VanKampen

variable {Q : LevelTree} {J : Input Q} (D : Radii J)
variable (F : Set (PortIndex Q 0)) (a : PortIndex Q 0)

def stepPhasePi1 (ha : a ∉ F) :
    FundamentalGroup (StepOverlap D F a) (stepOverlapBase D F a) →* FundamentalGroup loopCircle 0 :=
  FundamentalGroup.mapOfEq (stepLongitudePhase D F a ha) (stepLongitudePhase_base D F a ha)

def stepLongitudePi1 : FundamentalGroup loopCircle 0 →* StepLeftGroup D F a :=
  FundamentalGroup.mapOfEq (stepMarkedLongitude D F a) (stepMarkedLongitude_zero D F a)

/-- The whole original left overlap homomorphism factors through phase and
the literal marked longitude, at exactly the original step basepoint. -/
theorem stepLeftArrow_throughLongitude (ha : a ∉ F) :
    (stepLeftArrow D F a).hom =
      (stepLongitudePi1 D F a).comp (stepPhasePi1 D F a ha) := by
  let hphase := stepLongitudePhase_base D F a ha
  let hzero := stepMarkedLongitude_zero D F a
  let hcomp := (congrArg (stepMarkedLongitude D F a) hphase).trans hzero
  have hb : stepInterLeft D F a (stepOverlapBase D F a) = stepLeftBase D F a := rfl
  exact (mapOfEq_eq_of_basedHomotopy hb hcomp (stepLeftThroughLongitude D F a ha)).trans
    (fundamentalGroup_mapOfEq_comp (stepLongitudePhase D F a ha) (stepMarkedLongitude D F a)
      hphase hzero)

def stepLongitudeClass : StepLeftGroup D F a :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (stepLongitudeLoop D F a))

private abbrev circleClass : FundamentalGroup loopCircle 0 :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleGeneratorPath)

theorem stepLongitudeClass_eq_circle_read :
    stepLongitudePi1 D F a circleClass = stepLongitudeClass D F a :=
  mapOfEq_fromLoop (stepMarkedLongitude D F a) (stepMarkedLongitude_zero D F a) circleGeneratorPath

theorem stepPhasePi1_surjective (ha : a ∉ F) : Function.Surjective (stepPhasePi1 D F a ha) := by
  intro g
  let s := stepLongitudeSection D F a
  let f := stepLongitudePhase D F a ha
  let hs := stepLongitudeSection_zero D F a
  let hf := stepLongitudePhase_base D F a ha
  refine ⟨FundamentalGroup.mapOfEq s hs g,?_⟩
  have hc := fundamentalGroup_mapOfEq_comp s f hs hf
  change ((FundamentalGroup.mapOfEq f hf).comp (FundamentalGroup.mapOfEq s hs)) g = g
  rw [← hc]
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  have hq : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = g :=
    congrArg FundamentalGroup.fromPath hp
  rw [← hq, mapOfEq_fromLoop]
  apply congrArg (fun q : Path (0 : loopCircle) 0 => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
  apply Path.ext
  funext t
  exact stepLongitudePhase_section D F a ha (p t)

theorem stepLeftArrow_range (ha : a ∉ F) :
    range (stepLeftArrow D F a).hom = (Subgroup.zpowers (stepLongitudeClass D F a) : Set (StepLeftGroup D F a)) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨n,hn⟩ := exists_zpow_fundamentalGroup_loopCircle (stepPhasePi1 D F a ha x)
    apply Subgroup.mem_zpowers_iff.mpr
    refine ⟨n,?_⟩
    rw [stepLeftArrow_throughLongitude D F a ha, MonoidHom.comp_apply, hn,
      map_zpow, stepLongitudeClass_eq_circle_read]
  · intro hy
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hy
    obtain ⟨x,hx⟩ := stepPhasePi1_surjective D F a ha (circleClass ^ n)
    refine ⟨x,?_⟩
    rw [stepLeftArrow_throughLongitude D F a ha, MonoidHom.comp_apply, hx,
      map_zpow, stepLongitudeClass_eq_circle_read, hn]

theorem stepLongitudeClass_mem_range (ha : a ∉ F) :
    stepLongitudeClass D F a ∈ range (stepLeftArrow D F a).hom := by
  rw [stepLeftArrow_range D F a ha]
  exact Subgroup.mem_zpowers_iff.mpr ⟨1, zpow_one _⟩

/-- The normal subgroup defining the accepted quotient-left factor is exactly
the normal closure of this one original marked longitude. -/
theorem stepLeftNormalClosure_eq_longitude (ha : a ∉ F) :
    Subgroup.normalClosure (range (stepLeftArrow D F a).hom) =
      Subgroup.normalClosure ({stepLongitudeClass D F a} : Set (StepLeftGroup D F a)) := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rw [stepLeftArrow_range D F a ha]
    intro x hx
    obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact (Subgroup.normalClosure _).zpow_mem
      (Subgroup.subset_normalClosure (mem_singleton _)) n
  · exact Subgroup.normalClosure_mono (singleton_subset_iff.mpr (stepLongitudeClass_mem_range D F a ha))

theorem stepMarkedLongitude_killed (ha : a ∉ F) :
    (stepLeftAmbient D F a).hom (stepLongitudeClass D F a) = 1 := by
  obtain ⟨g,hg⟩ := stepLongitudeClass_mem_range D F a ha
  have he := DFunLike.congr_fun
    (congrArg GrpCat.Hom.hom (portPushout D F a ha).w) g
  change (stepLeftAmbient D F a).hom ((stepLeftArrow D F a).hom g) =
    (stepRightAmbient D F a).hom ((stepRightArrow D F a).hom g) at he
  rw [hg, stepRightArrow_eq_one D F a ha, map_one] at he
  exact he

/-- Return to the original complement using its existing roof read and
its existing actual whisker. -/
theorem markedLongitude_original_killed (K : B7UpperAccess.Input Q)
    (E : Radii (fromUpperInput K)) (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) (ha : a ∉ F) :
    (ambientToJointPi1 K E F a).symm
      (FundamentalGroup.map (subsetMap (step_subset E F a)) (stepAnchor E F a)
        ((stepLeftAmbient E F a).hom (stepLongitudeClass E F a))) = 1 := by
  rw [stepMarkedLongitude_killed E F a ha, map_one, map_one]

end Poincare4D.B7RoofCover
