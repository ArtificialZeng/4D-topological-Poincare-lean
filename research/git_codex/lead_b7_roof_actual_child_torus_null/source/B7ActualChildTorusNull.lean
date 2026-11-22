import B7ActualChildTorusGeometry

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7RoofCover

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Row4Design (branchSet)
open GlobalSelfPlumbing (normalRadius)
open GlobalPlumbingCore (normalZero)

section Based
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
variable {f : C(Y,Z)} {b : Y}

theorem basedNull_mapPath (H : f.HomotopyRel (ContinuousMap.const Y (f b)) {b})
    (p : Path b b) : (p.map f.continuous).Homotopic (Path.refl (f b)) := by
  refine ⟨{
    toFun := fun q => H (q.1,p q.2)
    continuous_toFun := H.continuous.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd))
    map_zero_left := fun t => H.apply_zero (p t)
    map_one_left := fun t => H.apply_one (p t)
    prop' := ?_ }⟩
  intro t s hs
  have h : p s = b := by
    simp only [mem_insert_iff, mem_singleton_iff] at hs
    rcases hs with rfl | rfl
    · exact p.source
    · exact p.target
  exact H.eq_fst t (show p s ∈ ({b} : Set Y) from h)

theorem fromPath_eq_one_of_homotopic_refl {z : Z} {p : Path z z}
    (h : p.Homotopic (Path.refl z)) : FundamentalGroup.fromPath ⟦p⟧ = 1 :=
  congrArg FundamentalGroup.fromPath (Quotient.sound h)

theorem basedNull_map_eq_one (H : f.HomotopyRel (ContinuousMap.const Y (f b)) {b})
    (g : FundamentalGroup Y b) : FundamentalGroup.map f b g = 1 := by
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  rw [← ActualLowSpinePi1Proof.fromPath_toPath g, ← hp]
  exact (ActualLowSpinePi1Proof.map_fromPath f p).trans
    (fromPath_eq_one_of_homotopic_refl (basedNull_mapPath H p))

end Based

abbrev NormalDisk := ↥(closedBall (0 : ℂ) normalRadius)

def shrinkNormal (u : I) (z : NormalDisk) : NormalDisk :=
  ⟨(1-u.val) • z.val, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr u.property.2)]
    exact (mul_le_of_le_one_left (norm_nonneg z.val) (sub_le_self _ u.property.1)).trans
      (mem_closedBall_zero_iff.mp z.property))⟩

theorem continuous_shrinkNormal : Continuous (fun q : I × NormalDisk => shrinkNormal q.1 q.2) :=
  (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem shrinkNormal_zero (z : NormalDisk) : shrinkNormal 0 z = z :=
  Subtype.ext (by simp [shrinkNormal])

theorem shrinkNormal_one (z : NormalDisk) : shrinkNormal 1 z = normalZero :=
  Subtype.ext (by simp [shrinkNormal,normalZero])

theorem shrinkNormal_center (u : I) : shrinkNormal u normalZero = normalZero :=
  Subtype.ext (by simp [shrinkNormal,normalZero])

section Branch
variable {Q : LevelTree} {J : Input Q} (D : Radii J) (a : PortIndex Q 0)

def torusPhase : C(↥(torus Q a), MarkCircle Q a) :=
  ⟨fun x => ((markedTorusHomeo a).symm x).1,
    continuous_fst.comp (markedTorusHomeo a).symm.continuous⟩

theorem torusPhase_anchor :
    torusPhase a (markedAnchor D a) = (centerParameter (seam Q a).val.count).1 :=
  congrArg Prod.fst (markedAnchor_coords D a)

def normalTorusMotion : C(I × ↥(torus Q a),↥(torus Q a)) := by
  let e := markedTorusHomeo a
  let q : I × ↥(torus Q a) → MarkParams Q a := fun x => e.symm x.2
  have hq : Continuous q := e.symm.continuous.comp continuous_snd
  refine ⟨fun x => e ((q x).1,shrinkNormal x.1 (q x).2),?_⟩
  exact e.continuous.comp ((continuous_fst.comp hq).prodMk
    (continuous_shrinkNormal.comp (continuous_fst.prodMk (continuous_snd.comp hq))))

theorem normalTorusMotion_coordinates (u : I) (p : MarkParams Q a) :
    normalTorusMotion a (u,markedTorusHomeo a p) =
      markedTorusHomeo a (p.1,shrinkNormal u p.2) := by
  change markedTorusHomeo a (((markedTorusHomeo a).symm (markedTorusHomeo a p)).1,
    shrinkNormal u ((markedTorusHomeo a).symm (markedTorusHomeo a p)).2) = _
  rw [Homeomorph.symm_apply_apply]

theorem normalTorusMotion_anchor (u : I) :
    normalTorusMotion a (u,markedAnchor D a) = markedAnchor D a := by
  rw [← markedTorusHomeo_center D a, normalTorusMotion_coordinates]
  change markedTorusHomeo a (_,shrinkNormal u normalZero) =
    markedTorusHomeo a (centerParameter (seam Q a).val.count)
  rw [shrinkNormal_center]
  rfl

abbrev childTorusIn := subsetMap (torus_in_branch D a)

def pushToLongitude :
    (childTorusIn D a).HomotopyRel ((zeroLongitude D a).comp (torusPhase a)) {markedAnchor D a} where
  toFun := fun x => childTorusIn D a (normalTorusMotion a x)
  continuous_toFun := (childTorusIn D a).continuous.comp (normalTorusMotion a).continuous
  map_zero_left x := by
    obtain ⟨p,rfl⟩ := (markedTorusHomeo a).surjective x
    rw [normalTorusMotion_coordinates, shrinkNormal_zero]
  map_one_left x := by
    obtain ⟨p,rfl⟩ := (markedTorusHomeo a).surjective x
    rw [normalTorusMotion_coordinates, shrinkNormal_one]
    change childTorusIn D a (markedTorusHomeo a (p.1,normalZero)) =
      zeroLongitude D a (((markedTorusHomeo a).symm (markedTorusHomeo a p)).1)
    rw [Homeomorph.symm_apply_apply]
    rfl
  prop' t x hx := by
    obtain rfl : x = markedAnchor D a := hx
    exact congrArg (childTorusIn D a) (normalTorusMotion_anchor D a t)

private def diskSegment (c : ChildDisk Q a) (x : I × ChildDisk Q a) : ChildDisk Q a :=
  ⟨(1-x.1.val) • x.2.val + x.1.val • c.val,
    (convex_closedBall (0 : ℂ) _ ) x.2.property c.property
      (sub_nonneg.mpr x.1.property.2) x.1.property.1 (sub_add_cancel _ _)⟩

private theorem continuous_diskSegment (c : ChildDisk Q a) :
    Continuous (diskSegment a c) := by
  apply Continuous.subtype_mk
  fun_prop

private theorem diskSegment_zero (c z : ChildDisk Q a) : diskSegment a c (0,z) = z :=
  Subtype.ext (by simp [diskSegment])

private theorem diskSegment_one (c z : ChildDisk Q a) : diskSegment a c (1,z) = c :=
  Subtype.ext (by simp [diskSegment])

private theorem diskSegment_fixed (c : ChildDisk Q a) (t : I) : diskSegment a c (t,c) = c := by
  apply Subtype.ext
  change (1-t.val) • c.val + t.val • c.val = c.val
  rw [← add_smul, sub_add_cancel, one_smul]

private def coreAnchor : ChildDisk Q a :=
  circleInChildDisk a (centerParameter (seam Q a).val.count).1

private theorem coreAnchor_read : childCoreDisk a (coreAnchor a) = childTorusIn D a (markedAnchor D a) := by
  rw [coreAnchor, childCoreDisk_boundary D a, ← markedTorusHomeo_center D a]
  rfl

/-- The longitude is contracted along the actual child core disk, keeping
its marked boundary point fixed throughout. -/
def contractLongitude :
    ((zeroLongitude D a).comp (torusPhase a)).HomotopyRel
      (ContinuousMap.const _ (childTorusIn D a (markedAnchor D a))) {markedAnchor D a} where
  toFun := fun x => childCoreDisk a (diskSegment a (coreAnchor a) (x.1,circleInChildDisk a (torusPhase a x.2)))
  continuous_toFun := (childCoreDisk a).continuous.comp
    ((continuous_diskSegment a (coreAnchor a)).comp (continuous_fst.prodMk
      (((circleInChildDisk a).continuous.comp (torusPhase a).continuous).comp continuous_snd)))
  map_zero_left x := by
    simp only [diskSegment_zero, childCoreDisk_boundary D a, ContinuousMap.comp_apply]
  map_one_left x := by
    simp only [diskSegment_one, coreAnchor_read D a, ContinuousMap.const_apply]
  prop' t x hx := by
    obtain rfl : x = markedAnchor D a := hx
    change childCoreDisk a (diskSegment a (coreAnchor a)
      (t,circleInChildDisk a (torusPhase a (markedAnchor D a)))) =
        zeroLongitude D a (torusPhase a (markedAnchor D a))
    rw [torusPhase_anchor D a]
    change childCoreDisk a (diskSegment a (coreAnchor a) (t,coreAnchor a)) =
      zeroLongitude D a (centerParameter (seam Q a).val.count).1
    rw [diskSegment_fixed, coreAnchor, childCoreDisk_boundary D a]

def childTorusNull :
    (childTorusIn D a).HomotopyRel
      (ContinuousMap.const _ (childTorusIn D a (markedAnchor D a))) {markedAnchor D a} :=
  (pushToLongitude D a).trans (contractLongitude D a)

theorem childTorus_map_eq_one (g : FundamentalGroup ↥(torus Q a) (markedAnchor D a)) :
    FundamentalGroup.map (childTorusIn D a) (markedAnchor D a) g = 1 :=
  basedNull_map_eq_one (childTorusNull D a) g

/-- The exact retracted right torus read of the original cover is trivial. -/
theorem rightTorusPi1_eq_one (p : Path (markedAnchor D a) (markedAnchor D a)) :
    (childRetraction D a).pi1Equiv (rightTorusLeg D a (markedAnchor D a))
      (FundamentalGroup.map (rightTorusLeg D a) (markedAnchor D a) (FundamentalGroup.fromPath ⟦p⟧)) = 1 := by
  rw [rightTorusPi1 D a p]
  let k := childTorusIn D a
  let e := congrArg (fun f : C(↥(torus Q a),↥(branchSet Q 2 a)) => f (markedAnchor D a))
    (rightTorusLeg_retract D a)
  have hh := (basedNull_mapPath (childTorusNull D a) p).pathCast e e
  have hRefl : (Path.refl (k (markedAnchor D a))).cast e e =
      Path.refl (((childRetraction D a).retract.comp (rightTorusLeg D a)) (markedAnchor D a)) := by
    apply Path.ext
    funext t
    exact e.symm
  rw [hRefl] at hh
  exact fromPath_eq_one_of_homotopic_refl hh

end Branch
end Poincare4D.B7RoofCover
