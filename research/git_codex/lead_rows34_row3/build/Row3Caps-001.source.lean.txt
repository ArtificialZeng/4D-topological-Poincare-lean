import R34SpineConverse
import TorusOff
import Row3LowNonterminal

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.Thm51Rows34
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteKinkCore (SourceDisk SmallDisk sourceCenter)
open PlacementContractR3
open ActualLowSpinePi1Proof

/-- A point in a specified source sheet, with its literal chart coordinate. -/
def sourceNear {n : ℕ} (a : FiniteKinkPorts.Label n) (z : SmallDisk) : SourceDisk n :=
  ⟨FiniteKinkPorts.center a + (z : Plane), by
    rw [mem_closedBall_zero_iff]
    have hc := FiniteKinkPorts.norm_center_le a
    have hz := mem_closedBall_zero_iff.mp z.property
    calc
      ‖FiniteKinkPorts.center a + (z : Plane)‖ ≤ ‖FiniteKinkPorts.center a‖ + ‖(z : Plane)‖ := norm_add_le _ _
      _ ≤ FiniteKinkPorts.outerRadius n := by
        dsimp [FiniteKinkPorts.outerRadius]
        norm_num [portRadius] at hz
        linarith⟩

theorem sourceNear_mem {n : ℕ} (a : FiniteKinkPorts.Label n) (z : SmallDisk) :
    sourceNear a z ∈ FiniteKinkCore.holePiece a := by
  change dist (FiniteKinkPorts.center a + (z : Plane)) (FiniteKinkPorts.center a) ≤ portRadius
  simpa only [dist_eq_norm, add_sub_cancel_left] using mem_closedBall_zero_iff.mp z.property

theorem sourceNear_ne {n : ℕ} (a : FiniteKinkPorts.Label n) (z : SmallDisk)
    (hz : (z : Plane) ≠ 0) (b : FiniteKinkPorts.Label n) : sourceNear a z ≠ sourceCenter b := by
  intro h
  have hv := congrArg Subtype.val h
  change FiniteKinkPorts.center a + (z : Plane) = FiniteKinkPorts.center b at hv
  by_cases hab : a = b
  · subst b
    apply hz
    exact add_left_cancel (hv.trans (add_zero _).symm)
  · have hs := FiniteKinkPorts.center_separation a b hab
    have hd : dist (FiniteKinkPorts.center a) (FiniteKinkPorts.center b) = ‖(z : Plane)‖ := by
      rw [← hv, dist_comm, dist_self_add_left]
    rw [hd] at hs
    have hb := mem_closedBall_zero_iff.mp z.property
    norm_num [portRadius] at hb
    linarith

theorem jointPush_sourceNear {n : ℕ} (s : Fin n → Bool) (a : FiniteKinkPorts.Label n)
    (z : SmallDisk) (w : GlobalPlumbingPushOff.NormalDisk) :
    FiniteNormalPushOff.jointPush s (sourceNear a z, w) =
      FiniteKinkPlumbing.localInclusion s a.1 (GlobalPlumbingPushOff.localSheet (s a.1) a.2 z w) := by
  rw [FiniteNormalPushOff.jointPush_on_piece s (some a) ⟨_, sourceNear_mem a z⟩]
  change FiniteKinkPlumbing.localInclusion s a.1
    (GlobalPlumbingPushOff.localSheet (s a.1) a.2
      (FiniteKinkCore.holeCoordinate a ⟨sourceNear a z, sourceNear_mem a z⟩) w) = _
  have he : FiniteKinkCore.holeCoordinate a ⟨sourceNear a z, sourceNear_mem a z⟩ = z := by
    apply Subtype.ext
    exact add_sub_cancel_left _ _
  rw [he]

/-- The source normal circle, now identified with the indicated plumbing sheet. -/
def sheetCircle (T : LevelTree) (v : Vertex T 1) (k : Fin (T.kinkCount 1 v))
    (b : Bool) (z : SmallDisk) (hz : (z : Plane) ≠ 0) :
    C(S1, ThreeStageMeridian.ThreeStageLowSpineComplement T) :=
  sourceCircle T v (sourceNear (k,b) z) (sourceNear_ne (k,b) z hz)
    normalRadius (by norm_num [normalRadius]) le_rfl

theorem sheetCircle_val (T : LevelTree) (v : Vertex T 1) (k : Fin (T.kinkCount 1 v))
    (b : Bool) (z : SmallDisk) (hz : (z : Plane) ≠ 0) (u : S1) :
    (sheetCircle T v k b z hz u).val =
      CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn T 1 v
        (FiniteKinkPlumbing.localInclusion (T.sign 1 v) k
          (GlobalPlumbingPushOff.localSheet (T.sign 1 v k) b z
            (normalCirclePoint normalRadius (by norm_num [normalRadius]) le_rfl u))) := by
  change CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn T 1 v
    (FiniteNormalPushOff.jointPush _ _) = _
  rw [jointPush_sourceNear]

theorem sheetCircle_null (T : LevelTree) (_hT : LowNonterminal T 2)
    (v : Vertex T 1) (k : Fin (T.kinkCount 1 v)) (b : Bool)
    (z : SmallDisk) (hz : (z : Plane) ≠ 0) : (sheetCircle T v k b z hz).Nullhomotopic :=
  row3SourceMeridianNull T v (sourceNear (k,b) z) (sourceNear_ne (k,b) z hz)
    normalRadius (by norm_num [normalRadius]) le_rfl

/-- Real source coordinates used on the two sheets. -/
def faceSource : SmallDisk := ⟨(ThreeStageMeridian.faceRadius : ℂ), by
  rw [mem_closedBall_zero_iff, Complex.norm_real]
  norm_num [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap, normalRadius, portRadius]⟩
def normalSource : SmallDisk := ⟨(normalRadius : ℂ), by
  rw [mem_closedBall_zero_iff, Complex.norm_real]
  norm_num [normalRadius, portRadius]⟩
theorem faceSource_ne : (faceSource : Plane) ≠ 0 := by
  norm_num [faceSource, ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap, normalRadius, portRadius]
theorem normalSource_ne : (normalSource : Plane) ≠ 0 := by
  norm_num [normalSource, normalRadius]

/-- Reflection of the normal parameter in a negative plumbing. -/
def circleTwist (negative : Bool) : C(S1,S1) :=
  ⟨fun u => ⟨KinkyPlumbing.planeTwist negative u, by
    rw [mem_sphere_zero_iff_norm, KinkyPlumbing.norm_planeTwist]
    exact mem_sphere_zero_iff_norm.mp u.property⟩,
    ((KinkyPlumbing.planeTwist negative).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem torusPatch_realization (negative : Bool) (p : S1 × S1) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (torusPatch negative p) = torusAmbient p := by
  change ((KinkyPlumbing.closedPlumbingHomeomorph negative _)
    ((KinkyPlumbing.closedPlumbingHomeomorph negative _).symm ⟨_, _⟩)).val = _
  rw [Homeomorph.apply_symm_apply]

theorem firstSheet_eq (negative : Bool) (u : S1) :
    GlobalPlumbingPushOff.localSheet negative true faceSource
      (normalCirclePoint normalRadius (by norm_num [normalRadius]) le_rfl (circleTwist negative u)) =
        torusPatch negative (u,one) := by
  apply (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).injective
  apply Subtype.ext
  change KinkyPlumbing.closedRealization negative _ _ = KinkyPlumbing.closedRealization negative _ _
  rw [GlobalPlumbingPushOff.localSheet_realization, torusPatch_realization]
  simp only [ite_true, KinkyPlumbing.signedSwap_apply]
  apply Prod.ext
  · change KinkyPlumbing.planeTwist negative (normalRadius • KinkyPlumbing.planeTwist negative (u : ℂ)) = _
    rw [map_smul, KinkyPlumbing.planeTwist_involutive]
    rfl
  · cases negative <;> simp [KinkyPlumbing.planeTwist, faceSource, torusAmbient, one]

/-- The actual distinguished torus with its complement certificate. -/
def row3Torus (T : LevelTree) (v : Vertex T 1) (k : Fin (T.kinkCount 1 v)) :
    C(S1 × S1, SpineComplement (carriedSpines T 2) 1) :=
  ⟨fun p => ⟨distinguishedTorus T 2 1 one_le_two v k p, torusOffTarget_holds T v k p⟩,
    (distinguishedTorus T 2 1 one_le_two v k).continuous.subtype_mk _⟩

def firstGenerator (T : LevelTree) (v : Vertex T 1) (k : Fin (T.kinkCount 1 v)) :
    C(S1, SpineComplement (carriedSpines T 2) 1) :=
  (row3Torus T v k).comp ⟨fun u => (u,one), continuous_id.prodMk continuous_const⟩

def secondGenerator (T : LevelTree) (v : Vertex T 1) (k : Fin (T.kinkCount 1 v)) :
    C(S1, SpineComplement (carriedSpines T 2) 1) :=
  (row3Torus T v k).comp ⟨fun w => (one,w), continuous_const.prodMk continuous_id⟩

theorem firstGenerator_null (T : LevelTree) (hT : LowNonterminal T 2)
    (v : Vertex T 1) (k : Fin (T.kinkCount 1 v)) : (firstGenerator T v k).Nullhomotopic := by
  have hn := ((sheetCircle_null T hT v k true faceSource faceSource_ne).comp_left
    (circleTwist (T.sign 1 v k))).comp_right (transferMap T)
  have he : (transferMap T).comp ((sheetCircle T v k true faceSource faceSource_ne).comp
      (circleTwist (T.sign 1 v k))) = firstGenerator T v k := by
    apply ContinuousMap.ext
    intro u
    apply Subtype.ext
    apply Subtype.ext
    change compare T (sheetCircle T v k true faceSource faceSource_ne (circleTwist (T.sign 1 v k) u)).val = _
    rw [sheetCircle_val, firstSheet_eq, compare_block]
    rfl
  exact he ▸ hn

/-- Move the second coordinate radially from the face torus to the inner normal circle. -/
def slideRadius (t : unitInterval) : ℝ :=
  (1 - (t : ℝ)) * ThreeStageMeridian.faceRadius + (t : ℝ) * normalRadius

theorem slideRadius_bounds (t : unitInterval) :
    0 < slideRadius t ∧ slideRadius t ≤ portRadius := by
  have h0 := t.property.1
  have h1 := t.property.2
  dsimp [slideRadius, ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap]
  norm_num [normalRadius, portRadius] at *
  constructor <;> linarith

def slideAmbient (p : unitInterval × S1) : KinkyPlumbing.Ambient :=
  ((normalRadius : ℂ), slideRadius p.1 • (p.2 : ℂ))

theorem slideAmbient_mem (p : unitInterval × S1) :
    slideAmbient p ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  right
  constructor
  · change ‖(normalRadius : ℂ)‖ ≤ normalRadius
    norm_num [normalRadius]
  · change ‖slideRadius p.1 • (p.2 : ℂ)‖ ≤ portRadius
    rw [norm_smul, Real.norm_of_nonneg (slideRadius_bounds p.1).1.le,
      mem_sphere_zero_iff_norm.mp p.2.property, mul_one]
    exact (slideRadius_bounds p.1).2

def slidePatch (negative : Bool) : C(unitInterval × S1, GlobalSelfPlumbing.LocalPatch negative) :=
  ⟨fun p => (KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius)).symm ⟨slideAmbient p, slideAmbient_mem p⟩,
    (KinkyPlumbing.closedPlumbingHomeomorph negative _).symm.continuous.comp
      ((by unfold slideAmbient slideRadius; fun_prop : Continuous slideAmbient).subtype_mk _)⟩

theorem slidePatch_realization (negative : Bool) (p : unitInterval × S1) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (slidePatch negative p) = slideAmbient p := by
  change ((KinkyPlumbing.closedPlumbingHomeomorph negative _)
    ((KinkyPlumbing.closedPlumbingHomeomorph negative _).symm ⟨_, _⟩)).val = _
  rw [Homeomorph.apply_symm_apply]

theorem slidePatch_not_core {n : ℕ} (s : Fin n → Bool) (k : Fin n) (p : unitInterval × S1) :
    FiniteKinkPlumbing.localInclusion s k (slidePatch (s k) p) ∉ FiniteKinkRetraction.coreSet s := by
  apply ThreeStageMeridian.local_not_core
  · rw [slidePatch_realization]
    change (normalRadius : ℂ) ≠ 0
    norm_num [normalRadius]
  · rw [slidePatch_realization]
    change slideRadius p.1 • (p.2 : ℂ) ≠ 0
    apply smul_ne_zero (ne_of_gt (slideRadius_bounds p.1).1)
    intro h
    have hn := mem_sphere_zero_iff_norm.mp p.2.property
    rw [h, norm_zero] at hn
    exact zero_ne_one hn

def slideMap (T : LevelTree) (v : Vertex T 1) (k : Fin (T.kinkCount 1 v)) :
    C(unitInterval × S1, ThreeStageMeridian.ThreeStageLowSpineComplement T) :=
  ⟨fun p => ⟨_, ThreeStageMeridian.child_mem T v _ (slidePatch_not_core (T.sign 1 v) k p)⟩,
    ((CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn T 1 v).continuous.comp
      ((FiniteKinkPlumbing.isClosedEmbedding_localsInclusion (T.sign 1 v)).continuous.comp
        (continuous_sigmaMk.comp (slidePatch (T.sign 1 v k)).continuous))).subtype_mk _⟩

theorem slidePatch_zero (negative : Bool) (w : S1) :
    slidePatch negative (0,w) = torusPatch negative (one,w) := by
  apply (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).injective
  apply Subtype.ext
  change KinkyPlumbing.closedRealization negative _ _ = KinkyPlumbing.closedRealization negative _ _
  rw [slidePatch_realization, torusPatch_realization]
  simp [slideAmbient, slideRadius, torusAmbient, one]

theorem slidePatch_one (negative : Bool) (w : S1) :
    slidePatch negative (1,w) = GlobalPlumbingPushOff.localSheet negative false normalSource
      (normalCirclePoint normalRadius (by norm_num [normalRadius]) le_rfl w) := by
  apply (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).injective
  apply Subtype.ext
  change KinkyPlumbing.closedRealization negative _ _ = KinkyPlumbing.closedRealization negative _ _
  rw [slidePatch_realization, GlobalPlumbingPushOff.localSheet_realization]
  simp [slideAmbient, slideRadius, normalSource, normalCirclePoint]

theorem secondGenerator_null (T : LevelTree) (hT : LowNonterminal T 2)
    (v : Vertex T 1) (k : Fin (T.kinkCount 1 v)) : (secondGenerator T v k).Nullhomotopic := by
  let endCircle := (transferMap T).comp (sheetCircle T v k false normalSource normalSource_ne)
  let H : ContinuousMap.Homotopy (secondGenerator T v k) endCircle :=
    { toContinuousMap := (transferMap T).comp (slideMap T v k)
      map_zero_left := fun w => by
        apply Subtype.ext
        apply Subtype.ext
        change compare T (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn T 1 v
          (FiniteKinkPlumbing.localInclusion _ k (slidePatch _ (0,w)))) = _
        rw [slidePatch_zero, compare_block]
        rfl
      map_one_left := fun w => by
        apply Subtype.ext
        apply Subtype.ext
        change compare T (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn T 1 v
          (FiniteKinkPlumbing.localInclusion _ k (slidePatch _ (1,w)))) =
            compare T (sheetCircle T v k false normalSource normalSource_ne w).val
        rw [slidePatch_one, sheetCircle_val] }
  obtain ⟨c,hc⟩ := (sheetCircle_null T hT v k false normalSource normalSource_ne).comp_right (transferMap T)
  exact ⟨c, (show (secondGenerator T v k).Homotopic endCircle from ⟨H⟩).trans hc⟩

/-- A6, the first generator cap, in the exact compression-field type. -/
def row3Compression (T : LevelTree) (hT : LowNonterminal T 2)
    (v : Vertex T 1) (k : Fin (T.kinkCount 1 v)) : TorusCompression (row3Torus T v k) where
  phase := one
  cap := Classical.choose (DifferentialGeometry.Topology.exists_continuous_closedBall_of_nullhomotopic
    (firstGenerator_null T hT v k))
  cap_boundary := fun u => congrArg (fun f : C(S1,SpineComplement (carriedSpines T 2) 1) => f u)
    (Classical.choose_spec (DifferentialGeometry.Topology.exists_continuous_closedBall_of_nullhomotopic
      (firstGenerator_null T hT v k)))

/-- A6, the dual generator cap in the exact output-field type. -/
def row3DualCap (T : LevelTree) (hT : LowNonterminal T 2)
    (v : Vertex T 1) (k : Fin (T.kinkCount 1 v)) : C(UnitDisk,SpineComplement (carriedSpines T 2) 1) :=
  Classical.choose (DifferentialGeometry.Topology.exists_continuous_closedBall_of_nullhomotopic
    (secondGenerator_null T hT v k))

theorem row3DualCap_boundary (T : LevelTree) (hT : LowNonterminal T 2)
    (v : Vertex T 1) (k : Fin (T.kinkCount 1 v)) (w : S1) :
    row3DualCap T hT v k (rim w) = row3Torus T v k (one,w) :=
  congrArg (fun f : C(S1,SpineComplement (carriedSpines T 2) 1) => f w)
    (Classical.choose_spec (DifferentialGeometry.Topology.exists_continuous_closedBall_of_nullhomotopic
      (secondGenerator_null T hT v k)))
end Poincare4D.Thm51Rows34
