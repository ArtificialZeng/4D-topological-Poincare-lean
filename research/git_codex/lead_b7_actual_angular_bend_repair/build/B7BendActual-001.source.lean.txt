import B7BendRoot

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Metric
open scoped ContinuousMap ContDiff
namespace Poincare4D.B7AngularRepair

open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open PlacementContractR3 (Stage GeometricTower RootTorus)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open SmoothStageLead SeamCompression B7Thinning B7Theorem42Actual B7RetainedScale
open DifferentialGeometry.Topology
open B7Parent (NormalDisk)
open GlobalSelfPlumbing (Ambient)
open B7RimGerm (graftPortSeam)
open B7SectorSplice (Scale Fits tube lift)
open B7FullRim (placedRadius)
open SSRimCharts (forwardNormal)

variable {Q : LevelTree}

def repairedRoot (W : Rooms Q) (G : GeometricTower Q 3) :
    RootThinning (half Q) (half_pos Q) (half_lt_one Q) G :=
  rootThinningWithMotionScale (half Q) (half_pos Q) (half_lt_one Q) G (repairedMotion W)
    (replacement (rootRooms Q))

def repairedRootMap (W : Rooms Q) (G : GeometricTower Q 3) : C(RootBlock Q, Stage Q 3) :=
  (repairedRoot W G).into (half Q) (half_pos Q) (half_lt_one Q)

theorem repairedRootSpineFixed (W : Rooms Q) (G : GeometricTower Q 3) :
    B7GraftSource.RootSpineFixed G (repairedRootMap W G) := by
  constructor
  · intro x
    let c : PlacementContract.ActualCore (RootSign Q) := ⟨_,mem_range_self x⟩
    exact (repairedRoot W G).into_core (half Q) (half_pos Q) (half_lt_one Q) c
  · intro a z
    obtain ⟨k,rfl⟩ := rootPort_surjective Q a
    obtain ⟨z,t⟩ := z
    exact (repairedRoot W G).into_connecting (half Q) (half_pos Q) (half_lt_one Q) k z t

theorem repairedRoot_matches_child (W : Rooms Q) (h41 : theorem41Strong) (G : GeometricTower Q 3)
    (pin : BlockPin G) (a : PortIndex Q 0) (x : RootTorus (ChildTree h41 G pin a)) :
    repairedRootMap W G (B7GraftPaste.attachInRoot Q (ChildTree h41 G pin) a x) =
      (actualPlacement h41 G pin).I.into (B7GraftSource.into Q (ChildTree h41 G pin) a 2
        (PlacementContractR3.rootMark (ChildTree h41 G pin a) 2 x)) := by
  have h := replacedRoot_matches_child h41 G pin a x
  refine Eq.trans ?_ h
  obtain ⟨k,rfl⟩ := rootPort_surjective Q a
  let a := rootPort Q k
  let T := ChildTree h41 G pin
  let p := Thm51Rows34.castTorus (markCount h41 G pin a) x
  have ha : B7GraftPaste.attachInRoot Q T a x = (rootAttach Q k p).val := by
    apply B7GraftPaste.rootBlock_injective Q T 2
    refine (B7GraftPaste.rootBlock_attach Q T 2 a x).trans ?_
    refine (B7GraftSource.into_rootMark Q T a 2 x).symm.trans ?_
    exact B7GraftSource.canonical_into_rootMark Q G pin
      (Row4Design.theorem42ChildReembeddings h41 G pin).J a x
  rw [ha]
  exact ((repairedRoot W G).into_attach (half Q) (half_pos Q) (half_lt_one Q) k p).trans
    ((replacedRoot G).into_attach (half Q) (half_pos Q) (half_lt_one Q) k p).symm

theorem repairedRoot_overlap (W : Rooms Q) (G : GeometricTower Q 3) (k : RootPort Q) :
    range (repairedRootMap W G) ∩ oldAttach Q k =
      range (replacedRootMap G) ∩ oldAttach Q k :=
  ((repairedRoot W G).old_overlap (half Q) (half_pos Q) (half_lt_one Q) k).trans
    ((replacedRoot G).old_overlap (half Q) (half_pos Q) (half_lt_one Q) k).symm

theorem repairedRoot_affine_excluded (W : Rooms Q) (h41 : theorem41Strong) (G : GeometricTower Q 3)
    (pin : BlockPin G) (k : RootPort Q) {B' : StageBase (B7OffSeam.OldSource h41 G pin) 3}
    (C' : SeamCollar B' (graftPortSeam Q (ChildTree h41 G pin) 2 (rootPort Q k)))
    {P : Scale} {η : ℝ} (F : Fits P C' (collar Q k) (placedRadius (rootPort Q k)) η)
    {q : Ambient} (hq : q ∈ tube C' η)
    (hb : P.b ≤ ‖forwardNormal (graftPortSeam Q (ChildTree h41 G pin) 2 (rootPort Q k)).delta q‖)
    (hs : q.1.im = 0)
    (hr : (graftPortSeam Q (ChildTree h41 G pin) 2 (rootPort Q k)).delta < ‖q.2‖) :
    (collar Q k).Γ (lift P (graftPortSeam Q (ChildTree h41 G pin) 2 (rootPort Q k)).delta
      (placedRadius (rootPort Q k)) q) ∉ range (repairedRootMap W G) := by
  let a := rootPort Q k
  let C := collar Q k
  let s := graftPortSeam Q (ChildTree h41 G pin) 2 a
  let z := lift P s.delta (placedRadius a) q
  have hz := B7SectorSplice.lift_mem C' C F hq
  have hh := B7OffSeam.affine_coordinates h41 G pin a C' F hq hb
  dsimp only at hh
  have hσ : z.1.im = 0 := by simp only [z,s,hh.2.1,hs,mul_zero]
  have hρ : ‖z.2‖ < delta Q k := (B7SectorSplice.fits_output C' C F hq).2.2
  obtain ⟨x,_,_,hx⟩ := C.seam z hz hσ hρ.le
  intro hnew
  have hattach : C.Γ z ∈ oldAttach Q k := ⟨x,(rootAttach_stage Q k x).trans hx.symm⟩
  have he : C.Γ z ∈ range (repairedRootMap W G) ∩ oldAttach Q k := ⟨hnew,hattach⟩
  rw [repairedRoot_overlap W G k] at he
  exact replacedRoot_affine_excluded h41 G pin k C' F hq hb hs hr he.1

theorem repairedRoot_native (W : Rooms Q) (G : GeometricTower Q 3)
    (p : RootPositive Q) (t : unitInterval) :
    let S := rootSpine G
    let D := rootRooms Q
    let b := ((repairedMotion W).move (t,p)).2
    let t' := scaledTime (replacement D).scale (replacement D).pos (replacement D).le_one (b,t)
    repairedRootMap W G (S.cylinder (mappingCylinderProduct S.collapse (p,t))) =
      rootIn Q (S.cylinder (mappingCylinderProduct S.collapse (b,t'))) :=
  congrArg (rootIn Q) (rootThinningWithMotionScale_cylinder (half Q) (half_pos Q)
    (half_lt_one Q) G (repairedMotion W) (replacement (rootRooms Q)) p t)

/-- The new root agrees with the scale-replaced old angular map wherever
the time-preserving boundary motion agrees. -/
theorem repairedRoot_native_agrees (W : Rooms Q) (G : GeometricTower Q 3)
    (p : RootPositive Q) (t : unitInterval)
    (he : (repairedMotion W).move (t,p) = (B7OffSeam.cylinderMotion (Q := Q)).move (t,p)) :
    let S := rootSpine G
    repairedRootMap W G (S.cylinder (mappingCylinderProduct S.collapse (p,t))) =
      replacedRootMap G (S.cylinder (mappingCylinderProduct S.collapse (p,t))) := by
  dsimp only
  rw [repairedRoot_native,he]
  exact (congrArg (rootIn Q) (rootThinningWithScale_cylinder (half Q) (half_pos Q) (half_lt_one Q) G
    (fun i => (certifiedCollars Q).seam i.val) (replacement (rootRooms Q)) p t)).symm

private def roomNorm (k : RootPort Q) (p : openCarrier (rootRooms Q) k) : ℝ :=
  ‖(coords (rootRooms Q) k ⟨p.val,openCarrier_subset (rootRooms Q) k p.property⟩).2.val‖

def bendWindow (W : Rooms Q) (k : RootPort Q) : Set (RootPositive Q) :=
  Subtype.val '' (roomNorm k ⁻¹'
    Ioo (delta Q k - (W k).value) (delta Q k + (W k).value))

theorem isOpen_bendWindow (W : Rooms Q) (k : RootPort Q) : IsOpen (bendWindow W k) := by
  let D := rootRooms Q
  have hr : Continuous (roomNorm k) :=
    (continuous_subtype_val.comp ((continuous_coords D k).comp
      (continuous_subtype_val.subtype_mk _)).snd).norm
  exact (open_openCarrier D k).isOpenMap_subtype_val _ (isOpen_Ioo.preimage hr)

theorem point_mem_bendWindow (W : Rooms Q) (k : RootPort Q)
    (q : loopCircle × NormalDisk ((rootRooms Q).radius k))
    (hq : ‖q.2.val‖ ∈ Ioo (delta Q k - (W k).value) (delta Q k + (W k).value)) :
    point (rootRooms Q) k q ∈ bendWindow W k := by
  let D := rootRooms Q
  have ho : point D k q ∈ openCarrier D k := (point_open_iff D k q).2 (hq.2.trans (W k).fits)
  refine ⟨⟨_,ho⟩,?_,rfl⟩
  change ‖(coords D k ⟨point D k q,openCarrier_subset D k ho⟩).2.val‖ ∈
    Ioo (delta Q k - (W k).value) (delta Q k + (W k).value)
  rwa [coords_point]

theorem move_agrees_off_bendWindows (W : Rooms Q) (u : unitInterval) (p : RootPositive Q)
    (hp : ∀ k, p ∉ bendWindow W k) :
    (repairedMotion W).move (u,p) = (B7OffSeam.cylinderMotion (Q := Q)).move (u,p) := by
  let D := rootRooms Q
  by_cases hc : ∃ k, p ∈ carrier D k
  · obtain ⟨k,hk⟩ := hc
    let q := coords D k ⟨p,hk⟩
    have he : point D k q = p := point_coords D k ⟨p,hk⟩
    rw [← he]
    refine move_agrees W k u q ?_
    by_cases hn : ‖q.2.val‖ ≤ delta Q k
    · exact Or.inl hn
    · refine Or.inr (le_of_not_gt ?_)
      intro h
      apply hp k
      rw [← he]
      exact point_mem_bendWindow W k q
        ⟨(sub_lt_self _ (W k).pos).trans (lt_of_not_ge hn),h⟩
  · exact move_agrees_off_ports W (u,p) (fun k hk => hc ⟨k,hk⟩)

theorem repairedRoot_native_localized (W : Rooms Q) (G : GeometricTower Q 3)
    (p : RootPositive Q) (t : unitInterval) (hp : ∀ k, p ∉ bendWindow W k) :
    let S := rootSpine G
    repairedRootMap W G (S.cylinder (mappingCylinderProduct S.collapse (p,t))) =
      replacedRootMap G (S.cylinder (mappingCylinderProduct S.collapse (p,t))) :=
  repairedRoot_native_agrees W G p t (move_agrees_off_bendWindows W t p hp)

theorem move_at_outer (W : Rooms Q) (k : RootPort Q) (u : unitInterval)
    (q : loopCircle × NormalDisk ((rootRooms Q).radius k))
    (hq : ‖q.2.val‖ = (rootRooms Q).radius k) :
    (repairedMotion W).move (u,point (rootRooms Q) k q) =
      (u,point (rootRooms Q) k q) := by
  rw [move_point]
  obtain ⟨τ,z⟩ := q
  have hz := disk_outer (port_delta_pos Q k) ((rootRooms Q).lower k) (W k)
    (half_pos Q (rootPort Q k)) (half_lt_one Q (rootPort Q k)).le u z hq
  change (u,point (rootRooms Q) k (τ,newDisk W k u z)) = _
  rw [show newDisk W k u z = z from hz]

theorem outer_identity_incompatible (W : Rooms Q) (k : RootPort Q) (u : unitInterval)
    (hu : 0 < u.val) (f : ℝ → ℝ)
    (agree : ∀ r ∈ Icc (delta Q k + (W k).value) ((rootRooms Q).radius k),
      f r = B7Parent.radialRadius (delta Q k) ((rootRooms Q).radius k)
        (linearTime (half Q (rootPort Q k)) u.val) r) :
    ¬ ∃ b < (rootRooms Q).radius k,
      ∀ r ∈ Icc b ((rootRooms Q).radius k), f r = r := by
  have hL : linearTime (half Q (rootPort Q k)) u.val < 1 := by
    unfold linearTime half
    linarith
  exact no_identity_collar (port_delta_pos Q k) (W k).pos (W k).fits hL f agree

theorem angular_linear_near_cut (W : Rooms Q) (k : RootPort Q) (u : unitInterval)
    (q : loopCircle × NormalDisk ((rootRooms Q).radius k))
    (hq : ‖q.2.val‖ ≤ seamRadius Q k / linearTime (half Q (rootPort Q k)) u.val + (W k).value/2) :
    (newDisk W k u q.2).val = linearTime (half Q (rootPort Q k)) u.val • q.2.val := by
  have hc := (retained_preimage W k u q).1
  exact normal_left_margin (W k).pos (hq.trans (by linarith only [hc]))

def native (δ R ε lam : ℝ) (p : ℝ × ℂ × ℝ) : ℝ × ℂ × ℝ :=
  let z := normal δ R ε lam (p.2.2,p.2.1)
  (p.1,z,p.2.2 * flat (δ/2) z)

theorem native_smooth {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (R lam : ℝ) :
    ContDiff ℝ ∞ (native δ R ε lam) := by
  have ht : ContDiff ℝ ∞ (fun p : ℝ × ℂ × ℝ => p.2.2) := contDiff_snd.comp contDiff_snd
  have hz : ContDiff ℝ ∞ (fun p : ℝ × ℂ × ℝ => p.2.1) := contDiff_fst.comp contDiff_snd
  have hn := (normal_smooth hδ hε R lam).comp (ht.prodMk hz)
  exact contDiff_fst.prodMk (hn.prodMk (ht.mul ((flat_smooth (δ/2)).comp hn)))

/-- In the actual room, the formula on a full neighborhood of the bend
uses the accepted flat scale and the repaired native angular motion. -/
theorem native_at_bend {η : ℝ} (hη : 0 < η) (G : GeometricTower Q 3) (k : RootPort Q) (τ : ℝ)
    (z : NormalDisk ((rootRooms Q).radius k)) (t : unitInterval)
    (hz : ‖z.val‖ ≤ delta Q k + (chooseWidths Q hη k).value) :
    let W := chooseWidths Q hη
    let D := rootRooms Q
    let S := rootSpine G
    let p := point D k ((τ : loopCircle),z)
    let z' := newDisk W k t z
    let b := point D k ((τ : loopCircle),z')
    let t' := scaledTime (replacement D).scale (replacement D).pos (replacement D).le_one (b,t)
    repairedRootMap W G (S.cylinder (mappingCylinderProduct S.collapse (p,t))) =
      rootIn Q (S.cylinder (mappingCylinderProduct S.collapse (b,t'))) ∧
    native (delta Q k) (D.radius k) (W k).value (half Q (rootPort Q k)) (τ,z.val,t.val) =
      (τ,z'.val,t'.val) := by
  dsimp only
  let W := chooseWidths Q hη
  let D := rootRooms Q
  have h1 := repairedRoot_native W G (point D k ((τ : loopCircle),z)) t
  dsimp only at h1
  rw [move_point W k t ((τ : loopCircle),z)] at h1
  refine ⟨h1,?_⟩
  have hδ := port_delta_pos Q k
  have hR := D.lower k
  let L := linearTime (half Q (rootPort Q k)) t.val
  have hL : L ≤ 1 := (time_bounds (half_pos Q _) (half_lt_one Q _).le t.property).2
  have ha : B7Parent.radialRadius (delta Q k) (D.radius k) L (delta Q k + (W k).value) ≤
      delta Q k + (W k).value := by
    rcases lt_or_eq_of_le hL with hh | hh
    · exact (old_outer_lt hδ hR hh (by linarith [(W k).pos]) (W k).fits).le
    · rw [hh]
      change 1 * (delta Q k + (W k).value) + coefficient (delta Q k) (D.radius k) 1 *
        max 0 (delta Q k + (W k).value - delta Q k) ≤ _
      simp [coefficient]
  have hb : ‖(newDisk W k t z).val‖ < innerRadius D k := by
    change ‖normal (delta Q k) (D.radius k) (W k).value (half Q (rootPort Q k)) (t.val,z.val)‖ < _
    rw [norm_normal hδ hR (W k).pos (half_pos Q _) (half_lt_one Q _).le t.property]
    have hm := (radius_strictMono hδ hR (W k).pos (half_pos Q (rootPort Q k))
      (half_lt_one Q (rootPort Q k)).le t.property).monotone hz
    have he := radius_right (R := D.radius k) (lam := half Q (rootPort Q k)) (t := t.val)
      (W k).pos (le_refl (delta Q k + (W k).value))
    rw [he] at hm
    exact (hm.trans ha).trans_lt (chooseWidths_inner Q hη k)
  have he := replacement_inner D k ((τ : loopCircle),newDisk W k t z) hb.le
  change (τ,(newDisk W k t z).val,t.val * flat (seamRadius Q k) (newDisk W k t z).val) =
    (τ,(newDisk W k t z).val,(replacement D).scale (point D k ((τ : loopCircle),newDisk W k t z)) * t.val)
  rw [he,mul_comm]

end Poincare4D.B7AngularRepair
