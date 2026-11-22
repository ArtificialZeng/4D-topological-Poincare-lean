import B7RetainedPaste
import B7RetainedAngular

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Metric
open scoped ContinuousMap ContDiff
namespace Poincare4D.B7RetainedScale

open FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex childCount)
open PlacementContractR3 (Stage GeometricTower RootTorus)
open Thm51Rows34 (castTorus)
open Thm51Rows34.R2 (BlockPin)
open GlobalSelfPlumbing (Ambient)
open SmoothStageLead SeamCompression B7Thinning B7Theorem42Actual
open Row4Design (theorem41Strong theorem42ChildReembeddings)
open DifferentialGeometry.Topology
open B7Parent (NormalDisk)
open B7RimGerm (graftPortSeam originalPortSeam)
open B7FullRim (placedRadius)
open B7SectorSplice (Scale Fits tube lift)
open SSRimCharts (forwardNormal)

variable {Q : LevelTree}

def replacedRoot (G : GeometricTower Q 3) :
    RootThinning (half Q) (half_pos Q) (half_lt_one Q) G :=
  rootThinningWithScale (half Q) (half_pos Q) (half_lt_one Q) G
    (fun i => (certifiedCollars Q).seam i.val) (replacement (rootRooms Q))

def replacedRootMap (G : GeometricTower Q 3) : C(RootBlock Q, Stage Q 3) :=
  (replacedRoot G).into (half Q) (half_pos Q) (half_lt_one Q)

theorem replacedRootSpineFixed (G : GeometricTower Q 3) :
    B7GraftSource.RootSpineFixed G (replacedRootMap G) := by
  constructor
  · intro x
    let c : PlacementContract.ActualCore (RootSign Q) := ⟨_, mem_range_self x⟩
    exact (replacedRoot G).into_core (half Q) (half_pos Q) (half_lt_one Q) c
  · intro a z
    obtain ⟨k,rfl⟩ := rootPort_surjective Q a
    obtain ⟨z,t⟩ := z
    exact (replacedRoot G).into_connecting (half Q) (half_pos Q) (half_lt_one Q) k z t

/-- The new root still attaches to the unchanged actual adjusted child at
every original marked parameter of the same graft source. -/
theorem replacedRoot_matches_child (h41 : theorem41Strong) (G : GeometricTower Q 3)
    (pin : BlockPin G) (a : PortIndex Q 0) (x : RootTorus (ChildTree h41 G pin a)) :
    replacedRootMap G (B7GraftPaste.attachInRoot Q (ChildTree h41 G pin) a x) =
      B7OffSeam.oldMap h41 G pin (B7GraftSource.into Q (ChildTree h41 G pin) a 2
        (PlacementContractR3.rootMark (ChildTree h41 G pin a) 2 x)) := by
  obtain ⟨k,rfl⟩ := rootPort_surjective Q a
  let a := rootPort Q k
  let T := ChildTree h41 G pin
  let p := castTorus (markCount h41 G pin a) x
  have ha : B7GraftPaste.attachInRoot Q T a x = (rootAttach Q k p).val := by
    apply B7GraftPaste.rootBlock_injective Q T 2
    refine (B7GraftPaste.rootBlock_attach Q T 2 a x).trans ?_
    refine (B7GraftSource.into_rootMark Q T a 2 x).symm.trans ?_
    exact B7GraftSource.canonical_into_rootMark Q G pin
      (theorem42ChildReembeddings h41 G pin).J a x
  rw [ha,(actualPlacement h41 G pin).readChild]
  exact ((replacedRoot G).into_attach (half Q) (half_pos Q) (half_lt_one Q) k p).trans
    (childMap_mark h41 G pin (certifiedCollars Q) a x).symm

theorem same_root_overlap (G : GeometricTower Q 3) (k : RootPort Q) :
    range (replacedRootMap G) ∩ oldAttach Q k =
      range (rootMap G (certifiedCollars Q)) ∩ oldAttach Q k :=
  ((replacedRoot G).old_overlap (half Q) (half_pos Q) (half_lt_one Q) k).trans
    ((thinnedRoot G (certifiedCollars Q)).old_overlap (half Q) (half_pos Q) (half_lt_one Q) k).symm

/-- The former outward affine plateau still falls outside the replaced
root range. This applies the earlier exact old-root obstruction through
the unchanged retained overlap. -/
theorem replacedRoot_affine_excluded (h41 : theorem41Strong) (G : GeometricTower Q 3)
    (pin : BlockPin G) (k : RootPort Q) {B' : StageBase (B7OffSeam.OldSource h41 G pin) 3}
    (C' : SeamCollar B' (graftPortSeam Q (ChildTree h41 G pin) 2 (rootPort Q k)))
    {P : Scale} {η : ℝ} (F : Fits P C' (collar Q k) (placedRadius (rootPort Q k)) η)
    {q : Ambient} (hq : q ∈ tube C' η)
    (hb : P.b ≤ ‖forwardNormal (graftPortSeam Q (ChildTree h41 G pin) 2 (rootPort Q k)).delta q‖)
    (hs : q.1.im = 0)
    (hr : (graftPortSeam Q (ChildTree h41 G pin) 2 (rootPort Q k)).delta < ‖q.2‖) :
    (collar Q k).Γ (lift P (graftPortSeam Q (ChildTree h41 G pin) 2 (rootPort Q k)).delta
      (placedRadius (rootPort Q k)) q) ∉ range (replacedRootMap G) := by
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
  have he : C.Γ z ∈ range (replacedRootMap G) ∩ oldAttach Q k := ⟨hnew,hattach⟩
  rw [same_root_overlap G k] at he
  have hlim := B7OffSeam.old_root_depthZero_bound G a hσ hρ.le he.1
  rw [show ‖z.2‖ = placedRadius a + P.lam * (‖q.2‖ - s.delta) from hh.2.2] at hlim
  linarith [mul_pos P.lam_pos (sub_pos.mpr hr)]

/-- On the true inner angular branch the replacement map uses the same
old phase and angular motion and the new flat time factor. -/
theorem native_inner_cylinder (G : GeometricTower Q 3) (k : RootPort Q) (τ : ℝ)
    (z : NormalDisk ((rootRooms Q).radius k)) (t : unitInterval)
    (hz : ‖z.val‖ ≤ delta Q k) :
    let D := rootRooms Q
    let S := rootSpine G
    let p := point D k ((τ : loopCircle),z)
    let z' := movedNormal k t z
    let b := point D k ((τ : loopCircle),z')
    let t' := scaledTime (replacement D).scale (replacement D).pos (replacement D).le_one (b,t)
    replacedRootMap G (S.cylinder (mappingCylinderProduct S.collapse (p,t))) =
      rootIn Q (S.cylinder (mappingCylinderProduct S.collapse (b,t'))) ∧
      nativeFlat (seamRadius Q k) (half Q (rootPort Q k)) (τ,z.val,t.val) =
        (τ,z'.val,t'.val) := by
  dsimp only
  let D := rootRooms Q
  let b := point D k ((τ : loopCircle),movedNormal k t z)
  have h1 := rootThinningWithScale_cylinder (half Q) (half_pos Q) (half_lt_one Q) G
    (fun i => (certifiedCollars Q).seam i.val) (replacement D)
    (point D k ((τ : loopCircle),z)) t
  dsimp only at h1
  have hmotion := motion_point k t ((τ : loopCircle),z)
  change ((rootMotion (fun i => (certifiedCollars Q).seam i.val) (half Q) (half_pos Q) (half_lt_one Q)).move
    (t,point D k ((τ : loopCircle),z))).2 = b at hmotion
  rw [hmotion] at h1
  refine ⟨congrArg (rootIn Q) h1,?_⟩
  have hnorm := movedNormal_inner k t z hz
  have htime : 0 ≤ B7Parent.timeScale (half Q (rootPort Q k)) t ∧
      B7Parent.timeScale (half Q (rootPort Q k)) t ≤ 1 := by
    unfold B7Parent.timeScale half
    constructor <;> linarith [t.property.1,t.property.2]
  have hm : ‖(movedNormal k t z).val‖ ≤ innerRadius D k := by
    rw [hnorm,norm_smul,Real.norm_eq_abs,abs_of_nonneg htime.1]
    exact ((mul_le_mul_of_nonneg_right htime.2 (norm_nonneg z.val)).trans
      (by simpa using hz)).trans (cutoff_radii D k).2.1.le
  have he := replacement_inner D k ((τ : loopCircle),movedNormal k t z) hm
  unfold nativeFlat
  change (τ, B7Parent.timeScale (half Q (rootPort Q k)) t • z.val,
      t.val * flat (seamRadius Q k) (B7Parent.timeScale (half Q (rootPort Q k)) t • z.val)) =
      (τ,(movedNormal k t z).val,(replacement D).scale b * t.val)
  rw [← hnorm,he,mul_comm]

/-- A genuine smooth full real formula for the replacement scale in
each smaller original phase/normal chart. -/
theorem actual_chart_flat (D : RootRooms Q) (k : RootPort Q) :
    ∃ f : ℝ × ℂ → ℝ, ContDiff ℝ ∞ f ∧
      ∀ (τ : ℝ) (z : NormalDisk (D.radius k)), ‖z.val‖ < innerRadius D k →
        f (τ,z.val) = (replacement D).scale (point D k ((τ : loopCircle),z)) := by
  refine ⟨fun p => flat (seamRadius Q k) p.2,
    (flat_smooth (seamRadius Q k)).comp contDiff_snd,?_⟩
  exact fun τ z hz => (replacement_inner D k ((τ : loopCircle),z) hz.le).symm

end Poincare4D.B7RetainedScale
