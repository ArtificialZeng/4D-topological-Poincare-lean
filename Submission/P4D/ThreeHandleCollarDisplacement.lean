import Submission.P4D.Port436
import Submission.P4D.ThreeHandleGeometry
import Submission.P4D.VerticalDisplacement

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContinuousMap

namespace LashofThreeHandleGeometry

/-- The cutoff depends on the genuine three-dimensional side radius. -/
def radialCutoff (x : Axis) : ℝ := max 0 (1 - 16 * abs (‖x.val‖ - 3 / 4))

theorem continuous_radialCutoff : Continuous radialCutoff := by
  unfold radialCutoff
  fun_prop

theorem radialCutoff_eq_one (x : Axis) (hx : ‖x.val‖ = 3 / 4) :
    radialCutoff x = 1 := by simp [radialCutoff,hx]

theorem radialCutoff_eq_zero_inner (x : Axis) (hx : ‖x.val‖ ≤ 11 / 16) :
    radialCutoff x = 0 := by
  have ha := neg_le_abs (‖x.val‖ - 3 / 4)
  exact max_eq_left (by linarith)

theorem radialCutoff_eq_zero_outer (x : Axis) (hx : 13 / 16 ≤ ‖x.val‖) :
    radialCutoff x = 0 := by
  have ha := le_abs_self (‖x.val‖ - 3 / 4)
  exact max_eq_left (by linarith)

/-- The entire closed one-dimensional free disk, including its norm=5/4 rim. -/
def innerDisk : Set Fiber := {y | ‖y.val‖ ≤ 5 / 4}

theorem isCompact_innerDisk : IsCompact innerDisk := by
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he : Subtype.val '' innerDisk = closedBall (0 : Free) (5 / 4) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      simpa only [mem_closedBall,dist_zero_right] using (show ‖z.val‖ ≤ 5 / 4 from hz)
    · intro hy
      have hn : ‖y‖ ≤ 5 / 4 := by simpa only [mem_closedBall,dist_zero_right] using hy
      have hb : y ∈ ball (0 : Free) 2 := by
        simp only [mem_ball,dist_zero_right]
        linarith
      exact ⟨⟨y,hb⟩,hn,rfl⟩
  rw [he]
  exact isCompact_closedBall _ _

/-- A real free-direction isotopy of the SAME p=3 physical collar.
It preserves all three side coordinates, fixes the entire protected radial bands,
and moves the whole closed transverse disk off any given compact obstacle.
No displacement, inverse, avoidance or output regularity is supplied as input. -/
theorem exists_collar_displacement (K : Set collar) (hK : IsCompact K) :
    ∃ q : (unitInterval × collar) ≃ₜ (unitInterval × collar),
      (∀ t x, (q (t,x)).1 = t) ∧
      (∀ t x, (q (t,x)).2.val.1 = x.val.1) ∧
      (∀ x, q (0,x) = (0,x)) ∧
      (∀ t x, ‖x.val.1‖ ≤ 11 / 16 ∨ 13 / 16 ≤ ‖x.val.1‖ → q (t,x) = (t,x)) ∧
      (∀ x, ‖x.val.1‖ = 3 / 4 → ‖x.val.2‖ ≤ 5 / 4 → (q (1,x)).2 ∉ K) := by
  let χ : C(Axis,ℝ) := ⟨radialCutoff,continuous_radialCutoff⟩
  let L : Set Axis := {a | ‖a.val‖ = 3 / 4}
  let R : Set Axis := {a | ‖a.val‖ ≤ 11 / 16 ∨ 13 / 16 ≤ ‖a.val‖}
  have hL : EqOn χ (fun _ => 1) L := fun a ha => radialCutoff_eq_one a ha
  have hR : EqOn χ (fun _ => 0) R := by
    intro a ha
    rcases ha with ha | ha
    · exact radialCutoff_eq_zero_inner a ha
    · exact radialCutoff_eq_zero_outer a ha
  let v : Free := EuclideanSpace.single 0 1
  have hv : v ≠ 0 := by
    intro he
    have h := congrArg (fun u : Free => u 0) he
    norm_num [v,EuclideanSpace.single] at h
  obtain ⟨d,_hd,hfixed,hescape⟩ :=
    LashofVerticalDisplacement.exists_transferred_vertical_displacement
      fiberChart χ L R hL hR innerDisk isCompact_innerDisk
      (collarCoordinates '' K) (hK.image collarCoordinates.continuous) v hv
  let A := LashofVerticalDisplacement.transferredFamily fiberChart χ d v
  let E := (Homeomorph.refl unitInterval).prodCongr collarCoordinates
  let q : (unitInterval × collar) ≃ₜ (unitInterval × collar) :=
    (E.trans A).trans E.symm
  have hcoordinates (t : unitInterval) (x : collar) :
      E (q (t,x)) = A (t,collarCoordinates x) := E.apply_symm_apply _
  refine ⟨q,?_,?_,?_,?_,?_⟩
  · intro t x
    exact congrArg Prod.fst (hcoordinates t x)
  · intro t x
    exact congrArg (fun z : unitInterval × (Axis × Fiber) => z.2.1.val)
      (hcoordinates t x)
  · intro x
    apply E.injective
    rw [hcoordinates]
    exact LashofVerticalDisplacement.transferredFamily_zero fiberChart χ d v _ _
  · intro t x hx
    apply E.injective
    rw [hcoordinates]
    exact hfixed t (collarCoordinates x).1 hx (collarCoordinates x).2
  · intro x hx hy hk
    apply hescape (collarCoordinates x).1 hx (collarCoordinates x).2 hy
    have he := congrArg Prod.snd (hcoordinates 1 x)
    exact he ▸ Set.mem_image_of_mem collarCoordinates hk

end LashofThreeHandleGeometry
