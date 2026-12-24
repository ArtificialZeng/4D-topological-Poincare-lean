import Submission.P4D.Port436
import Submission.P4D.LashofHandleContract
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Tactic

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Metric Poincare4D LashofHandleContract

namespace LashofVerticalCoordinates

abbrev Axis := {r : ℝ // (1 / 2 : ℝ) < |r| ∧ |r| < 2}
abbrev Fiber := ball (0 : EuclideanSpace ℝ (Fin 3)) 2

/-- The actual collar in the original four Euclidean coordinates. -/
def collarCoordinates : collar ≃ₜ Axis × Fiber where
  toFun x := (⟨x.val 0, x.property.1, x.property.2.1⟩,
    ⟨transverse x.val, by simpa only [mem_ball, dist_zero_right] using x.property.2.2⟩)
  invFun z := ⟨WithLp.toLp 2 (Fin.cons z.1.val z.2.val), by
    have ht : transverse (WithLp.toLp 2 (Fin.cons z.1.val z.2.val)) = z.2.val := by
      ext i
      rfl
    refine ⟨z.1.property.1, z.1.property.2, ?_⟩
    rw [ht]
    simpa only [mem_ball, dist_zero_right] using z.2.property⟩
  left_inv x := by
    apply Subtype.ext
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv z := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      ext i
      rfl
  continuous_toFun := by
    apply Continuous.prodMk
    · exact ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).subtype_mk
        (fun x => ⟨x.property.1, x.property.2.1⟩)
    · exact (continuous_transverse.comp continuous_subtype_val).subtype_mk
        (fun x => by simpa only [Function.comp_apply, mem_ball, dist_zero_right]
          using x.property.2.2)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_subtype_val.comp continuous_fst
    · exact (PiLp.continuous_apply 2 _ j).comp
        (continuous_subtype_val.comp continuous_snd)

@[simp] theorem collarCoordinates_fst (x : collar) :
    (collarCoordinates x).1.val = x.val 0 := rfl

@[simp] theorem collarCoordinates_snd (x : collar) :
    (collarCoordinates x).2.val = transverse x.val := rfl

/-- A genuine chart of the whole free open disk, not only a smaller neighborhood. -/
def fiberChart : Fiber ≃ₜ EuclideanSpace ℝ (Fin 3) := by
  let e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    OpenPartialHomeomorph.univBall 0 2
  have h : (univ : Set (EuclideanSpace ℝ (Fin 3))) ≃ₜ Fiber := by
    have hs : e.source = univ := OpenPartialHomeomorph.univBall_source 0 2
    have ht : e.target = ball 0 2 :=
      OpenPartialHomeomorph.univBall_target 0 (by norm_num : (0 : ℝ) < 2)
    exact (Homeomorph.setCongr hs).symm.trans
      (e.toHomeomorphSourceTarget.trans (Homeomorph.setCongr ht))
  exact ((Homeomorph.Set.univ _).symm.trans h).symm

/-- The cutoff is one on the inner cross-section and vanishes on open
neighborhoods of both the protected outer region and the inner seam. -/
def radialCutoff (x : Axis) : ℝ := max 0 (1 - 16 * abs (|x.val| - 3 / 4))

theorem continuous_radialCutoff : Continuous radialCutoff := by
  unfold radialCutoff
  fun_prop

theorem radialCutoff_eq_one (x : Axis) (hx : |x.val| = 3 / 4) :
    radialCutoff x = 1 := by
  simp [radialCutoff, hx]

theorem radialCutoff_eq_zero_inner (x : Axis) (hx : |x.val| ≤ 11 / 16) :
    radialCutoff x = 0 := by
  have ha := neg_le_abs (|x.val| - 3 / 4)
  exact max_eq_left (by linarith)

theorem radialCutoff_eq_zero_outer (x : Axis) (hx : 13 / 16 ≤ |x.val|) :
    radialCutoff x = 0 := by
  have ha := le_abs_self (|x.val| - 3 / 4)
  exact max_eq_left (by linarith)

def innerDisk : Set Fiber := {y | ‖y.val‖ ≤ 5 / 4}

theorem isCompact_innerDisk : IsCompact innerDisk := by
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he : Subtype.val '' innerDisk =
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) (5 / 4) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [mem_closedBall, dist_zero_right] using (show ‖z.val‖ ≤ 5 / 4 from hz)
    · intro hy
      have hnorm : ‖y‖ ≤ 5 / 4 := by
        simpa only [mem_closedBall, dist_zero_right] using hy
      have hball : y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 2 := by
        simp only [mem_ball, dist_zero_right]
        linarith
      exact ⟨⟨y,hball⟩,hnorm,rfl⟩
  rw [he]
  exact isCompact_closedBall _ _

end LashofVerticalCoordinates
