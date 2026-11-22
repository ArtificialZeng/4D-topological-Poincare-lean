import H3MiddleRoomsRaw
import NativeWhitneyDiskMiddleTubeCore
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

noncomputable section
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (IPlane JFour)

namespace Poincare4D.H3.OriginalMiddleEdge

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

/-- Native smooth admission of the literal read around the whole closed disk. -/
structure DiskAdmission (d : ℂ → X) (r : ℝ) : Prop where
  smooth_near : ∃ O : Set ℂ, IsOpen O ∧ closedBall (0 : ℂ) r ⊆ O ∧ ContMDiffOn IPlane JFour ∞ d O
  rank : ∀ z ∈ closedBall (0 : ℂ) r, Injective (mfderiv IPlane JFour d z)
  interior : ∀ z ∈ closedBall (0 : ℂ) r, JFour.IsInteriorPoint (d z)

/-- The supplier's global input agrees with the original on an open
neighborhood of the whole chosen disk. -/
structure DiskExtension (d : ℂ → X) (r : ℝ) where
  map : ℂ → X
  smooth : ContMDiff IPlane JFour ∞ map
  largerRadius : ℝ
  strict : r < largerRadius
  agrees : EqOn map d (ball (0 : ℂ) largerRadius)

theorem DiskExtension.agrees_on_disk {d : ℂ → X} {r : ℝ}
    (D : DiskExtension d r) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) r) : D.map z = d z :=
  D.agrees (closedBall_subset_ball D.strict hz)

theorem DiskExtension.agrees_near_disk {d : ℂ → X} {r : ℝ}
    (D : DiskExtension d r) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) r) :
    D.map =ᶠ[𝓝 z] d :=
  D.agrees.eventuallyEq_of_mem (isOpen_ball.mem_nhds (closedBall_subset_ball D.strict hz))

/-- An explicit source cutoff suffices for the global supplier. It is the
identity on a larger disk and sends the whole plane into the admitted room. -/
theorem extend_disk {d : ℂ → X} {r : ℝ} (hr : 0 < r) (A : DiskAdmission d r) :
    Nonempty (DiskExtension d r) := by
  obtain ⟨O,hO,hDisk,hSmooth⟩ := A.smooth_near
  obtain ⟨ε,hε,hBig⟩ := (isCompact_closedBall (0 : ℂ) r).exists_cthickening_subset_open hO hDisk
  rw [cthickening_closedBall hε.le hr.le] at hBig
  let b : ContDiffBump (0 : ℂ) :=
    ⟨r + ε/2, ε+r, by linarith, by linarith⟩
  let η := fun z : ℂ => b z • z
  have hη : ContDiff ℝ ∞ η := b.contDiff.smul contDiff_id
  have hrange : MapsTo η univ (closedBall (0 : ℂ) (ε+r)) := by
    intro z _
    by_cases hz : z ∈ closedBall (0 : ℂ) (ε+r)
    · rw [mem_closedBall_iff_norm, sub_zero] at hz ⊢
      change ‖b z • z‖ ≤ ε+r
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg z) b.le_one).trans hz
    · have hb : b z = 0 := b.zero_of_le_dist (le_of_not_ge hz)
      rw [show η z = 0 by simp [η, hb]]
      exact mem_closedBall_self (by linarith : 0 ≤ ε+r)
  have hmaps : MapsTo η univ O := fun _ hz => hBig (hrange hz)
  have hg : ContMDiff IPlane JFour ∞ (d ∘ η) :=
    contMDiffOn_univ.mp (hSmooth.comp hη.contMDiff.contMDiffOn hmaps)
  refine ⟨⟨d ∘ η,hg,b.rIn,by dsimp [b]; linarith,?_⟩⟩
  intro z hz
  change d (b z • z) = _
  rw [b.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul]

end Poincare4D.H3.OriginalMiddleEdge
