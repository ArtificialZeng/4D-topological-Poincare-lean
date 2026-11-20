import I5XContourLeaf
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
set_option autoImplicit false

open Set Filter Function Topology TopologicalSpace Metric
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.I5X

/-- A disk parametrization smooth near the closed disk extends as a plane map.
The extension agrees as a germ at every point of the closed disk. -/
theorem extendSmoothNearClosedDisk {e : Disk 2 → Disk 2} {R : ℝ} (hR : 1 < R)
    (he : ContDiffOn ℝ ∞ e (ball 0 R)) :
    ∃ E : Disk 2 → Disk 2, ContDiff ℝ ∞ E ∧
      ∀ x ∈ closedBall 0 1, E =ᶠ[𝓝 x] e := by
  let r := (1 + R) / 2
  have hr₁ : 1 < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hr₀ : 0 < r := zero_lt_one.trans hr₁
  have hC : closedBall (0 : Disk 2) 1 ⊆ interior (closedBall 0 r) := by
    rw [interior_closedBall (0 : Disk 2) hr₀.ne']
    exact closedBall_subset_ball hr₁
  obtain ⟨χ,hχnear,hχoff,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘(ℝ, Disk 2)) (n := ⊤) isClosed_closedBall hC
  have hχ : ContDiff ℝ ∞ (χ : Disk 2 → ℝ) := χ.contMDiff.contDiff
  let E (x : Disk 2) := χ x • e x
  refine ⟨E, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ ball (0 : Disk 2) R
    · exact hχ.contDiffAt.smul (he.contDiffAt (isOpen_ball.mem_nhds hx))
    · have h₀ : x ∉ closedBall (0 : Disk 2) r := fun hz => hx (closedBall_subset_ball hrR hz)
      have hh : E =ᶠ[𝓝 x] fun _ => (0 : Disk 2) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h₀] with y hy
        have hcy : χ y = 0 := hχoff y hy
        simp [E, hcy]
      exact contDiffAt_const.congr_of_eventuallyEq hh
  · intro x hx
    filter_upwards [hχnear.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [E, hy]

end Poincare4D.H1.Handle.I5X
