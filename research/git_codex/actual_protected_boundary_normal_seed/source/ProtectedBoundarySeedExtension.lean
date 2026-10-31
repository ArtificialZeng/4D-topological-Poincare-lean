import ProtectedBoundarySeedCutoff

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualProtectedBoundaryNormalSeed
open Set Function Filter Metric Topology
open scoped ContDiff Manifold

def maskedGerm {Kfoot O : Set ℂ} (C : BoundaryFootCutoff Kfoot O) (f : ℂ → ℂ)
    (z : ℂ) : ℂ := C.chi z • f z

/-- f is smooth ONLY on O. At support points use the actual germ; outside
tsupport use the real neighbourhood on which chi is zero, so the product
is identically zero there even if f is arbitrarily nonsmooth outside O. -/
theorem masked_germ_smooth {Kfoot O : Set ℂ} (C : BoundaryFootCutoff Kfoot O)
    (f : ℂ → ℂ) (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) :
    ContDiff ℝ ∞ (maskedGerm C f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport C.chi
  · exact C.smooth.contDiffAt.smul (hf.contDiffAt (hO.mem_nhds (C.support_in hx).1.1))
  · apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℂ => (0 : ℂ)) x).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    change C.chi y • f y = 0
    have hy0 : C.chi y = 0 := by simpa only [Pi.zero_apply] using hy
    rw [hy0,zero_smul]

/-- A real bound is chosen from f's actual compact support image. No global
continuity, global bound on f, or successful bound/extension is an input. -/
theorem masked_germ_bound {Kfoot O : Set ℂ} (C : BoundaryFootCutoff Kfoot O)
    (f : ℂ → ℂ) (hf : ContDiffOn ℝ ∞ f O) :
    ∃ M : ℝ, 0 < M ∧ ∀ z, ‖maskedGerm C f z‖ ≤ M := by
  have hCont : ContinuousOn f (tsupport C.chi) :=
    hf.continuousOn.mono (fun _ hz => (C.support_in hz).1.1)
  obtain ⟨M,hM,hBound⟩ :=
    (C.support_compact.image_of_continuousOn hCont).isBounded.exists_pos_norm_le
  refine ⟨M,hM,?_⟩
  intro z
  by_cases hz : z ∈ tsupport C.chi
  · have hChi : ‖C.chi z‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (C.range z).1]
      exact (C.range z).2
    calc
      ‖maskedGerm C f z‖ = ‖C.chi z‖ * ‖f z‖ := norm_smul _ _
      _ ≤ 1 * M := mul_le_mul hChi (hBound (f z) ⟨z,hz,rfl⟩)
        (norm_nonneg _) (by norm_num)
      _ = M := one_mul _
  · rw [maskedGerm,image_eq_zero_of_notMem_tsupport hz,zero_smul,norm_zero]
    exact hM.le

end Poincare4D.ActualProtectedBoundaryNormalSeed
#print axioms Poincare4D.ActualProtectedBoundaryNormalSeed.masked_germ_smooth
#print axioms Poincare4D.ActualProtectedBoundaryNormalSeed.masked_germ_bound
