import SourceSaturationMain

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped ContDiff
namespace Poincare4D.NativeInteriorWorkingRegion

/-- A consumer of the proved raw producer. It fixes all actual closed-disk
points and their full open germs and real derivatives, and has exactly the
original two corner preimages. It does not assert global injectivity. -/
theorem sourceSaturation_closed_disk_consumer (R : ℝ) (hR : 1<R) :
    ∃ σ : ℂ → ℂ, ContDiff ℝ ∞ σ ∧ Continuous σ ∧
      (∀ z, ‖σ z‖<R) ∧ EqOn σ id (closedBall (0:ℂ) 1) ∧
      (∀ z∈closedBall (0:ℂ) 1, σ =ᶠ[𝓝 z] id) ∧
      (∀ z∈closedBall (0:ℂ) 1, fderiv ℝ σ z=ContinuousLinearMap.id ℝ ℂ) ∧
      σ ⁻¹' ({(-1:ℂ),1} : Set ℂ)=({(-1:ℂ),1} : Set ℂ) := by
  obtain ⟨σ,hsm,hcont,hbound,ε,hε,hfix,houtside⟩ := sourceSaturationTarget_holds R hR
  have hsub : closedBall (0:ℂ) 1 ⊆ ball (0:ℂ) (1+ε) := by
    intro z hz
    simp only [mem_closedBall,dist_zero_right] at hz
    simp only [mem_ball,dist_zero_right]
    linarith
  have hclosed : EqOn σ id (closedBall (0:ℂ) 1) := fun z hz => hfix (hsub hz)
  have hgerm : ∀ z∈closedBall (0:ℂ) 1, σ =ᶠ[𝓝 z] id := by
    intro z hz
    exact Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hsub hz)) hfix
  have hpre : σ ⁻¹' ({(-1:ℂ),1} : Set ℂ)=({(-1:ℂ),1} : Set ℂ) := by
    ext z
    change σ z∈({(-1:ℂ),1} : Set ℂ) ↔ z∈({(-1:ℂ),1} : Set ℂ)
    constructor
    · intro hz
      have hn : ‖σ z‖=1 := by
        rcases hz with h | h
        · rw [h]; norm_num
        · rw [h]; norm_num
      have hz1 : ‖z‖ ≤ 1 := by
        by_contra h
        have hh := houtside z (lt_of_not_ge h)
        rw [hn] at hh
        exact (lt_irrefl 1) hh
      have hzc : z∈closedBall (0:ℂ) 1 := by simpa only [mem_closedBall,dist_zero_right] using hz1
      simpa only [hclosed hzc,id_eq] using hz
    · intro hz
      have hz1 : ‖z‖ ≤ 1 := by
        rcases hz with h | h
        · rw [h]; norm_num
        · rw [h]; norm_num
      have hzc : z∈closedBall (0:ℂ) 1 := by simpa only [mem_closedBall,dist_zero_right] using hz1
      simpa only [hclosed hzc,id_eq] using hz
  refine ⟨σ,hsm,hcont,hbound,hclosed,hgerm,?_,hpre⟩
  intro z hz
  rw [(hgerm z hz).fderiv_eq]
  simp

#print axioms sourceSaturation_closed_disk_consumer
end Poincare4D.NativeInteriorWorkingRegion
