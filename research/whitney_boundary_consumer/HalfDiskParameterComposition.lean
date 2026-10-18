import HalfDiskParameterMap

/-! The actual two-corner source map preserves precisely its two exceptional
points. Thus composition transports global smoothness away from those points,
not merely smoothness on a punctured neighborhood of the closed disk. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.WhitneyBoundaryConsumer.HalfDiskParameter
open Set Filter Metric Topology Function
open scoped ContDiff

private theorem eq_of_phi_eq_corner {z c : ℂ} (hc : c∈corners) (he : phi z=c) : z=c := by
  have hr : z.re=c.re := by simpa only [phi] using congrArg Complex.re he
  have hcim : c.im=0 := by
    simp only [corners,mem_insert_iff,mem_singleton_iff] at hc
    rcases hc with rfl | rfl <;> simp
  have hh : height z=0 := by
    unfold height
    rw [hr]
    simp only [corners,mem_insert_iff,mem_singleton_iff] at hc
    rcases hc with rfl | rfl <;> norm_num
  have hd : rootSize z=z.im^2 := by
    unfold rootSize
    rw [hh]
    have hp : z.im^4=(z.im^2)^2 := by ring
    simpa [hp] using Real.sqrt_sq (sq_nonneg z.im)
  have ht : theta z=0 := theta_eq_zero_of_height_nonpos hh.le
  have hT : radicand z=2*z.im^2 := by simp [radicand,ht,hd]
  have hi := congrArg Complex.im he
  change (z.im+Real.sqrt (radicand z))/2=c.im at hi
  rw [hT,hcim] at hi
  have hs : Real.sqrt (2*z.im^2)^2=2*z.im^2 := Real.sq_sqrt (by positivity)
  have hz : z.im=0 := by nlinarith
  exact Complex.ext hr (hz.trans hcim.symm)

theorem phi_mem_corners_iff (z : ℂ) : phi z∈corners ↔ z∈corners := by
  constructor
  · intro hz
    have he : z=phi z := eq_of_phi_eq_corner hz rfl
    exact he ▸ hz
  · intro hz
    simp only [corners,mem_insert_iff,mem_singleton_iff] at hz ⊢
    rcases hz with rfl | rfl
    · left;apply Complex.ext <;> norm_num [phi,radicand,theta,rootSize,height]
    · right;apply Complex.ext <;> norm_num [phi,radicand,theta,rootSize,height]

theorem contDiffOn_comp_phi {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : ℂ → F} (hd : ContDiffOn ℝ ∞ d cornersᶜ) :
    ContDiffOn ℝ ∞ (d ∘ phi) cornersᶜ :=
  hd.comp contDiffOn_phi (fun z hz h => hz ((phi_mem_corners_iff z).mp h))

end Poincare4D.WhitneyBoundaryConsumer.HalfDiskParameter
