import SBA5R4LocalInverseBridge
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace Poincare4D.SBA5.R4
open InteriorHalfSpace (E4)

theorem open_slice_strict_bound (U : Set E4) (hU : IsOpen U) (y : E4) (hy : y ∈ U) (c : ℝ)
    (hb : ∀ z ∈ U, z 0 = y 0 → |z 1| ≤ c) : |y 1| < c := by
  let p : ℝ → E4 := fun t => y + !₂[0,t,0,0]
  have hp : Continuous p := by unfold p; fun_prop
  have hp0 : p 0 = y := by ext i; fin_cases i <;> simp [p]
  have hn : ∀ᶠ t : ℝ in 𝓝 0, p t ∈ U := hp.continuousAt.eventually
    (show U ∈ 𝓝 (p 0) by rw [hp0]; exact hU.mem_nhds hy)
  have hby := abs_le.mp (hb y hy rfl)
  rw [abs_lt]
  constructor
  · by_contra h
    have he : y 1 = -c := le_antisymm (le_of_not_gt h) hby.1
    have hmin : IsLocalMin (fun t : ℝ => t) 0 := by
      filter_upwards [hn] with t ht
      have hh := (abs_le.mp (hb (p t) ht (by simp [p]))).1
      have hpt : p t 1 = y 1+t := by simp [p]
      rw [hpt,he] at hh
      change 0 ≤ t
      linarith
    have hh := congrArg (fun f : ℝ →L[ℝ] ℝ => f 1) hmin.fderiv_eq_zero
    norm_num at hh
  · by_contra h
    have he : y 1 = c := le_antisymm hby.2 (le_of_not_gt h)
    have hmax : IsLocalMax (fun t : ℝ => t) 0 := by
      filter_upwards [hn] with t ht
      have hh := (abs_le.mp (hb (p t) ht (by simp [p]))).2
      have hpt : p t 1 = y 1+t := by simp [p]
      rw [hpt,he] at hh
      change t ≤ 0
      linarith
    have hh := congrArg (fun f : ℝ →L[ℝ] ℝ => f 1) hmax.fderiv_eq_zero
    norm_num at hh
end Poincare4D.SBA5.R4
