import HoleBoundaryFibre

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.IdealDesign.HoleFibre

structure NormalProfile (u : Real.Angle) where
  S : ℝ → ℝ
  T : ℝ → ℝ
  continuous_S : Continuous S
  continuous_T : Continuous T
  edge : (S 2, T 2) = innerCircleMap 2 u
  formula : ∀ r : ℝ, r ≤ 3 → ∀ n : ℝ,
    tubeChart (u, ((r : ℂ) + (n : ℂ) * Complex.I) * collarNormal u) =
      strip3 (S r) (T r) (-(wtr * n) / ‖WI (S r)‖)

theorem exists_normalProfile (u : Real.Angle) : Nonempty (NormalProfile u) := by
  let z := sOf u
  have h0 : sW4 < z := (sOf_mem u).1
  have h4 : z ≤ sW4 + 2 * Real.pi := (sOf_mem u).2
  have hu : (z : Real.Angle) = u := coe_sOf u
  by_cases h1 : z < sW1
  · let S : ℝ → ℝ := fun _ => ΘI z
    let T : ℝ → ℝ := fun r => 1 - wtr * r / ‖WI (ΘI z)‖
    have hc := collar_arcI (by norm_num : (0 : ℝ) ≤ 2) le_rfl h0 h1 (by norm_num : (0 : ℝ) ≤ 1) le_rfl
    have hp : (S 2, T 2) ∈ collarSet 2 := Or.inl (Or.inl (Or.inl (by simpa [S, T] using hc.1)))
    have hm : spanMap (S 2, T 2) = tubeChart (u, (2 : ℂ) * collarNormal u) := by
      simpa [S, T, strip3, spanMap_apply, hu] using (FF_arcI_collar h0 h1 2 0).symm
    refine ⟨⟨S, T, continuous_const, ?_, edge_point_unique hp hm, ?_⟩⟩
    · dsimp [T]; fun_prop
    · intro r _ n
      simpa [S, T, hu] using FF_arcI_collar h0 h1 r n
  by_cases h2 : z ≤ sW2
  · have hs : sW1 ≤ z := le_of_not_gt h1
    let S : ℝ → ℝ := hookAS z
    let T : ℝ → ℝ := hookAT z
    have hc := collar_hookA (by norm_num : (0 : ℝ) ≤ 2) le_rfl hs h2 (by norm_num : (0 : ℝ) ≤ 1) le_rfl
    have hp : (S 2, T 2) ∈ collarSet 2 := Or.inl (Or.inr (by simpa [S, T, hookAS, hookAT] using hc.1))
    have hm : spanMap (S 2, T 2) = tubeChart (u, (2 : ℂ) * collarNormal u) := by
      simpa [S, T, strip3, spanMap_apply, hu] using (FF_hookA_collar hs h2 (by norm_num : (2 : ℝ) ≤ 3) 0).symm
    refine ⟨⟨S, T, ?_, ?_, edge_point_unique hp hm, ?_⟩⟩
    · change Continuous (fun r : ℝ => spanB + wtε * (1 / 4 - wtr * r) * Real.cos (φA z)); fun_prop
    · change Continuous (fun r : ℝ => 4 * (1 / 4 - wtr * r) * Real.sin (φA z)); fun_prop
    · intro r hr n
      have hn : ‖WI (S r)‖ = 1 / 4 := by
        rw [show S r = hookAS z r from rfl, WI_of_ge (hookAS_plateau hs h2 hr)]
        norm_num [lq]
      rw [hn, show -(wtr * n) / (1 / 4 : ℝ) = -4 * wtr * n by ring]
      simpa [S, T, hu] using FF_hookA_collar hs h2 hr n
  by_cases h3 : z < sW3
  · have hs : sW2 < z := lt_of_not_ge h2
    let S : ℝ → ℝ := fun _ => ΘIII z
    let T : ℝ → ℝ := fun r => -1 + wtr * r / ‖WI (ΘIII z)‖
    have hc := collar_arcIII (by norm_num : (0 : ℝ) ≤ 2) le_rfl hs h3 (by norm_num : (0 : ℝ) ≤ 1) le_rfl
    have hp : (S 2, T 2) ∈ collarSet 2 := Or.inl (Or.inl (Or.inr (by simpa [S, T] using hc.1)))
    have hm : spanMap (S 2, T 2) = tubeChart (u, (2 : ℂ) * collarNormal u) := by
      simpa [S, T, strip3, spanMap_apply, hu] using (FF_arcIII_collar hs h3 2 0).symm
    refine ⟨⟨S, T, continuous_const, ?_, edge_point_unique hp hm, ?_⟩⟩
    · dsimp [T]; fun_prop
    · intro r _ n
      simpa [S, T, hu] using FF_arcIII_collar hs h3 r n
  · have hs : sW3 ≤ z := le_of_not_gt h3
    let S : ℝ → ℝ := hookBS z
    let T : ℝ → ℝ := hookBT z
    have hc := collar_hookB (by norm_num : (0 : ℝ) ≤ 2) le_rfl hs h4 (by norm_num : (0 : ℝ) ≤ 1) le_rfl
    have hp : (S 2, T 2) ∈ collarSet 2 := Or.inr (by simpa [S, T, hookBS, hookBT] using hc.1)
    have hm : spanMap (S 2, T 2) = tubeChart (u, (2 : ℂ) * collarNormal u) := by
      simpa [S, T, strip3, spanMap_apply, hu] using (FF_hookB_collar hs h4 (by norm_num : (2 : ℝ) ≤ 3) 0).symm
    refine ⟨⟨S, T, ?_, ?_, edge_point_unique hp hm, ?_⟩⟩
    · change Continuous (fun r : ℝ => spanA - wtε * (1 / 4 - wtr * r) * Real.cos (φB z)); fun_prop
    · change Continuous (fun r : ℝ => 4 * (1 / 4 - wtr * r) * Real.sin (φB z)); fun_prop
    · intro r hr n
      have hn : ‖WI (S r)‖ = 1 / 4 := by
        rw [show S r = hookBS z r from rfl, WI_of_le (hookBS_plateau hs h4 hr)]
        norm_num [liq]
      rw [hn, show -(wtr * n) / (1 / 4 : ℝ) = -4 * wtr * n by ring]
      simpa [S, T, hu] using FF_hookB_collar hs h4 hr n

end Poincare4D.IdealDesign.HoleParam
