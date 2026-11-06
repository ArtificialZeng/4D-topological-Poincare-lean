import NativeWhitneyNormalGermBridgeLiteral
import NativeStartTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric
open scoped ContDiff

namespace Poincare4D.ActualNativeWhitneyNormalGermBridge
open ActualNativeStartData (sphereComplexCoordinates)
open WholeWhitneyCollar (exists_normal_bridge)

private def clampGerm (c η t : ℝ) : ℝ :=
  c + Real.smoothTransition (2 - 2*((t-c)/η)^2) * (t-c)

private theorem clamp_smooth (c η : ℝ) : ContDiff ℝ ∞ (clampGerm c η) := by
  unfold clampGerm
  exact contDiff_const.add
    ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop))

private theorem clamp_outside (c η t : ℝ) (hη : 0<η) (ht : η ≤ |t-c|) :
    clampGerm c η t = c := by
  have hAbs : (1:ℝ) ≤ |(t-c)/η| := by
    rw [abs_div,abs_of_pos hη]
    exact (le_div_iff₀ hη).2 (by simpa only [one_mul] using ht)
  have hSquare : (1:ℝ) ≤ ((t-c)/η)^2 := by
    have h := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) (abs_nonneg ((t-c)/η))).2 hAbs
    simpa only [one_pow,sq_abs] using h
  unfold clampGerm
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul,add_zero]

private theorem clamp_inside (c η t : ℝ) (hη : 0<η) (ht : t ∈ ball c (η/2)) :
    clampGerm c η t = t := by
  rw [mem_ball,Real.dist_eq] at ht
  have hAbs : |(t-c)/η| ≤ (1:ℝ)/2 := by
    rw [abs_div,abs_of_pos hη]
    exact (div_le_iff₀ hη).2 (by linarith)
  have hSquare : ((t-c)/η)^2 ≤ (1/2:ℝ)^2 := by
    have h := (sq_le_sq₀ (abs_nonneg ((t-c)/η)) (by norm_num : (0:ℝ) ≤ 1/2)).2 hAbs
    simpa only [sq_abs] using h
  unfold clampGerm
  rw [Real.smoothTransition.one_of_one_le (by linarith),one_mul]
  ring

private theorem clamp_range (c η : ℝ) (hη : 0<η) : MapsTo (clampGerm c η) univ (ball c η) := by
  intro t _
  by_cases ht : |t-c| < η
  · rw [mem_ball,Real.dist_eq]
    change |c + Real.smoothTransition (2 - 2*((t-c)/η)^2)*(t-c) - c| < η
    rw [show c + Real.smoothTransition (2 - 2*((t-c)/η)^2)*(t-c) - c =
      Real.smoothTransition (2 - 2*((t-c)/η)^2)*(t-c) by ring,
      abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans_lt ht
  · rw [clamp_outside c η t hη (le_of_not_gt ht)]
    exact mem_ball_self hη

theorem nativeWhitneyNormalGermBridgeTarget_holds : nativeWhitneyNormalGermBridgeTarget := by
  intro a b η u v hη hSep hu hv hnu hnv
  have hab : 0 < b-a := by linarith
  let E := sphereComplexCoordinates
  have ha : u a ≠ 0 := hnu a (mem_ball_self hη)
  have hb : v b ≠ 0 := hnv b (mem_ball_self hη)
  have hEa : E.symm (u a) ≠ 0 := by
    intro hz
    exact ha ((E.apply_symm_apply (u a)).symm.trans
      ((congrArg (fun z => E z) hz).trans E.map_zero))
  have hEb : E.symm (v b) ≠ 0 := by
    intro hz
    exact hb ((E.apply_symm_apply (v b)).symm.trans
      ((congrArg (fun z => E z) hz).trans E.map_zero))
  obtain ⟨B,hBS,hBN,hBL,hBR⟩ := exists_normal_bridge hEa hEb
  let M : ℝ → ℂ := fun t => E (B ((t-a)/(b-a)))
  have hMS : ContDiff ℝ ∞ M :=
    E.toContinuousLinearMap.contDiff.comp (hBS.comp (by fun_prop))
  have hMN : ∀ t, M t ≠ 0 := by
    intro t
    exact fun h => hBN _ (E.injective (h.trans (E.map_zero.symm)))
  have hML (t : ℝ) (ht : t ∈ ball a η) : M t = u a := by
    have hdist : |t-a| < η := by simpa only [mem_ball,Real.dist_eq] using ht
    have hArg : (t-a)/(b-a) ≤ 1/3 := (div_le_iff₀ hab).2 (by linarith [(abs_lt.mp hdist).2])
    change E (B ((t-a)/(b-a))) = u a
    rw [hBL _ hArg,E.apply_symm_apply]
  have hMR (t : ℝ) (ht : t ∈ ball b η) : M t = v b := by
    have hdist : |t-b| < η := by simpa only [mem_ball,Real.dist_eq] using ht
    have hArg : (2:ℝ)/3 ≤ (t-a)/(b-a) :=
      (le_div_iff₀ hab).2 (by linarith [(abs_lt.mp hdist).1])
    change E (B ((t-a)/(b-a))) = v b
    rw [hBR _ hArg,E.apply_symm_apply]
  let U := u ∘ clampGerm a η
  let V := v ∘ clampGerm b η
  let N : ℝ → ℂ := fun t => M t + (U t - u a) + (V t - v b)
  have hUS : ContDiff ℝ ∞ U := contDiffOn_univ.mp
    (hu.comp (clamp_smooth a η).contDiffOn (clamp_range a η hη))
  have hVS : ContDiff ℝ ∞ V := contDiffOn_univ.mp
    (hv.comp (clamp_smooth b η).contDiffOn (clamp_range b η hη))
  have hNS : ContDiff ℝ ∞ N :=
    (hMS.add (hUS.sub contDiff_const)).add (hVS.sub contDiff_const)
  have hUout (t : ℝ) (ht : t ∉ ball a η) : U t = u a := by
    have hh : η ≤ |t-a| := by simpa only [mem_ball,Real.dist_eq,not_lt] using ht
    exact congrArg u (clamp_outside a η t hη hh)
  have hVout (t : ℝ) (ht : t ∉ ball b η) : V t = v b := by
    have hh : η ≤ |t-b| := by simpa only [mem_ball,Real.dist_eq,not_lt] using ht
    exact congrArg v (clamp_outside b η t hη hh)
  have hSepBall (t : ℝ) (ht : t ∈ ball a η) : t ∉ ball b η := by
    intro hh
    rw [mem_ball,Real.dist_eq,abs_lt] at ht hh
    linarith [ht.2,hh.1]
  have hNL (t : ℝ) (ht : t ∈ ball a η) : N t = U t := by
    change M t + (U t - u a) + (V t - v b) = U t
    rw [hML t ht,hVout t (hSepBall t ht)]
    abel
  have hNR (t : ℝ) (ht : t ∈ ball b η) : N t = V t := by
    change M t + (U t - u a) + (V t - v b) = V t
    rw [hMR t ht,hUout t (fun hh => hSepBall t hh ht)]
    abel
  refine ⟨N,hNS,?_,?_,?_⟩
  · intro t
    by_cases ht : t ∈ ball a η
    · rw [hNL t ht]
      exact hnu _ (clamp_range a η hη (mem_univ t))
    by_cases ht' : t ∈ ball b η
    · rw [hNR t ht']
      exact hnv _ (clamp_range b η hη (mem_univ t))
    · change M t + (U t - u a) + (V t - v b) ≠ 0
      simpa only [hUout t ht,hVout t ht',sub_self,add_zero] using hMN t
  · intro t ht
    rw [hNL t (ball_subset_ball (by linarith) ht)]
    exact congrArg u (clamp_inside a η t hη ht)
  · intro t ht
    rw [hNR t (ball_subset_ball (by linarith) ht)]
    exact congrArg v (clamp_inside b η t hη ht)

end Poincare4D.ActualNativeWhitneyNormalGermBridge
#print axioms Poincare4D.ActualNativeWhitneyNormalGermBridge.nativeWhitneyNormalGermBridgeTarget_holds
