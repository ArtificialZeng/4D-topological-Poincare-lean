import I5XCollarGermFill

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

private theorem two_level_axes (i : Fin 5) :
    ∃ a b : Fin 5, a ≠ b ∧ i ≠ a ∧ i ≠ b := by
  fin_cases i
  · exact ⟨1,2,by decide,by decide,by decide⟩
  · exact ⟨0,2,by decide,by decide,by decide⟩
  · exact ⟨0,1,by decide,by decide,by decide⟩
  · exact ⟨0,1,by decide,by decide,by decide⟩
  · exact ⟨0,1,by decide,by decide,by decide⟩

/-- A bounded smooth plane read, linear on a neighborhood of the unit
circle and lying entirely in a fixed level hyperplane. -/
theorem bounded_level_plane (i : Fin 5) {r : ℝ} (hr : 0 < r) :
    ∃ q : Disk 2 → (Fin 5 → ℝ), ContDiff ℝ ∞ q ∧
      MapsTo q univ (ball 0 r) ∧ (∀ z, q z i = 0) ∧
      InjOn q (sphere 0 1) ∧ ∀ z ∈ sphere (0 : Disk 2) 1, Injective (fderiv ℝ q z) := by
  obtain ⟨a,b,hab,hia,hib⟩ := two_level_axes i
  let L : Disk 2 →L[ℝ] (Fin 5 → ℝ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (Pi.single a 1) +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (Pi.single b 1)
  have hLa (z : Disk 2) : L z a = z 0 := by
    simp [L,ContinuousLinearMap.smulRight_apply,Pi.single_apply,hab,hab.symm]
  have hLb (z : Disk 2) : L z b = z 1 := by
    simp [L,ContinuousLinearMap.smulRight_apply,Pi.single_apply,hab,hab.symm]
  have hLi (z : Disk 2) : L z i = 0 := by
    simp [L,ContinuousLinearMap.smulRight_apply,Pi.single_apply,hia,hib,hia.symm,hib.symm]
  have hL : Injective L := by
    intro x y h
    apply PiLp.ext
    intro j
    fin_cases j
    · exact (hLa x).symm.trans ((congrFun h a).trans (hLa y))
    · exact (hLb x).symm.trans ((congrFun h b).trans (hLb y))
  let e : ℂ ≃ₗᵢ[ℝ] Disk 2 := Complex.orthonormalBasisOneI.repr
  obtain ⟨η,hη,hηI,_,hηsup,hηone⟩ := DGP.smooth_cutoff_for_compact
    (isCompact_closedBall (0 : ℂ) 2) isOpen_ball (closedBall_subset_ball (by norm_num : (2:ℝ)<3))
  let δ : ℝ := r / (4 * (‖L‖ + 1))
  have hδ : 0 < δ := div_pos hr (by positivity)
  have hδr : δ * (4 * (‖L‖ + 1)) = r := div_mul_cancel₀ _ (by positivity)
  let LE : Disk 2 →L[ℝ] ℂ := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let q (z : Disk 2) := (δ * η (LE z)) • L z
  have hηE : ContDiff ℝ ∞ (η ∘ LE) := hη.comp LE.contDiff
  have hq : ContDiff ℝ ∞ q := (contDiff_const.mul hηE).smul L.contDiff
  have hqIn : MapsTo q univ (ball 0 r) := by
    intro z _
    rw [mem_ball_zero_iff]
    by_cases hz : LE z ∈ tsupport η
    · have hz3 := mem_ball_zero_iff.mp (hηsup hz)
      change ‖e.symm z‖ < 3 at hz3
      rw [e.symm.norm_map] at hz3
      have he0 := (hηI (LE z)).1
      have he1 := (hηI (LE z)).2
      have hscale : δ * η (LE z) ≤ δ := by nlinarith
      change ‖(δ * η (LE z)) • L z‖ < r
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hδ.le he0)]
      calc
        δ * η (LE z) * ‖L z‖ ≤ δ * ‖L z‖ := mul_le_mul_of_nonneg_right hscale (norm_nonneg _)
        _ ≤ δ * (‖L‖ * ‖z‖) := mul_le_mul_of_nonneg_left (L.le_opNorm z) hδ.le
        _ < δ * (4 * (‖L‖ + 1)) := by
          apply mul_lt_mul_of_pos_left _ hδ
          nlinarith [norm_nonneg L, mul_nonneg (norm_nonneg L) (sub_nonneg.mpr hz3.le)]
        _ = r := hδr
    · have h0 : η (LE z) = 0 := by
        by_contra hn
        exact hz (subset_closure (mem_support.mpr hn))
      simpa [q,h0] using hr
  have hqLi (z : Disk 2) : q z i = 0 := by simp [q,hLi]
  have hqEq : EqOn q (δ • L : Disk 2 →L[ℝ] (Fin 5 → ℝ)) (ball 0 2) := by
    intro z hz
    have hzE : LE z ∈ closedBall 0 2 := by
      rw [mem_closedBall_zero_iff]
      change ‖e.symm z‖ ≤ 2
      rw [e.symm.norm_map]
      exact (mem_ball_zero_iff.mp hz).le
    have hηz : η (LE z) = 1 :=
      (show LE z ∈ {x : ℂ | η x = 1} from interior_subset (hηone hzE))
    simp [q,hηz]
  have hScale : Injective (δ • L : Disk 2 →L[ℝ] (Fin 5 → ℝ)) := by
    intro x y h
    exact hL (smul_right_injective _ hδ.ne' h)
  have hS : sphere (0 : Disk 2) 1 ⊆ ball 0 2 := by
    intro z hz
    rw [mem_ball_zero_iff,mem_sphere_zero_iff_norm.mp hz]
    norm_num
  refine ⟨q,hq,hqIn,hqLi,hScale.injOn.congr (hqEq.mono hS).symm,?_⟩
  intro z hz
  have hnear : q =ᶠ[𝓝 z] (δ • L : Disk 2 →L[ℝ] (Fin 5 → ℝ)) := by
    filter_upwards [isOpen_ball.mem_nhds (hS hz)] with w hw
    exact hqEq hw
  rw [hnear.fderiv_eq,(δ • L : Disk 2 →L[ℝ] (Fin 5 → ℝ)).fderiv]
  exact hScale

end Poincare4D.H1.Handle.I5X
