import ActualMultiChildShellPeripheral
import IdealOneStepAdapter
import DifferentialGeometry.Topology.Manifold.AffineBallIsotopy

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Metric Function
open ActualDesignOpenCharts (angleH angleH_apply affH rotH childC childA childPhase
  continuous_childPhase childHomeo)
open IdealDesign (childC_pos)
open IdealAdapter (exists_real_phase host_collar host_gap hostRadius)
open CoreFramedTubeBridge.GeneratorRadiusChange (normalHomeomorph normalHomeomorph_inner
  normalHomeomorph_outer ratio)
open DifferentialGeometry.Analysis (exists_compact_isotopy_translate_on_closedBall)

private def selectedPhaseCut (z : ℂ) : ℝ :=
  max 0 (min 1 (2 - ‖z‖))

private theorem continuous_selectedPhaseCut : Continuous selectedPhaseCut :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))

private theorem selectedPhaseCut_on {z : ℂ} (h : ‖z‖ ≤ 1) : selectedPhaseCut z = 1 := by
  unfold selectedPhaseCut
  rw [min_eq_left (by linarith),max_eq_right zero_le_one]

private theorem selectedPhaseCut_off {z : ℂ} (h : 2 ≤ ‖z‖) : selectedPhaseCut z = 0 := by
  unfold selectedPhaseCut
  rw [max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h))]

private theorem selectedHost_room {n : ℕ} (k : Fin n) :
    childC (n := n) + ‖childA k‖ < 2 := by
  have h := host_collar k
  have hg := host_gap n
  have hp := childC_pos (n := n)
  have hd : 0 < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- Extend the exact selected port's angular rotation and affine disk
placement on the complete closed radius-one parent subtorus. The extension
fixes every point of radius at least two. -/
theorem exists_selectedShellAmbientNormalization {n : ℕ} (sign : Fin n → Bool) (k : Fin n) :
    ∃ H : (Real.Angle × ℂ) ≃ₜ (Real.Angle × ℂ),
      (∀ p, 2 ≤ ‖p.2‖ → H p = p) ∧
      (∀ p, ‖p.2‖ ≤ 1 → H p = childHomeo sign k p) := by
  let c := childC (n := n)
  have hc : 0 < c := childC_pos
  have hc2 : c < 2 := by linarith [selectedHost_room k, norm_nonneg (childA k)]
  let q : Ioo (0 : ℝ) 2 := ⟨c,hc,hc2⟩
  let S : ℂ ≃ₜ ℂ := normalHomeomorph (δ := 1) (by norm_num) (by norm_num) q
  have hSin : ∀ z : ℂ, ‖z‖ ≤ 1 → S z = c • z := by
    intro z hz
    change normalHomeomorph _ _ q z = c • z
    rw [normalHomeomorph_inner _ _ _ hz]
    simp [ratio,q]
  have hSout : ∀ z : ℂ, 2 ≤ ‖z‖ → S z = z := fun _ hz =>
    normalHomeomorph_outer _ _ _ hz
  obtain ⟨R,hlo,hhi⟩ := exists_between (selectedHost_room k)
  have hR : c + ‖childA k - (0 : ℂ)‖ < R := by simpa only [sub_zero] using hlo
  obtain ⟨D,-,-,-,hDin,hDout⟩ := exists_compact_isotopy_translate_on_closedBall
    (0 : ℂ) (childA k) hc.le hR
  let M : ℂ ≃ₜ ℂ := (D 1).toHomeomorph
  obtain ⟨L,hL,hread⟩ := exists_real_phase (childPhase sign k) (continuous_childPhase sign k)
  let u : ℂ → Circle := fun z => angleH (((selectedPhaseCut z * L z : ℝ)) : Real.Angle)
  have hu : Continuous u := angleH.continuous.comp
    (Real.Angle.continuous_coe.comp (continuous_selectedPhaseCut.mul hL))
  let B := rotH u hu
  let J : (Real.Angle × ℂ) ≃ₜ (Real.Angle × ℂ) :=
    (Homeomorph.refl Real.Angle).prodCongr (S.trans M)
  refine ⟨B.trans J,?_,?_⟩
  · intro p hp
    have hup : u p.2 = 1 := by
      change angleH (((selectedPhaseCut p.2 * L p.2 : ℝ)) : Real.Angle) = 1
      rw [selectedPhaseCut_off hp,zero_mul]
      simp [angleH_apply]
    have hx : p.2 ∉ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff]
      exact not_le.mpr (hhi.trans_le hp)
    change (angleH.symm (u p.2 * angleH p.1), M (S p.2)) = p
    rw [hup,one_mul,Homeomorph.symm_apply_apply,hSout _ hp]
    exact Prod.ext rfl (hDout 1 _ hx).1
  · intro p hp
    have hup : u p.2 = childPhase sign k p.2 := by
      change angleH (((selectedPhaseCut p.2 * L p.2 : ℝ)) : Real.Angle) = _
      rw [selectedPhaseCut_on hp,one_mul]
      exact hread _
    have hx : S p.2 ∈ closedBall (0 : ℂ) c := by
      rw [hSin _ hp,mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg hc.le]
      simpa using mul_le_mul_of_nonneg_left hp hc.le
    change (angleH.symm (u p.2 * angleH p.1), M (S p.2)) =
      (angleH.symm (childPhase sign k p.2 * angleH p.1),childA k + c • p.2)
    refine Prod.ext (by rw [hup]) ?_
    change D 1 (S p.2) = _
    rw [hDin _ hx,sub_zero,hSin _ hp,add_comm]

end Poincare4D.ActualFrontier
