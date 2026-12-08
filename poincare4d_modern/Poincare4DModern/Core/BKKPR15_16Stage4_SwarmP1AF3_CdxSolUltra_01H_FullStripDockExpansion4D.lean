import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01G_ActualEmptyBandFullWallDocks4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_14_FullDockGermExpansion4D

/-! A supported anisotropic expansion in a real wall dock. The small
source germ can be arbitrarily small. Its expanded positive-radius full
normal-disc strip spans both strictly exterior tangential flanks, and the
whole support stays inside the actual empty-band box. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Recenter and resize the coordinates to fit a unit Euclidean ball into
the empty-band box, while retaining enough tangential width for both flanks. -/
def cdxSolUltra_dockAffine (δ : ℝ) (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![1 + δ*z 0, (7/4)*z 1, z 2/2, z 3/2]

private def dockInv (δ : ℝ) (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![(z 0-1)/δ, (4/7)*z 1, 2*z 2, 2*z 3]

private theorem dockAffine_cd (δ : ℝ) : ContDiff ℝ ∞ (cdxSolUltra_dockAffine δ) := by
  have h (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact contDiff_const.add (contDiff_const.mul (h 0))
  · exact contDiff_const.mul (h 1)
  · exact (h 2).div_const 2
  · exact (h 3).div_const 2

private theorem dockInv_cd (δ : ℝ) : ContDiff ℝ ∞ (dockInv δ) := by
  have h (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact ((h 0).sub contDiff_const).div_const δ
  · exact contDiff_const.mul (h 1)
  · exact contDiff_const.mul (h 2)
  · exact contDiff_const.mul (h 3)

private theorem dockInv_left {δ : ℝ} (hδ : δ ≠ 0) :
    LeftInverse (dockInv δ) (cdxSolUltra_dockAffine δ) := by
  intro z
  ext i
  fin_cases i
  · change (1+δ*z 0-1)/δ = z 0
    field_simp; ring
  · change (4/7)*((7/4)*z 1) = z 1
    ring
  · change 2*(z 2/2) = z 2
    ring
  · change 2*(z 3/2) = z 3
    ring

private theorem dockAffine_bij {δ : ℝ} (hδ : δ ≠ 0) (z : Euc4) :
    Bijective (fderiv ℝ (cdxSolUltra_dockAffine δ) z) := by
  have he : dockInv δ ∘ cdxSolUltra_dockAffine δ = id := funext (dockInv_left hδ)
  have hc : (fderiv ℝ (dockInv δ) (cdxSolUltra_dockAffine δ z)).comp
      (fderiv ℝ (cdxSolUltra_dockAffine δ) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z ((dockInv_cd δ).differentiable (by simp) _)
      ((dockAffine_cd δ).differentiable (by simp) _), he, fderiv_id]
  have hi : Injective (fderiv ℝ (cdxSolUltra_dockAffine δ) z) :=
    Function.LeftInverse.injective (fun v => by
      have h := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hc
      exact h)
  exact ⟨hi, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (cdxSolUltra_dockAffine δ) z).toLinearMap)).mp hi⟩

private theorem dockAffine_mem_box {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/4)
    {z : Euc4} (hz : z ∈ closedBall 0 1) :
    cdxSolUltra_dockAffine δ z ∈ sub24Seal07Box δ ∧
    cdxSolUltra_dockAffine δ z ∈ sub24Seal06WallBox := by
  have hn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have habs (i : Fin 4) : |z i| ≤ 1 :=
    (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i : |z i| ≤ ‖z‖).trans hn
  have hs (i : Fin 4) : (z i)^2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [habs i, abs_nonneg (z i)]
  have hN : ‖(WithLp.toLp 2 ![z 2/2,z 3/2] : Euc2)‖ ≤ 1 := by
    have hs' : ‖(WithLp.toLp 2 ![z 2/2,z 3/2] : Euc2)‖ ^ 2 =
        (z 2)^2/4+(z 3)^2/4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
      ring_nf
      rw [sq_abs, sq_abs]
    nlinarith [hs 2, hs 3, norm_nonneg (WithLp.toLp 2 ![z 2/2,z 3/2] : Euc2)]
  refine ⟨⟨?_,?_,mem_closedBall_zero_iff.mpr hN⟩,?_,?_,?_,?_,?_⟩
  · change |1+δ*z 0-1| ≤ δ
    rw [show 1+δ*z 0-1 = δ*z 0 by ring, abs_mul, abs_of_pos hδ]
    simpa using mul_le_mul_of_nonneg_left (habs 0) hδ.le
  · change |(7/4:ℝ)*z 1| ≤ 2
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<7/4)]
    linarith [habs 1]
  · change 0 < 1 + δ*z 0
    nlinarith [(abs_le.mp (habs 0)).1, hδ, hδ',
      mul_nonneg hδ.le (show 0 ≤ z 0+1 by linarith [(abs_le.mp (habs 0)).1])]
  · change 1 + δ*z 0 < 3/2
    nlinarith [(abs_le.mp (habs 0)).2, hδ, hδ',
      mul_nonneg hδ.le (show 0 ≤ 1-z 0 by linarith [(abs_le.mp (habs 0)).2])]
  · change |(7/4:ℝ)*z 1| < 2
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<7/4)]
    linarith [habs 1]
  · change |z 2/2| < 3/2
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [habs 2]
  · change |z 3/2| < 3/2
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [habs 3]

/-- A positive-radius base disk, with the whole closed normal disk
given a positive width, fits inside the exact expansion patch. -/
private theorem strip_vector_bound {u : Euc2} (hu : ‖u‖ ≤ 6/7) (v : ClosedD2) :
    euc2ProdToEuc4 (u,(1/8 : ℝ) • v.1) ∈ closedBall 0 (7/8) := by
  have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
  have hs : ‖euc2ProdToEuc4 (u,(1/8 : ℝ) • v.1)‖^2 =
      ‖u‖^2+(1/64)*‖v.1‖^2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs, PiLp.smul_apply]
    ring_nf
    rw [sq_abs, sq_abs]
  apply mem_closedBall_zero_iff.mpr
  nlinarith [norm_nonneg u, norm_nonneg v.1,
    mul_nonneg (show 0 ≤ 6/7-‖u‖ by linarith) (show 0 ≤ 6/7+‖u‖ by positivity),
    mul_nonneg (show 0 ≤ 1-‖v.1‖ by linarith) (show 0 ≤ 1+‖v.1‖ by positivity),
    norm_nonneg (euc2ProdToEuc4 (u,(1/8 : ℝ) • v.1))]

/-- Exact supported expansion in any regular real-wall dock. The bound
on the input germ can be chosen arbitrarily small while the output strip,
including the whole normal disc and both outer flanks, is fixed. -/
theorem cdxSolUltra_regular_dock_fullStrip_expansion
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (F : Euc4 → M) (hcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F sub24Seal06WallBox)
    (hbij : ∀ z ∈ sub24Seal06WallBox, Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hinj : InjOn F sub24Seal06WallBox) {δ ε : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1/4) (hε : 0 < ε) :
    let H := F ∘ cdxSolUltra_dockAffine δ
    let B := F '' sub24Seal07Box δ
    ∃ (a : ℝ) (Φ : SmoothDiffeo4D M),
      0 < a ∧ a ≤ 1 ∧ a * (7/8) < ε ∧
      (∀ x ∉ B, Φ x = x) ∧ MapsTo Φ B B ∧
      (∀ z ∈ closedBall (0:Euc4) 1, H z ∈ B) ∧
      (∀ z ∈ closedBall (0:Euc4) (7/8), Φ (H (a • z)) = H z) ∧
      (∀ u : Euc2, ‖u‖ ≤ 6/7 → ∀ v : ClosedD2,
        Φ (H (a • euc2ProdToEuc4 (u,(1/8 : ℝ) • v.1))) =
          F (WithLp.toLp 2 ![1 + δ*u 0, (7/4)*u 1, v.1 0/16, v.1 1/16])) := by
  intro H B
  let L := cdxSolUltra_dockAffine δ
  let U := L ⁻¹' sub24Seal06WallBox
  have hL := dockAffine_cd δ
  have hU : IsOpen U := sub24Seal06WallBox_isOpen.preimage hL.continuous
  have hHcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ H U :=
    hcd.comp hL.contMDiff.contMDiffOn (fun _ hz => hz)
  have hHbij (z : Euc4) (hz : z ∈ U) :
      Bijective (fderiv ℝ (chartAt Euc4 (H z) ∘ H) z) := by
    have hm : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F (L z) :=
      hcd.contMDiffAt (sub24Seal06WallBox_isOpen.mem_nhds hz)
    have hd : DifferentiableAt ℝ (chartAt Euc4 (F (L z)) ∘ F) (L z) := by
      have hc := (contMDiffAt_iff.mp hm).2
      simpa [extChartAt, modelWithCornersSelf_coe] using
        (hc.contDiffAt (by simp [modelWithCornersSelf_coe])).differentiableAt (by simp)
    have heq : fderiv ℝ (chartAt Euc4 (H z) ∘ H) z =
        (fderiv ℝ (chartAt Euc4 (F (L z)) ∘ F) (L z)).comp (fderiv ℝ L z) :=
      fderiv_comp z hd (hL.differentiable (by simp) z)
    rw [heq]
    exact (hbij (L z) hz).comp (dockAffine_bij hδ.ne' z)
  have hHinj : InjOn H U := fun _ hz _ hw h =>
    (dockInv_left hδ.ne').injective (hinj hz hw h)
  have hRoom : closedBall (0:Euc4) 1 ⊆ U := fun _ hz => (dockAffine_mem_box hδ hδ' hz).2
  obtain ⟨a,Φ,ha,ha1,haε,hExact,hFix,hMap⟩ :=
    cdxSolV3B_expand_regular_dock hU hHcd hHbij hHinj (r := 7/8) (R := 1)
      (by norm_num) (by norm_num) hε hRoom
  have hB : H '' ball (0:Euc4) 1 ⊆ B := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨L z,(dockAffine_mem_box hδ hδ' (ball_subset_closedBall hz)).1,rfl⟩
  refine ⟨a,Φ,ha,ha1,haε,fun x hx => hFix x (fun h => hx (hB h)),?_,?_,hExact,?_⟩
  · intro x hx
    by_cases hs : x ∈ H '' ball (0:Euc4) 1
    · exact hB (hMap hs)
    · rwa [hFix x hs]
  · intro z hz
    exact ⟨L z,(dockAffine_mem_box hδ hδ' hz).1,rfl⟩
  · intro u hu v
    rw [hExact _ (strip_vector_bound hu v)]
    change F (L (euc2ProdToEuc4 (u,(1/8 : ℝ) • v.1))) = _
    congr 1
    ext i
    fin_cases i
    · rfl
    · rfl
    · change ((1/8:ℝ) * v.1 0)/2 = v.1 0/16
      ring
    · change ((1/8:ℝ) * v.1 1)/2 = v.1 1/16
      ring

#print axioms cdxSolUltra_regular_dock_fullStrip_expansion

end Poincare4DModern.Core
