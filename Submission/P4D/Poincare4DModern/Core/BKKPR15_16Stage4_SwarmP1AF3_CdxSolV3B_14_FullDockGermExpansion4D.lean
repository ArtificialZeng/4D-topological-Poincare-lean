import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Y1_LinearGerm4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02A_TubeStretch

set_option maxSynthPendingDepth 3

noncomputable section


/-! A supported enlargement of a given small chart germ to a prescribed closed
sub-ball of the same regular dock. Unlike a germ extension, the outer radius
of the prescribed exact patch is independent of the small input germ. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Arbitrarily strong exact radial contraction on a prescribed closed ball,
supported in any strictly larger open ball. The inverse is exact expansion
from the resulting arbitrarily small ball. -/
theorem cdxSolV3B_supported_dock_contraction {r R ε : ℝ}
    (hr : 0 < r) (hrR : r < R) (hε : 0 < ε) :
    ∃ (a : ℝ) (ψ : SmoothEucDiffeo 4),
      0 < a ∧ a ≤ 1 ∧ a * r < ε ∧
      (∀ z, R ≤ ‖z‖ → ψ.toEquiv z = z) ∧
      (∀ z, ‖z‖ ≤ r → ψ.toEquiv z = a • z) ∧
      (∀ z, ‖ψ.toEquiv z‖ ≤ ‖z‖) ∧
      (∀ z, ‖z‖ ≤ a * r → ψ.toEquiv.symm z = a⁻¹ • z) := by
  classical
  let β : ContDiffBump (0 : Euc4) := ⟨r,R,hr,hrR⟩
  let w : Euc4 → Euc4 := fun z => -(β z) • z
  have hcd : ContDiff ℝ ∞ w := β.contDiff.neg.smul contDiff_id
  have hR : 0 < R := hr.trans hrR
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Euc4) R).exists_bound_of_continuousOn
    (hcd.continuous_fderiv (by simp)).continuousOn
  let C : ℝ := max 1 B
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hbound (z : Euc4) : ‖fderiv ℝ w z‖ ≤ C := by
    by_cases hz : ‖z‖ ≤ R
    · exact (hB z (mem_closedBall_zero_iff.mpr hz)).trans (le_max_right _ _)
    · have he : w =ᶠ[𝓝 z] (fun _ => (0 : Euc4)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge hz)] with x hx
        have hb : β x = 0 := β.zero_of_le_dist (by simpa [dist_zero_right] using hx.le)
        simp [w,hb]
      rw [he.fderiv_eq,fderiv_fun_const]
      simpa using hC.le
  let t : ℝ := 1 / (4 * C)
  have ht : 0 < t := by positivity
  have ht1 : t < 1 := by
    dsimp [t]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith [le_max_left (1 : ℝ) B])
  let s := 1 - t
  have hs : 0 < s := sub_pos.mpr ht1
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hd : ∀ z, ‖fderiv ℝ (fun x => t • w x) z‖ ≤ 1/2 := by
    intro z
    rw [fderiv_fun_const_smul (hcd.differentiable (by simp) z),norm_smul,Real.norm_of_nonneg ht.le]
    calc
      _ ≤ t * C := mul_le_mul_of_nonneg_left (hbound z) ht.le
      _ = 1/4 := by dsimp [t]; field_simp
      _ ≤ 1/2 := by norm_num
  let φ := banachContractionDiffeoEuc (fun x => t • w x) (hcd.const_smul t) hd
  have hφ (z : Euc4) : φ.toEquiv z = (1 - t * β z) • z := by
    change z + t • (-(β z) • z) = _
    rw [smul_smul]
    calc
      z + (t * -(β z)) • z = (1 : ℝ) • z + (t * -(β z)) • z := by rw [one_smul]
      _ = (1 - t * β z) • z := by rw [← add_smul]; congr 1; ring
  have hfix (z : Euc4) (hz : R ≤ ‖z‖) : φ.toEquiv z = z := by
    rw [hφ,β.zero_of_le_dist (by simpa [dist_zero_right] using hz),mul_zero,sub_zero,one_smul]
  have hlin (z : Euc4) (hz : ‖z‖ ≤ r) : φ.toEquiv z = s • z := by
    rw [hφ,β.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz),mul_one]
  have hnorm (z : Euc4) : ‖φ.toEquiv z‖ ≤ ‖z‖ := by
    rw [hφ,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by nlinarith [β.nonneg (x := z),β.le_one (x := z)])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [β.nonneg (x := z)])
  have hΨ (n : ℕ) : ∃ Ψ : SmoothEucDiffeo 4,
      (∀ z : Euc4, R ≤ ‖z‖ → Ψ.toEquiv z = z) ∧
      (∀ z : Euc4, ‖z‖ ≤ r → Ψ.toEquiv z = s^n • z) ∧
      (∀ z : Euc4, ‖Ψ.toEquiv z‖ ≤ ‖z‖) := by
    induction n with
    | zero => exact ⟨SmoothEucDiffeo.refl 4,fun _ _ => rfl,
        fun z _ => by simp [SmoothEucDiffeo.refl],fun _ => le_rfl⟩
    | succ n ih =>
      obtain ⟨Ψ,hout,hin,hN⟩ := ih
      refine ⟨Ψ.trans φ,?_,?_,?_⟩
      · intro z hz
        change φ.toEquiv (Ψ.toEquiv z) = z
        rw [hout z hz,hfix z hz]
      · intro z hz
        change φ.toEquiv (Ψ.toEquiv z) = _
        rw [hlin _ ((hN z).trans hz),hin z hz,smul_smul,pow_succ,mul_comm]
      · intro z
        exact (hnorm (Ψ.toEquiv z)).trans (hN z)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hr) hs1
  let a := s^n
  have ha : 0 < a := pow_pos hs _
  have ha1 : a ≤ 1 := pow_le_one₀ hs.le hs1.le
  obtain ⟨Ψ,hout,hin,hN⟩ := hΨ n
  refine ⟨a,Ψ,ha,ha1,(lt_div_iff₀ hr).mp hn,hout,hin,hN,?_⟩
  intro z hz
  have hza : ‖a⁻¹ • z‖ ≤ r := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),inv_mul_le_iff₀ ha]
    simpa [mul_comm] using hz
  apply Ψ.toEquiv.injective
  rw [Ψ.toEquiv.apply_symm_apply,hin _ hza]
  change z = a • a⁻¹ • z
  rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]

/-- Lift exact expansion through a regular injective chart. The entire
chosen outer patch is reached from an arbitrarily small germ; no radius
shrinkage of the target patch is required. -/
theorem cdxSolV3B_expand_regular_dock
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {U : Set Euc4} {F : Euc4 → M}
    (hU : IsOpen U)
    (hcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U)
    (hbij : ∀ z ∈ U, Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hinj : InjOn F U)
    {r R ε : ℝ} (hr : 0 < r) (hrR : r < R) (hε : 0 < ε)
    (hRoom : closedBall (0 : Euc4) R ⊆ U) :
    ∃ (a : ℝ) (Φ : SmoothDiffeo4D M),
      0 < a ∧ a ≤ 1 ∧ a * r < ε ∧
      (∀ z ∈ closedBall (0 : Euc4) r, Φ (F (a • z)) = F z) ∧
      (∀ x ∉ F '' ball (0 : Euc4) R, Φ x = x) ∧
      MapsTo Φ (F '' ball (0 : Euc4) R) (F '' ball (0 : Euc4) R) := by
  obtain ⟨a,ψ,ha,ha1,has,hfix,_hlin,_hnorm,hinv⟩ :=
    cdxSolV3B_supported_dock_contraction hr hrR hε
  have hfix' : ∀ z ∉ ball (0 : Euc4) R, ψ.symm.toEquiv z = z := by
    intro z hz
    exact ψ.toEquiv.symm_apply_eq.mpr (hfix z (le_of_not_gt (fun h => hz (mem_ball_zero_iff.mpr h)))).symm
  obtain ⟨Φ,hΦ,hout,hmap⟩ := exists_smoothDiffeo4D_of_compact_supported
    hU isOpen_ball (isCompact_closedBall _ _) ball_subset_closedBall hRoom hcd hbij hinj ψ.symm hfix'
  refine ⟨a,Φ,ha,ha1,has,?_,hout,hmap⟩
  intro z hz
  have hnorm' : ‖a • z‖ ≤ a*r := by
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) ha.le
  have hsub : a • z ∈ closedBall (0 : Euc4) R :=
    mem_closedBall_zero_iff.mpr (hnorm'.trans ((mul_le_of_le_one_left hr.le ha1).trans hrR.le))
  rw [hΦ _ hsub]
  change F (ψ.toEquiv.symm (a • z)) = _
  rw [hinv _ hnorm',smul_smul,inv_mul_cancel₀ ha.ne',one_smul]

#print axioms cdxSolV3B_supported_dock_contraction
#print axioms cdxSolV3B_expand_regular_dock

end Poincare4DModern.Core
