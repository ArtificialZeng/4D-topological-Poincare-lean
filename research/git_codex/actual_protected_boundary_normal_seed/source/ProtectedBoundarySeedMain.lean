import ProtectedBoundarySeedExtension

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualProtectedBoundaryNormalSeed
open Set Function Filter Metric Topology
open scoped ContDiff Manifold

/-- Construct the real global seed from a LOCAL smooth germ. The cutoff,
compact bound, positive scaling and protected nonzero constant are all
supplied internally; f is never assumed globally smooth or bounded. -/
theorem protectedBoundarySeedTarget_holds : protectedBoundarySeedTarget := by
  intro Kfoot O f hK hSep hO hCircle hf hfB epsilon rBound hE hR
  obtain ⟨C⟩ := exists_boundary_foot_cutoff Kfoot O hK hSep hO hCircle
  have hg := masked_germ_smooth C f hO hf
  obtain ⟨M,hM,hBound⟩ := masked_germ_bound C f hf
  let delta : ℂ := ((epsilon/8 : ℝ) : ℂ)
  have hDeltaNorm : ‖delta‖ = epsilon/8 := by
    change ‖((epsilon/8 : ℝ) : ℂ)‖ = epsilon/8
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hDeltaPos : 0 < ‖delta‖ := by rw [hDeltaNorm]; positivity
  have hDeltaNe : delta ≠ 0 := by
    intro he
    rw [he,norm_zero] at hDeltaPos
    exact (lt_irrefl (0 : ℝ)) hDeltaPos
  have hDeltaSmall : ‖delta‖ < epsilon := by rw [hDeltaNorm]; linarith
  let r := min (rBound/2) ((epsilon/8)/(M+1))
  have hMplus : 0 < M+1 := by linarith
  have hr : 0 < r := lt_min (half_pos hR) (div_pos (by positivity) hMplus)
  have hrBound : r < rBound := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hrC : r*(M+1) ≤ epsilon/8 := (le_div_iff₀ hMplus).mp (min_le_right _ _)
  have hrM : r*M ≤ epsilon/8 := by
    calc
      r*M ≤ r*(M+1) := mul_le_mul_of_nonneg_left (by linarith) hr.le
      _ ≤ epsilon/8 := hrC
  let h0 : ℂ → ℂ := fun z => r • maskedGerm C f z + (1-C.chi z) • delta
  have hConstR : ContDiff ℝ ∞ (fun _ : ℂ => r) := contDiff_const
  have hTermOne : ContDiff ℝ ∞ (fun z : ℂ => r • maskedGerm C f z) :=
    hConstR.smul hg
  have hTermTwo : ContDiff ℝ ∞ (fun z : ℂ => (1-C.chi z) • delta) :=
    (contDiff_const.sub C.smooth).smul contDiff_const
  have hSmooth : ContDiff ℝ ∞ h0 := hTermOne.add hTermTwo
  have hQuarter : ∀ z, ‖h0 z‖ ≤ epsilon/4 := by
    intro z
    have hOne : ‖r • maskedGerm C f z‖ ≤ r*M := by
      calc
        _ = r * ‖maskedGerm C f z‖ := by rw [norm_smul,Real.norm_of_nonneg hr.le]
        _ ≤ r*M := mul_le_mul_of_nonneg_left (hBound z) hr.le
    have hCoeff : 0 ≤ 1-C.chi z := sub_nonneg.mpr (C.range z).2
    have hCoeffOne : 1-C.chi z ≤ 1 := by linarith [(C.range z).1]
    have hTwo : ‖(1-C.chi z) • delta‖ ≤ epsilon/8 := by
      calc
        _ = (1-C.chi z)*(epsilon/8) := by
          rw [norm_smul,Real.norm_of_nonneg hCoeff,hDeltaNorm]
        _ ≤ 1*(epsilon/8) := mul_le_mul_of_nonneg_right hCoeffOne (by positivity)
        _ = epsilon/8 := one_mul _
    calc
      ‖h0 z‖ ≤ ‖r • maskedGerm C f z‖ + ‖(1-C.chi z) • delta‖ := norm_add_le _ _
      _ ≤ r*M+epsilon/8 := add_le_add hOne hTwo
      _ ≤ epsilon/4 := by linarith
  have hFoot : EqOn h0 (fun _ => delta) Kfoot := by
    intro z hz
    change r • (C.chi z • f z) + (1-C.chi z) • delta = delta
    rw [cutoff_foot_zero C hz,zero_smul,smul_zero,sub_zero,one_smul,zero_add]
  have hBoundary : ∀ theta ∈ sphere (0 : ℂ) 1, h0 theta = r • f theta := by
    intro theta ht
    change r • (C.chi theta • f theta) + (1-C.chi theta) • delta = r • f theta
    rw [C.boundary_one ht,one_smul,sub_self,zero_smul,add_zero]
  exact ⟨{
    r := r
    r_pos := hr
    r_lt_bound := hrBound
    delta := delta
    delta_nonzero := hDeltaNe
    delta_small := hDeltaSmall
    h0 := h0
    smooth := hSmooth
    uniform_quarter := hQuarter
    uniform_small := fun z => (hQuarter z).trans_lt (by linarith)
    feet := hFoot
    boundary := hBoundary
    protected_nonzero := by
      intro z hz
      rcases hz with hk | hs
      · rw [hFoot hk]
        exact hDeltaNe
      · rw [hBoundary z hs]
        exact smul_ne_zero (ne_of_gt hr) (hfB z hs) }⟩

end Poincare4D.ActualProtectedBoundaryNormalSeed
#print axioms Poincare4D.ActualProtectedBoundaryNormalSeed.protectedBoundarySeedTarget_holds
