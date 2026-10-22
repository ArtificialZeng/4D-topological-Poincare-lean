import CollarInsertionTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
namespace Poincare4D.CollarFillingInsertion
open WhiskeredWhitney ActualWhitneyCircle

theorem disk_norm_le (z : ClosedDisk) : ‖z.val‖≤1 := by
  simpa only [mem_closedBall,dist_zero_right] using z.property

/-- Compactness makes the given complete-boundary neighborhood contain a
uniform closed annulus. No extension property of the target is used. -/
theorem exists_disk_annulus (U : Set ClosedDisk) (hU : IsOpen U)
    (hboundary : ∀ z : ClosedDisk, ‖z.val‖=1 → z∈U) :
    ∃ a : ℝ, 0<a ∧ a<1 ∧ ∀ z : ClosedDisk, a≤‖z.val‖ → z∈U := by
  letI : CompactSpace ClosedDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:ℂ) 1)
  by_cases hn : Uᶜ.Nonempty
  · obtain ⟨z,hz,hm⟩ := hU.isClosed_compl.isCompact.exists_isMaxOn hn
      continuous_subtype_val.norm.continuousOn
    have hzlt : ‖z.val‖<1 := lt_of_le_of_ne (disk_norm_le z)
      (fun he => hz (hboundary z he))
    refine ⟨(‖z.val‖+1)/2,by positivity,by linarith,?_⟩
    intro w hw
    by_contra hwU
    have hh := hm hwU
    change ‖w.val‖≤‖z.val‖ at hh
    linarith
  · refine ⟨1/2,by norm_num,by norm_num,?_⟩
    intro z _
    by_contra hz
    exact hn ⟨z,hz⟩

def innerRadial (a : ℝ) (ha : 0<a) (z : ClosedDisk) : ClosedDisk :=
  ⟨(max a ‖z.val‖)⁻¹ • z.val,by
    have hp : 0<max a ‖z.val‖ := ha.trans_le (le_max_left _ _)
    simp only [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp)]
    have hh := (div_le_one hp).mpr (le_max_right a ‖z.val‖)
    simpa only [div_eq_mul_inv,mul_comm] using hh⟩

theorem continuous_innerRadial (a : ℝ) (ha : 0<a) : Continuous (innerRadial a ha) := by
  apply Continuous.subtype_mk
  have hd : Continuous (fun z : ClosedDisk => max a ‖z.val‖) :=
    continuous_const.max continuous_subtype_val.norm
  exact (hd.inv₀ (fun z => ne_of_gt (ha.trans_le (le_max_left _ _)))).smul
    continuous_subtype_val

def radialScale (a r : ℝ) : ℝ := min 1 (max r (1+a-r))

theorem radialScale_nonneg (a : ℝ) (z : ClosedDisk) : 0≤radialScale a ‖z.val‖ :=
  le_min zero_le_one ((norm_nonneg _).trans (le_max_left _ _))

theorem radialScale_le_one (a r : ℝ) : radialScale a r≤1 := min_le_left _ _

def outerRadial (a : ℝ) (ha : 0<a) (z : ClosedDisk) : ClosedDisk :=
  ⟨radialScale a ‖z.val‖ • (innerRadial a ha z).val,by
    simp only [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (radialScale_nonneg a z)]
    exact (mul_le_mul_of_nonneg_left (disk_norm_le _) (radialScale_nonneg a z)).trans
      (by simpa using radialScale_le_one a ‖z.val‖)⟩

theorem continuous_outerRadial (a : ℝ) (ha : 0<a) : Continuous (outerRadial a ha) := by
  apply Continuous.subtype_mk
  have hs : Continuous (fun z : ClosedDisk => radialScale a ‖z.val‖) := by
    unfold radialScale
    exact continuous_const.min (continuous_subtype_val.norm.max
      (continuous_const.sub continuous_subtype_val.norm))
  exact hs.smul (continuous_subtype_val.comp (continuous_innerRadial a ha))

theorem innerRadial_norm (a : ℝ) (ha : 0<a) (z : ClosedDisk) (hz : a≤‖z.val‖) :
    ‖(innerRadial a ha z).val‖=1 := by
  have hp : 0<‖z.val‖ := ha.trans_le hz
  simp [innerRadial,max_eq_right hz,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ (ne_of_gt hp)]

theorem outerRadial_at_seam (a : ℝ) (ha : 0<a) (ha1 : a<1)
    (z : ClosedDisk) (hz : ‖z.val‖=a) : outerRadial a ha z=innerRadial a ha z := by
  apply Subtype.ext
  change radialScale a ‖z.val‖ • (innerRadial a ha z).val=(innerRadial a ha z).val
  have hs : radialScale a ‖z.val‖=1 := by
    simp [radialScale,hz,max_eq_right ha1.le]
  rw [hs,one_smul]

theorem outerRadial_annulus (a : ℝ) (ha : 0<a) (ha1 : a<1)
    (z : ClosedDisk) (hz : a≤‖z.val‖) :
    (1+a)/2≤‖(outerRadial a ha z).val‖ := by
  change (1+a)/2≤‖radialScale a ‖z.val‖ • (innerRadial a ha z).val‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (radialScale_nonneg a z),
    innerRadial_norm a ha z hz,mul_one]
  apply le_min (by linarith)
  by_cases hh : (1+a)/2≤‖z.val‖
  · exact hh.trans (le_max_left _ _)
  · exact (show (1+a)/2≤1+a-‖z.val‖ by linarith).trans (le_max_right _ _)

theorem outerRadial_eq_self (a : ℝ) (ha : 0<a) (ha1 : a<1)
    (z : ClosedDisk) (hz : (1+a)/2≤‖z.val‖) : outerRadial a ha z=z := by
  have har : a≤‖z.val‖ := by linarith
  have hp : 0<‖z.val‖ := ha.trans_le har
  have hs : radialScale a ‖z.val‖=‖z.val‖ := by
    rw [radialScale,max_eq_left (by linarith),min_eq_right (disk_norm_le z)]
  apply Subtype.ext
  change radialScale a ‖z.val‖ • ((max a ‖z.val‖)⁻¹ • z.val)=z.val
  rw [hs,max_eq_right har,smul_smul,mul_inv_cancel₀ (ne_of_gt hp),one_smul]

end Poincare4D.CollarFillingInsertion
