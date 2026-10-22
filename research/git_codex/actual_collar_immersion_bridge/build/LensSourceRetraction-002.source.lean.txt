import ActualCollarBridgeTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
namespace Poincare4D.ActualCollarImmersionBridge
open WholeWhitneyCollar CollarFillingInsertion

def clip (h x : ℝ) : ℝ := max 0 (min h x)

theorem clip_bounds (h x : ℝ) (hh : 0≤h) : clip h x∈Icc 0 h :=
  ⟨le_max_left _ _,max_le hh (min_le_left _ _)⟩

theorem clip_eq (h x : ℝ) (hx : x∈Icc 0 h) : clip h x=x := by
  rw [clip,min_eq_right hx.2,max_eq_right hx.1]

/-- A continuous genuine source retraction; no smoothness is asserted. -/
def lensClamp (z : Plane) : Lens :=
  let x := clip 1 z.1
  ⟨(x,clip (x*(1-x)) z.2),clip_bounds 1 z.1 zero_le_one,
    clip_bounds _ _ (mul_nonneg (clip_bounds 1 z.1 zero_le_one).1
      (sub_nonneg.mpr (clip_bounds 1 z.1 zero_le_one).2))⟩

theorem continuous_lensClamp : Continuous lensClamp := by
  apply Continuous.subtype_mk
  unfold clip
  fun_prop

theorem lensClamp_eq (z : Lens) : lensClamp z.val=z := by
  apply Subtype.ext
  simp only [lensClamp,clip_eq 1 z.val.1 z.property.1,
    clip_eq _ z.val.2 z.property.2]

theorem lens_norm_le (z : Lens) : ‖z.val‖≤1 := by
  have hy : z.val.2≤1 := by nlinarith [z.property.1.1,z.property.1.2,z.property.2.2]
  rw [Prod.norm_def]
  exact max_le (by simpa [Real.norm_eq_abs,abs_of_nonneg z.property.1.1] using z.property.1.2)
    (by simpa [Real.norm_eq_abs,abs_of_nonneg z.property.2.1] using hy)

theorem isCompact_lens : IsCompact lens := by
  apply (isCompact_closedBall (0:Plane) 1).of_isClosed_subset isClosed_lens
  intro z hz
  simpa only [mem_closedBall,dist_zero_right] using lens_norm_le ⟨z,hz⟩

def retractScale (ε r : ℝ) : ℝ := min 1 (ε / max (ε/2) r)

theorem retractScale_nonneg (ε : ℝ) (hε : 0<ε) (r : ℝ) : 0≤retractScale ε r := by
  apply le_min zero_le_one
  exact div_nonneg hε.le ((half_pos hε).le.trans (le_max_left _ _))

theorem retractScale_le_one (ε r : ℝ) : retractScale ε r≤1 := min_le_left _ _

theorem retractScale_eq_one (ε : ℝ) (hε : 0<ε) (r : ℝ) (hr : r≤ε) :
    retractScale ε r=1 := by
  apply min_eq_left
  apply (le_div_iff₀ ((half_pos hε).trans_le (le_max_left _ _))).mpr
  simpa only [one_mul] using max_le (by linarith) hr

theorem retractScale_mul_le (ε : ℝ) (hε : 0<ε) (r : ℝ) (hr : 0≤r) :
    retractScale ε r*r≤ε := by
  by_cases h : r≤ε
  · exact (mul_le_mul_of_nonneg_right (retractScale_le_one ε r) hr).trans (by simpa using h)
  · have hp : 0<r := hε.trans (lt_of_not_ge h)
    have hm : max (ε/2) r=r := max_eq_right (by linarith)
    have hh := mul_le_mul_of_nonneg_right (min_le_right 1 (ε/r)) hr
    simpa only [retractScale,hm,div_mul_cancel₀ _ (ne_of_gt hp)] using hh

def nearRetraction (ε : ℝ) (z : Plane) : Plane :=
  (lensClamp z).val + retractScale ε ‖z-(lensClamp z).val‖ • (z-(lensClamp z).val)

theorem continuous_nearRetraction (ε : ℝ) (hε : 0<ε) : Continuous (nearRetraction ε) := by
  have hp : Continuous (fun z : Plane => (lensClamp z).val) :=
    continuous_subtype_val.comp continuous_lensClamp
  have hr : Continuous (fun z : Plane => ‖z-(lensClamp z).val‖) := (continuous_id.sub hp).norm
  have hs : Continuous (fun z : Plane => retractScale ε ‖z-(lensClamp z).val‖) := by
    unfold retractScale
    exact continuous_const.min (continuous_const.div (continuous_const.max hr)
      (fun z => ne_of_gt ((half_pos hε).trans_le (le_max_left _ _))))
  exact hp.add (hs.smul (continuous_id.sub hp))

theorem nearRetraction_eq (ε : ℝ) (hε : 0<ε) (z : Plane)
    (hz : ‖z-(lensClamp z).val‖≤ε) : nearRetraction ε z=z := by
  rw [nearRetraction,retractScale_eq_one ε hε _ hz,one_smul,add_sub_cancel]

theorem nearRetraction_mem (ε : ℝ) (hε : 0<ε) (z : Plane) :
    nearRetraction ε z∈cthickening ε lens := by
  apply mem_cthickening_of_dist_le _ (lensClamp z).val _ _ (lensClamp z).property
  rw [dist_eq_norm,nearRetraction,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (retractScale_nonneg ε hε _)]
  exact retractScale_mul_le ε hε _ (norm_nonneg _)

def farFold (z : Plane) : Plane := min 1 (max 0 (3-‖z‖)) • z

theorem continuous_farFold : Continuous farFold := by unfold farFold; fun_prop

theorem farFold_eq (z : Plane) (hz : ‖z‖≤2) : farFold z=z := by
  have hh : 1≤max 0 (3-‖z‖) := (show 1≤3-‖z‖ by linarith).trans (le_max_right _ _)
  rw [farFold,min_eq_left hh,one_smul]

theorem farFold_zero (z : Plane) (hz : 3≤‖z‖) : farFold z=0 := by
  rw [farFold,max_eq_left (by linarith),min_eq_right zero_le_one,zero_smul]

end Poincare4D.ActualCollarImmersionBridge
