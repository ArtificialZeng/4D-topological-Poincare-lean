import FiniteSingleGlobal
import Mathlib.Analysis.Convex.GaugeRescale

/-! Actual two-kink half-disk normalization. The cut is Re(z)=2.
In coordinates centred at its kink, each half contains the radius-two disk.
The normalization fixes the entire radius-three-halves disk, hence the full
common generator corridor, rather than only the central loop. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CoreFramedTubeBridge.DoubleKink
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing

/-- The left half, or the right half translated back by four. -/
def halfBody (b : Bool) : Set Plane :=
  closedBall (if b then (-4 : Plane) else 0) 12 ∩
    (if b then {z | (-2 : ℝ) ≤ z.re} else {z | z.re ≤ 2})

theorem convex_halfBody (b : Bool) : Convex ℝ (halfBody b) := by
  cases b
  · exact (convex_closedBall (0 : Plane) 12).inter
      ((convex_Iic (2 : ℝ)).linear_preimage Complex.reLm)
  · exact (convex_closedBall (-4 : Plane) 12).inter
      ((convex_Ici (-2 : ℝ)).linear_preimage Complex.reLm)

theorem isClosed_halfBody (b : Bool) : IsClosed (halfBody b) := by
  cases b
  · exact (isClosed_closedBall).inter (isClosed_le Complex.continuous_re continuous_const)
  · exact (isClosed_closedBall).inter (isClosed_le continuous_const Complex.continuous_re)

theorem closedBall_two_subset (b : Bool) : closedBall (0 : Plane) 2 ⊆ halfBody b := by
  intro z hz
  have hn := mem_closedBall_zero_iff.mp hz
  have hre := Complex.abs_re_le_norm z
  cases b
  · exact ⟨mem_closedBall_zero_iff.mpr (by linarith), (le_abs_self z.re).trans (hre.trans hn)⟩
  · change z ∈ closedBall (-4 : Plane) 12 ∧ (-2 : ℝ) ≤ z.re
    refine ⟨?_,?_⟩
    · rw [mem_closedBall_iff_norm]
      have ht := norm_add_le z (4 : Plane)
      norm_num at ht
      simpa only [sub_neg_eq_add] using (show ‖z + 4‖ ≤ (12 : ℝ) by linarith)
    · have hh := neg_le_abs z.re
      linarith

theorem halfBody_subset_closedBall (b : Bool) : halfBody b ⊆ closedBall (0 : Plane) 16 := by
  intro z hz
  cases b
  · exact mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans (by norm_num))
  · have hn := mem_closedBall_iff_norm.mp hz.1
    change ‖z - (-4 : Plane)‖ ≤ 12 at hn
    simp only [sub_neg_eq_add] at hn
    have ht := norm_sub_le (z + 4) (4 : Plane)
    norm_num at ht
    exact mem_closedBall_zero_iff.mpr (by simpa only [sub_neg_eq_add] using (show ‖z‖ ≤ (16 : ℝ) by linarith))

theorem halfBody_nhds_zero (b : Bool) : halfBody b ∈ 𝓝 (0 : Plane) :=
  Filter.mem_of_superset (closedBall_mem_nhds (0 : Plane) (by norm_num : (0 : ℝ) < 2))
    (closedBall_two_subset b)

def q (b : Bool) : Plane → ℝ := gauge (halfBody b)

theorem continuous_q (b : Bool) : Continuous (q b) :=
  continuous_gauge (convex_halfBody b) (halfBody_nhds_zero b)

theorem q_bounds (b : Bool) (z : Plane) : ‖z‖ / 16 ≤ q b z ∧ q b z ≤ ‖z‖ / 2 := by
  refine ⟨le_gauge_of_subset_closedBall (absorbent_nhds_zero (halfBody_nhds_zero b))
    (by norm_num) (halfBody_subset_closedBall b),?_⟩
  have h := mul_gauge_le_norm (s := halfBody b)
    ((ball_subset_closedBall : ball (0 : Plane) 2 ⊆ closedBall 0 2).trans (closedBall_two_subset b))
    (x := z)
  change 2 * q b z ≤ ‖z‖ at h
  linarith

theorem q_smul (b : Bool) {a : ℝ} (ha : 0 ≤ a) (z : Plane) : q b (a • z) = a * q b z :=
  gauge_smul_of_nonneg ha z

theorem q_le_one_iff (b : Bool) (z : Plane) : q b z ≤ 1 ↔ z ∈ halfBody b := by
  simpa only [q,(isClosed_halfBody b).closure_eq] using
    (gauge_le_one_iff_mem_closure (convex_halfBody b) (halfBody_nhds_zero b) (x := z))

private def m (z : Plane) : ℝ := max (3/2 : ℝ) ‖z‖
private def a (b : Bool) (z : Plane) : ℝ :=
  (3/2 : ℝ) * q b z / (m z - (3/2 : ℝ) * q b z)
private def ai (b : Bool) (z : Plane) : ℝ :=
  (m z - (3/2 : ℝ) * q b z) / ((3/2 : ℝ) * max (1/32 : ℝ) (q b z))

def radialMap (b : Bool) (z : Plane) : Plane :=
  (((3/2 : ℝ) + a b z * (m z - 3/2)) / m z) • z

def radialInverse (b : Bool) (z : Plane) : Plane :=
  (((3/2 : ℝ) + ai b z * (m z - 3/2)) / m z) • z

private theorem m_pos (z : Plane) : 0 < m z :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

private theorem denominator_pos (b : Bool) (z : Plane) : 0 < m z - (3/2 : ℝ) * q b z := by
  have hn : ‖z‖ ≤ m z := le_max_right _ _
  have hq := (q_bounds b z).2
  have hm := m_pos z
  nlinarith

private theorem a_pos (b : Bool) {z : Plane} (hz : (3/2 : ℝ) ≤ ‖z‖) : 0 < a b z := by
  have hq := (q_bounds b z).1
  exact div_pos (mul_pos (by norm_num) (by linarith)) (denominator_pos b z)

private theorem ai_eq_inv (b : Bool) {z : Plane} (hz : (3/2 : ℝ) ≤ ‖z‖) : ai b z = (a b z)⁻¹ := by
  have hq := (q_bounds b z).1
  have hbig : (1/32 : ℝ) ≤ q b z := by linarith
  unfold ai
  rw [max_eq_right hbig]
  exact (inv_div ((3/2 : ℝ) * q b z) (m z - (3/2 : ℝ) * q b z)).symm

private theorem a_smul (b : Bool) {z : Plane} (hz : (3/2 : ℝ) ≤ ‖z‖)
    {c : ℝ} (hc : 0 < c) (hcz : (3/2 : ℝ) ≤ ‖c • z‖) : a b (c • z) = a b z := by
  dsimp only [a,m]
  rw [max_eq_right hcz,max_eq_right hz,norm_smul,
    Real.norm_of_nonneg hc.le,q_smul b hc.le]
  have hn : ‖z‖ - (3/2 : ℝ) * q b z ≠ 0 := by
    have h := denominator_pos b z
    simpa only [m,max_eq_right hz] using h.ne'
  rw [show c * ‖z‖ - (3/2 : ℝ) * (c * q b z) = c * (‖z‖ - (3/2 : ℝ) * q b z) by ring]
  field_simp [hc.ne',hn]

theorem radialMap_fixed (b : Bool) {z : Plane} (hz : ‖z‖ ≤ 3/2) : radialMap b z = z := by
  norm_num [radialMap,m,max_eq_left hz]

theorem radialInverse_fixed (b : Bool) {z : Plane} (hz : ‖z‖ ≤ 3/2) : radialInverse b z = z := by
  norm_num [radialInverse,m,max_eq_left hz]

private theorem map_outer (b : Bool) {z : Plane} (hz : (3/2 : ℝ) ≤ ‖z‖) :
    radialMap b z = (((3/2 : ℝ) + a b z * (‖z‖ - 3/2)) / ‖z‖) • z := by
  simp only [radialMap,m,max_eq_right hz]

private theorem inverse_outer (b : Bool) {z : Plane} (hz : (3/2 : ℝ) ≤ ‖z‖) :
    radialInverse b z = (((3/2 : ℝ) + (a b z)⁻¹ * (‖z‖ - 3/2)) / ‖z‖) • z := by
  simp only [radialInverse,m,max_eq_right hz,ai_eq_inv b hz]

private theorem norm_map (b : Bool) {z : Plane} (hz : (3/2 : ℝ) ≤ ‖z‖) :
    ‖radialMap b z‖ = 3/2 + a b z * (‖z‖ - 3/2) := by
  have hn : 0 < ‖z‖ := by linarith
  have hp : 0 < (3/2 : ℝ) + a b z * (‖z‖ - 3/2) := by
    have ha := a_pos b hz
    positivity
  rw [map_outer b hz,norm_smul,Real.norm_of_nonneg (div_pos hp hn).le]
  exact div_mul_cancel₀ _ hn.ne'

private theorem norm_inverse (b : Bool) {z : Plane} (hz : (3/2 : ℝ) ≤ ‖z‖) :
    ‖radialInverse b z‖ = 3/2 + (a b z)⁻¹ * (‖z‖ - 3/2) := by
  have hn : 0 < ‖z‖ := by linarith
  have hp : 0 < (3/2 : ℝ) + (a b z)⁻¹ * (‖z‖ - 3/2) := by
    have ha := inv_pos.mpr (a_pos b hz)
    positivity
  rw [inverse_outer b hz,norm_smul,Real.norm_of_nonneg (div_pos hp hn).le]
  exact div_mul_cancel₀ _ hn.ne'

theorem inverse_map (b : Bool) (z : Plane) : radialInverse b (radialMap b z) = z := by
  by_cases hz : ‖z‖ ≤ 3/2
  · rw [radialMap_fixed b hz,radialInverse_fixed b hz]
  · have hz' : (3/2 : ℝ) ≤ ‖z‖ := (lt_of_not_ge hz).le
    have ha := a_pos b hz'
    have hn : 0 < ‖z‖ := by linarith
    have hp : 0 < (3/2 : ℝ) + a b z * (‖z‖ - 3/2) := by positivity
    have hm := norm_map b hz'
    have hlarge : (3/2 : ℝ) ≤ ‖radialMap b z‖ := by
      rw [hm]
      exact le_add_of_nonneg_right (mul_nonneg ha.le (sub_nonneg.mpr hz'))
    have hinv : a b (radialMap b z) = a b z := by
      rw [map_outer b hz']
      exact a_smul b hz' (div_pos hp hn) (by rw [← map_outer b hz']; exact hlarge)
    rw [inverse_outer b hlarge,hinv,hm,map_outer b hz',smul_smul]
    have hs : ((3/2 + (a b z)⁻¹ * ((3/2 + a b z * (‖z‖ - 3/2)) - 3/2)) /
        (3/2 + a b z * (‖z‖ - 3/2))) *
      ((3/2 + a b z * (‖z‖ - 3/2)) / ‖z‖) = (1 : ℝ) := by
      have hnum : (3/2 : ℝ) + (a b z)⁻¹ * ((3/2 + a b z * (‖z‖ - 3/2)) - 3/2) = ‖z‖ := by
        field_simp [ha.ne']
        ring
      rw [hnum]
      calc
        _ = (‖z‖ / ‖z‖) * ((3/2 + a b z * (‖z‖ - 3/2)) /
            (3/2 + a b z * (‖z‖ - 3/2))) := by ring
        _ = 1 := by rw [div_self hn.ne',div_self hp.ne']; norm_num
    rw [hs,one_smul]

theorem map_inverse (b : Bool) (z : Plane) : radialMap b (radialInverse b z) = z := by
  by_cases hz : ‖z‖ ≤ 3/2
  · rw [radialInverse_fixed b hz,radialMap_fixed b hz]
  · have hz' : (3/2 : ℝ) ≤ ‖z‖ := (lt_of_not_ge hz).le
    have ha := a_pos b hz'
    have hn : 0 < ‖z‖ := by linarith
    have hp : 0 < (3/2 : ℝ) + (a b z)⁻¹ * (‖z‖ - 3/2) := by positivity
    have hm := norm_inverse b hz'
    have hlarge : (3/2 : ℝ) ≤ ‖radialInverse b z‖ := by
      rw [hm]
      exact le_add_of_nonneg_right (mul_nonneg (inv_pos.mpr ha).le (sub_nonneg.mpr hz'))
    have hinv : a b (radialInverse b z) = a b z := by
      rw [inverse_outer b hz']
      exact a_smul b hz' (div_pos hp hn) (by rw [← inverse_outer b hz']; exact hlarge)
    rw [map_outer b hlarge,hinv,hm,inverse_outer b hz',smul_smul]
    have hs : ((3/2 + a b z * ((3/2 + (a b z)⁻¹ * (‖z‖ - 3/2)) - 3/2)) /
        (3/2 + (a b z)⁻¹ * (‖z‖ - 3/2))) *
      ((3/2 + (a b z)⁻¹ * (‖z‖ - 3/2)) / ‖z‖) = (1 : ℝ) := by
      have hnum : (3/2 : ℝ) + a b z * ((3/2 + (a b z)⁻¹ * (‖z‖ - 3/2)) - 3/2) = ‖z‖ := by
        field_simp [ha.ne']
        ring
      rw [hnum]
      calc
        _ = (‖z‖ / ‖z‖) * ((3/2 + (a b z)⁻¹ * (‖z‖ - 3/2)) /
            (3/2 + (a b z)⁻¹ * (‖z‖ - 3/2))) := by ring
        _ = 1 := by rw [div_self hn.ne',div_self hp.ne']; norm_num
    rw [hs,one_smul]

private theorem continuous_a (b : Bool) : Continuous (a b) :=
  (continuous_const.mul (continuous_q b)).div
    ((continuous_const.max continuous_norm).sub (continuous_const.mul (continuous_q b)))
    (fun z => (denominator_pos b z).ne')

private theorem continuous_ai (b : Bool) : Continuous (ai b) :=
  ((continuous_const.max continuous_norm).sub (continuous_const.mul (continuous_q b))).div
    (continuous_const.mul (continuous_const.max (continuous_q b)))
    (fun z => ne_of_gt (mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num)
      (le_max_left (1/32 : ℝ) (q b z)))))

theorem continuous_radialMap (b : Bool) : Continuous (radialMap b) :=
  (continuous_const.add ((continuous_a b).mul
    ((continuous_const.max continuous_norm).sub continuous_const))).div
    (continuous_const.max continuous_norm) (fun z => (m_pos z).ne') |>.smul continuous_id

theorem continuous_radialInverse (b : Bool) : Continuous (radialInverse b) :=
  (continuous_const.add ((continuous_ai b).mul
    ((continuous_const.max continuous_norm).sub continuous_const))).div
    (continuous_const.max continuous_norm) (fun z => (m_pos z).ne') |>.smul continuous_id

def radialHomeomorph (b : Bool) : Plane ≃ₜ Plane where
  toFun := radialMap b
  invFun := radialInverse b
  left_inv := inverse_map b
  right_inv := map_inverse b
  continuous_toFun := continuous_radialMap b
  continuous_invFun := continuous_radialInverse b

theorem radialHomeomorph_fixed (b : Bool) {z : Plane} (hz : ‖z‖ ≤ 3/2) :
    radialHomeomorph b z = z := radialMap_fixed b hz

theorem radialHomeomorph_mem_ball (b : Bool) (z : Plane) :
    ‖radialHomeomorph b z‖ ≤ 3 ↔ z ∈ halfBody b := by
  change ‖radialMap b z‖ ≤ 3 ↔ _
  by_cases hz : ‖z‖ ≤ 3/2
  · rw [radialMap_fixed b hz]
    exact iff_of_true (by linarith) (closedBall_two_subset b (mem_closedBall_zero_iff.mpr (by linarith)))
  · have hz' : (3/2 : ℝ) ≤ ‖z‖ := (lt_of_not_ge hz).le
    rw [norm_map b hz',← q_le_one_iff b z]
    have hd := denominator_pos b z
    rw [show m z = ‖z‖ from max_eq_right hz'] at hd
    have hn : 0 < ‖z‖ := by linarith
    rw [a,show m z = ‖z‖ from max_eq_right hz']
    constructor
    · intro h
      have hmul := (div_le_iff₀ hd).mp (show
          (3/2 : ℝ) * q b z * (‖z‖ - 3/2) / (‖z‖ - 3/2 * q b z) ≤ 3/2 by
        have he : (3/2 : ℝ) * q b z / (‖z‖ - 3/2 * q b z) * (‖z‖ - 3/2) =
            (3/2 : ℝ) * q b z * (‖z‖ - 3/2) / (‖z‖ - 3/2 * q b z) := by ring
        rw [← he]; linarith)
      nlinarith
    · intro h
      have hmul : (3/2 : ℝ) * q b z * (‖z‖ - 3/2) ≤
          (3/2 : ℝ) * (‖z‖ - 3/2 * q b z) := by nlinarith
      have hh := (div_le_iff₀ hd).mpr hmul
      have he : (3/2 : ℝ) * q b z / (‖z‖ - 3/2 * q b z) * (‖z‖ - 3/2) =
            (3/2 : ℝ) * q b z * (‖z‖ - 3/2) / (‖z‖ - 3/2 * q b z) := by ring
      rw [← he] at hh
      linarith


/-- No point outside the protected disk can move into it. -/
theorem radialHomeomorph_norm_le_cutoff_iff (b : Bool) (z : Plane) :
    ‖radialHomeomorph b z‖ ≤ 3/2 ↔ ‖z‖ ≤ 3/2 := by
  by_cases hz : ‖z‖ ≤ 3/2
  · rw [radialHomeomorph_fixed b hz]
  · have hz' : (3/2 : ℝ) < ‖z‖ := lt_of_not_ge hz
    have hh : (3/2 : ℝ) < ‖radialHomeomorph b z‖ := by
      change 3/2 < ‖radialMap b z‖
      rw [norm_map b hz'.le]
      exact lt_add_of_pos_right _ (mul_pos (a_pos b hz'.le) (sub_pos.mpr hz'))
    exact iff_of_false (not_le.mpr hh) hz

theorem radial_mem_hole_iff (b s : Bool) (z : Plane) :
    radialHomeomorph b z ∈ ball (GlobalSelfPlumbing.center s) portRadius ↔
      z ∈ ball (GlobalSelfPlumbing.center s) portRadius := by
  have hsmall : ∀ z ∈ ball (GlobalSelfPlumbing.center s) portRadius, ‖z‖ ≤ (3/2 : ℝ) := by
    intro z hz
    have ht := dist_triangle z (GlobalSelfPlumbing.center s) 0
    rw [dist_zero_right,dist_zero_right,GlobalSelfPlumbing.norm_center] at ht
    have hd := mem_ball.mp hz
    norm_num [portRadius] at hd
    linarith
  by_cases hz : ‖z‖ ≤ 3/2
  · rw [radialHomeomorph_fixed b hz]
  · exact iff_of_false
      (fun h => hz ((radialHomeomorph_norm_le_cutoff_iff b z).mp (hsmall _ h)))
      (fun h => hz (hsmall _ h))

def halfBase (b : Bool) : Set Plane := halfBody b \
  (ball (GlobalSelfPlumbing.center false) portRadius ∪ ball (GlobalSelfPlumbing.center true) portRadius)

theorem halfBase_iff (b : Bool) (z : Plane) : z ∈ halfBase b ↔
    z ∈ halfBody b ∧ ∀ s : Bool, z ∉ ball (GlobalSelfPlumbing.center s) portRadius := by
  simp only [halfBase,mem_sdiff,mem_union,not_or]
  constructor
  · rintro ⟨hz,hp,hm⟩
    refine ⟨hz,?_⟩
    intro s
    cases s
    · exact hp
    · exact hm
  · rintro ⟨hz,hh⟩
    exact ⟨hz,hh false,hh true⟩

theorem radial_mem_base_iff (b : Bool) (z : Plane) :
    radialHomeomorph b z ∈ GlobalSelfPlumbing.outsideBase ↔ z ∈ halfBase b := by
  rw [SingleKink.global_base_iff,halfBase_iff,radialHomeomorph_mem_ball]
  simp_rw [radial_mem_hole_iff]

def baseHomeomorph (b : Bool) : halfBase b ≃ₜ GlobalSelfPlumbing.outsideBase where
  toFun z := ⟨radialHomeomorph b z,(radial_mem_base_iff b z).mpr z.property⟩
  invFun z := ⟨(radialHomeomorph b).symm z,(radial_mem_base_iff b _).mp
    (by rw [Homeomorph.apply_symm_apply]; exact z.property)⟩
  left_inv z := Subtype.ext ((radialHomeomorph b).symm_apply_apply z)
  right_inv z := Subtype.ext ((radialHomeomorph b).apply_symm_apply z)
  continuous_toFun := ((radialHomeomorph b).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((radialHomeomorph b).symm.continuous.comp continuous_subtype_val).subtype_mk _

abbrev HalfOutside (b : Bool) := halfBase b × closedBall (0 : Plane) normalRadius

def outsideHomeomorph (b : Bool) : HalfOutside b ≃ₜ GlobalSelfPlumbing.Outside :=
  (baseHomeomorph b).prodCongr (Homeomorph.refl _)

def kinkIndex (b : Bool) : Fin 2 := if b then 1 else 0

def shift (b : Bool) : Plane := if b then 4 else 0

theorem center_translation (b s : Bool) :
    FiniteKinkPorts.center (kinkIndex b,s) = shift b + GlobalSelfPlumbing.center s := by
  cases b <;> cases s <;>
    norm_num [FiniteKinkPorts.center,FiniteKinkPorts.centerReal,kinkIndex,shift,GlobalSelfPlumbing.center]

theorem translated_mem_base (b : Bool) {z : Plane} (hz : z ∈ halfBase b) :
    z + shift b ∈ FiniteKinkPorts.outsideBase 2 := by
  obtain ⟨hbody,hh⟩ := (halfBase_iff b z).mp hz
  refine ⟨?_,?_⟩
  · rw [mem_closedBall_zero_iff]
    cases b
    · have hn := mem_closedBall_zero_iff.mp hbody.1
      norm_num [shift,FiniteKinkPorts.outerRadius] at hn ⊢
      exact hn
    · have hn := mem_closedBall_iff_norm.mp hbody.1
      norm_num [shift,FiniteKinkPorts.outerRadius,sub_neg_eq_add] at hn ⊢
      exact hn
  · intro h
    obtain ⟨⟨k,s⟩,hk⟩ := mem_iUnion.mp h
    by_cases he : k = kinkIndex b
    · subst k
      rw [center_translation] at hk
      apply hh s
      rw [mem_ball,dist_eq_norm,show z + shift b - (shift b + GlobalSelfPlumbing.center s) =
        z - GlobalSelfPlumbing.center s by ring] at hk
      exact mem_ball.mpr (by simpa only [dist_eq_norm] using hk)
    · have hd := mem_ball.mp hk
      rw [dist_eq_norm] at hd
      have hu := (le_abs_self ((z + shift b) - FiniteKinkPorts.center (k,s)).re).trans
        (Complex.abs_re_le_norm _)
      have hl := (neg_le_abs ((z + shift b) - FiniteKinkPorts.center (k,s)).re).trans
        (Complex.abs_re_le_norm _)
      have hcut : (if b then (-2 : ℝ) ≤ z.re else z.re ≤ 2) := by
        cases b <;> exact hbody.2
      cases b <;> fin_cases k <;> cases s
      all_goals first
        | exact (he rfl).elim
        | (simp only [Bool.false_eq_true,↓reduceIte] at hcut
           norm_num [shift,FiniteKinkPorts.center,FiniteKinkPorts.centerReal,
             Complex.sub_re,Complex.add_re,portRadius] at hu hl hd
           linarith)

def translatedBase (b : Bool) : halfBase b → FiniteKinkPorts.Base 2 :=
  fun z => ⟨(z : Plane) + shift b,translated_mem_base b z.property⟩

def translatedOutside (b : Bool) : HalfOutside b → FiniteKinkPorts.Outside 2 :=
  fun p => (translatedBase b p.1,p.2)

theorem continuous_translatedOutside (b : Bool) : Continuous (translatedOutside b) := by
  exact (((continuous_subtype_val.comp continuous_fst).add continuous_const).subtype_mk _).prodMk
    continuous_snd

end Poincare4D.CoreFramedTubeBridge.DoubleKink
