import CompressionProfilesTarget
import DifferentialGeometry.Topology.Manifold.ChartDisk.Construction

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRoundedCompressionProfiles
open Set Metric Filter Topology
open scoped ContDiff

@[fun_prop] theorem phaseClock_smooth (δ b:ℝ) : ContDiff ℝ ∞ (phaseClock δ b) := by
  unfold phaseClock
  have hs:ContDiff ℝ ∞ Real.smoothTransition:=Real.smoothTransition.contDiff
  fun_prop

theorem phaseClock_low (δ:ℝ) {b h:ℝ} (hb:0<b) (hh:h≤-b) : phaseClock δ b h=δ := by
  unfold phaseClock
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]
  ring

theorem phaseClock_high (δ:ℝ) {b h:ℝ} (hb:0<b) (hh:b≤h) :
    phaseClock δ b h=2*Real.pi-δ := by
  unfold phaseClock
  rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity:0<2*b)];linarith)]
  ring

theorem phaseClock_deriv_pos {δ b h:ℝ} (hδ:δ<Real.pi) (hb:0<b) (hh:|h|<b) :
    0<deriv (phaseClock δ b) h := by
  have ha:0<(h+b)/(2*b) := div_pos (by linarith [(abs_lt.mp hh).1]) (by positivity)
  have haz:(h+b)/(2*b)<1 := by rw [div_lt_one (by positivity:0<2*b)];linarith [(abs_lt.mp hh).2]
  have ht:HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((h+b)/(2*b))) ((h+b)/(2*b)) :=
    (Real.smoothTransition.contDiffAt (n:=(⊤:ℕ∞))).differentiableAt (by simp) |>.hasDerivAt
  have hi:HasDerivAt (fun x:ℝ=>(x+b)/(2*b)) (1/(2*b)) h :=
    ((hasDerivAt_id h).add_const b).div_const (2*b)
  have hd:=((ht.comp h hi).const_mul (2*Real.pi-2*δ)).const_add δ
  change HasDerivAt (phaseClock δ b) _ h at hd
  rw [hd.deriv]
  exact mul_pos (by linarith) (mul_pos
    (DifferentialGeometry.Topology.smoothTransition_deriv_pos ha haz) (by positivity))

@[fun_prop] theorem middleCutoff_smooth (a b:ℝ) : ContDiff ℝ ∞ (middleCutoff a b) := by
  unfold middleCutoff
  have hs:ContDiff ℝ ∞ Real.smoothTransition:=Real.smoothTransition.contDiff
  fun_prop

theorem middleCutoff_bounds (a b h:ℝ) : 0≤middleCutoff a b h ∧ middleCutoff a b h≤1 := by
  have h0:=Real.smoothTransition.nonneg ((h+b)/(b-a))
  have h1:=Real.smoothTransition.le_one ((h+b)/(b-a))
  have k0:=Real.smoothTransition.nonneg ((h-a)/(b-a))
  have k1:=Real.smoothTransition.le_one ((h-a)/(b-a))
  unfold middleCutoff
  constructor <;> nlinarith

theorem middleCutoff_one {a b h:ℝ} (hab:a<b) (hh:|h|≤a) : middleCutoff a b h=1 := by
  rw [abs_le] at hh
  unfold middleCutoff
  rw [Real.smoothTransition.one_of_one_le,Real.smoothTransition.zero_of_nonpos]
  · ring
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · rw [le_div_iff₀ (by linarith:0<b-a)]
    linarith

theorem middleCutoff_zero {a b h:ℝ} (hab:a<b) (hh:b≤|h|) : middleCutoff a b h=0 := by
  rcases le_abs.mp hh with hh|hh
  · have ht:Real.smoothTransition ((h-a)/(b-a))=1 :=
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith:0<b-a)];linarith)
    simp [middleCutoff,ht]
  · unfold middleCutoff
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),zero_mul]

theorem capScale_pos : 0<capScale := by unfold capScale;positivity

theorem radius_pos {b h:ℝ} (hb:b<1/2) (hh:|h|≤b) : 0<Real.sqrt (1-h^2) := by
  apply Real.sqrt_pos.mpr
  have ha:=abs_nonneg h
  have hs:=sq_abs h
  nlinarith

theorem radialProfile_inner {a b h:ℝ} (hab:a<b) (hh:|h|≤a) :
    radialProfile a b h=(Real.sqrt (1-h^2))⁻¹ := by
  simp [radialProfile,middleCutoff_one hab hh]

theorem radialProfile_outer {a b h:ℝ} (hab:a<b) (hh:b≤|h|) :
    radialProfile a b h=capScale := by
  simp [radialProfile,middleCutoff_zero hab hh]

theorem radialProfile_pos {a b:ℝ} (hab:a<b) (hb:b<1/2) (h:ℝ) : 0<radialProfile a b h := by
  by_cases hh:b≤|h|
  · rw [radialProfile_outer hab hh];exact capScale_pos
  · have hr:=inv_pos.mpr (radius_pos hb (le_of_not_ge hh))
    obtain ⟨h0,h1⟩:=middleCutoff_bounds a b h
    rcases lt_or_eq_of_le h1 with hl|he
    · unfold radialProfile
      exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) capScale_pos) (mul_nonneg h0 hr.le)
    · simp only [radialProfile,he,sub_self,zero_mul,one_mul,zero_add]
      exact hr

theorem radialProfile_smooth {a b:ℝ} (hab:a<b) (hb:b<1/2) :
    ContDiff ℝ ∞ (radialProfile a b) := by
  rw [contDiff_iff_contDiffAt]
  intro h
  by_cases hh:|h|<3/4
  · have hp:0<1-h^2 := by have hs:=sq_abs h;have ha:=abs_nonneg h;nlinarith
    have hs:ContDiffAt ℝ ∞ (fun x:ℝ=>(Real.sqrt (1-x^2))⁻¹) h :=
      ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne'
    exact (contDiffAt_const.sub (middleCutoff_smooth a b).contDiffAt).mul contDiffAt_const |>.add
      ((middleCutoff_smooth a b).contDiffAt.mul hs)
  · have hh':b< |h| := by linarith [le_of_not_gt hh]
    have hO:IsOpen {x:ℝ | b< |x|} := isOpen_lt continuous_const continuous_abs
    have heq:radialProfile a b =ᶠ[𝓝 h] fun _=>capScale := by
      filter_upwards [hO.mem_nhds hh'] with x hx
      exact radialProfile_outer hab hx.le
    exact contDiffAt_const.congr_of_eventuallyEq heq
end Poincare4D.ActualRoundedCompressionProfiles
