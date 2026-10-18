import MarkedFingerModel
import ConnectedFingerStart
import ActualConnectedFinger

/-! Explicit bounds for the one-sided marked finger after the same smooth
initial straightening. The changed part stays strictly inside radius 7/4.
These are actual inequalities derived from the cutoff, not domain hypotheses. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.MarkedFingerBounds
open Set Metric Topology KinkyPlumbing
open scoped ContDiff Manifold
open MarkedFinger (a maximum Time weight)

def displacement (c : ℝ) (z : Plane) : ℝ := c*weight z/(z.im^2+a)
def baseReal (c : ℝ) (z : Plane) : ℝ := z.re-displacement c z

def normalized (c : ℝ) (z : Plane) : Ambient :=
  (ConnectedFingerStart.neighborhood RelativeConnectedFinger.a_pos).symm (MarkedFinger.map c z)

theorem normalized_formula (c : ℝ) (z : Plane) : normalized c z =
    ((⟨baseReal c z,z.im⟩ : Plane),
      (⟨z.re^2-(baseReal c z)^2,
        z.re*(z.re^2-1)-baseReal c z*((baseReal c z)^2-1)⟩ : Plane)) := by
  have hn : z.im^2+a ≠ 0 := ne_of_gt
    (ConnectedFingerStart.denominator_pos RelativeConnectedFinger.a_pos z.im)
  have hb : (z.re*(z.im^2+a)-c*weight z)/(z.im^2+a) = baseReal c z := by
    dsimp [baseReal,displacement]
    field_simp
  apply Prod.ext <;> apply Complex.ext <;>
    simp [normalized,ConnectedFingerStart.neighborhood,ConnectedFingerStart.backward,
      MarkedFinger.map,-Complex.ofReal_pow,hb]

theorem displacement_bounds (c : Time) (z : Plane) :
    0 ≤ displacement c z ∧ displacement c z ≤ 21/8 := by
  have hd : 0 < z.im^2+a := ConnectedFingerStart.denominator_pos RelativeConnectedFinger.a_pos z.im
  have hc0 := c.2.1
  have hc1 := c.2.2
  have hw0 := MarkedFinger.weight_nonneg z
  have hw1 := MarkedFinger.weight_le_one z
  constructor
  · exact div_nonneg (mul_nonneg hc0 hw0) hd.le
  · apply (div_le_iff₀ hd).mpr
    dsimp [maximum] at hc1
    nlinarith [sq_nonneg z.im]

theorem active_source_bounds {z : Plane} (hz : weight z ≠ 0) :
    15/16 < z.re ∧ z.re < 17/16 ∧ |z.im|<1/32 := by
  have hx : MarkedFinger.positiveBump z.re ≠ 0 := by
    intro h
    apply hz
    simp [weight,h]
  have hy : RelativeConnectedFinger.cutoffY z.im ≠ 0 := by
    intro h
    apply hz
    simp [weight,h]
  have hx' : z.re ∈ ball (1 : ℝ) (1/16) := by
    change z.re ∈ ball (1 : ℝ) MarkedFinger.positiveBump.rOut
    rw [← MarkedFinger.positiveBump.support_eq]
    exact hx
  have hy' : z.im ∈ ball (0 : ℝ) (1/32) := by
    change z.im ∈ ball (0 : ℝ) RelativeConnectedFinger.cutoffY.rOut
    rw [← RelativeConnectedFinger.cutoffY.support_eq]
    exact hy
  rw [mem_ball,Real.dist_eq] at hx' hy'
  have hxx := abs_lt.mp hx'
  exact ⟨by linarith,by linarith,by simpa using hy'⟩

theorem active_baseReal_bounds (c : Time) {z : Plane} (hz : weight z ≠ 0) :
    -27/16 < baseReal c z ∧ baseReal c z < 17/16 := by
  have hx := active_source_bounds hz
  have hδ := displacement_bounds c z
  dsimp [baseReal]
  constructor <;> linarith

/-- The entire changed image base stays below the fixed collar of the source. -/
theorem active_base_norm (c : Time) {z : Plane} (hz : weight z ≠ 0) :
    ‖(normalized c z).1‖ < 7/4 := by
  rw [normalized_formula,Complex.norm_eq_sqrt_sq_add_sq]
  have hx := active_baseReal_bounds c hz
  have hy := (active_source_bounds hz).2.2
  have hxsq : (baseReal c z)^2 < (27/16 : ℝ)^2 := by
    apply sq_lt_sq.mpr
    rw [abs_of_pos (by norm_num : (0 : ℝ)<27/16)]
    exact abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hysq : z.im^2 < (1/32 : ℝ)^2 := sq_lt_sq.mpr (by simpa using hy)
  apply (Real.sqrt_lt' (by norm_num : (0 : ℝ)<7/4)).mpr
  nlinarith

theorem normalized_fixed (c : ℝ) {z : Plane} (hz : weight z = 0) : normalized c z = (z,0) := by
  rw [normalized_formula]
  have he : baseReal c z = z.re := by simp [baseReal,displacement,hz]
  apply Prod.ext <;> apply Complex.ext <;> simp [he]

theorem normalized_initial (z : Plane) : normalized 0 z = (z,0) := by
  rw [normalized,MarkedFinger.map_initial,ConnectedFingerStart.straightening_initial]

/-- A coarse but sufficient whole-normal bound, uniform over every time. -/
theorem active_normal_norm (c : Time) {z : Plane} (hz : weight z ≠ 0) :
    ‖(normalized c z).2‖ < 32 := by
  rw [normalized_formula]
  have hx := active_source_bounds hz
  have hX := active_baseReal_bounds c hz
  have habsx : |z.re|<2 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have habsX : |baseReal c z|<2 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hsqx : z.re^2 < 4 := by
    have h : z.re^2 < (2 : ℝ)^2 := sq_lt_sq.mpr (by simpa using habsx)
    norm_num at h
    exact h
  have hsqX : (baseReal c z)^2 < 4 := by
    have h : (baseReal c z)^2 < (2 : ℝ)^2 := sq_lt_sq.mpr (by simpa using habsX)
    norm_num at h
    exact h
  have h1 : |z.re^2-(baseReal c z)^2| ≤ 8 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg z.re,sq_nonneg (baseReal c z)]
  have h2 : |z.re*(z.re^2-1)| ≤ 10 := by
    have hh : |z.re^2-1|≤5 := abs_le.mpr ⟨by nlinarith [sq_nonneg z.re],by linarith⟩
    rw [abs_mul]
    nlinarith [abs_nonneg z.re,abs_nonneg (z.re^2-1)]
  have h3 : |baseReal c z*((baseReal c z)^2-1)| ≤ 10 := by
    have hh : |(baseReal c z)^2-1|≤5 := abs_le.mpr ⟨by nlinarith [sq_nonneg (baseReal c z)],by linarith⟩
    rw [abs_mul]
    nlinarith [abs_nonneg (baseReal c z),abs_nonneg ((baseReal c z)^2-1)]
  have h := Complex.norm_le_abs_re_add_abs_im
    (⟨z.re^2-(baseReal c z)^2,z.re*(z.re^2-1)-baseReal c z*((baseReal c z)^2-1)⟩ : Plane)
  have hs := abs_sub (z.re*(z.re^2-1)) (baseReal c z*((baseReal c z)^2-1))
  change ‖(⟨z.re^2-(baseReal c z)^2,z.re*(z.re^2-1)-baseReal c z*((baseReal c z)^2-1)⟩ : Plane)‖ < 32
  linarith

/-- The previously chosen actual scale is sufficient; no new radius is chosen. -/
theorem normalized_bound (c : Time) (z : ActualConnectedFinger.Disk) : ‖normalized c z‖ < 32 := by
  by_cases hz : weight z = 0
  · rw [normalized_fixed c hz,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact (mem_closedBall_zero_iff.mp z.2).trans_lt (by norm_num)
  · rw [Prod.norm_def]
    exact max_lt ((active_base_norm c hz).trans (by norm_num)) (active_normal_norm c hz)


theorem contDiff_normalized_joint : ContDiff ℝ ∞ (fun p : ℝ × Plane => normalized p.1 p.2) :=
  (ConnectedFingerStart.contDiff_straightening RelativeConnectedFinger.a_pos).comp MarkedFinger.contDiff_joint

theorem isImmersionAt_normalized (c : ℝ) (z : Plane) :
    _root_.Manifold.IsImmersionAt 𝓘(ℝ,Plane) 𝓘(ℝ,Ambient) ∞ (normalized c) z :=
  (MarkedFinger.isImmersionAt_map c z).comp_diffeomorph
    (ConnectedFingerStart.smoothNeighborhood RelativeConnectedFinger.a_pos).symm

end Poincare4D.CoreReembedding.MarkedFingerBounds
