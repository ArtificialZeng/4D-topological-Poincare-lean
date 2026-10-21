import ReferencePairModelTarget
import StandardPairModel

/-!
# CL-W11-REFERENCE-HANDLE-MODEL: the standard cancelling pair in the reference handle vocabulary

Proves the three frozen targets of `ReferencePairModelTarget` (frozen at `ac029303c`).

* **CP1** (`cp1Target_holds`). Explicit homeomorphisms `cylBall : cyl ≃ₜ ClosedCell 3` and
  `coneBall : cone3 ≃ₜ ClosedCell 3`. Each is an affine centring `ιcyl` / `ιcone` into `E3`, followed by the radial
  rescaling `radialFwd γ` along a continuous positively homogeneous gauge `γ` with linear two-sided bounds. The gauges are
  `γcyl = max (2|y₂|) √(y₀²+y₁²)` and `γcone = max (-4 y₂) (4/3 (√(y₀²+y₁²) + y₂))`. The gauge of the centred cell is `≤ 1`
  exactly on the cell and `= 1` exactly on its FULL literal boundary, so both boundaries go onto the unit sphere. The
  common incidence point (the cylinder point `(0, 0)` and the cone apex `(0, 1)`) lies on the positive third axis and
  goes to `northPole`.
* **CP2** (`cp2Target_holds`). `φ2 = ψ2.trans e2` and `φ3 = ψ3.trans e3`, where `ψ2`/`ψ3` normalize the cocore/core
  factor by CP1 and `e2`/`e3` are the proved model charts (`0611f9a70`). The images of the reference attaching regions,
  belt spheres and attaching spheres are exact, and so is the reference incidence. The attaching sphere of `φ2` and the
  belt sphere of `φ3` come out as `(((3/2) u, 0), 0)` and `((0, (15/8) w), 1/4)`, because the cell centres go to
  `(1/2, 0) ∈ cyl` and `(0, 1/4) ∈ cone3`.
* **CP3** (`cp3Target_holds`). CP2 packaged with the proved model product `standardPair_product`.

These are MODEL theorems. The actual common regular level and sphere placement in W (M1/M2) and the actual
realization transfer (M3) remain OPEN and are not used.
-/

noncomputable section
set_option autoImplicit false
open Set Topology Metric Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle

namespace Poincare4D.Geometric23Cancellation.ReferencePair
open Poincare4D.Geometric23Cancellation.StandardPair

/-! ## Generic radial rescaling by a gauge -/

section Radial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {γ : E → ℝ} (hc : Continuous γ) (hh : ∀ (r : ℝ) (x : E), 0 ≤ r → γ (r • x) = r * γ x)
  {k : ℝ} (hk : 0 < k) (hlo : ∀ x, k * ‖x‖ ≤ γ x)

/-- Radial rescaling sending the gauge `γ` to the norm. -/
def radialFwd (γ : E → ℝ) (x : E) : E := (γ x / ‖x‖) • x

/-- Its inverse. -/
def radialBwd (γ : E → ℝ) (y : E) : E := (‖y‖ / γ y) • y

include hh in
theorem gauge_zero : γ 0 = 0 := by
  have := hh 0 0 le_rfl
  simpa using this

omit [NormedSpace ℝ E] in
include hk hlo in
theorem gauge_pos {x : E} (hx : x ≠ 0) : 0 < γ x :=
  lt_of_lt_of_le (mul_pos hk (norm_pos_iff.2 hx)) (hlo x)

include hh hk hlo in
theorem norm_radialFwd (x : E) : ‖radialFwd γ x‖ = γ x := by
  by_cases hx : x = 0
  · subst hx; simp [radialFwd, gauge_zero hh]
  · have hn := norm_pos_iff.2 hx
    rw [radialFwd, norm_smul_of_nonneg (div_nonneg (gauge_pos hk hlo hx).le hn.le)]
    field_simp

include hh hk hlo in
theorem gauge_radialBwd (y : E) : γ (radialBwd γ y) = ‖y‖ := by
  by_cases hy : y = 0
  · subst hy; simp [radialBwd, gauge_zero hh]
  · have hg := gauge_pos hk hlo hy
    rw [radialBwd, hh _ _ (div_nonneg (norm_nonneg _) hg.le)]
    field_simp

include hh hk hlo in
theorem radialBwd_fwd (x : E) : radialBwd γ (radialFwd γ x) = x := by
  by_cases hx : x = 0
  · subst hx; simp [radialFwd, radialBwd]
  · have hn := norm_pos_iff.2 hx
    have hg := gauge_pos hk hlo hx
    have hc' : 0 ≤ γ x / ‖x‖ := div_nonneg hg.le hn.le
    have h1 : γ (radialFwd γ x) = γ x / ‖x‖ * γ x := hh _ _ hc'
    rw [radialBwd, norm_radialFwd hh hk hlo, h1, radialFwd, smul_smul]
    have : γ x / (γ x / ‖x‖ * γ x) * (γ x / ‖x‖) = 1 := by field_simp
    rw [this, one_smul]

include hh hk hlo in
theorem radialFwd_bwd (y : E) : radialFwd γ (radialBwd γ y) = y := by
  by_cases hy : y = 0
  · subst hy; simp [radialFwd, radialBwd]
  · have hn := norm_pos_iff.2 hy
    have hg := gauge_pos hk hlo hy
    have hd : 0 ≤ ‖y‖ / γ y := div_nonneg hn.le hg.le
    have h1 : ‖radialBwd γ y‖ = ‖y‖ / γ y * ‖y‖ := by
      rw [radialBwd, norm_smul_of_nonneg hd]
    rw [radialFwd, gauge_radialBwd hh hk hlo, h1, radialBwd, smul_smul]
    have : ‖y‖ / (‖y‖ / γ y * ‖y‖) * (‖y‖ / γ y) = 1 := by field_simp
    rw [this, one_smul]

include hc hh hk hlo in
theorem continuous_radialFwd {K : ℝ} (hhi : ∀ x, γ x ≤ K * ‖x‖) : Continuous (radialFwd γ) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x = 0
  · subst hx
    have h0 : radialFwd γ 0 = 0 := by simp [radialFwd]
    rw [ContinuousAt, h0]
    apply squeeze_zero_norm (fun y => (norm_radialFwd hh hk hlo y).le.trans (hhi y))
    have h := (tendsto_const_nhds (x := K)).mul (tendsto_norm_zero (E := E))
    rw [mul_zero] at h
    exact h
  · exact ((hc.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.2 hx)).smul
      continuousAt_id)

include hc hk hlo in
theorem continuous_radialBwd : Continuous (radialBwd γ) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y = 0
  · subst hy
    have h0 : radialBwd γ 0 = 0 := by simp [radialBwd]
    rw [ContinuousAt, h0]
    have hb : ∀ z : E, ‖radialBwd γ z‖ ≤ k⁻¹ * ‖z‖ := by
      intro z
      by_cases hz : z = 0
      · subst hz; simp [radialBwd]
      · have hn := norm_pos_iff.2 hz
        have hg := gauge_pos hk hlo hz
        rw [radialBwd, norm_smul_of_nonneg (div_nonneg hn.le hg.le), div_mul_eq_mul_div,
          div_le_iff₀ hg]
        have := hlo z
        calc ‖z‖ * ‖z‖ = k⁻¹ * ‖z‖ * (k * ‖z‖) := by field_simp
          _ ≤ k⁻¹ * ‖z‖ * γ z := mul_le_mul_of_nonneg_left this (by positivity)
    apply squeeze_zero_norm hb
    have h := (tendsto_const_nhds (x := k⁻¹)).mul (tendsto_norm_zero (E := E))
    rw [mul_zero] at h
    exact h
  · exact ((continuous_norm.continuousAt.div hc.continuousAt (gauge_pos hk hlo hy).ne').smul
      continuousAt_id)

end Radial

/-! ## Coordinates in `E3` -/

/-- A point of `E3` from coordinates. -/
def mk3 (a b c : ℝ) : E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a, b, c]

/-- A point of `E2` from coordinates. -/
def mk2 (a b : ℝ) : E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

@[simp] theorem mk3_0 (a b c : ℝ) : mk3 a b c 0 = a := by simp [mk3]
@[simp] theorem mk3_1 (a b c : ℝ) : mk3 a b c 1 = b := by simp [mk3]
@[simp] theorem mk3_2 (a b c : ℝ) : mk3 a b c 2 = c := by simp [mk3]
@[simp] theorem mk2_0 (a b : ℝ) : mk2 a b 0 = a := by simp [mk2]
@[simp] theorem mk2_1 (a b : ℝ) : mk2 a b 1 = b := by simp [mk2]

theorem mk3_eta (y : E3) : mk3 (y 0) (y 1) (y 2) = y := by
  ext i; fin_cases i <;> simp

theorem mk2_eta (v : E2) : mk2 (v 0) (v 1) = v := by
  ext i; fin_cases i <;> simp

theorem continuous_mk3 : Continuous fun x : ℝ × ℝ × ℝ => mk3 x.1 x.2.1 x.2.2 := by
  unfold mk3; fun_prop

theorem continuous_mk2 : Continuous fun x : ℝ × ℝ => mk2 x.1 x.2 := by
  unfold mk2; fun_prop

theorem norm3 (y : E3) : ‖y‖ = Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [sq_abs]

theorem norm2 (v : E2) : ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [sq_abs]

/-- The planar radius `√(y₀² + y₁²)`. -/
def planar (y : E3) : ℝ := Real.sqrt (y 0 ^ 2 + y 1 ^ 2)

theorem planar_nonneg (y : E3) : 0 ≤ planar y := Real.sqrt_nonneg _

theorem continuous_planar : Continuous planar := by
  unfold planar; fun_prop

theorem planar_le (y : E3) : planar y ≤ ‖y‖ := by
  rw [norm3]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (y 2)])

theorem abs2_le (y : E3) : |y 2| ≤ ‖y‖ := by
  rw [norm3, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)])

theorem norm_le_planar_add (y : E3) : ‖y‖ ≤ planar y + |y 2| := by
  have hP := planar_nonneg y
  have hP2 : planar y ^ 2 = y 0 ^ 2 + y 1 ^ 2 := Real.sq_sqrt (by positivity)
  rw [norm3, show y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = planar y ^ 2 + |y 2| ^ 2 by rw [hP2, sq_abs]]
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [abs_nonneg (y 2)]

theorem planar_smul {r : ℝ} (hr : 0 ≤ r) (y : E3) : planar (r • y) = r * planar y := by
  unfold planar
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [show (r * y 0) ^ 2 + (r * y 1) ^ 2 = r ^ 2 * (y 0 ^ 2 + y 1 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

theorem planar_mk3 (v : E2) (c : ℝ) : planar (mk3 (v 0) (v 1) c) = ‖v‖ := by
  rw [planar, norm2]; simp

/-! ## The two gauges -/

/-- Gauge of the centred cylinder. -/
def γcyl (y : E3) : ℝ := max (2*|y 2|) (planar y)

/-- Gauge of the centred cone. -/
def γcone (y : E3) : ℝ := max (-4*y 2) (4/3*(planar y+y 2))

theorem continuous_γcyl : Continuous γcyl := by
  unfold γcyl
  have := continuous_planar
  fun_prop

theorem continuous_γcone : Continuous γcone := by
  unfold γcone
  have := continuous_planar
  fun_prop

theorem γcyl_smul (r : ℝ) (y : E3) (hr : 0 ≤ r) : γcyl (r • y) = r*γcyl y := by
  unfold γcyl
  rw [planar_smul hr]
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr]
  rw [show 2*(r*|y 2|) = r*(2*|y 2|) by ring]
  exact (mul_max_of_nonneg _ _ hr).symm

theorem γcone_smul (r : ℝ) (y : E3) (hr : 0 ≤ r) : γcone (r • y) = r*γcone y := by
  unfold γcone
  rw [planar_smul hr]
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [show -4*(r*y 2) = r*(-4*y 2) by ring, show 4/3*(r*planar y+r*y 2) = r*(4/3*(planar y+y 2)) by ring]
  exact (mul_max_of_nonneg _ _ hr).symm

theorem γcyl_lower (y : E3) : 1/2*‖y‖ ≤ γcyl y := by
  have h1 := norm_le_planar_add y
  have h2 : 2*|y 2| ≤ γcyl y := le_max_left _ _
  have h3 : planar y ≤ γcyl y := le_max_right _ _
  linarith [abs_nonneg (y 2)]

theorem γcyl_upper (y : E3) : γcyl y ≤ 2*‖y‖ :=
  max_le (by linarith [abs2_le y]) (by linarith [planar_le y, norm_nonneg y])

theorem γcone_lower (y : E3) : 4/9*‖y‖ ≤ γcone y := by
  have h1 := norm_le_planar_add y
  have hP := planar_nonneg y
  have hl : -4*y 2 ≤ γcone y := le_max_left _ _
  have hr : 4/3*(planar y+y 2) ≤ γcone y := le_max_right _ _
  rcases le_or_gt 0 (y 2) with h | h
  · rw [abs_of_nonneg h] at h1
    linarith
  · rw [abs_of_neg h] at h1
    rcases le_or_gt (planar y) (-2*y 2) with h' | h'
    · linarith
    · linarith

theorem γcone_upper (y : E3) : γcone y ≤ 4*‖y‖ :=
  max_le (by linarith [neg_abs_le (y 2), abs2_le y])
    (by linarith [planar_le y, le_abs_self (y 2), abs2_le y, norm_nonneg y])

/-! ## The affine embeddings and the marked normalizations -/

/-- The cylinder `[0,1] × D²`, centred, in `E3`; its top point `(0, 0)` goes up the third axis. -/
def ιcyl (x : ℝ × E2) : E3 := mk3 (x.2 0) (x.2 1) (1/2-x.1)

/-- Inverse of `ιcyl`. -/
def ιcylInv (y : E3) : ℝ × E2 := (1/2-y 2, mk2 (y 0) (y 1))

theorem ιcylInv_ιcyl (x : ℝ × E2) : ιcylInv (ιcyl x) = x := by
  refine Prod.ext ?_ ?_
  · simp [ιcylInv, ιcyl]
  · simpa [ιcylInv, ιcyl] using mk2_eta x.2

theorem ιcyl_ιcylInv (y : E3) : ιcyl (ιcylInv y) = y := by
  simpa [ιcylInv, ιcyl] using mk3_eta y

theorem continuous_ιcyl : Continuous ιcyl := by
  have h : ιcyl = (fun x : ℝ × ℝ × ℝ => mk3 x.1 x.2.1 x.2.2) ∘
      (fun x : ℝ × E2 => (x.2 0, x.2 1, 1/2-x.1)) := rfl
  rw [h]; exact continuous_mk3.comp (by fun_prop)

theorem continuous_ιcylInv : Continuous ιcylInv := by
  have h2 : Continuous fun y : E3 => mk2 (y 0) (y 1) :=
    continuous_mk2.comp (show Continuous fun y : E3 => (y 0, y 1) by fun_prop)
  unfold ιcylInv
  exact (by fun_prop : Continuous fun y : E3 => 1/2-y 2).prodMk h2

theorem γcyl_ιcyl (x : ℝ × E2) : γcyl (ιcyl x) = max (2*|1/2-x.1|) ‖x.2‖ := by
  unfold γcyl ιcyl
  rw [planar_mk3, mk3_2]

theorem two_abs_le_iff (t : ℝ) : 2*|1/2-t| ≤ 1 ↔ 0 ≤ t ∧ t ≤ 1 := by
  have : 2*|1/2-t| ≤ 1 ↔ |1/2-t| ≤ 1/2 := by constructor <;> intro h <;> linarith
  rw [this, abs_le]
  constructor
  · rintro ⟨h0, h1⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩; exact ⟨by linarith, by linarith⟩

theorem mem_cyl_iff (x : ℝ × E2) : x ∈ cyl ↔ γcyl (ιcyl x) ≤ 1 := by
  rw [γcyl_ιcyl, max_le_iff, two_abs_le_iff]
  constructor
  · rintro ⟨h0, h1, h2⟩; exact ⟨⟨h0, h1⟩, h2⟩
  · rintro ⟨⟨h0, h1⟩, h2⟩; exact ⟨h0, h1, h2⟩

theorem cylBoundary_iff {x : ℝ × E2} (hx : x ∈ cyl) : x ∈ cylBoundary ↔ γcyl (ιcyl x) = 1 := by
  obtain ⟨h0, h1, h2⟩ := hx
  rw [γcyl_ιcyl]
  have ha : 2*|1/2-x.1| ≤ 1 := (two_abs_le_iff _).2 ⟨h0, h1⟩
  constructor
  · rintro ⟨-, h | h | h⟩
    · refine le_antisymm (max_le ha h2) (le_max_of_le_left ?_)
      rw [h, sub_zero, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; norm_num
    · refine le_antisymm (max_le ha h2) (le_max_of_le_left ?_)
      rw [h, show (1/2:ℝ)-1 = -(1/2) by norm_num, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      norm_num
    · exact le_antisymm (max_le ha h2) (le_max_of_le_right h.ge)
  · intro h
    refine ⟨⟨h0, h1, h2⟩, ?_⟩
    rcases max_choice (2*|1/2-x.1|) ‖x.2‖ with hm | hm <;> rw [hm] at h
    · rcases abs_cases (1/2-x.1) with ⟨ha', -⟩ | ⟨ha', -⟩ <;> rw [ha'] at h
      · left; linarith
      · right; left; linarith
    · right; right; exact h

/-- **CP1 (cylinder).** Marked full-boundary normalization of `[0,1] × D²` to the reference closed 3-cell. -/
def cylBall : cyl ≃ₜ ClosedCell 3 where
  toFun x := ⟨radialFwd γcyl (ιcyl x), by
    rw [norm_radialFwd (fun r y hr => γcyl_smul r y hr) (by norm_num : (0:ℝ) < 1/2) γcyl_lower]
    exact (mem_cyl_iff _).1 x.2⟩
  invFun y := ⟨ιcylInv (radialBwd γcyl y), by
    rw [mem_cyl_iff, ιcyl_ιcylInv, gauge_radialBwd (fun r y hr => γcyl_smul r y hr)
      (by norm_num : (0:ℝ) < 1/2) γcyl_lower]
    exact y.2⟩
  left_inv x := by
    apply Subtype.ext
    show ιcylInv (radialBwd γcyl (radialFwd γcyl (ιcyl x))) = x
    rw [radialBwd_fwd (fun r y hr => γcyl_smul r y hr) (by norm_num : (0:ℝ) < 1/2) γcyl_lower, ιcylInv_ιcyl]
  right_inv y := by
    apply Subtype.ext
    show radialFwd γcyl (ιcyl (ιcylInv (radialBwd γcyl y))) = y
    rw [ιcyl_ιcylInv, radialFwd_bwd (fun r y hr => γcyl_smul r y hr) (by norm_num : (0:ℝ) < 1/2) γcyl_lower]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_radialFwd continuous_γcyl (fun r y hr => γcyl_smul r y hr)
      (by norm_num : (0:ℝ) < 1/2) γcyl_lower γcyl_upper).comp (continuous_ιcyl.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_ιcylInv.comp ((continuous_radialBwd continuous_γcyl
      (by norm_num : (0:ℝ) < 1/2) γcyl_lower).comp continuous_subtype_val)

theorem norm_cylBall (x : cyl) : ‖((cylBall x : ClosedCell 3) : E3)‖ = γcyl (ιcyl x) :=
  norm_radialFwd (fun r y hr => γcyl_smul r y hr) (by norm_num : (0:ℝ) < 1/2) γcyl_lower _

theorem cylBall_boundary (x : cyl) : (x : ℝ × E2) ∈ cylBoundary ↔ ‖((cylBall x : ClosedCell 3) : E3)‖ = 1 := by
  rw [norm_cylBall]; exact cylBoundary_iff x.2

theorem northPole_val : ((northPole : ClosedCell 3) : E3) = mk3 0 0 1 := by
  ext i; fin_cases i <;> simp [northPole]

/-- Radial normalization of a point on the third axis with gauge one. -/
theorem radialFwd_axis {γ : E3 → ℝ} {c : ℝ} (hc : 0 < c) (hγ : γ (mk3 0 0 c) = 1) :
    radialFwd γ (mk3 0 0 c) = mk3 0 0 1 := by
  have hn : ‖mk3 0 0 c‖ = c := by
    rw [norm3]; simp [Real.sqrt_sq hc.le]
  rw [radialFwd, hγ, hn]
  ext i; fin_cases i <;> simp [hc.ne']

theorem cylBall_top : cylBall ⟨(0, 0), cylTop_mem⟩ = northPole := by
  apply Subtype.ext
  rw [northPole_val]
  show radialFwd γcyl (ιcyl ((0:ℝ), (0:E2))) = mk3 0 0 1
  have h : ιcyl ((0:ℝ), (0:E2)) = mk3 0 0 (1/2) := by simp [ιcyl]
  rw [h]
  refine radialFwd_axis (by norm_num) ?_
  rw [← h, γcyl_ιcyl]; norm_num

/-! ## The cone -/

/-- The cone `cone3`, centred, in `E3`; its apex `(0, 1)` goes up the third axis. -/
def ιcone (y : E2 × ℝ) : E3 := mk3 (y.1 0) (y.1 1) (y.2-1/4)

/-- Inverse of `ιcone`. -/
def ιconeInv (z : E3) : E2 × ℝ := (mk2 (z 0) (z 1), z 2+1/4)

theorem ιconeInv_ιcone (y : E2 × ℝ) : ιconeInv (ιcone y) = y := by
  refine Prod.ext ?_ ?_
  · simpa [ιconeInv, ιcone] using mk2_eta y.1
  · simp [ιconeInv, ιcone]

theorem ιcone_ιconeInv (z : E3) : ιcone (ιconeInv z) = z := by
  simpa [ιconeInv, ιcone] using mk3_eta z

theorem continuous_ιcone : Continuous ιcone := by
  have h : ιcone = (fun x : ℝ × ℝ × ℝ => mk3 x.1 x.2.1 x.2.2) ∘
      (fun y : E2 × ℝ => (y.1 0, y.1 1, y.2-1/4)) := rfl
  rw [h]; exact continuous_mk3.comp (by fun_prop)

theorem continuous_ιconeInv : Continuous ιconeInv := by
  have h2 : Continuous fun z : E3 => mk2 (z 0) (z 1) :=
    continuous_mk2.comp (show Continuous fun z : E3 => (z 0, z 1) by fun_prop)
  unfold ιconeInv
  exact h2.prodMk (by fun_prop : Continuous fun z : E3 => z 2+1/4)

theorem γcone_ιcone (y : E2 × ℝ) : γcone (ιcone y) = max (1-4*y.2) (4/3*(‖y.1‖+y.2)-1/3) := by
  unfold γcone ιcone
  rw [planar_mk3, mk3_2]
  congr 1 <;> ring

theorem mem_cone3_iff (y : E2 × ℝ) : y ∈ cone3 ↔ γcone (ιcone y) ≤ 1 := by
  rw [γcone_ιcone, max_le_iff]
  constructor
  · rintro ⟨h0, h1⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩; exact ⟨by linarith, by linarith⟩

theorem cone3Boundary_iff {y : E2 × ℝ} (hy : y ∈ cone3) : y ∈ cone3Boundary ↔ γcone (ιcone y) = 1 := by
  have hy' := hy
  obtain ⟨h0, h1⟩ := hy'
  rw [γcone_ιcone]
  have ha : 1-4*y.2 ≤ 1 := by linarith
  have hb : 4/3*(‖y.1‖+y.2)-1/3 ≤ 1 := by linarith
  constructor
  · rintro ⟨-, h | h⟩
    · exact le_antisymm (max_le ha hb) (le_max_of_le_left (by rw [h]; norm_num))
    · exact le_antisymm (max_le ha hb) (le_max_of_le_right (by rw [h]; norm_num))
  · intro h
    refine ⟨hy, ?_⟩
    rcases max_choice (1-4*y.2) (4/3*(‖y.1‖+y.2)-1/3) with hm | hm <;> rw [hm] at h
    · left; linarith
    · right; linarith

/-- **CP1 (cone).** Marked full-boundary normalization of `cone3` to the reference closed 3-cell. -/
def coneBall : cone3 ≃ₜ ClosedCell 3 where
  toFun x := ⟨radialFwd γcone (ιcone x), by
    rw [norm_radialFwd (fun r y hr => γcone_smul r y hr) (by norm_num : (0:ℝ) < 4/9) γcone_lower]
    exact (mem_cone3_iff _).1 x.2⟩
  invFun y := ⟨ιconeInv (radialBwd γcone y), by
    rw [mem_cone3_iff, ιcone_ιconeInv, gauge_radialBwd (fun r y hr => γcone_smul r y hr)
      (by norm_num : (0:ℝ) < 4/9) γcone_lower]
    exact y.2⟩
  left_inv x := by
    apply Subtype.ext
    show ιconeInv (radialBwd γcone (radialFwd γcone (ιcone x))) = x
    rw [radialBwd_fwd (fun r y hr => γcone_smul r y hr) (by norm_num : (0:ℝ) < 4/9) γcone_lower,
      ιconeInv_ιcone]
  right_inv y := by
    apply Subtype.ext
    show radialFwd γcone (ιcone (ιconeInv (radialBwd γcone y))) = y
    rw [ιcone_ιconeInv, radialFwd_bwd (fun r y hr => γcone_smul r y hr) (by norm_num : (0:ℝ) < 4/9)
      γcone_lower]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_radialFwd continuous_γcone (fun r y hr => γcone_smul r y hr)
      (by norm_num : (0:ℝ) < 4/9) γcone_lower γcone_upper).comp (continuous_ιcone.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_ιconeInv.comp ((continuous_radialBwd continuous_γcone
      (by norm_num : (0:ℝ) < 4/9) γcone_lower).comp continuous_subtype_val)

theorem norm_coneBall (y : cone3) : ‖((coneBall y : ClosedCell 3) : E3)‖ = γcone (ιcone y) :=
  norm_radialFwd (fun r y hr => γcone_smul r y hr) (by norm_num : (0:ℝ) < 4/9) γcone_lower _

theorem coneBall_boundary (y : cone3) :
    (y : E2 × ℝ) ∈ cone3Boundary ↔ ‖((coneBall y : ClosedCell 3) : E3)‖ = 1 := by
  rw [norm_coneBall]; exact cone3Boundary_iff y.2

theorem coneBall_apex : coneBall ⟨(0, 1), coneApex_mem⟩ = northPole := by
  apply Subtype.ext
  rw [northPole_val]
  show radialFwd γcone (ιcone ((0:E2), (1:ℝ))) = mk3 0 0 1
  have h : ιcone ((0:E2), (1:ℝ)) = mk3 0 0 (3/4) := by
    simp [ιcone]; norm_num
  rw [h]
  refine radialFwd_axis (by norm_num) ?_
  rw [← h, γcone_ιcone]; norm_num

/-- **CP1.** -/
theorem cp1Target_holds : cp1Target :=
  ⟨⟨cylBall, cylBall_boundary, cylBall_top⟩, ⟨coneBall, coneBall_boundary, coneBall_apex⟩⟩

/-! ## CP2: the reference handle charts -/

theorem cylBall_symm_boundary (b : ClosedCell 3) :
    ((cylBall.symm b : cyl) : ℝ × E2) ∈ cylBoundary ↔ ‖(b : E3)‖ = 1 := by
  have := cylBall_boundary (cylBall.symm b)
  rwa [Homeomorph.apply_symm_apply] at this

theorem coneBall_symm_boundary (b : ClosedCell 3) :
    ((coneBall.symm b : cone3) : E2 × ℝ) ∈ cone3Boundary ↔ ‖(b : E3)‖ = 1 := by
  have := coneBall_boundary (coneBall.symm b)
  rwa [Homeomorph.apply_symm_apply] at this

theorem mk2_zero : mk2 0 0 = 0 := by
  ext i; fin_cases i <;> simp

theorem cylBall_symm_center : ((cylBall.symm (closedCellCenter 3) : cyl) : ℝ × E2) = (1/2, 0) := by
  show ιcylInv (radialBwd γcyl 0) = _
  simp [radialBwd, ιcylInv, mk2_zero]

theorem coneBall_symm_center : ((coneBall.symm (closedCellCenter 3) : cone3) : E2 × ℝ) = (0, 1/4) := by
  show ιconeInv (radialBwd γcone 0) = _
  simp [radialBwd, ιconeInv, mk2_zero]

theorem cylBall_symm_northPole : ((cylBall.symm northPole : cyl) : ℝ × E2) = (0, 0) := by
  rw [← cylBall_top, Homeomorph.symm_apply_apply]

theorem coneBall_symm_northPole : ((coneBall.symm northPole : cone3) : E2 × ℝ) = (0, 1) := by
  rw [← coneBall_apex, Homeomorph.symm_apply_apply]

/-- The reference 2-handle `D² × D³` onto the boxy `handle2Dom`, normalizing the cocore factor. -/
def ψ2 : StandardHandle 2 3 ≃ₜ handle2Dom where
  toFun p := ⟨((p.1 : E2), ((cylBall.symm p.2 : cyl) : ℝ × E2)), p.1.2, (cylBall.symm p.2).2⟩
  invFun x := (⟨(x : E2 × (ℝ × E2)).1, x.2.1⟩, cylBall ⟨(x : E2 × (ℝ × E2)).2, x.2.2⟩)
  left_inv p := Prod.ext rfl (cylBall.apply_symm_apply p.2)
  right_inv x := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    show ((cylBall.symm (cylBall ⟨(x : E2 × (ℝ × E2)).2, x.2.2⟩) : cyl) : ℝ × E2) = _
    simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (cylBall.symm.continuous.comp continuous_snd))
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_fst.comp continuous_subtype_val).subtype_mk _
    · exact cylBall.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

/-- The reference 3-handle `D³ × D²` onto the boxy `handle3Dom`, normalizing the core factor. -/
def ψ3 : StandardHandle 3 2 ≃ₜ handle3Dom where
  toFun p := ⟨(((coneBall.symm p.1 : cone3) : E2 × ℝ), (p.2 : E2)), (coneBall.symm p.1).2, p.2.2⟩
  invFun x := (coneBall ⟨(x : (E2 × ℝ) × E2).1, x.2.1⟩, ⟨(x : (E2 × ℝ) × E2).2, x.2.2⟩)
  left_inv p := by
    refine Prod.ext ?_ rfl
    show coneBall ⟨((coneBall.symm p.1 : cone3) : E2 × ℝ), _⟩ = p.1
    simp
  right_inv x := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    show ((coneBall.symm (coneBall ⟨(x : (E2 × ℝ) × E2).1, x.2.1⟩) : cone3) : E2 × ℝ) = _
    simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp (coneBall.symm.continuous.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · exact coneBall.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
    · exact (continuous_snd.comp continuous_subtype_val).subtype_mk _

/-- The reference 2-handle chart onto the model `H2`. -/
def φ2 : StandardHandle 2 3 ≃ₜ H2 := ψ2.trans e2

/-- The reference 3-handle chart onto the model `H3`. -/
def φ3 : StandardHandle 3 2 ≃ₜ H3 := ψ3.trans e3

theorem φ2_apply (p : StandardHandle 2 3) :
    (φ2 p : Pt) = chart2 ((p.1 : E2), ((cylBall.symm p.2 : cyl) : ℝ × E2)) := rfl

theorem φ3_apply (p : StandardHandle 3 2) :
    (φ3 p : Pt) = chart3 (((coneBall.symm p.1 : cone3) : E2 × ℝ), (p.2 : E2)) := rfl

/-- Images of a subset under a homeomorphism onto a subset, read in the ambient type. -/
theorem image_coe_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {D : Set Y} (ψ : X ≃ₜ D)
    {S : Set X} {T : Set Y} (hT : T ⊆ D) (h : ∀ p, p ∈ S ↔ (ψ p : Y) ∈ T) :
    (fun p => (ψ p : Y)) '' S = T := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩; exact (h p).1 hp
  · intro hy
    refine ⟨ψ.symm ⟨y, hT hy⟩, (h _).2 ?_, ?_⟩ <;> simp [hy]

theorem φ2_image (S : Set (StandardHandle 2 3)) :
    (fun p => (φ2 p : Pt)) '' S = chart2 '' ((fun p => (ψ2 p : E2 × (ℝ × E2))) '' S) := by
  rw [Set.image_image]; rfl

theorem φ3_image (S : Set (StandardHandle 3 2)) :
    (fun p => (φ3 p : Pt)) '' S = chart3 '' ((fun p => (ψ3 p : (E2 × ℝ) × E2)) '' S) := by
  rw [Set.image_image]; rfl

theorem mem_range_beltSphereInclusion {k l : ℕ} (p : StandardHandle k l) :
    p ∈ range (beltSphereInclusion k l) ↔ p.1 = closedCellCenter k ∧ ‖(p.2 : EuclideanSpace ℝ (Fin l))‖ = 1 := by
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨rfl, y.2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨p.2, h2⟩, Prod.ext h1.symm rfl⟩

theorem mem_range_attachingSphereInclusion {k l : ℕ} (p : StandardHandle k l) :
    p ∈ range (attachingSphereInclusion k l) ↔
      ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ = 1 ∧ p.2 = closedCellCenter l := by
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x.2, rfl⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨p.1, h1⟩, Prod.ext rfl h2.symm⟩

theorem cell_eq_center_iff {n : ℕ} (a : ClosedCell n) : a = closedCellCenter n ↔ (a : EuclideanSpace ℝ (Fin n)) = 0 :=
  Subtype.ext_iff

theorem ψ2_attach : (fun p => (ψ2 p : E2 × (ℝ × E2))) '' DifferentialGeometry.Topology.Handle.attachingRegion 2 3 =
    handle2Attach :=
  image_coe_eq ψ2 (fun _ hx => hx.1) fun p => ⟨fun h => ⟨(ψ2 p).2, h⟩, fun h => h.2⟩

theorem ψ2_belt : (fun p => (ψ2 p : E2 × (ℝ × E2))) '' range (beltSphereInclusion 2 3) = handle2Belt := by
  refine image_coe_eq ψ2 (fun _ hx => hx.1) fun p => ?_
  rw [mem_range_beltSphereInclusion, cell_eq_center_iff, ← cylBall_symm_boundary]
  constructor
  · rintro ⟨h1, -, h2⟩; exact ⟨(ψ2 p).2, h1, h2⟩
  · rintro ⟨-, h1, h2⟩; exact ⟨h1, (cylBall.symm p.2).2, h2⟩

theorem ψ3_attach : (fun p => (ψ3 p : (E2 × ℝ) × E2)) '' DifferentialGeometry.Topology.Handle.attachingRegion 3 2 =
    handle3Attach := by
  refine image_coe_eq ψ3 (fun _ hx => hx.1) fun p => ?_
  show ‖(p.1 : E3)‖ = 1 ↔ _
  rw [← coneBall_symm_boundary]
  exact ⟨fun h => ⟨(ψ3 p).2, h⟩, fun h => h.2⟩

theorem ψ3_attachingSphere :
    (fun p => (ψ3 p : (E2 × ℝ) × E2)) '' range (attachingSphereInclusion 3 2) = handle3AttachSphere := by
  refine image_coe_eq ψ3 (fun x hx => ⟨hx.1.1, by rw [hx.2, norm_zero]; exact zero_le_one⟩) fun p => ?_
  rw [mem_range_attachingSphereInclusion, cell_eq_center_iff, ← coneBall_symm_boundary]
  rfl

theorem φ2_attachingSphere (u : CellBoundary 2) :
    (φ2 (attachingSphereInclusion 2 3 u) : Pt) = (((3/2:ℝ) • (u : E2), 0), 0) := by
  rw [φ2_apply]
  show chart2 ((u : E2), ((cylBall.symm (closedCellCenter 3) : cyl) : ℝ × E2)) = _
  rw [cylBall_symm_center]
  simp only [chart2, u.2]
  norm_num

theorem φ3_beltSphere (w : CellBoundary 2) :
    (φ3 (beltSphereInclusion 3 2 w) : Pt) = ((0, (15/8:ℝ) • (w : E2)), 1/4) := by
  rw [φ3_apply]
  show chart3 (((coneBall.symm (closedCellCenter 3) : cone3) : E2 × ℝ), (w : E2)) = _
  rw [coneBall_symm_center]
  simp only [chart3]
  norm_num

theorem φ2_belt : (fun p => (φ2 p : Pt)) '' range (beltSphereInclusion 2 3) = StandardPair.beltSphere := by
  rw [φ2_image, ψ2_belt]; rfl

theorem φ3_attachingSphere :
    (fun p => (φ3 p : Pt)) '' range (attachingSphereInclusion 3 2) = StandardPair.attachingSphere := by
  rw [φ3_image, ψ3_attachingSphere]; rfl

theorem φ2_attach :
    (fun p => (φ2 p : Pt)) '' DifferentialGeometry.Topology.Handle.attachingRegion 2 3 = H2 ∩ slab Base := by
  rw [φ2_image, ψ2_attach, attach2]

theorem φ3_attach :
    (fun p => (φ3 p : Pt)) '' DifferentialGeometry.Topology.Handle.attachingRegion 3 2 = H3 ∩ (slab Base ∪ H2) := by
  rw [φ3_image, ψ3_attach, attach3]

theorem φ2_attachingSphere_image : (fun p => (φ2 p : Pt)) '' range (attachingSphereInclusion 2 3) =
    {p : Pt | ∃ u : E2, ‖u‖ = 1 ∧ p = (((3/2:ℝ) • u, 0), 0)} := by
  rw [← Set.range_comp]
  ext q
  constructor
  · rintro ⟨u, rfl⟩; exact ⟨u, u.2, φ2_attachingSphere u⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, φ2_attachingSphere _⟩

theorem φ3_beltSphere_image : (fun p => (φ3 p : Pt)) '' range (beltSphereInclusion 3 2) =
    {p : Pt | ∃ w : E2, ‖w‖ = 1 ∧ p = ((0, (15/8:ℝ) • w), 1/4)} := by
  rw [← Set.range_comp]
  ext q
  constructor
  · rintro ⟨w, rfl⟩; exact ⟨w, w.2, φ3_beltSphere w⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, hw⟩, φ3_beltSphere _⟩

theorem φ2_incidence : (φ2 (closedCellCenter 2, northPole) : Pt) = incidencePoint := by
  rw [φ2_apply, cylBall_symm_northPole]
  simp [chart2, incidencePoint, closedCellCenter]

theorem φ3_incidence : (φ3 (northPole, closedCellCenter 2) : Pt) = incidencePoint := by
  rw [φ3_apply, coneBall_symm_northPole]
  simp [chart3, incidencePoint, closedCellCenter]

theorem reference_incidence : (fun p => (φ2 p : Pt)) '' range (beltSphereInclusion 2 3) ∩
    (fun p => (φ3 p : Pt)) '' range (attachingSphereInclusion 3 2) = {incidencePoint} := by
  rw [φ2_belt, φ3_attachingSphere, incidence]

/-- **CP2.** -/
theorem cp2Target_holds : cp2Target :=
  ⟨φ2, φ3, φ2_attach, φ2_belt, φ2_attachingSphere_image, φ3_attach, φ3_attachingSphere, φ3_beltSphere_image,
    φ2_incidence, φ3_incidence, reference_incidence⟩

/-! ## CP3: the reference cancelling pair with the model product -/

/-- **CP3.** -/
theorem cp3Target_holds : cp3Target := by
  obtain ⟨h, hbase, hlow, hoff⟩ := standardPair_product
  exact ⟨φ2, φ3, h, φ2_attach, φ3_attach, reference_incidence, hbase, hlow, hoff, φstd_support⟩

end Poincare4D.Geometric23Cancellation.ReferencePair

#print axioms Poincare4D.Geometric23Cancellation.ReferencePair.cp1Target_holds
#print axioms Poincare4D.Geometric23Cancellation.ReferencePair.cp2Target_holds
#print axioms Poincare4D.Geometric23Cancellation.ReferencePair.cp3Target_holds

