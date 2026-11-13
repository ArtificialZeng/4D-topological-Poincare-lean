import H6CModelTransport
/-! Local checked reuse of the radial cylinder/cone normalization from
claude-q/research/git_claude/reference_23_pair_model/source/ReferencePairModel.lean.
Its original module is absent from the prepared search path. No environment changes.
Only CP1 geometry is reused; no model product or cancellation premise is imported. -/
noncomputable section
set_option autoImplicit false
open Set Topology Metric Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
namespace Poincare4D.Section10H6.RefGeometry
abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)
def cyl : Set (ℝ × E2) := {x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ ‖x.2‖ ≤ 1}
def cylBoundary : Set (ℝ × E2) := {x | x ∈ cyl ∧ (x.1 = 0 ∨ x.1 = 1 ∨ ‖x.2‖ = 1)}
def cone3 : Set (E2 × ℝ) := {y | 0 ≤ y.2 ∧ ‖y.1‖+y.2 ≤ 1}
def cone3Boundary : Set (E2 × ℝ) := {y | y ∈ cone3 ∧ (y.2 = 0 ∨ ‖y.1‖+y.2 = 1)}
def northPole : ClosedCell 3 := ⟨EuclideanSpace.single 2 1, by simp⟩
theorem cylTop_mem : ((0:ℝ),(0:E2)) ∈ cyl := ⟨le_rfl,by norm_num,by simp⟩
theorem coneApex_mem : ((0:E2),(1:ℝ)) ∈ cone3 := ⟨by norm_num,by simp⟩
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


end Poincare4D.Section10H6.RefGeometry
