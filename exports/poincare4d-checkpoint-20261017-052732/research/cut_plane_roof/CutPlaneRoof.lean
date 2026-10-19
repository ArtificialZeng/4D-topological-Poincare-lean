import Poincare4D.HalfOutsideCollar

/-! Exact cut-plane roofs of the actual two half-outside collars.
The roof is derived from the literal shifted half-disk and its ray test;
it is not a prescribed value or an assumed collar comparison. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutPlaneRoof
open Set Metric Topology
open GlobalSelfPlumbing ActualParentKirbyBridge ParentHalfOutsideCollar

/-- A ray reaching the cut plane inside the outer disk has reached its
actual roof: any further ray point violates the defining half-plane. -/
theorem roof_eq_of_cut_ray (b : Bool) (z : sphere (0 : Plane) portRadius)
    (t : ℝ) (ht : 0 ≤ t)
    (hcut : (GlobalSelfPlumbing.center b + t • (z : Plane)).re = 0)
    (hball : ‖GlobalSelfPlumbing.center b + t • (z : Plane)‖ ≤ 3) :
    roof b z = t := by
  have hmem : t • (z : Plane) ∈ shiftedHalf b := by
    apply (mem_shiftedHalf b _).mpr
    refine ⟨hball, ?_⟩
    cases b <;> simp only [sideCondition, Bool.false_eq_true, ↓reduceIte] <;> rw [hcut]
  have hle : t ≤ roof b z := (ray_mem_shiftedHalf_iff b z t ht).mp hmem
  have htop := (mem_shiftedHalf b _).mp
    ((ray_mem_shiftedHalf_iff b z (roof b z) (roof_pos b z).le).mpr le_rfl)
  have hside := htop.2
  apply le_antisymm ?_ hle
  cases b
  · change 0 ≤ (1 + roof false z • (z : Plane)).re at hside
    change (1 + t • (z : Plane)).re = 0 at hcut
    simp only [Complex.add_re, Complex.one_re, Complex.smul_re, smul_eq_mul] at hside hcut
    have hz : (z : Plane).re < 0 := by nlinarith
    nlinarith
  · change (-1 + roof true z • (z : Plane)).re ≤ 0 at hside
    change (-1 + t • (z : Plane)).re = 0 at hcut
    simp only [Complex.add_re, Complex.neg_re, Complex.one_re, Complex.smul_re,
      smul_eq_mul] at hside hcut
    have hz : 0 < (z : Plane).re := by nlinarith
    nlinarith

/-- Both actual endpoint directions, with no conjugation of the imaginary
coordinate. The left direction has real part `-a`, the right `a`. -/
def rayVector (b : Bool) (a Y : ℝ) : Plane :=
  ((if b then a else -a : ℝ) : Plane) + Complex.I * (Y : Plane)

def rho (a Y : ℝ) : ℝ := Real.sqrt (a ^ 2 + Y ^ 2)

theorem rho_sq (a Y : ℝ) : rho a Y ^ 2 = a ^ 2 + Y ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem rho_pos {a : ℝ} (ha : 0 < a) (Y : ℝ) : 0 < rho a Y :=
  Real.sqrt_pos.mpr (by nlinarith [sq_nonneg Y])

theorem a_le_rho {a : ℝ} (ha : 0 < a) (Y : ℝ) : a ≤ rho a Y := by
  have hs := rho_sq a Y
  have hp := rho_pos ha Y
  nlinarith [sq_nonneg Y]

theorem norm_rayVector (b : Bool) (a Y : ℝ) : ‖rayVector b a Y‖ = rho a Y := by
  rw [Complex.norm_def, rho]
  congr 1
  cases b <;> simp [rayVector, Complex.normSq_apply] <;> ring

/-- The actual radius-R port direction of the same unnormalized vector. -/
def portDirection (b : Bool) {a : ℝ} (ha : 0 < a) (Y : ℝ) :
    sphere (0 : Plane) portRadius :=
  ⟨(portRadius / rho a Y) • rayVector b a Y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (by norm_num : 0 < portRadius) (rho_pos ha Y)), norm_rayVector]
    exact div_mul_cancel₀ _ (rho_pos ha Y).ne'⟩

@[simp] theorem portDirection_coe (b : Bool) {a : ℝ} (ha : 0 < a) (Y : ℝ) :
    (portDirection b ha Y : Plane) = (portRadius / rho a Y) • rayVector b a Y := rfl

/-- The proposed roof ray point is exactly the cut point, including its
complete imaginary coordinate; the real direction changes on the two sides. -/
theorem cut_ray_point (b : Bool) {a : ℝ} (ha : 0 < a) (Y : ℝ) :
    GlobalSelfPlumbing.center b +
      (rho a Y / (portRadius * a)) • (portDirection b ha Y : Plane) =
      Complex.I * ((Y / a : ℝ) : Plane) := by
  rw [portDirection_coe, smul_smul]
  have hc : rho a Y / (portRadius * a) * (portRadius / rho a Y) = 1 / a := by
    field_simp [(rho_pos ha Y).ne', ha.ne']
  rw [hc]
  cases b <;> apply Complex.ext <;>
    simp [GlobalSelfPlumbing.center, rayVector] <;> field_simp [ha.ne'] <;> norm_num

/-- Exact actual roof. The weak height bound even permits the outer cut
corner. `rho > R` is unnecessary for this roof identity itself. -/
theorem roof_portDirection (b : Bool) {a Y : ℝ} (ha : 0 < a)
    (hheight : |Y / a| ≤ 3) :
    roof b (portDirection b ha Y) = rho a Y / (portRadius * a) := by
  apply roof_eq_of_cut_ray b _ _
    (div_pos (rho_pos ha Y) (mul_pos (by norm_num : 0 < portRadius) ha)).le
  · rw [cut_ray_point]
    simp
  · rw [cut_ray_point, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact hheight

theorem denominator_pos {a : ℝ} (ha : 0 < a) (Y : ℝ) :
    0 < rho a Y - portRadius * a := by
  have h := a_le_rho ha Y
  norm_num [portRadius] at *
  nlinarith

/-- The old actual half-collar inverse uses exactly this normalized port
vector. The vector equality is a literal base-coordinate input. -/
theorem halfInverse_direction (b : Bool) (p : halfOutside b)
    {a Y : ℝ} (ha : 0 < a)
    (hvector : (p.val.1 : Plane) - GlobalSelfPlumbing.center b = rayVector b a Y) :
    ((halfCollarHomeomorph b).symm p).1.1 = portDirection b ha Y := by
  apply Subtype.ext
  rw [halfCollarHomeomorph_symm_base, hvector, norm_rayVector]
  rfl

/-- Usable on actual half-outside points without replacing their original
angle, normal coordinate, or collar map. -/
theorem roof_halfInverse (b : Bool) (p : halfOutside b)
    {a Y : ℝ} (ha : 0 < a) (hheight : |Y / a| ≤ 3)
    (hvector : (p.val.1 : Plane) - GlobalSelfPlumbing.center b = rayVector b a Y) :
    roof b ((halfCollarHomeomorph b).symm p).1.1 =
      rho a Y / (portRadius * a) := by
  rw [halfInverse_direction b p ha hvector]
  exact roof_portDirection b ha hheight

/-- Exact actual collar time, obtained by substituting the proved roof
into the already constructed inverse half-collar. -/
theorem halfInverse_time (b : Bool) (p : halfOutside b)
    {a Y : ℝ} (ha : 0 < a) (hheight : |Y / a| ≤ 3)
    (hvector : (p.val.1 : Plane) - GlobalSelfPlumbing.center b = rayVector b a Y) :
    (((halfCollarHomeomorph b).symm p).2 : ℝ) =
      a * (rho a Y - portRadius) / (rho a Y - portRadius * a) := by
  rw [halfCollarHomeomorph_symm_time, hvector, norm_rayVector,
    roof_halfInverse b p ha hheight hvector]
  field_simp [ha.ne', (denominator_pos ha Y).ne']

/-- Literal long length after the same actual collar absorption. In
particular the endpoint crossing is read by `1-a`, not by resetting the
normal radius of the tube. -/
theorem absorbed_longLength (b : Bool) (p : halfOutside b)
    {a Y : ℝ} (ha : 0 < a) (hheight : |Y / a| ≤ 3)
    (hvector : (p.val.1 : Plane) - GlobalSelfPlumbing.center b = rayVector b a Y) :
    portRadius * (1 + 3 * (((halfCollarHomeomorph b).symm p).2 : ℝ)) =
      1 - (1 - portRadius) * rho a Y * (1-a) / (rho a Y - portRadius * a) := by
  rw [halfInverse_time b p ha hheight hvector]
  have hd : -a + rho a Y * 4 ≠ 0 := by
    have hp := denominator_pos ha Y
    norm_num [portRadius] at hp
    nlinarith
  norm_num [portRadius]
  field_simp [hd]
  linear_combination 3 * (mul_inv_cancel₀ hd)

end Poincare4D.CutPlaneRoof
