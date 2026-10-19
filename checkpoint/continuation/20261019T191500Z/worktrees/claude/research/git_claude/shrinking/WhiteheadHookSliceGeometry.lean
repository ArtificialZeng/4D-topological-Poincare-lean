import WhiteheadSpanningDiskSlice

/-!
# Exact constant-angle slices of the actual hooks (CL-WHITEHEAD-HOOK-SLICES, one-stage producer)

Same actual `tubeChart` (no rotation). With `d(ζ) = 1/4 + wtr·Re ζ` (`hookD`), a hook point with polar parameter
`φ ∈ [-π/2, π/2]` and normal coordinate `ζ` is (`tubeChart_hookA`/`tubeChart_hookB`, `hookA_param`/`hookB_param`):

* hook A: `(θA + wtε·d(ζ)·cos φ, d(ζ)·sin φ + i·wtr·Im ζ)` (`hookAPoint`), source parameter `cA - φ/κH`;
* hook B: `(θB - wtε·d(ζ)·cos φ, i·d(ζ)·sin φ - wtr·Im ζ)` (`hookBPoint`), source parameter `cB + φ/κH`.

Proved for source radius `0 ≤ R ≤ 2`:

* `hookA_angle_eq_iff`, `hookB_angle_eq_iff` (genuine `Real.Angle` equality, no-wrap): for `0 < a < 64π`
  (`= 2π/wtε`), the plane of angle `θA + wtε·a` (resp. `θB - wtε·a`) contains the hook point iff `d(ζ)·cos φ = a`;
  for `a = 64π + x`, `0 ≤ x ≤ dmax`, the angle wraps onto the hook again, so the bound is the exact no-wrap range;
* `hookSlice R a = {(φ, ζ) | -π/2 ≤ φ ≤ π/2, ‖ζ‖ ≤ R, d(ζ)·cos φ = a}` is compact (`isCompact_hookSlice`) and
  `hookAPoint '' hookSlice R a = tubeChart '' hookASource R ∩ {angle = θA + wtε·a}` (`hookAPoint_image_hookSlice`),
  likewise for hook B (`hookBPoint_image_hookSlice`), with the source-radius constraint preserved;
* `hookDmin R = 1/4 - wtr·R > 0`, `hookDmin R ≤ d(ζ) ≤ hookDmax R = 1/4 + wtr·R` (`hookD_mem`);
* `hookSlice_eq_empty`: empty when `a > dmax`;
* for `0 < a < dmin`: the parts `φ ≤ 0`, `φ ≥ 0` are compact, disjoint, cover the slice, and are separated in the
  parameter angle by `2·arccos (a/dmin) > 0` (`hookSlice_split`);
* `hookSlice_cap`: on the slice `|φ| ≤ arccos (a/dmax)` (the cap confinement, for every `a > 0`).

* the no-wrap inclusion `hookDmax_lt_noWrap` (every relevant `a ≤ dmax` has `a < 64π`), the `_of_le` forms of the
  slice equations, and the angle-plane emptiness `hookA_plane_empty`, `hookB_plane_empty` (`dmax < a < 64π`);
* **M1, the complete one-stage classification** of the constant-angle slices of `Φ '' stageT` (with
  `slice_generic` from `WhiteheadSpanningDiskSlice.lean`): `slice_clasp` (`θB < θ₀ < θA`: exactly four meridian
  disks), `slice_hookA` / `slice_hookB` (`θA + wtε a`, resp. `θB - wtε a`, `0 < a ≤ dmax`: exactly the two arc meridian
  disks and the exact hook slice `hookAPoint '' hookSlice 2 a`, resp. `hookBPoint '' …`), `slice_junctionA` /
  `slice_junctionB` (`θ₀ = θA`, resp. `θB`: two arc meridian disks and the two hook end disks `φ = ±π/2`).

Not claimed: connectedness, finiteness of components, homeomorphism types, diameters, any multi-stage statement.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Real

/-! ### The radial factor `d(ζ)` -/

def hookD (ζ : ℂ) : ℝ := 1 / 4 + wtr * ζ.re
def hookDmin (R : ℝ) : ℝ := 1 / 4 - wtr * R
def hookDmax (R : ℝ) : ℝ := 1 / 4 + wtr * R

theorem hookDmin_pos {R : ℝ} (hR : R ≤ 2) : 0 < hookDmin R := by unfold hookDmin wtr; linarith

theorem hookD_mem {R : ℝ} {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) : hookDmin R ≤ hookD ζ ∧ hookD ζ ≤ hookDmax R := by
  obtain ⟨h1, h2⟩ := abs_le.1 ((Complex.abs_re_le_norm ζ).trans hζ)
  have hw : (0 : ℝ) < wtr := by unfold wtr; norm_num
  unfold hookD hookDmin hookDmax
  constructor <;> nlinarith

theorem hookD_pos {R : ℝ} (hR : R ≤ 2) {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) : 0 < hookD ζ :=
  (hookDmin_pos hR).trans_le (hookD_mem hζ).1

theorem continuous_hookD : Continuous hookD := continuous_const.add (continuous_const.mul Complex.continuous_re)

theorem hookDmax_le {R : ℝ} (hR : R ≤ 2) : hookDmax R ≤ 1 / 4 + 1 / 128 := by unfold hookDmax wtr; linarith

/-! ### The hook points -/

/-- The hook-A point with polar parameter `p.1` and normal coordinate `p.2`. -/
def hookAPoint (p : ℝ × ℂ) : Real.Angle × ℂ :=
  (((θA + wtε * (hookD p.2 * Real.cos p.1) : ℝ) : Real.Angle),
    ((hookD p.2 * Real.sin p.1 : ℝ) : ℂ) + ((wtr * p.2.im : ℝ) : ℂ) * Complex.I)

/-- The hook-B point with polar parameter `p.1` and normal coordinate `p.2`. -/
def hookBPoint (p : ℝ × ℂ) : Real.Angle × ℂ :=
  (((θB - wtε * (hookD p.2 * Real.cos p.1) : ℝ) : Real.Angle),
    ((hookD p.2 * Real.sin p.1 : ℝ) : ℂ) * Complex.I - ((wtr * p.2.im : ℝ) : ℂ))

theorem continuous_hookAPoint : Continuous hookAPoint := by
  have hd : Continuous fun p : ℝ × ℂ => hookD p.2 := continuous_hookD.comp continuous_snd
  exact (Real.Angle.continuous_coe.comp (continuous_const.add (continuous_const.mul
    (hd.mul (Real.continuous_cos.comp continuous_fst))))).prodMk
    ((Complex.continuous_ofReal.comp (hd.mul (Real.continuous_sin.comp continuous_fst))).add
      ((Complex.continuous_ofReal.comp (continuous_const.mul (Complex.continuous_im.comp continuous_snd))).mul
        continuous_const))

theorem continuous_hookBPoint : Continuous hookBPoint := by
  have hd : Continuous fun p : ℝ × ℂ => hookD p.2 := continuous_hookD.comp continuous_snd
  exact (Real.Angle.continuous_coe.comp (continuous_const.sub (continuous_const.mul
    (hd.mul (Real.continuous_cos.comp continuous_fst))))).prodMk
    (((Complex.continuous_ofReal.comp (hd.mul (Real.continuous_sin.comp continuous_fst))).mul continuous_const).sub
      (Complex.continuous_ofReal.comp (continuous_const.mul (Complex.continuous_im.comp continuous_snd))))

/-- The actual chart on hook A is the hook point at polar parameter `φA σ`. -/
theorem tubeChart_hookA_eq {σ : ℝ} (h1 : sW1 ≤ σ) (h2 : σ ≤ sW2) (ζ : ℂ) :
    tubeChart ((σ : Real.Angle), ζ) = hookAPoint (φA σ, ζ) := by
  rw [tubeChart_hookA h1 h2]
  show _ = ((((θA + wtε * (hookD ζ * Real.cos (φA σ))) : ℝ) : Real.Angle), _)
  rw [Real.Angle.coe_add]
  rfl

theorem tubeChart_hookB_eq {σ : ℝ} (h1 : sW3 ≤ σ) (h2 : σ ≤ sW4 + 2 * π) (ζ : ℂ) :
    tubeChart ((σ : Real.Angle), ζ) = hookBPoint (φB σ, ζ) := by
  rw [tubeChart_hookB h1 h2]
  refine Prod.ext ?_ rfl
  show (θB : Real.Angle) + ((-wtε * ((1 / 4 + wtr * ζ.re) * Real.cos (φB σ)) : ℝ) : Real.Angle) =
    ((θB - wtε * (hookD ζ * Real.cos (φB σ)) : ℝ) : Real.Angle)
  rw [← Real.Angle.coe_add]
  congr 1
  unfold hookD; ring

/-- Through the original inverse parametrization `hookA_param`. -/
theorem hookAPoint_eq_tubeChart {φ : ℝ} (h1 : -(π / 2) ≤ φ) (h2 : φ ≤ π / 2) (ζ : ℂ) :
    hookAPoint (φ, ζ) = tubeChart (((cA - φ / κH : ℝ) : Real.Angle), ζ) := by
  obtain ⟨a1, a2, a3⟩ := hookA_param h1 h2
  rw [tubeChart_hookA_eq a1 a2, a3]

theorem hookBPoint_eq_tubeChart {φ : ℝ} (h1 : -(π / 2) ≤ φ) (h2 : φ ≤ π / 2) (ζ : ℂ) :
    hookBPoint (φ, ζ) = tubeChart (((cB + φ / κH : ℝ) : Real.Angle), ζ) := by
  obtain ⟨a1, a2, a3⟩ := hookB_param h1 h2
  rw [tubeChart_hookB_eq a1 a2, a3]

/-! ### The exact slice equation (no wrap) -/

theorem hook_offset_bounds {R : ℝ} (hR : R ≤ 2) {φ : ℝ} (h1 : -(π / 2) ≤ φ) (h2 : φ ≤ π / 2) {ζ : ℂ}
    (hζ : ‖ζ‖ ≤ R) : 0 ≤ hookD ζ * Real.cos φ ∧ hookD ζ * Real.cos φ ≤ hookDmax R := by
  have hd := hookD_pos hR hζ
  have hc0 := Real.cos_nonneg_of_neg_pi_div_two_le_of_le h1 h2
  exact ⟨mul_nonneg hd.le hc0, (mul_le_of_le_one_right hd.le (Real.cos_le_one φ)).trans (hookD_mem hζ).2⟩

/-- **Hook A slice equation**, both directions, with the genuine angle equality. -/
theorem hookA_angle_eq_iff {R a : ℝ} (hR : R ≤ 2) (ha0 : 0 < a) (ha : a < 64 * π) {φ : ℝ} (h1 : -(π / 2) ≤ φ)
    (h2 : φ ≤ π / 2) {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) :
    (hookAPoint (φ, ζ)).1 = ((θA + wtε * a : ℝ) : Real.Angle) ↔ hookD ζ * Real.cos φ = a := by
  have hπ := pi_gt'
  obtain ⟨b0, b1⟩ := hook_offset_bounds hR h1 h2 hζ
  have hdm := hookDmax_le hR
  constructor
  · intro h
    rcases coe_eq_cases h (by unfold wtε; nlinarith) (by unfold wtε; nlinarith) with e | e | e
    · exfalso; unfold wtε at e; nlinarith
    · unfold wtε at e; linarith
    · exfalso; unfold wtε at e; nlinarith
  · intro h
    show ((θA + wtε * (hookD ζ * Real.cos φ) : ℝ) : Real.Angle) = _
    rw [h]

/-- **Hook B slice equation**, both directions. -/
theorem hookB_angle_eq_iff {R a : ℝ} (hR : R ≤ 2) (ha0 : 0 < a) (ha : a < 64 * π) {φ : ℝ} (h1 : -(π / 2) ≤ φ)
    (h2 : φ ≤ π / 2) {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) :
    (hookBPoint (φ, ζ)).1 = ((θB - wtε * a : ℝ) : Real.Angle) ↔ hookD ζ * Real.cos φ = a := by
  have hπ := pi_gt'
  obtain ⟨b0, b1⟩ := hook_offset_bounds hR h1 h2 hζ
  have hdm := hookDmax_le hR
  constructor
  · intro h
    rcases coe_eq_cases h (by unfold wtε; nlinarith) (by unfold wtε; nlinarith) with e | e | e
    · exfalso; unfold wtε at e; nlinarith
    · unfold wtε at e; linarith
    · exfalso; unfold wtε at e; nlinarith
  · intro h
    show ((θB - wtε * (hookD ζ * Real.cos φ) : ℝ) : Real.Angle) = _
    rw [h]

/-- The same equation for the actual chart on hook A, in terms of the original source parameter. -/
theorem tubeChart_hookA_angle_eq_iff {R a : ℝ} (hR : R ≤ 2) (ha0 : 0 < a) (ha : a < 64 * π) {σ : ℝ}
    (h1 : sW1 ≤ σ) (h2 : σ ≤ sW2) {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) :
    (tubeChart ((σ : Real.Angle), ζ)).1 = ((θA + wtε * a : ℝ) : Real.Angle) ↔ hookD ζ * Real.cos (φA σ) = a := by
  obtain ⟨p1, p2⟩ := φA_mem h1 h2
  rw [tubeChart_hookA_eq h1 h2]
  exact hookA_angle_eq_iff hR ha0 ha p1 p2 hζ

theorem tubeChart_hookB_angle_eq_iff {R a : ℝ} (hR : R ≤ 2) (ha0 : 0 < a) (ha : a < 64 * π) {σ : ℝ}
    (h1 : sW3 ≤ σ) (h2 : σ ≤ sW4 + 2 * π) {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) :
    (tubeChart ((σ : Real.Angle), ζ)).1 = ((θB - wtε * a : ℝ) : Real.Angle) ↔ hookD ζ * Real.cos (φB σ) = a := by
  obtain ⟨p1, p2⟩ := φB_mem h1 h2
  rw [tubeChart_hookB_eq h1 h2]
  exact hookB_angle_eq_iff hR ha0 ha p1 p2 hζ

/-! ### The compact parameter slice and its image -/

/-- The exact parameter slice `{(φ, ζ) | -π/2 ≤ φ ≤ π/2, ‖ζ‖ ≤ R, d(ζ)·cos φ = a}`. -/
def hookSlice (R a : ℝ) : Set (ℝ × ℂ) :=
  {p | -(π / 2) ≤ p.1 ∧ p.1 ≤ π / 2 ∧ ‖p.2‖ ≤ R ∧ hookD p.2 * Real.cos p.1 = a}

theorem isClosed_hookSlice (R a : ℝ) : IsClosed (hookSlice R a) := by
  have hd : Continuous fun p : ℝ × ℂ => hookD p.2 * Real.cos p.1 :=
    (continuous_hookD.comp continuous_snd).mul (Real.continuous_cos.comp continuous_fst)
  exact (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_fst continuous_const).inter
    ((isClosed_le continuous_snd.norm continuous_const).inter (isClosed_eq hd continuous_const)))

theorem hookSlice_subset (R a : ℝ) : hookSlice R a ⊆ Icc (-(π / 2)) (π / 2) ×ˢ closedBall (0 : ℂ) R :=
  fun _ hp => ⟨⟨hp.1, hp.2.1⟩, mem_closedBall_zero_iff.2 hp.2.2.1⟩

theorem isCompact_hookSlice (R a : ℝ) : IsCompact (hookSlice R a) :=
  (isCompact_Icc.prod (isCompact_closedBall 0 R)).of_isClosed_subset (isClosed_hookSlice R a) (hookSlice_subset R a)

/-- The original hook-A source of radius `R`. -/
def hookASource (R : ℝ) : Set (Real.Angle × ℂ) :=
  ((fun σ : ℝ => (σ : Real.Angle)) '' Icc sW1 sW2) ×ˢ closedBall (0 : ℂ) R

/-- The original hook-B source of radius `R`. -/
def hookBSource (R : ℝ) : Set (Real.Angle × ℂ) :=
  ((fun σ : ℝ => (σ : Real.Angle)) '' Icc sW3 (sW4 + 2 * π)) ×ˢ closedBall (0 : ℂ) R

/-- **The slice of the actual hook A by the plane of angle `θA + wtε·a` is the image of the compact parameter slice.** -/
theorem hookAPoint_image_hookSlice {R a : ℝ} (hR : R ≤ 2) (ha0 : 0 < a) (ha : a < 64 * π) :
    hookAPoint '' hookSlice R a =
      tubeChart '' hookASource R ∩ {x | x.1 = ((θA + wtε * a : ℝ) : Real.Angle)} := by
  ext x
  constructor
  · rintro ⟨⟨φ, ζ⟩, ⟨h1, h2, hζ, heq⟩, rfl⟩
    obtain ⟨a1, a2, -⟩ := hookA_param h1 h2
    refine ⟨⟨(((cA - φ / κH : ℝ) : Real.Angle), ζ), ⟨⟨_, ⟨a1, a2⟩, rfl⟩, mem_closedBall_zero_iff.2 hζ⟩,
      (hookAPoint_eq_tubeChart h1 h2 ζ).symm⟩, ?_⟩
    exact (hookA_angle_eq_iff hR ha0 ha h1 h2 hζ).2 heq
  · rintro ⟨⟨⟨u, ζ⟩, ⟨⟨σ, ⟨s1, s2⟩, rfl⟩, hζ⟩, rfl⟩, hang⟩
    have hζ' : ‖ζ‖ ≤ R := mem_closedBall_zero_iff.1 hζ
    obtain ⟨p1, p2⟩ := φA_mem s1 s2
    refine ⟨(φA σ, ζ), ⟨p1, p2, hζ', ?_⟩, (tubeChart_hookA_eq s1 s2 ζ).symm⟩
    have hang' : (hookAPoint (φA σ, ζ)).1 = ((θA + wtε * a : ℝ) : Real.Angle) := by
      rw [← tubeChart_hookA_eq s1 s2]; exact hang
    exact (hookA_angle_eq_iff hR ha0 ha p1 p2 hζ').1 hang'

/-- **The slice of the actual hook B by the plane of angle `θB - wtε·a`.** -/
theorem hookBPoint_image_hookSlice {R a : ℝ} (hR : R ≤ 2) (ha0 : 0 < a) (ha : a < 64 * π) :
    hookBPoint '' hookSlice R a =
      tubeChart '' hookBSource R ∩ {x | x.1 = ((θB - wtε * a : ℝ) : Real.Angle)} := by
  ext x
  constructor
  · rintro ⟨⟨φ, ζ⟩, ⟨h1, h2, hζ, heq⟩, rfl⟩
    obtain ⟨a1, a2, -⟩ := hookB_param h1 h2
    refine ⟨⟨(((cB + φ / κH : ℝ) : Real.Angle), ζ), ⟨⟨_, ⟨a1, a2⟩, rfl⟩, mem_closedBall_zero_iff.2 hζ⟩,
      (hookBPoint_eq_tubeChart h1 h2 ζ).symm⟩, ?_⟩
    exact (hookB_angle_eq_iff hR ha0 ha h1 h2 hζ).2 heq
  · rintro ⟨⟨⟨u, ζ⟩, ⟨⟨σ, ⟨s1, s2⟩, rfl⟩, hζ⟩, rfl⟩, hang⟩
    have hζ' : ‖ζ‖ ≤ R := mem_closedBall_zero_iff.1 hζ
    obtain ⟨p1, p2⟩ := φB_mem s1 s2
    refine ⟨(φB σ, ζ), ⟨p1, p2, hζ', ?_⟩, (tubeChart_hookB_eq s1 s2 ζ).symm⟩
    have hang' : (hookBPoint (φB σ, ζ)).1 = ((θB - wtε * a : ℝ) : Real.Angle) := by
      rw [← tubeChart_hookB_eq s1 s2]; exact hang
    exact (hookB_angle_eq_iff hR ha0 ha p1 p2 hζ').1 hang'

/-! ### Emptiness, two-sided separation and cap confinement -/

/-- The slice is empty beyond the outermost radius. -/
theorem hookSlice_eq_empty {R a : ℝ} (hR : R ≤ 2) (ha : hookDmax R < a) : hookSlice R a = ∅ := by
  ext ⟨φ, ζ⟩
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨h1, h2, hζ, heq⟩
  have := (hook_offset_bounds hR h1 h2 hζ).2
  linarith

/-- On the slice, `cos φ = a / d(ζ)`. -/
theorem hookSlice_cos {R a : ℝ} (hR : R ≤ 2) {p : ℝ × ℂ} (hp : p ∈ hookSlice R a) :
    Real.cos p.1 = a / hookD p.2 := by
  have hd := hookD_pos hR hp.2.2.1
  rw [eq_div_iff hd.ne', mul_comm]; exact hp.2.2.2

/-- **Cap confinement**: on the slice `|φ| ≤ arccos (a / dmax)`. -/
theorem hookSlice_cap {R a : ℝ} (hR : R ≤ 2) (ha0 : 0 < a) {p : ℝ × ℂ} (hp : p ∈ hookSlice R a) :
    |p.1| ≤ Real.arccos (a / hookDmax R) := by
  have hd := hookD_pos hR hp.2.2.1
  have hdm := (hookD_mem hp.2.2.1).2
  have hcos : a / hookDmax R ≤ Real.cos |p.1| := by
    rw [Real.cos_abs, hookSlice_cos hR hp]
    exact div_le_div_of_nonneg_left ha0.le hd hdm
  have habs : |p.1| ≤ π / 2 := abs_le.2 ⟨hp.1, hp.2.1⟩
  have hπ := pi_gt'
  calc |p.1| = Real.arccos (Real.cos |p.1|) := (Real.arccos_cos (abs_nonneg _) (by linarith)).symm
    _ ≤ Real.arccos (a / hookDmax R) := Real.antitone_arccos hcos

/-- On the slice with `a < dmin`, `|φ| ≥ arccos (a / dmin) > 0`. -/
theorem hookSlice_abs_ge {R a : ℝ} (hR : R ≤ 2) (ha0 : 0 < a) {p : ℝ × ℂ} (hp : p ∈ hookSlice R a) :
    Real.arccos (a / hookDmin R) ≤ |p.1| := by
  have hd := hookD_pos hR hp.2.2.1
  have hdm := (hookD_mem hp.2.2.1).1
  have hcos : Real.cos |p.1| ≤ a / hookDmin R := by
    rw [Real.cos_abs, hookSlice_cos hR hp]
    exact div_le_div_of_nonneg_left ha0.le (hookDmin_pos hR) hdm
  have habs : |p.1| ≤ π / 2 := abs_le.2 ⟨hp.1, hp.2.1⟩
  have hπ := pi_gt'
  calc Real.arccos (a / hookDmin R) ≤ Real.arccos (Real.cos |p.1|) := Real.antitone_arccos hcos
    _ = |p.1| := Real.arccos_cos (abs_nonneg _) (by linarith)

theorem arccos_div_hookDmin_pos {R a : ℝ} (hR : R ≤ 2) (ha : a < hookDmin R) :
    0 < Real.arccos (a / hookDmin R) :=
  Real.arccos_pos.2 ((div_lt_one (hookDmin_pos hR)).2 ha)

/-- **Two-sided split for `0 < a < dmin`**: the parts `φ ≤ 0` and `φ ≥ 0` are compact, cover the slice, are
disjoint, and are separated in the parameter angle by `2·arccos (a/dmin) > 0`. -/
theorem hookSlice_split {R a : ℝ} (hR : R ≤ 2) (ha0 : 0 < a) (ha : a < hookDmin R) :
    IsCompact (hookSlice R a ∩ {p | p.1 ≤ 0}) ∧ IsCompact (hookSlice R a ∩ {p | 0 ≤ p.1}) ∧
      hookSlice R a = (hookSlice R a ∩ {p | p.1 ≤ 0}) ∪ (hookSlice R a ∩ {p | 0 ≤ p.1}) ∧
      Disjoint (hookSlice R a ∩ {p | p.1 ≤ 0}) (hookSlice R a ∩ {p | 0 ≤ p.1}) ∧
      0 < Real.arccos (a / hookDmin R) ∧
      ∀ p ∈ hookSlice R a ∩ {p | p.1 ≤ 0}, ∀ q ∈ hookSlice R a ∩ {p | 0 ≤ p.1},
        2 * Real.arccos (a / hookDmin R) ≤ q.1 - p.1 := by
  have hpos := arccos_div_hookDmin_pos hR ha
  refine ⟨(isCompact_hookSlice R a).inter_right (isClosed_le continuous_fst continuous_const),
    (isCompact_hookSlice R a).inter_right (isClosed_le continuous_const continuous_fst), ?_, ?_, hpos, ?_⟩
  · ext p
    constructor
    · intro hp
      rcases le_total p.1 0 with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, -⟩ | ⟨hp, -⟩) <;> exact hp
  · rw [Set.disjoint_left]
    rintro p ⟨hp, h1⟩ ⟨-, h2⟩
    have h0 : p.1 = 0 := le_antisymm h1 h2
    have := hookSlice_abs_ge hR ha0 hp
    rw [h0, abs_zero] at this
    linarith
  · rintro p ⟨hp, h1⟩ q ⟨hq, h2⟩
    have hp' := hookSlice_abs_ge hR ha0 hp
    have hq' := hookSlice_abs_ge hR ha0 hq
    rw [abs_of_nonpos h1] at hp'
    rw [abs_of_nonneg h2] at hq'
    linarith

/-! ### The relevant range is inside the no-wrap range; plane emptiness -/

/-- Every relevant `a ≤ dmax` satisfies the no-wrap bound `a < 64π = 2π/wtε`. -/
theorem hookDmax_lt_noWrap {R : ℝ} (hR : R ≤ 2) : hookDmax R < 64 * π := by
  have := hookDmax_le hR; have := pi_gt'; linarith

theorem hookA_angle_eq_iff_of_le {R a : ℝ} (hR : R ≤ 2) (ha0 : 0 < a) (ha : a ≤ hookDmax R) {φ : ℝ}
    (h1 : -(π / 2) ≤ φ) (h2 : φ ≤ π / 2) {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) :
    (hookAPoint (φ, ζ)).1 = ((θA + wtε * a : ℝ) : Real.Angle) ↔ hookD ζ * Real.cos φ = a :=
  hookA_angle_eq_iff hR ha0 (ha.trans_lt (hookDmax_lt_noWrap hR)) h1 h2 hζ

theorem hookB_angle_eq_iff_of_le {R a : ℝ} (hR : R ≤ 2) (ha0 : 0 < a) (ha : a ≤ hookDmax R) {φ : ℝ}
    (h1 : -(π / 2) ≤ φ) (h2 : φ ≤ π / 2) {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) :
    (hookBPoint (φ, ζ)).1 = ((θB - wtε * a : ℝ) : Real.Angle) ↔ hookD ζ * Real.cos φ = a :=
  hookB_angle_eq_iff hR ha0 (ha.trans_lt (hookDmax_lt_noWrap hR)) h1 h2 hζ

/-- **Angle-plane emptiness** (needs the no-wrap bound): for `dmax < a < 64π` the plane `θA + wtε a` misses hook A. -/
theorem hookA_plane_empty {R a : ℝ} (hR : R ≤ 2) (ha0 : 0 < a) (ha : hookDmax R < a) (ha' : a < 64 * π) :
    tubeChart '' hookASource R ∩ {x | x.1 = ((θA + wtε * a : ℝ) : Real.Angle)} = ∅ := by
  rw [← hookAPoint_image_hookSlice hR ha0 ha', hookSlice_eq_empty hR ha, image_empty]

theorem hookB_plane_empty {R a : ℝ} (hR : R ≤ 2) (ha0 : 0 < a) (ha : hookDmax R < a) (ha' : a < 64 * π) :
    tubeChart '' hookBSource R ∩ {x | x.1 = ((θB - wtε * a : ℝ) : Real.Angle)} = ∅ := by
  rw [← hookBPoint_image_hookSlice hR ha0 ha', hookSlice_eq_empty hR ha, image_empty]

/-! ### M1: the complete one-stage classification of constant-angle slices of `Φ '' stageT` -/

theorem hookASource_subset_stageT {R : ℝ} (hR : R ≤ 2) : hookASource R ⊆ stageT :=
  fun _ hx => ⟨mem_univ _, closedBall_subset_closedBall hR hx.2⟩

theorem hookBSource_subset_stageT {R : ℝ} (hR : R ≤ 2) : hookBSource R ⊆ stageT :=
  fun _ hx => ⟨mem_univ _, closedBall_subset_closedBall hR hx.2⟩

/-- A meridian disk of an arc-I parameter lies in the slice of its own angle. -/
theorem arcI_disk_subset_slice {σ θ₀ : ℝ} (h1 : sW4 < σ) (h2 : σ < sW1) (he : ΘI σ = θ₀) :
    tubeChart '' ({(σ : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2) ⊆ tubeChart '' stageT ∩ {x | x.1 = (θ₀ : Real.Angle)} := by
  rintro _ ⟨⟨u, ζ⟩, ⟨hu, hζ⟩, rfl⟩
  rw [mem_singleton_iff] at hu
  subst hu
  refine ⟨⟨_, ⟨mem_univ _, hζ⟩, rfl⟩, ?_⟩
  show (tubeChart ((σ : Real.Angle), ζ)).1 = (θ₀ : Real.Angle)
  rw [tubeChart_arcI_fst h1 h2, he]

theorem arcIII_disk_subset_slice {σ θ₀ : ℝ} (h1 : sW2 < σ) (h2 : σ < sW3) (he : ΘIII σ = θ₀) :
    tubeChart '' ({(σ : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2) ⊆ tubeChart '' stageT ∩ {x | x.1 = (θ₀ : Real.Angle)} := by
  rintro _ ⟨⟨u, ζ⟩, ⟨hu, hζ⟩, rfl⟩
  rw [mem_singleton_iff] at hu
  subst hu
  refine ⟨⟨_, ⟨mem_univ _, hζ⟩, rfl⟩, ?_⟩
  show (tubeChart ((σ : Real.Angle), ζ)).1 = (θ₀ : Real.Angle)
  rw [tubeChart_arcIII_fst h1 h2, he]

theorem mem_disk_of_sOf {u : Real.Angle} {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 2) {σ : ℝ} (h : sOf u = σ) :
    tubeChart (((sOf u : ℝ) : Real.Angle), ζ) ∈ tubeChart '' ({(σ : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2) :=
  ⟨((sOf u : ℝ), ζ), ⟨by rw [h]; exact mem_singleton _, hζ⟩, rfl⟩

/-- **Clasp angles**: the slice consists of exactly four meridian disks. -/
theorem slice_clasp {θ₀ : ℝ} (h1 : -(15 / 128) < θ₀) (h2 : θ₀ < 15 / 128) :
    tubeChart '' stageT ∩ {x | x.1 = (θ₀ : Real.Angle)} =
      (tubeChart '' ({(((θ₀ + 3 * π - 3 / 4) / 4 : ℝ) : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2) ∪
        tubeChart '' ({(((θ₀ + 5 * π - 3 / 4) / 4 : ℝ) : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2)) ∪
      (tubeChart '' ({(((9 * π - 3 / 4 - θ₀) / 4 : ℝ) : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2) ∪
        tubeChart '' ({(((7 * π - 3 / 4 - θ₀) / 4 : ℝ) : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2)) := by
  have hπ := pi_gt'
  have hπ4 := pi_lt'
  ext x
  constructor
  · rintro ⟨⟨⟨u, ζ⟩, ⟨-, hζ⟩, rfl⟩, hang⟩
    have hζ' : ‖ζ‖ ≤ 2 := mem_closedBall_zero_iff.1 hζ
    have hu : u = ((sOf u : ℝ) : Real.Angle) := (coe_sOf u).symm
    change (tubeChart (u, ζ)).1 = (θ₀ : Real.Angle) at hang
    rw [hu] at hang ⊢
    rcases sOf_cases u with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
    · rw [tubeChart_arcI_fst a1 a2] at hang
      obtain ⟨b1, b2⟩ := ΘI_mem a1 a2
      rcases coe_eq_cases hang (by linarith) (by linarith) with e | e | e
      · exfalso; linarith
      · exact Or.inl (Or.inl (mem_disk_of_sOf hζ (by unfold ΘI at e; linarith)))
      · exact Or.inl (Or.inr (mem_disk_of_sOf hζ (by unfold ΘI at e; linarith)))
    · obtain ⟨δ, hδ0, hδ1, hδ⟩ := tubeChart_hookA_angle a1 a2 hζ'
      rw [hδ] at hang
      rcases coe_eq_cases hang (by linarith) (by linarith) with e | e | e <;> exfalso <;> linarith
    · rw [tubeChart_arcIII_fst a1 a2] at hang
      obtain ⟨b1, b2⟩ := ΘIII_mem a1 a2
      rcases coe_eq_cases hang (by linarith) (by linarith) with e | e | e
      · exfalso; linarith
      · exact Or.inr (Or.inl (mem_disk_of_sOf hζ (by unfold ΘIII at e; linarith)))
      · exact Or.inr (Or.inr (mem_disk_of_sOf hζ (by unfold ΘIII at e; linarith)))
    · obtain ⟨δ, hδ0, hδ1, hδ⟩ := tubeChart_hookB_angle a1 a2 hζ'
      rw [hδ] at hang
      rcases coe_eq_cases hang (by linarith) (by linarith) with e | e | e <;> exfalso <;> linarith
  · rintro ((h | h) | (h | h))
    · exact arcI_disk_subset_slice (by unfold sW4; linarith) (by unfold sW1; linarith)
        (by unfold ΘI; ring) h
    · exact (arcI_disk_subset_slice (θ₀ := θ₀ + 2 * π) (by unfold sW4; linarith) (by unfold sW1; linarith)
        (by unfold ΘI; ring) h).imp_right fun hx => by
          change _ = ((θ₀ + 2 * π : ℝ) : Real.Angle) at hx
          change _ = (θ₀ : Real.Angle)
          rw [hx, Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
    · exact arcIII_disk_subset_slice (by unfold sW2; linarith) (by unfold sW3; linarith)
        (by unfold ΘIII; ring) h
    · exact (arcIII_disk_subset_slice (θ₀ := θ₀ + 2 * π) (by unfold sW2; linarith) (by unfold sW3; linarith)
        (by unfold ΘIII; ring) h).imp_right fun hx => by
          change _ = ((θ₀ + 2 * π : ℝ) : Real.Angle) at hx
          change _ = (θ₀ : Real.Angle)
          rw [hx, Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]

/-- **Hook-A-range angles** `θA + wtε a`, `0 < a ≤ dmax`: the two arc meridian disks and the exact hook-A slice. -/
theorem slice_hookA {a : ℝ} (ha0 : 0 < a) (ha : a ≤ hookDmax 2) :
    tubeChart '' stageT ∩ {x | x.1 = ((θA + wtε * a : ℝ) : Real.Angle)} =
      (tubeChart '' ({((((θA + wtε * a) + 3 * π - 3 / 4) / 4 : ℝ) : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2) ∪
        tubeChart '' ({(((9 * π - 3 / 4 - (θA + wtε * a)) / 4 : ℝ) : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2)) ∪
      hookAPoint '' hookSlice 2 a := by
  have hπ := pi_gt'
  have hπ4 := pi_lt'
  have hwa : wtε * a ≤ 33 / 4096 := by
    have := hookDmax_le (le_refl (2 : ℝ)); unfold wtε; nlinarith
  have hwa0 : 0 < wtε * a := mul_pos wtε_pos ha0
  have hnw : a < 64 * π := ha.trans_lt (hookDmax_lt_noWrap (le_refl _))
  have himg := hookAPoint_image_hookSlice (le_refl (2 : ℝ)) ha0 hnw
  unfold θA at himg ⊢
  ext x
  constructor
  · rintro ⟨⟨⟨u, ζ⟩, ⟨-, hζ⟩, rfl⟩, hang⟩
    have hζ' : ‖ζ‖ ≤ 2 := mem_closedBall_zero_iff.1 hζ
    have hu : u = ((sOf u : ℝ) : Real.Angle) := (coe_sOf u).symm
    change (tubeChart (u, ζ)).1 = ((15 / 128 + wtε * a : ℝ) : Real.Angle) at hang
    rw [hu] at hang ⊢
    rcases sOf_cases u with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
    · rw [tubeChart_arcI_fst a1 a2] at hang
      obtain ⟨b1, b2⟩ := ΘI_mem a1 a2
      rcases coe_eq_cases hang (by linarith) (by linarith) with e | e | e
      · exfalso; linarith
      · exact Or.inl (Or.inl (mem_disk_of_sOf hζ (by unfold ΘI at e; linarith)))
      · exfalso; linarith
    · right
      rw [himg]
      exact ⟨⟨((sOf u : ℝ), ζ), ⟨⟨sOf u, ⟨a1, a2⟩, rfl⟩, hζ⟩, rfl⟩, hang⟩
    · rw [tubeChart_arcIII_fst a1 a2] at hang
      obtain ⟨b1, b2⟩ := ΘIII_mem a1 a2
      rcases coe_eq_cases hang (by linarith) (by linarith) with e | e | e
      · exfalso; linarith
      · exact Or.inl (Or.inr (mem_disk_of_sOf hζ (by unfold ΘIII at e; linarith)))
      · exfalso; linarith
    · obtain ⟨δ, hδ0, hδ1, hδ⟩ := tubeChart_hookB_angle a1 a2 hζ'
      rw [hδ] at hang
      rcases coe_eq_cases hang (by linarith) (by linarith) with e | e | e <;> exfalso <;> linarith
  · rintro ((h | h) | h)
    · exact arcI_disk_subset_slice (by unfold sW4; linarith) (by unfold sW1; linarith) (by unfold ΘI; ring) h
    · exact arcIII_disk_subset_slice (by unfold sW2; linarith) (by unfold sW3; linarith) (by unfold ΘIII; ring) h
    · rw [himg] at h
      exact ⟨image_mono (hookASource_subset_stageT (le_refl _)) h.1, h.2⟩

/-- **Hook-B-range angles** `θB - wtε a`, `0 < a ≤ dmax`: the two arc meridian disks and the exact hook-B slice. -/
theorem slice_hookB {a : ℝ} (ha0 : 0 < a) (ha : a ≤ hookDmax 2) :
    tubeChart '' stageT ∩ {x | x.1 = ((θB - wtε * a : ℝ) : Real.Angle)} =
      (tubeChart '' ({((((θB - wtε * a) + 5 * π - 3 / 4) / 4 : ℝ) : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2) ∪
        tubeChart '' ({(((7 * π - 3 / 4 - (θB - wtε * a)) / 4 : ℝ) : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2)) ∪
      hookBPoint '' hookSlice 2 a := by
  have hπ := pi_gt'
  have hπ4 := pi_lt'
  have hwa : wtε * a ≤ 33 / 4096 := by
    have := hookDmax_le (le_refl (2 : ℝ)); unfold wtε; nlinarith
  have hwa0 : 0 < wtε * a := mul_pos wtε_pos ha0
  have hnw : a < 64 * π := ha.trans_lt (hookDmax_lt_noWrap (le_refl _))
  have himg := hookBPoint_image_hookSlice (le_refl (2 : ℝ)) ha0 hnw
  unfold θB at himg ⊢
  ext x
  constructor
  · rintro ⟨⟨⟨u, ζ⟩, ⟨-, hζ⟩, rfl⟩, hang⟩
    have hζ' : ‖ζ‖ ≤ 2 := mem_closedBall_zero_iff.1 hζ
    have hu : u = ((sOf u : ℝ) : Real.Angle) := (coe_sOf u).symm
    change (tubeChart (u, ζ)).1 = ((-(15 / 128) - wtε * a : ℝ) : Real.Angle) at hang
    rw [hu] at hang ⊢
    rcases sOf_cases u with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
    · rw [tubeChart_arcI_fst a1 a2] at hang
      obtain ⟨b1, b2⟩ := ΘI_mem a1 a2
      rcases coe_eq_cases hang (by linarith) (by linarith) with e | e | e
      · exfalso; linarith
      · exfalso; linarith
      · exact Or.inl (Or.inl (mem_disk_of_sOf hζ (by unfold ΘI at e; linarith)))
    · obtain ⟨δ, hδ0, hδ1, hδ⟩ := tubeChart_hookA_angle a1 a2 hζ'
      rw [hδ] at hang
      rcases coe_eq_cases hang (by linarith) (by linarith) with e | e | e <;> exfalso <;> linarith
    · rw [tubeChart_arcIII_fst a1 a2] at hang
      obtain ⟨b1, b2⟩ := ΘIII_mem a1 a2
      rcases coe_eq_cases hang (by linarith) (by linarith) with e | e | e
      · exfalso; linarith
      · exfalso; linarith
      · exact Or.inl (Or.inr (mem_disk_of_sOf hζ (by unfold ΘIII at e; linarith)))
    · right
      rw [himg]
      exact ⟨⟨((sOf u : ℝ), ζ), ⟨⟨sOf u, ⟨a1, a2⟩, rfl⟩, hζ⟩, rfl⟩, hang⟩
  · rintro ((h | h) | h)
    · exact (arcI_disk_subset_slice (θ₀ := -(15 / 128) - wtε * a + 2 * π) (by unfold sW4; linarith)
        (by unfold sW1; linarith) (by unfold ΘI; ring) h).imp_right fun hx => by
          change _ = ((-(15 / 128) - wtε * a + 2 * π : ℝ) : Real.Angle) at hx
          change _ = ((-(15 / 128) - wtε * a : ℝ) : Real.Angle)
          rw [hx, Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
    · exact (arcIII_disk_subset_slice (θ₀ := -(15 / 128) - wtε * a + 2 * π) (by unfold sW2; linarith)
        (by unfold sW3; linarith) (by unfold ΘIII; ring) h).imp_right fun hx => by
          change _ = ((-(15 / 128) - wtε * a + 2 * π : ℝ) : Real.Angle) at hx
          change _ = ((-(15 / 128) - wtε * a : ℝ) : Real.Angle)
          rw [hx, Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
    · rw [himg] at h
      exact ⟨image_mono (hookBSource_subset_stageT (le_refl _)) h.1, h.2⟩

/-! ### The two junction angles -/

theorem sW1_le_sW2 : sW1 ≤ sW2 := by unfold sW1 sW2; linarith [pi_gt']
theorem sW3_le_sW4 : sW3 ≤ sW4 + 2 * π := by unfold sW3 sW4; linarith [pi_gt']

/-- On a hook, `d(ζ)·cos φ = 0` forces `φ = ±π/2`. -/
theorem eq_of_hookD_cos_eq_zero {R : ℝ} (hR : R ≤ 2) {φ : ℝ} (h1 : -(π / 2) ≤ φ) (h2 : φ ≤ π / 2) {ζ : ℂ}
    (hζ : ‖ζ‖ ≤ R) (h : hookD ζ * Real.cos φ = 0) : φ = π / 2 ∨ φ = -(π / 2) := by
  have hd := hookD_pos hR hζ
  have hc : Real.cos φ = 0 := by
    rcases mul_eq_zero.1 h with h' | h'
    · exact absurd h' hd.ne'
    · exact h'
  rcases eq_or_lt_of_le h2 with e | e
  · exact Or.inl e
  rcases eq_or_lt_of_le h1 with e' | e'
  · exact Or.inr e'.symm
  exact absurd hc (Real.cos_pos_of_mem_Ioo ⟨e', e⟩).ne'

/-- **The junction angle `θA`**: two arc meridian disks and the two hook-A end disks (`φ = ±π/2`). -/
theorem slice_junctionA :
    tubeChart '' stageT ∩ {x | x.1 = (θA : Real.Angle)} =
      (tubeChart '' ({(((θA + 3 * π - 3 / 4) / 4 : ℝ) : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2) ∪
        tubeChart '' ({(((9 * π - 3 / 4 - θA) / 4 : ℝ) : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2)) ∪
      (tubeChart '' ({(sW1 : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2) ∪
        tubeChart '' ({(sW2 : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2)) := by
  have hπ := pi_gt'
  have hπ4 := pi_lt'
  have hk := κH_pos
  have hm := κH_mul_LH
  unfold θA
  ext x
  constructor
  · rintro ⟨⟨⟨u, ζ⟩, ⟨-, hζ⟩, rfl⟩, hang⟩
    have hζ' : ‖ζ‖ ≤ 2 := mem_closedBall_zero_iff.1 hζ
    have hu : u = ((sOf u : ℝ) : Real.Angle) := (coe_sOf u).symm
    change (tubeChart (u, ζ)).1 = ((15 / 128 : ℝ) : Real.Angle) at hang
    rw [hu] at hang ⊢
    rcases sOf_cases u with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
    · rw [tubeChart_arcI_fst a1 a2] at hang
      obtain ⟨b1, b2⟩ := ΘI_mem a1 a2
      rcases coe_eq_cases hang (by linarith) (by linarith) with e | e | e
      · exfalso; linarith
      · exact Or.inl (Or.inl (mem_disk_of_sOf hζ (by unfold ΘI at e; linarith)))
      · exfalso; linarith
    · obtain ⟨p1, p2⟩ := φA_mem a1 a2
      obtain ⟨o1, o2⟩ := hook_offset_bounds (le_refl (2 : ℝ)) p1 p2 hζ'
      rw [tubeChart_hookA_eq a1 a2] at hang
      change ((θA + wtε * (hookD ζ * Real.cos (φA (sOf u))) : ℝ) : Real.Angle) = _ at hang
      unfold θA at hang
      have hdm := hookDmax_le (le_refl (2 : ℝ))
      rcases coe_eq_cases hang (by unfold wtε; nlinarith) (by unfold wtε; nlinarith) with e | e | e
      · exfalso; unfold wtε at e; nlinarith
      · have hz : hookD ζ * Real.cos (φA (sOf u)) = 0 := by unfold wtε at e; linarith
        rcases eq_of_hookD_cos_eq_zero (le_refl (2 : ℝ)) p1 p2 hζ' hz with f | f
        · refine Or.inr (Or.inl (mem_disk_of_sOf hζ ?_))
          unfold φA at f
          have : sOf u - cA = -(LH / 2) := by
            have h' : κH * (sOf u - cA) = κH * (-(LH / 2)) := by linarith
            exact mul_left_cancel₀ hk.ne' h'
          unfold cA at this; linarith
        · refine Or.inr (Or.inr (mem_disk_of_sOf hζ ?_))
          unfold φA at f
          have : sOf u - cA = LH / 2 := by
            have h' : κH * (sOf u - cA) = κH * (LH / 2) := by linarith
            exact mul_left_cancel₀ hk.ne' h'
          rw [sW2_eq]; linarith
      · exfalso; unfold wtε at e; nlinarith
    · rw [tubeChart_arcIII_fst a1 a2] at hang
      obtain ⟨b1, b2⟩ := ΘIII_mem a1 a2
      rcases coe_eq_cases hang (by linarith) (by linarith) with e | e | e
      · exfalso; linarith
      · exact Or.inl (Or.inr (mem_disk_of_sOf hζ (by unfold ΘIII at e; linarith)))
      · exfalso; linarith
    · obtain ⟨δ, hδ0, hδ1, hδ⟩ := tubeChart_hookB_angle a1 a2 hζ'
      rw [hδ] at hang
      rcases coe_eq_cases hang (by linarith) (by linarith) with e | e | e <;> exfalso <;> linarith
  · rintro ((h | h) | (h | h))
    · exact arcI_disk_subset_slice (by unfold sW4; linarith) (by unfold sW1; linarith) (by unfold ΘI; ring) h
    · exact arcIII_disk_subset_slice (by unfold sW2; linarith) (by unfold sW3; linarith) (by unfold ΘIII; ring) h
    · obtain ⟨⟨u, ζ⟩, ⟨hu, hζ⟩, rfl⟩ := h
      rw [mem_singleton_iff] at hu
      subst hu
      refine ⟨⟨_, ⟨mem_univ _, hζ⟩, rfl⟩, ?_⟩
      show (tubeChart ((sW1 : Real.Angle), ζ)).1 = ((15 / 128 : ℝ) : Real.Angle)
      rw [tubeChart_hookA_eq le_rfl sW1_le_sW2, φA_sW1]
      show ((θA + wtε * (hookD ζ * Real.cos (π / 2)) : ℝ) : Real.Angle) = _
      rw [Real.cos_pi_div_two, mul_zero, mul_zero, add_zero]; rfl
    · obtain ⟨⟨u, ζ⟩, ⟨hu, hζ⟩, rfl⟩ := h
      rw [mem_singleton_iff] at hu
      subst hu
      refine ⟨⟨_, ⟨mem_univ _, hζ⟩, rfl⟩, ?_⟩
      show (tubeChart ((sW2 : Real.Angle), ζ)).1 = ((15 / 128 : ℝ) : Real.Angle)
      rw [tubeChart_hookA_eq sW1_le_sW2 le_rfl, φA_sW2]
      show ((θA + wtε * (hookD ζ * Real.cos (-(π / 2))) : ℝ) : Real.Angle) = _
      rw [Real.cos_neg, Real.cos_pi_div_two, mul_zero, mul_zero, add_zero]; rfl

/-- **The junction angle `θB`**: two arc meridian disks and the two hook-B end disks. -/
theorem slice_junctionB :
    tubeChart '' stageT ∩ {x | x.1 = (θB : Real.Angle)} =
      (tubeChart '' ({(((θB + 5 * π - 3 / 4) / 4 : ℝ) : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2) ∪
        tubeChart '' ({(((7 * π - 3 / 4 - θB) / 4 : ℝ) : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2)) ∪
      (tubeChart '' ({(sW3 : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2) ∪
        tubeChart '' ({((sW4 + 2 * π : ℝ) : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2)) := by
  have hπ := pi_gt'
  have hπ4 := pi_lt'
  have hk := κH_pos
  have hm := κH_mul_LH
  unfold θB
  ext x
  constructor
  · rintro ⟨⟨⟨u, ζ⟩, ⟨-, hζ⟩, rfl⟩, hang⟩
    have hζ' : ‖ζ‖ ≤ 2 := mem_closedBall_zero_iff.1 hζ
    have hu : u = ((sOf u : ℝ) : Real.Angle) := (coe_sOf u).symm
    change (tubeChart (u, ζ)).1 = ((-(15 / 128) : ℝ) : Real.Angle) at hang
    rw [hu] at hang ⊢
    rcases sOf_cases u with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
    · rw [tubeChart_arcI_fst a1 a2] at hang
      obtain ⟨b1, b2⟩ := ΘI_mem a1 a2
      rcases coe_eq_cases hang (by linarith) (by linarith) with e | e | e
      · exfalso; linarith
      · exfalso; linarith
      · exact Or.inl (Or.inl (mem_disk_of_sOf hζ (by unfold ΘI at e; linarith)))
    · obtain ⟨δ, hδ0, hδ1, hδ⟩ := tubeChart_hookA_angle a1 a2 hζ'
      rw [hδ] at hang
      rcases coe_eq_cases hang (by linarith) (by linarith) with e | e | e <;> exfalso <;> linarith
    · rw [tubeChart_arcIII_fst a1 a2] at hang
      obtain ⟨b1, b2⟩ := ΘIII_mem a1 a2
      rcases coe_eq_cases hang (by linarith) (by linarith) with e | e | e
      · exfalso; linarith
      · exfalso; linarith
      · exact Or.inl (Or.inr (mem_disk_of_sOf hζ (by unfold ΘIII at e; linarith)))
    · obtain ⟨p1, p2⟩ := φB_mem a1 a2
      obtain ⟨o1, o2⟩ := hook_offset_bounds (le_refl (2 : ℝ)) p1 p2 hζ'
      rw [tubeChart_hookB_eq a1 a2] at hang
      change ((θB - wtε * (hookD ζ * Real.cos (φB (sOf u))) : ℝ) : Real.Angle) = _ at hang
      unfold θB at hang
      have hdm := hookDmax_le (le_refl (2 : ℝ))
      rcases coe_eq_cases hang (by unfold wtε; nlinarith) (by unfold wtε; nlinarith) with e | e | e
      · exfalso; unfold wtε at e; nlinarith
      · have hz : hookD ζ * Real.cos (φB (sOf u)) = 0 := by unfold wtε at e; linarith
        rcases eq_of_hookD_cos_eq_zero (le_refl (2 : ℝ)) p1 p2 hζ' hz with f | f
        · refine Or.inr (Or.inr (mem_disk_of_sOf hζ ?_))
          unfold φB at f
          have : sOf u - cB = LH / 2 := by
            have h' : κH * (sOf u - cB) = κH * (LH / 2) := by linarith
            exact mul_left_cancel₀ hk.ne' h'
          rw [sW4_eq]; linarith
        · refine Or.inr (Or.inl (mem_disk_of_sOf hζ ?_))
          unfold φB at f
          have : sOf u - cB = -(LH / 2) := by
            have h' : κH * (sOf u - cB) = κH * (-(LH / 2)) := by linarith
            exact mul_left_cancel₀ hk.ne' h'
          unfold cB at this; linarith
      · exfalso; unfold wtε at e; nlinarith
  · rintro ((h | h) | (h | h))
    · exact (arcI_disk_subset_slice (θ₀ := -(15 / 128) + 2 * π) (by unfold sW4; linarith)
        (by unfold sW1; linarith) (by unfold ΘI; ring) h).imp_right fun hx => by
          change _ = ((-(15 / 128) + 2 * π : ℝ) : Real.Angle) at hx
          change _ = ((-(15 / 128) : ℝ) : Real.Angle)
          rw [hx, Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
    · exact (arcIII_disk_subset_slice (θ₀ := -(15 / 128) + 2 * π) (by unfold sW2; linarith)
        (by unfold sW3; linarith) (by unfold ΘIII; ring) h).imp_right fun hx => by
          change _ = ((-(15 / 128) + 2 * π : ℝ) : Real.Angle) at hx
          change _ = ((-(15 / 128) : ℝ) : Real.Angle)
          rw [hx, Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
    · obtain ⟨⟨u, ζ⟩, ⟨hu, hζ⟩, rfl⟩ := h
      rw [mem_singleton_iff] at hu
      subst hu
      refine ⟨⟨_, ⟨mem_univ _, hζ⟩, rfl⟩, ?_⟩
      show (tubeChart ((sW3 : Real.Angle), ζ)).1 = ((-(15 / 128) : ℝ) : Real.Angle)
      rw [tubeChart_hookB_eq le_rfl sW3_le_sW4, φB_sW3]
      show ((θB - wtε * (hookD ζ * Real.cos (-(π / 2))) : ℝ) : Real.Angle) = _
      rw [Real.cos_neg, Real.cos_pi_div_two, mul_zero, mul_zero, sub_zero]; rfl
    · obtain ⟨⟨u, ζ⟩, ⟨hu, hζ⟩, rfl⟩ := h
      rw [mem_singleton_iff] at hu
      subst hu
      refine ⟨⟨_, ⟨mem_univ _, hζ⟩, rfl⟩, ?_⟩
      show (tubeChart (((sW4 + 2 * π : ℝ) : Real.Angle), ζ)).1 = ((-(15 / 128) : ℝ) : Real.Angle)
      rw [tubeChart_hookB_eq sW3_le_sW4 le_rfl, φB_sW4]
      show ((θB - wtε * (hookD ζ * Real.cos (π / 2)) : ℝ) : Real.Angle) = _
      rw [Real.cos_pi_div_two, mul_zero, mul_zero, sub_zero]; rfl

end Poincare4D.BingShrinking.Whitehead
