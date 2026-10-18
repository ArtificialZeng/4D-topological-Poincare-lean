import RelativeFingerPair
import Mathlib.Analysis.Convex.GaugeRescale

/-! An actual embedded Whitney disk for the explicit finger-born pair.
Its two boundary arcs lie on the actual two sheets and its interior misses
both sheets.  This is the standard local pair; no assertion is made about
arbitrary Whitney circles, framing, or a global Whitney move. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.FingerWhitneyDisk
open Set Metric Topology KinkyPlumbing

def lens (s : ℝ) : Set Plane := {z | z.re ^ 2 - s ^ 2 ≤ z.im ∧ z.im ≤ 0}

theorem isClosed_lens (s : ℝ) : IsClosed (lens s) :=
  (isClosed_le ((Complex.continuous_re.pow 2).sub continuous_const)
    Complex.continuous_im).inter (isClosed_le Complex.continuous_im continuous_const)

theorem coordinate_bounds {s : ℝ} (hs : 0 ≤ s) {z : Plane} (hz : z ∈ lens s) :
    |z.re| ≤ s ∧ |z.im| ≤ s ^ 2 := by
  obtain ⟨hlo, hhi⟩ := hz
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · nlinarith [sq_nonneg (z.re + s)]
  · nlinarith [sq_nonneg (z.re - s)]
  · rw [abs_of_nonpos hhi]
    nlinarith [sq_nonneg z.re]

theorem isCompact_lens {s : ℝ} (hs : 0 ≤ s) : IsCompact (lens s) := by
  apply (isCompact_closedBall (0 : Plane) (s + s ^ 2)).of_isClosed_subset (isClosed_lens s)
  intro z hz
  obtain ⟨hr, hi⟩ := coordinate_bounds hs hz
  exact mem_closedBall_zero_iff.mpr ((Complex.norm_le_abs_re_add_abs_im z).trans
    (add_le_add hr hi))

theorem convex_lens (s : ℝ) : Convex ℝ (lens s) := by
  intro x hx y hy a b ha hb hab
  simp only [lens, mem_ofPred_eq, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  change (a * x.re + b * y.re) ^ 2 - s ^ 2 ≤ a * x.im + b * y.im ∧
    a * x.im + b * y.im ≤ 0
  have hvariance : a * x.re ^ 2 + b * y.re ^ 2 - (a * x.re + b * y.re) ^ 2 =
      a * b * (x.re - y.re) ^ 2 := by
    calc
      _ = (a + b) * (a * x.re ^ 2 + b * y.re ^ 2) -
          (a * x.re + b * y.re) ^ 2 := by rw [hab, one_mul]
      _ = _ := by ring
  have hs : a * s ^ 2 + b * s ^ 2 = s ^ 2 := by rw [← add_mul, hab, one_mul]
  constructor
  · nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.re - y.re)),
      mul_nonneg ha (sub_nonneg.mpr hx.1), mul_nonneg hb (sub_nonneg.mpr hy.1)]
  · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx.2)
      (mul_nonpos_of_nonneg_of_nonpos hb hy.2)

theorem strict_subset_interior (s : ℝ) :
    {z : Plane | z.re ^ 2 - s ^ 2 < z.im ∧ z.im < 0} ⊆ interior (lens s) := by
  apply interior_maximal
  · exact fun z hz => ⟨hz.1.le, hz.2.le⟩
  exact (isOpen_lt ((Complex.continuous_re.pow 2).sub continuous_const)
    Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)

theorem interior_lens (s : ℝ) : interior (lens s) =
    {z : Plane | z.re ^ 2 - s ^ 2 < z.im ∧ z.im < 0} := by
  apply subset_antisymm _ (strict_subset_interior s)
  intro z hz
  have hzL := interior_subset hz
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hz)
  have hd : ‖((ε / 2 : ℝ) : Plane) * Complex.I‖ < ε := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    linarith
  constructor
  · by_contra hn
    have he : z.im = z.re ^ 2 - s ^ 2 := le_antisymm (le_of_not_gt hn) hzL.1
    have hm : z - ((ε / 2 : ℝ) : Plane) * Complex.I ∈ ball z ε := by
      rw [mem_ball, dist_eq_norm]
      simpa only [sub_sub_cancel_left, norm_neg] using hd
    have hh := interior_subset (hball hm)
    have hlo := hh.1
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, sub_self] at hlo
    linarith
  · by_contra hn
    have he : z.im = 0 := le_antisymm hzL.2 (le_of_not_gt hn)
    have hm : z + ((ε / 2 : ℝ) : Plane) * Complex.I ∈ ball z ε := by
      rw [mem_ball, dist_eq_norm]
      simpa only [add_sub_cancel_left] using hd
    have hh := interior_subset (hball hm)
    have hhi := hh.2
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, he, zero_add] at hhi
    linarith

theorem frontier_lens (s : ℝ) : frontier (lens s) =
    {z : Plane | z ∈ lens s ∧ (z.im = 0 ∨ z.im = z.re ^ 2 - s ^ 2)} := by
  rw [frontier, (isClosed_lens s).closure_eq, interior_lens]
  ext z
  change (z ∈ lens s ∧ ¬ (z.re ^ 2 - s ^ 2 < z.im ∧ z.im < 0)) ↔ _
  constructor
  · rintro ⟨hz, hn⟩
    refine ⟨hz, ?_⟩
    by_cases hu : z.im = 0
    · exact Or.inl hu
    · exact Or.inr (le_antisymm (le_of_not_gt (fun hl => hn
        ⟨hl, lt_of_le_of_ne hz.2 hu⟩)) hz.1)
  · rintro ⟨hz, h | h⟩
    · exact ⟨hz, fun hi => hi.2.ne h⟩
    · exact ⟨hz, fun hi => hi.1.ne' h⟩

theorem interior_lens_nonempty {s : ℝ} (hs : 0 < s) : (interior (lens s)).Nonempty := by
  refine ⟨((-s ^ 2 / 2 : ℝ) : Plane) * Complex.I, strict_subset_interior s ?_⟩
  change _ < _ ∧ _ < _
  norm_num only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, zero_sub, zero_add,
    zero_pow, OfNat.ofNat_ne_zero]
  constructor <;> nlinarith [sq_pos_of_pos hs]

theorem exists_straightening {s : ℝ} (hs : 0 < s) :
    ∃ H : Plane ≃ₜ Plane, H '' interior (lens s) = ball 0 1 ∧
      H '' lens s = closedBall 0 1 ∧ H '' frontier (lens s) = sphere 0 1 := by
  obtain ⟨H, hi, hH, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_lens s) (interior_lens_nonempty hs) (isCompact_lens hs.le).isBounded
  exact ⟨H, hi, (isClosed_lens s).closure_eq ▸ hH, hf⟩

/-- The domain is a genuine closed two-disk, proved using its convex geometry. -/
def diskCoordinates {s : ℝ} (hs : 0 < s) :
    lens s ≃ₜ closedBall (0 : Plane) 1 :=
  ((exists_straightening hs).choose.image (lens s)).trans
    (Homeomorph.setCongr (exists_straightening hs).choose_spec.2.1)

def planeInclusion (z : Plane) : Ambient := ((z.re : Plane), (z.im : Plane))

theorem continuous_planeInclusion : Continuous planeInclusion :=
  (Complex.continuous_ofReal.comp Complex.continuous_re).prodMk
    (Complex.continuous_ofReal.comp Complex.continuous_im)

theorem isClosedEmbedding_planeInclusion : IsClosedEmbedding planeInclusion := by
  let inverse : Ambient → Plane := fun p => (p.1.re : Plane) + (p.2.re : Plane) * Complex.I
  have hi : Function.LeftInverse inverse planeInclusion := by
    intro z
    exact Complex.ext (by simp [inverse, planeInclusion]) (by simp [inverse, planeInclusion])
  apply hi.isClosedEmbedding _ continuous_planeInclusion
  exact (Complex.continuous_ofReal.comp (Complex.continuous_re.comp continuous_fst)).add
    ((Complex.continuous_ofReal.comp (Complex.continuous_re.comp continuous_snd)).mul
      continuous_const)

private def splitCoordinates (p : Ambient) : Ambient :=
  ((p.1.re : Plane) + (p.2.re : Plane) * Complex.I,
    (p.1.im : Plane) + (p.2.im : Plane) * Complex.I)

private theorem splitCoordinates_involutive : Function.Involutive splitCoordinates := by
  intro p
  apply Prod.ext <;> apply Complex.ext <;> simp [splitCoordinates]

private theorem continuous_splitCoordinates : Continuous splitCoordinates :=
  ((Complex.continuous_ofReal.comp (Complex.continuous_re.comp continuous_fst)).add
    ((Complex.continuous_ofReal.comp (Complex.continuous_re.comp continuous_snd)).mul
      continuous_const)).prodMk
    ((Complex.continuous_ofReal.comp (Complex.continuous_im.comp continuous_fst)).add
      ((Complex.continuous_ofReal.comp (Complex.continuous_im.comp continuous_snd)).mul
        continuous_const))

/-- A whole ambient normal-coordinate homeomorphism for the disk. This
trivializes its normal bundle; it does not identify the Whitney boundary
framing determined by the two intersecting sheets. -/
def neighborhood : Ambient ≃ₜ Ambient where
  toFun := splitCoordinates
  invFun := splitCoordinates
  left_inv := splitCoordinates_involutive
  right_inv := splitCoordinates_involutive
  continuous_toFun := continuous_splitCoordinates
  continuous_invFun := continuous_splitCoordinates

theorem neighborhood_zero (z : Plane) : neighborhood (z, 0) = planeInclusion z := by
  simp [neighborhood, splitCoordinates, planeInclusion]

theorem neighborhood_whole_normal (z w : Plane) : neighborhood (z, w) =
    ((z.re : Plane) + (w.re : Plane) * Complex.I,
      (z.im : Plane) + (w.im : Plane) * Complex.I) := rfl

def disk (s : ℝ) : lens s → Ambient := fun z => planeInclusion z

theorem isClosedEmbedding_disk (s : ℝ) : IsClosedEmbedding (disk s) :=
  isClosedEmbedding_planeInclusion.comp (isClosed_lens s).isClosedEmbedding_subtypeVal

def fromUnitDisk {s : ℝ} (hs : 0 < s) : closedBall (0 : Plane) 1 → Ambient :=
  disk s ∘ (diskCoordinates hs).symm

theorem isClosedEmbedding_fromUnitDisk {s : ℝ} (hs : 0 < s) :
    IsClosedEmbedding (fromUnitDisk hs) :=
  (isClosedEmbedding_disk s).comp (diskCoordinates hs).symm.isClosedEmbedding

/-- The entire upper boundary arc is on the fixed sheet. -/
theorem upper_arc (x : ℝ) : planeInclusion (x : Plane) = leftBranch (x : Plane) := by
  simp [planeInclusion, leftBranch]

/-- The entire lower boundary arc is on the moving sheet. -/
theorem lower_arc (s x : ℝ) :
    planeInclusion ((x : Plane) + ((x ^ 2 - s ^ 2 : ℝ) : Plane) * Complex.I) =
      FingerPair.sheet (s ^ 2) (x : Plane) := by
  simp only [planeInclusion, FingerPair.sheet, FingerPair.normal,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  simp

theorem mem_fixed_iff (z : Plane) :
    planeInclusion z ∈ range (leftBranch : Plane → Ambient) ↔ z.im = 0 := by
  constructor
  · rintro ⟨v, hv⟩
    have hi := congrArg (fun p : Ambient => p.2.re) hv
    simpa [planeInclusion, leftBranch] using hi.symm
  · intro h
    refine ⟨(z.re : Plane), ?_⟩
    simp [planeInclusion, leftBranch, h]

theorem mem_moving_iff (s : ℝ) (z : Plane) :
    planeInclusion z ∈ range (FingerPair.sheet (s ^ 2)) ↔ z.im = z.re ^ 2 - s ^ 2 := by
  constructor
  · rintro ⟨v, hv⟩
    have hb : v = (z.re : Plane) := congrArg Prod.fst hv
    have hi := congrArg (fun p : Ambient => p.2.re) hv
    simpa only [FingerPair.sheet, FingerPair.normal, planeInclusion, hb,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero] using hi.symm
  · intro h
    refine ⟨(z.re : Plane), ?_⟩
    simp [planeInclusion, FingerPair.sheet, FingerPair.normal, h]

/-- The open lens has no further intersections with either sheet. -/
theorem interior_disjoint_sheets {s : ℝ} {z : Plane}
    (hz : z.re ^ 2 - s ^ 2 < z.im ∧ z.im < 0) :
    planeInclusion z ∉ range (leftBranch : Plane → Ambient) ∪
      range (FingerPair.sheet (s ^ 2)) := by
  simp only [mem_union, mem_fixed_iff, mem_moving_iff, not_or]
  exact ⟨ne_of_lt hz.2, ne_of_gt hz.1⟩

theorem lower_arc_relative {s : ℝ} (hs : s < 1 / 64) {x : ℝ} (hx : |x| ≤ s) :
    planeInclusion ((x : Plane) + ((x ^ 2 - s ^ 2 : ℝ) : Plane) * Complex.I) =
      RelativeFingerPair.sheet (s ^ 2) (x : Plane) := by
  rw [lower_arc]
  change ((x : Plane), FingerPair.normal (s ^ 2) (x : Plane)) =
    ((x : Plane), RelativeFingerPair.normal (s ^ 2) (x : Plane))
  exact congrArg (fun w : Plane => ((x : Plane), w))
    (RelativeFingerPair.normal_eq_polynomial
      (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hx.trans hs.le)).symm

/-- Exact intersection with the cutoff family, including every point of
the transition region of its source. -/
theorem mem_relative_moving_iff {s : ℝ} (hs0 : 0 < s) (hs : s < 1 / 64)
    {z : Plane} (hz : z ∈ lens s) :
    planeInclusion z ∈ range (RelativeFingerPair.sheet (s ^ 2)) ↔
      z.im = z.re ^ 2 - s ^ 2 := by
  have hnorm : ‖(z.re : Plane)‖ ≤ 1 / 64 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using
      ((coordinate_bounds hs0.le hz).1.trans hs.le)
  have he : RelativeFingerPair.sheet (s ^ 2) (z.re : Plane) =
      FingerPair.sheet (s ^ 2) (z.re : Plane) :=
    congrArg (fun w : Plane => ((z.re : Plane), w))
      (RelativeFingerPair.normal_eq_polynomial hnorm)
  constructor
  · rintro ⟨v, hv⟩
    have hb : v = (z.re : Plane) := congrArg Prod.fst hv
    subst v
    rw [he] at hv
    exact (mem_moving_iff s z).mp ⟨_, hv⟩
  · intro h
    obtain ⟨v, hv⟩ := (mem_moving_iff s z).mpr h
    have hb : v = (z.re : Plane) := congrArg Prod.fst hv
    subst v
    exact ⟨_, he.trans hv⟩

/-- The whole closed disk meets the two sheets exactly on its whole
boundary. This includes both corners where the sheets intersect. -/
theorem disk_meets_relative_sheets_iff_frontier {s : ℝ} (hs0 : 0 < s)
    (hs : s < 1 / 64) (z : lens s) :
    disk s z ∈ range (leftBranch : Plane → Ambient) ∪
      range (RelativeFingerPair.sheet (s ^ 2)) ↔ (z : Plane) ∈ frontier (lens s) := by
  change planeInclusion z ∈ _ ↔ _
  rw [mem_union, mem_fixed_iff, mem_relative_moving_iff hs0 hs z.2, frontier_lens]
  exact ⟨fun h => ⟨z.2, h⟩, fun h => h.2⟩

theorem interior_disjoint_relative_sheets {s : ℝ} (hs0 : 0 < s)
    (hs : s < 1 / 64) {z : Plane} (hz : z ∈ interior (lens s)) :
    planeInclusion z ∉ range (leftBranch : Plane → Ambient) ∪
      range (RelativeFingerPair.sheet (s ^ 2)) := by
  rw [interior_lens] at hz
  simp only [mem_union, mem_fixed_iff,
    mem_relative_moving_iff hs0 hs (show z ∈ lens s from ⟨hz.1.le, hz.2.le⟩), not_or]
  exact ⟨ne_of_lt hz.2, ne_of_gt hz.1⟩

end Poincare4D.CoreReembedding.FingerWhitneyDisk
