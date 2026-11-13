import SSLeafPow
import SSLeafCrossing
import SSLeafFields

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff
namespace Poincare4D.SSRimCharts
open SmoothStageLead
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage)
open GlobalSelfPlumbing (Ambient)
variable {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m}

/-- The ambient open restrictions in addition to the model and phase window. -/
def rimExtra (C : SeamCollar B s) (θ : ℝ) : Set Ambient :=
  {q | s.delta - C.ε < ‖q.2‖ ∧ q.2 * (Circle.exp (-θ) : ℂ) ∈ Complex.slitPlane}

def rimSrc (C : SeamCollar B s) (τ θ : ℝ) : Set Ambient :=
  (seamModel s.delta C.ε ∩ phaseWindow τ) ∩ rimExtra C θ

theorem rimSrc_model (C : SeamCollar B s) (τ θ : ℝ) :
    rimSrc C τ θ ⊆ seamModel s.delta C.ε ∩ phaseWindow τ := fun _ h => h.1

theorem isOpen_rimExtra (C : SeamCollar B s) (θ : ℝ) : IsOpen (rimExtra C θ) := by
  change IsOpen ({q : Ambient | s.delta - C.ε < ‖q.2‖} ∩
    ((fun q : Ambient => q.2 * (Circle.exp (-θ) : ℂ)) ⁻¹' Complex.slitPlane))
  exact (isOpen_lt continuous_const (by fun_prop)).inter
    (Complex.isOpen_slitPlane.preimage (by fun_prop))

theorem rimSrc_relative_open (C : SeamCollar B s) (τ θ : ℝ) :
    IsOpen {q : (seamModel s.delta C.ε ∩ phaseWindow τ : Set Ambient) | (q : Ambient) ∈ rimSrc C τ θ} := by
  have he : {q : (seamModel s.delta C.ε ∩ phaseWindow τ : Set Ambient) | (q : Ambient) ∈ rimSrc C τ θ} =
      Subtype.val ⁻¹' rimExtra C θ := by
    ext q; exact and_iff_right q.property
  rw [he]
  exact (isOpen_rimExtra C θ).preimage continuous_subtype_val

def rimMap (C : SeamCollar B s) (τ θ : ℝ) (q : rimSrc C τ θ) : Stage T m := C.Γ q

theorem rimMap_openEmbedding (C : SeamCollar B s) (τ θ : ℝ) :
    IsOpenEmbedding (rimMap C τ θ) :=
  (C.emb τ).comp (IsOpenEmbedding.inclusion (rimSrc_model C τ θ) (rimSrc_relative_open C τ θ))

theorem rimSrc_covers_rim (C : SeamCollar B s) {q : Ambient}
    (hq : q ∈ seamModel s.delta C.ε) (hz : ‖q.2‖ = s.delta) :
    q ∈ rimSrc C q.1.re q.2.arg := by
  have hd : 0 < s.delta := lt_trans C.ε_pos C.ε_lt
  refine ⟨⟨hq, ?_⟩, ?_, SSLeafFields.rotate_mem_slitPlane ?_⟩
  · change |q.1.re - q.1.re| < 1 / 4
    norm_num
  · rw [hz]; linarith [C.ε_pos]
  · exact norm_pos_iff.mp (hz ▸ hd)

theorem rimSrc_normal_ne_zero (C : SeamCollar B s) {τ θ : ℝ} {q : Ambient}
    (hq : q ∈ rimSrc C τ θ) : q.2 ≠ 0 := by
  have hp : 0 < ‖q.2‖ := lt_trans (sub_pos.mpr C.ε_lt) hq.2.1
  exact norm_pos_iff.mp hp

theorem continuousOn_argNear (θ : ℝ) :
    ContinuousOn (argNear θ) {z | z * (Circle.exp (-θ) : ℂ) ∈ Complex.slitPlane} := by
  intro z hz
  have hc : ContinuousAt (fun z : ℂ => z * (Circle.exp (-θ) : ℂ)) z := by fun_prop
  change ContinuousWithinAt (fun z : ℂ => θ + Complex.arg (z * (Circle.exp (-θ) : ℂ))) _ z
  have ha : ContinuousAt (fun z : ℂ => Complex.arg (z * (Circle.exp (-θ) : ℂ))) z :=
    (Complex.continuousAt_arg hz).comp (f := fun z : ℂ => z * (Circle.exp (-θ) : ℂ)) hc
  exact (continuousAt_const.add ha).continuousWithinAt


theorem rimSrc_nonempty (C : SeamCollar B s) (τ θ : ℝ) : Nonempty (rimSrc C τ θ) := by
  have hd : 0 < s.delta := lt_trans C.ε_pos C.ε_lt
  have hn : ‖(s.delta : ℂ) * (Circle.exp θ : ℂ)‖ = s.delta := by
    simp [abs_of_pos hd]
  have he : ((s.delta : ℂ) * (Circle.exp θ : ℂ)) * (Circle.exp (-θ) : ℂ) = s.delta := by
    rw [Circle.coe_exp, Circle.coe_exp, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
      mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]
  refine ⟨⟨((τ : ℂ), (s.delta : ℂ) * (Circle.exp θ : ℂ)), ?_⟩⟩
  change (((|(τ : ℂ).im| < C.ε ∧ ‖(s.delta : ℂ) * (Circle.exp θ : ℂ)‖ < s.delta + C.ε ∧
    ((τ : ℂ).im ≤ 0 ∨ ‖(s.delta : ℂ) * (Circle.exp θ : ℂ)‖ ≤ s.delta)) ∧
    |(τ : ℂ).re - τ| < 1 / 4) ∧
    s.delta - C.ε < ‖(s.delta : ℂ) * (Circle.exp θ : ℂ)‖ ∧
    ((s.delta : ℂ) * (Circle.exp θ : ℂ)) * (Circle.exp (-θ) : ℂ) ∈ Complex.slitPlane)
  rw [hn, he]
  refine ⟨⟨⟨by simpa using C.ε_pos, by linarith [C.ε_pos], Or.inr le_rfl⟩, by norm_num⟩,
    by linarith [C.ε_pos], ?_⟩
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hd))

/-- The topological chart into the rim-source subtype, before identifying it with an open subset of H4. -/
def rimModelChart (C : SeamCollar B s) (τ θ : ℝ) :
    OpenPartialHomeomorph (Stage T m) (rimSrc C τ θ) :=
  haveI := rimSrc_nonempty C τ θ
  ((rimMap_openEmbedding C τ θ).toOpenPartialHomeomorph (rimMap C τ θ)).symm

theorem rimModelChart_source (C : SeamCollar B s) (τ θ : ℝ) :
    (rimModelChart C τ θ).source = C.Γ '' rimSrc C τ θ := by
  have := rimSrc_nonempty C τ θ
  simp only [rimModelChart, OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target]
  ext x
  exact ⟨fun ⟨q, h⟩ => ⟨q, q.property, h⟩, fun ⟨q, hq, h⟩ => ⟨⟨q, hq⟩, h⟩⟩

theorem rimModelChart_target (C : SeamCollar B s) (τ θ : ℝ) :
    (rimModelChart C τ θ).target = univ := by
  have := rimSrc_nonempty C τ θ
  simp [rimModelChart, IsOpenEmbedding.toOpenPartialHomeomorph_source]

theorem rimModelChart_apply (C : SeamCollar B s) (τ θ : ℝ) (q : rimSrc C τ θ) :
    rimModelChart C τ θ (C.Γ q) = q := by
  have := rimSrc_nonempty C τ θ
  exact ((rimMap_openEmbedding C τ θ).toOpenPartialHomeomorph (rimMap C τ θ)).left_inv (x := q)
    (by simp [IsOpenEmbedding.toOpenPartialHomeomorph_source])


/-- The upper-half-plane description of the sector by a linear inequality. -/
theorem upper_arg_le_iff {z : ℂ} (hz : z ≠ 0) (hi : 0 ≤ z.im) :
    z.arg ≤ 3 * Real.pi / 4 ↔ 0 ≤ z.re + z.im := by
  let r : ℂ := Circle.exp (-(Real.pi / 4))
  have hr : r.arg = -(Real.pi / 4) :=
    Circle.arg_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hr0 : r ≠ 0 := by simp [r, Circle.coe_exp, Complex.exp_ne_zero]
  have ha : (z * r).arg = z.arg - Real.pi / 4 := by
    rw [(Complex.arg_mul_eq_add_arg_iff hz hr0).mpr ?_, hr]
    ring
    rw [hr]
    exact ⟨by linarith [Complex.arg_nonneg_iff.mpr hi, Real.pi_pos],
      by linarith [Complex.arg_le_pi z, Real.pi_pos]⟩
  have hre : (z * r).re = (z.re + z.im) * (Real.sqrt 2 / 2) := by
    change (z * (Circle.exp (-(Real.pi / 4)) : ℂ)).re = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I]
    simp [Complex.mul_re, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  have him : (z * r).im = (z.im - z.re) * (Real.sqrt 2 / 2) := by
    change (z * (Circle.exp (-(Real.pi / 4)) : ℂ)).im = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I]
    simp [Complex.mul_im, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  have hs : 0 < Real.sqrt 2 / 2 := by positivity
  have hh := Complex.arg_le_pi_div_two_iff (z := z * r)
  rw [ha, hre, him] at hh
  constructor
  · intro h
    have h' : z.arg - Real.pi / 4 ≤ Real.pi / 2 := by linarith
    rcases hh.mp h' with h0 | h0
    · exact nonneg_of_mul_nonneg_left h0 hs
    · have : z.im - z.re < 0 := neg_of_mul_neg_left h0 hs.le
      linarith
  · intro h
    have h' := hh.mpr (Or.inl (mul_nonneg h hs.le))
    linarith

/-- A Cartesian description of the 270 degree sector, including its vertex. -/
theorem sector_iff {z : ℂ} : z ∈ SSLeafPow.sector ↔ 0 ≤ z.re + |z.im| := by
  by_cases hz : z = 0
  · subst z; simp [SSLeafPow.sector]
  change (z = 0 ∨ |z.arg| ≤ 3 * Real.pi / 4) ↔ _
  rw [or_iff_right hz]
  by_cases hi : 0 ≤ z.im
  · rw [abs_of_nonneg (Complex.arg_nonneg_iff.mpr hi), abs_of_nonneg hi]
    exact upper_arg_le_iff hz hi
  · have hi' : z.im < 0 := lt_of_not_ge hi
    have hz' : star z ≠ 0 := by simpa using hz
    have hi'' : 0 ≤ (star z).im := by simpa using hi'.le
    have he : |(star z).arg| = |z.arg| := by
      rw [Complex.arg_of_im_nonneg_of_ne_zero hi'' hz', Complex.arg_of_im_neg hi']
      simp
    have ha : 0 ≤ (star z).arg := Complex.arg_nonneg_iff.mpr hi''
    rw [← he, abs_of_nonneg ha, abs_of_neg hi']
    simpa using upper_arg_le_iff hz' hi''


def rotateNormal (v : ℂ) : ℂ := -v * (Circle.exp (-(Real.pi / 4)) : ℂ)

theorem rotateNormal_re (v : ℂ) :
    (rotateNormal v).re = -(v.re + v.im) * (Real.sqrt 2 / 2) := by
  unfold rotateNormal
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I]
  simp [Complex.mul_re, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

theorem rotateNormal_im (v : ℂ) :
    (rotateNormal v).im = (v.re - v.im) * (Real.sqrt 2 / 2) := by
  unfold rotateNormal
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I]
  simp [Complex.mul_im, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

theorem rotateNormal_sector (v : ℂ) :
    rotateNormal v ∈ SSLeafPow.sector ↔ v.im ≤ 0 ∨ v.re ≤ 0 := by
  have hs : 0 < Real.sqrt 2 / 2 := by positivity
  rw [sector_iff, rotateNormal_re, rotateNormal_im, abs_mul, abs_of_pos hs]
  rw [show -(v.re + v.im) * (Real.sqrt 2 / 2) + |v.re - v.im| * (Real.sqrt 2 / 2) =
    (-(v.re + v.im) + |v.re - v.im|) * (Real.sqrt 2 / 2) by ring,
    mul_nonneg_iff_of_pos_right hs]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have hh : |v.re - v.im| < v.re + v.im := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  · rintro (h | h)
    · linarith [le_abs_self (v.re - v.im)]
    · linarith [neg_le_abs (v.re - v.im)]

/-- The actual normal coordinate used by the proposed rim chart. -/
def forwardNormal (δ : ℝ) (q : Ambient) : ℂ :=
  rotateNormal ((‖q.2‖ - δ : ℝ) + (q.1.im : ℂ) * Complex.I)

theorem forwardNormal_mem_sector (C : SeamCollar B s) {q : Ambient}
    (hq : q ∈ seamModel s.delta C.ε) : forwardNormal s.delta q ∈ SSLeafPow.sector := by
  rw [forwardNormal, rotateNormal_sector]
  simpa using hq.2.2


def polar (r a : ℝ) : ℂ := (r : ℂ) * (Circle.exp a : ℂ)

theorem norm_polar {r : ℝ} (hr : 0 ≤ r) (a : ℝ) : ‖polar r a‖ = r := by
  simp [polar, abs_of_nonneg hr]

theorem polar_rotate (r a θ : ℝ) :
    polar r a * (Circle.exp (-θ) : ℂ) = polar r (a - θ) := by
  unfold polar
  rw [mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, sub_eq_add_neg]

theorem polar_argNear {r : ℝ} (hr : 0 < r) {a θ : ℝ} (ha : |a - θ| < Real.pi) :
    argNear θ (polar r a) = a := by
  unfold argNear
  rw [polar_rotate, polar, Complex.arg_real_mul _ hr,
    Circle.arg_exp (abs_lt.mp ha).1 (abs_lt.mp ha).2.le]
  ring

theorem polar_reconstruct (θ : ℝ) (z : ℂ) : polar ‖z‖ (argNear θ z) = z := by
  have hrot : (Circle.exp (-θ) : ℂ) ≠ 0 := by simp [Circle.coe_exp, Complex.exp_ne_zero]
  apply mul_right_cancel₀ hrot
  rw [polar_rotate, show argNear θ z - θ = Complex.arg (z * (Circle.exp (-θ) : ℂ)) by
    simp [argNear]]
  simpa [polar, Circle.coe_exp] using Complex.norm_mul_exp_arg_mul_I (z * (Circle.exp (-θ) : ℂ))

theorem rotation_pair :
    (Circle.exp (-(Real.pi / 4)) : ℂ) * (Circle.exp (Real.pi / 4) : ℂ) = 1 := by
  rw [← Circle.coe_mul, ← Circle.exp_add]
  simp

/-- The proposed inverse normal coordinate, before reconstructing polar coordinates. -/
def inverseNormal (h : H4) : ℂ :=
  -SSLeafPow.pow32 ((h.val 0 : ℂ) + (h.val 2 : ℂ) * Complex.I) *
    (Circle.exp (Real.pi / 4) : ℂ)

@[fun_prop] theorem continuous_inverseNormal : Continuous inverseNormal := by
  have hw : Continuous (fun h : H4 => (h.val 0 : ℂ) + (h.val 2 : ℂ) * Complex.I) := by fun_prop
  have hp : Continuous (fun h : H4 => SSLeafPow.pow32 ((h.val 0 : ℂ) + (h.val 2 : ℂ) * Complex.I)) := by
    apply continuous_iff_continuousAt.mpr
    intro h
    apply (SSLeafPow.continuousAt_pow32 ?_).comp hw.continuousAt
    change 0 ≤ ((h.val 0 : ℂ) + (h.val 2 : ℂ) * Complex.I).re
    simpa using h.property
  exact hp.neg.mul continuous_const


theorem rotate_inverseNormal (h : H4) :
    rotateNormal (inverseNormal h) = SSLeafPow.pow32 ((h.val 0 : ℂ) + (h.val 2 : ℂ) * Complex.I) := by
  unfold rotateNormal inverseNormal
  calc
    _ = SSLeafPow.pow32 ((h.val 0 : ℂ) + (h.val 2 : ℂ) * Complex.I) *
      ((Circle.exp (-(Real.pi / 4)) : ℂ) * (Circle.exp (Real.pi / 4) : ℂ)) := by ring
    _ = _ := by rw [rotation_pair, mul_one]

/-- The proposed inverse expressed entirely in the two complex model coordinates. -/
def inverseModel (δ : ℝ) (h : H4) : Ambient :=
  ((h.val 1 : ℂ) + ((inverseNormal h).im : ℂ) * Complex.I,
    ((δ + (inverseNormal h).re : ℝ) : ℂ) * (Circle.exp (h.val 3) : ℂ))

@[fun_prop] theorem continuous_inverseModel (δ : ℝ) : Continuous (inverseModel δ) := by
  have he (i : Fin 4) : Continuous (fun h : H4 => h.val i) := by fun_prop
  have hr : Continuous (fun h : H4 => (inverseNormal h).re) :=
    Complex.continuous_re.comp continuous_inverseNormal
  have hi : Continuous (fun h : H4 => (inverseNormal h).im) :=
    Complex.continuous_im.comp continuous_inverseNormal
  exact ((Complex.continuous_ofReal.comp (he 1)).add
    ((Complex.continuous_ofReal.comp hi).mul continuous_const)).prodMk
      ((Complex.continuous_ofReal.comp (continuous_const.add hr)).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (he 3)).mul continuous_const)))

/-- Continuity of the Stage-valued inverse on any verified target.
Target membership is an explicit hypothesis; this is not a chart construction. -/
theorem continuousOn_inverse (C : SeamCollar B s) (τ : ℝ) (U : Set H4)
    (hU : MapsTo (inverseModel s.delta) U (seamModel s.delta C.ε ∩ phaseWindow τ)) :
    ContinuousOn (fun h => C.Γ (inverseModel s.delta h)) U := by
  let f : U → (seamModel s.delta C.ε ∩ phaseWindow τ : Set Ambient) :=
    fun h => ⟨inverseModel s.delta h, hU h.property⟩
  have hf : Continuous f := ((continuous_inverseModel s.delta).comp continuous_subtype_val).subtype_mk _
  rw [continuousOn_iff_continuous_domRestrict]
  exact (C.emb τ).continuous.comp hf


def rimValue (C : SeamCollar B s) (τ θ : ℝ) (q : rimSrc C τ θ) : H4 :=
  let w := SSLeafPow.pow23 (forwardNormal s.delta q)
  ⟨!₂[w.re, q.val.1.re, w.im, argNear θ q.val.2], by
    simpa [SSLeafPow.halfPlane] using SSLeafPow.pow23_mem (forwardNormal_mem_sector C q.property.1.1)⟩

theorem inverseNormal_rimValue (C : SeamCollar B s) (τ θ : ℝ) (q : rimSrc C τ θ) :
    inverseNormal (rimValue C τ θ q) = (‖q.val.2‖ - s.delta : ℝ) + (q.val.1.im : ℂ) * Complex.I := by
  change -SSLeafPow.pow32 (((SSLeafPow.pow23 (forwardNormal s.delta q)).re : ℂ) +
    ((SSLeafPow.pow23 (forwardNormal s.delta q)).im : ℂ) * Complex.I) * _ = _
  rw [Complex.re_add_im, SSLeafPow.pow32_pow23 (forwardNormal_mem_sector C q.property.1.1)]
  unfold forwardNormal rotateNormal
  calc
    _ = ((‖q.val.2‖ - s.delta : ℝ) + (q.val.1.im : ℂ) * Complex.I) *
      ((Circle.exp (-(Real.pi / 4)) : ℂ) * (Circle.exp (Real.pi / 4) : ℂ)) := by ring
    _ = _ := by rw [rotation_pair, mul_one]

def rimTarget (C : SeamCollar B s) (τ θ : ℝ) : Set H4 :=
  {h | |(inverseNormal h).im| < C.ε ∧ |(inverseNormal h).re| < C.ε ∧
    |h.val 1 - τ| < 1 / 4 ∧ |h.val 3 - θ| < Real.pi}

theorem isOpen_rimTarget (C : SeamCollar B s) (τ θ : ℝ) : IsOpen (rimTarget C τ θ) := by
  change IsOpen ({h : H4 | |(inverseNormal h).im| < C.ε} ∩
    ({h : H4 | |(inverseNormal h).re| < C.ε} ∩
      ({h : H4 | |h.val 1 - τ| < 1 / 4} ∩ {h : H4 | |h.val 3 - θ| < Real.pi})))
  apply IsOpen.inter (isOpen_lt ((Complex.continuous_im.comp continuous_inverseNormal).abs) continuous_const)
  apply IsOpen.inter (isOpen_lt ((Complex.continuous_re.comp continuous_inverseNormal).abs) continuous_const)
  exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)

theorem rimValue_mem_target (C : SeamCollar B s) (τ θ : ℝ) (q : rimSrc C τ θ) :
    rimValue C τ θ q ∈ rimTarget C τ θ := by
  have hq := q.property
  have hi : |q.val.1.im| < C.ε := hq.1.1.1
  have hn : |‖q.val.2‖ - s.delta| < C.ε := abs_lt.mpr ⟨by linarith [hq.2.1], by linarith [hq.1.1.2.1]⟩
  have ha : |argNear θ q.val.2 - θ| < Real.pi := by
    change |θ + (q.val.2 * (Circle.exp (-θ) : ℂ)).arg - θ| < Real.pi
    rw [add_sub_cancel_left]
    exact abs_lt.mpr ⟨Complex.neg_pi_lt_arg _,
      lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hq.2.2)⟩
  change |(inverseNormal (rimValue C τ θ q)).im| < C.ε ∧
    |(inverseNormal (rimValue C τ θ q)).re| < C.ε ∧ |q.val.1.re - τ| < 1 / 4 ∧
      |argNear θ q.val.2 - θ| < Real.pi
  rw [inverseNormal_rimValue]
  simpa [phaseWindow] using And.intro hi (And.intro hn (And.intro hq.1.2 ha))

theorem polar_mem_slitPlane {r a : ℝ} (hr : 0 < r) (ha : |a| < Real.pi) :
    polar r a ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff_arg.mpr
  have harg : (polar r a).arg = a := by
    rw [polar, Complex.arg_real_mul _ hr, Circle.arg_exp (abs_lt.mp ha).1 (abs_lt.mp ha).2.le]
  refine ⟨?_, norm_pos_iff.mp (by rw [norm_polar hr.le]; exact hr)⟩
  rw [harg]
  exact (abs_lt.mp ha).2.ne

theorem inverseModel_mem_source (C : SeamCollar B s) (τ θ : ℝ) {h : H4}
    (hh : h ∈ rimTarget C τ θ) : inverseModel s.delta h ∈ rimSrc C τ θ := by
  have hr : 0 < s.delta + (inverseNormal h).re := by
    linarith [(abs_lt.mp hh.2.1).1, C.ε_lt]
  have hn : ‖(inverseModel s.delta h).2‖ = s.delta + (inverseNormal h).re :=
    norm_polar hr.le _
  have him : (inverseModel s.delta h).1.im = (inverseNormal h).im := by simp [inverseModel]
  have hre : (inverseModel s.delta h).1.re = h.val 1 := by simp [inverseModel]
  have hw : SSLeafPow.pow32 ((h.val 0 : ℂ) + (h.val 2 : ℂ) * Complex.I) ∈ SSLeafPow.sector :=
    SSLeafPow.pow32_mem (by simpa [SSLeafPow.halfPlane] using h.property)
  rw [← rotate_inverseNormal, rotateNormal_sector] at hw
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · simpa [him] using hh.1
  · rw [hn]; linarith [(abs_lt.mp hh.2.1).2]
  · rw [him, hn]
    simpa only [add_le_iff_nonpos_right] using hw
  · simpa [phaseWindow, hre] using hh.2.2.1
  · rw [hn]; linarith [(abs_lt.mp hh.2.1).1]
  · change polar (s.delta + (inverseNormal h).re) (h.val 3) * (Circle.exp (-θ) : ℂ) ∈ Complex.slitPlane
    rw [polar_rotate]
    exact polar_mem_slitPlane hr hh.2.2.2


theorem inverseModel_rimValue (C : SeamCollar B s) (τ θ : ℝ) (q : rimSrc C τ θ) :
    inverseModel s.delta (rimValue C τ θ q) = q.val := by
  unfold inverseModel
  rw [inverseNormal_rimValue]
  apply Prod.ext
  · change (q.val.1.re : ℂ) +
      (((((‖q.val.2‖ - s.delta : ℝ) : ℂ) + (q.val.1.im : ℂ) * Complex.I).im) : ℂ) * Complex.I = q.val.1
    simp [Complex.re_add_im]
  · change (((s.delta + ((((‖q.val.2‖ - s.delta : ℝ) : ℂ) +
      (q.val.1.im : ℂ) * Complex.I).re)) : ℝ) : ℂ) * (Circle.exp (argNear θ q.val.2) : ℂ) = q.val.2
    simpa [polar] using polar_reconstruct θ q.val.2

theorem forwardNormal_inverseModel (C : SeamCollar B s) (τ θ : ℝ) {h : H4}
    (hh : h ∈ rimTarget C τ θ) :
    forwardNormal s.delta (inverseModel s.delta h) =
      SSLeafPow.pow32 ((h.val 0 : ℂ) + (h.val 2 : ℂ) * Complex.I) := by
  have hr : 0 < s.delta + (inverseNormal h).re := by
    linarith [(abs_lt.mp hh.2.1).1, C.ε_lt]
  rw [← rotate_inverseNormal]
  unfold forwardNormal
  congr 1
  have hn : ‖(inverseModel s.delta h).2‖ = s.delta + (inverseNormal h).re := norm_polar hr.le _
  rw [hn]
  simp [inverseModel, Complex.re_add_im]

theorem rimValue_inverseModel (C : SeamCollar B s) (τ θ : ℝ) (h : rimTarget C τ θ) :
    rimValue C τ θ ⟨inverseModel s.delta h, inverseModel_mem_source C τ θ h.property⟩ = h.val := by
  have hr : 0 < s.delta + (inverseNormal h).re := by
    linarith [(abs_lt.mp h.property.2.1).1, C.ε_lt]
  have hw : SSLeafPow.pow23 (forwardNormal s.delta (inverseModel s.delta h)) =
      (h.val.val 0 : ℂ) + (h.val.val 2 : ℂ) * Complex.I := by
    rw [forwardNormal_inverseModel C τ θ h.property, SSLeafPow.pow23_pow32]
    simpa [SSLeafPow.halfPlane] using h.val.property
  apply Subtype.ext
  ext i
  fin_cases i
  · change (SSLeafPow.pow23 (forwardNormal s.delta (inverseModel s.delta h))).re = h.val.val 0
    rw [hw]; simp
  · change (inverseModel s.delta h).1.re = h.val.val 1
    simp [inverseModel]
  · change (SSLeafPow.pow23 (forwardNormal s.delta (inverseModel s.delta h))).im = h.val.val 2
    rw [hw]; simp
  · change argNear θ (polar (s.delta + (inverseNormal h).re) (h.val.val 3)) = h.val.val 3
    exact polar_argNear hr h.property.2.2.2


theorem continuous_rimValue (C : SeamCollar B s) (τ θ : ℝ) : Continuous (rimValue C τ θ) := by
  have hn : Continuous (fun q : rimSrc C τ θ => forwardNormal s.delta q) := by
    unfold forwardNormal rotateNormal
    fun_prop
  have hp : Continuous (fun q : rimSrc C τ θ => SSLeafPow.pow23 (forwardNormal s.delta q)) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    exact (SSLeafPow.continuousAt_pow23 (forwardNormal_mem_sector C q.property.1.1)).comp
      (f := fun q : rimSrc C τ θ => forwardNormal s.delta q) hn.continuousAt
  have ha : Continuous (fun q : rimSrc C τ θ => argNear θ q.val.2) :=
    (continuousOn_argNear θ).comp_continuous
      (continuous_snd.comp continuous_subtype_val) (fun q => q.property.2.2)
  have hv : Continuous (fun q : rimSrc C τ θ =>
      ![(SSLeafPow.pow23 (forwardNormal s.delta q)).re, q.val.1.re,
        (SSLeafPow.pow23 (forwardNormal s.delta q)).im, argNear θ q.val.2]) := by
    apply continuous_pi_iff.mpr
    intro i
    fin_cases i
    · exact Complex.continuous_re.comp hp
    · fun_prop
    · exact Complex.continuous_im.comp hp
    · exact ha
  exact ((PiLp.continuous_toLp 2 _).comp hv).subtype_mk _

def rimCoordHomeomorph (C : SeamCollar B s) (τ θ : ℝ) : rimSrc C τ θ ≃ₜ rimTarget C τ θ where
  toFun q := ⟨rimValue C τ θ q, rimValue_mem_target C τ θ q⟩
  invFun h := ⟨inverseModel s.delta h, inverseModel_mem_source C τ θ h.property⟩
  left_inv q := Subtype.ext (inverseModel_rimValue C τ θ q)
  right_inv h := Subtype.ext (rimValue_inverseModel C τ θ h)
  continuous_toFun := (continuous_rimValue C τ θ).subtype_mk _
  continuous_invFun := ((continuous_inverseModel s.delta).comp continuous_subtype_val).subtype_mk _

/-- The rim chart into the frozen half-space model H4. -/
def rimChart (C : SeamCollar B s) (τ θ : ℝ) : OpenPartialHomeomorph (Stage T m) H4 :=
  haveI := (rimSrc_nonempty C τ θ).map (rimCoordHomeomorph C τ θ)
  ((rimModelChart C τ θ).transHomeomorph (rimCoordHomeomorph C τ θ)).trans
    ((isOpen_rimTarget C τ θ).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)

theorem rimChart_source (C : SeamCollar B s) (τ θ : ℝ) :
    (rimChart C τ θ).source = C.Γ '' rimSrc C τ θ := by
  simp [rimChart, IsOpenEmbedding.toOpenPartialHomeomorph_source, rimModelChart_source]

theorem rimChart_target (C : SeamCollar B s) (τ θ : ℝ) :
    (rimChart C τ θ).target = rimTarget C τ θ := by
  simp [rimChart, IsOpenEmbedding.toOpenPartialHomeomorph_target, rimModelChart_target]

theorem rimChart_apply (C : SeamCollar B s) (τ θ : ℝ) (q : rimSrc C τ θ) :
    rimChart C τ θ (C.Γ q) = rimValue C τ θ q := by
  change rimValue C τ θ (rimModelChart C τ θ (C.Γ q)) = rimValue C τ θ q
  rw [rimModelChart_apply]

theorem rimChart_symm_apply (C : SeamCollar B s) (τ θ : ℝ) (h : H4)
    (hh : h ∈ rimTarget C τ θ) : (rimChart C τ θ).symm h = C.Γ (inverseModel s.delta h) := by
  let q : rimSrc C τ θ := ⟨inverseModel s.delta h, inverseModel_mem_source C τ θ hh⟩
  have hsource : C.Γ q ∈ (rimChart C τ θ).source := by
    rw [rimChart_source]
    exact ⟨q, q.property, rfl⟩
  have ha : rimChart C τ θ (C.Γ q) = h :=
    (rimChart_apply C τ θ q).trans (rimValue_inverseModel C τ θ ⟨h, hh⟩)
  calc
    _ = (rimChart C τ θ).symm (rimChart C τ θ (C.Γ q)) := congrArg (rimChart C τ θ).symm ha.symm
    _ = C.Γ q := (rimChart C τ θ).left_inv hsource
    _ = _ := rfl


theorem rimChart_apply_val (C : SeamCollar B s) (τ θ : ℝ) {q : Ambient}
    (hq : q ∈ rimSrc C τ θ) :
    (rimChart C τ θ (C.Γ q)).val =
      !₂[(SSLeafPow.pow23 (forwardNormal s.delta q)).re, q.1.re,
        (SSLeafPow.pow23 (forwardNormal s.delta q)).im, argNear θ q.2] := by
  rw [show rimChart C τ θ (C.Γ q) = rimValue C τ θ ⟨q, hq⟩ from rimChart_apply C τ θ ⟨q, hq⟩]
  rfl

theorem rimChart_inverse_continuous (C : SeamCollar B s) (τ θ : ℝ) :
    ContinuousOn (fun h => C.Γ (inverseModel s.delta h)) (rimTarget C τ θ) :=
  continuousOn_inverse C τ _ (fun _ hh => (inverseModel_mem_source C τ θ hh).1)

end Poincare4D.SSRimCharts
