import LongitudeNull
import MeridianFillingTarget

/-!
# CL-ACTUAL-THREE-STAGE-MERIDIAN, CP2 leaf L5: the second-core meridian bounds a disk (proof)

We prove the frozen CP2 target `lemma41_meridian_filling_target`: for every depth-1 vertex `v` the
second-core meridian bounds a disk in `T₃ − C₁₋₂` (Freedman 1982, Lemma 4.1 final clause, p. 388). The
hypothesis `NoTerminalVertices` is not used.

**Chain** (`s = 1/2`).
- **L2b (`tubeMeridian_holds`).** The meridian is freely homotopic to the descended tube meridian at the
  face-B crossing.
- **L3 (`torusCommutator_holds`).** That is freely homotopic to `squareLoop`, the boundary of the square of
  half-side `π` around the cylinder puncture `P` on the descended face-B torus.
- **L5 (`squareEnd_null`).** The square loop is null:
  - **Reparametrization.** Interpolate between the square loop and the edge-by-edge loop around the same
    square, through `π · sqdR((1-t) z + t E)`. The circle point and the edge point lie in a common
    quarter cone (`square_combo_ne`), so the interpolation never meets `P`. The edge loop is the
    commutator `Z_y W_y Z_y⁻¹ W_y⁻¹` of the generator loops at the corner `y` (`cornerLoop_eq`).
  - **Algebra.** By the L4a transport square and the L4b/L4c nullity of the longitude, `Z_x^ε ≃ W_x`
    at the crossing `x` (`zEps_homotopic_wCross`). The straight path from `x` to `y` stays off the
    puncture lines and conjugates `Z_x` to `Z_y` and `W_x` to `W_y` (`zCross_conj`, `wCross_conj`). So
    `W_y` is a conjugate of `Z_y^{±1}` and the commutator is trivial (`q_commutator`,
    `cornerCommutator_null`).
- **Disk.** A null-homotopic circle extends over the closed disk
  (`exists_continuous_closedBall_of_nullhomotopic`).
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ThreeStageMeridian

open Set Metric Topology unitInterval Function
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open FiniteOuterTorusTwist (phaseCoordinate phaseCoordinate_real)

/-! ### Quarter concatenations -/

section Quarter

variable {Y : Type*} [TopologicalSpace Y] {a b c d : Y}

theorem quarter_mem (s : I) (k : ℝ) (h0 : k / 4 ≤ (s : ℝ)) (h1 : (s : ℝ) ≤ (k + 1) / 4) :
    4 * (s : ℝ) - k ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩

theorem quarter₀ (p₀ : Path a b) (p₁ : Path b c) (p₂ : Path c d) (p₃ : Path d a) (s : I)
    (h : (s : ℝ) ≤ 1 / 4) :
    ((p₀.trans p₁).trans (p₂.trans p₃)) s = p₀ ⟨4 * (s : ℝ) - 0, quarter_mem s 0 (by simp [s.2.1]) (by linarith)⟩ := by
  rw [Path.trans_apply, dif_pos (by linarith), Path.trans_apply, dif_pos (by change 2 * (s : ℝ) ≤ 1 / 2; linarith)]
  congr 1
  apply Subtype.ext
  change 2 * (2 * (s : ℝ)) = 4 * (s : ℝ) - 0
  ring

theorem quarter₁ (p₀ : Path a b) (p₁ : Path b c) (p₂ : Path c d) (p₃ : Path d a) (s : I)
    (h₀ : 1 / 4 ≤ (s : ℝ)) (h : (s : ℝ) ≤ 1 / 2) :
    ((p₀.trans p₁).trans (p₂.trans p₃)) s = p₁ ⟨4 * (s : ℝ) - 1, quarter_mem s 1 (by linarith) (by linarith)⟩ := by
  rw [Path.trans_apply, dif_pos h, Path.trans_apply]
  by_cases h' : 2 * (s : ℝ) ≤ 1 / 2
  · have hs : (s : ℝ) = 1 / 4 := by linarith
    rw [dif_pos (by change 2 * (s : ℝ) ≤ 1 / 2; exact h')]
    have e1 : p₀ ⟨2 * (2 * (s : ℝ)), by constructor <;> nlinarith⟩ = p₀ 1 := by
      congr 1; apply Subtype.ext; change 2 * (2 * (s : ℝ)) = 1; rw [hs]; norm_num
    have e2 : p₁ ⟨4 * (s : ℝ) - 1, quarter_mem s 1 (by linarith) (by linarith)⟩ = p₁ 0 := by
      congr 1; apply Subtype.ext; change 4 * (s : ℝ) - 1 = 0; rw [hs]; norm_num
    rw [e1, e2, Path.target, Path.source]
  · rw [dif_neg (by change ¬ 2 * (s : ℝ) ≤ 1 / 2; exact h')]
    congr 1
    apply Subtype.ext
    change 2 * (2 * (s : ℝ)) - 1 = 4 * (s : ℝ) - 1
    ring

theorem quarter₂ (p₀ : Path a b) (p₁ : Path b c) (p₂ : Path c d) (p₃ : Path d a) (s : I)
    (h₀ : 1 / 2 ≤ (s : ℝ)) (h : (s : ℝ) ≤ 3 / 4) :
    ((p₀.trans p₁).trans (p₂.trans p₃)) s = p₂ ⟨4 * (s : ℝ) - 2, quarter_mem s 2 (by linarith) (by linarith)⟩ := by
  rw [Path.trans_apply]
  by_cases hh : (s : ℝ) ≤ 1 / 2
  · have hs : (s : ℝ) = 1 / 2 := by linarith
    rw [dif_pos hh, Path.trans_apply, dif_neg (by change ¬ 2 * (s : ℝ) ≤ 1 / 2; linarith)]
    have e1 : p₁ ⟨2 * (2 * (s : ℝ)) - 1, by constructor <;> nlinarith⟩ = p₁ 1 := by
      congr 1; apply Subtype.ext; change 2 * (2 * (s : ℝ)) - 1 = 1; rw [hs]; norm_num
    have e2 : p₂ ⟨4 * (s : ℝ) - 2, quarter_mem s 2 (by linarith) (by linarith)⟩ = p₂ 0 := by
      congr 1; apply Subtype.ext; change 4 * (s : ℝ) - 2 = 0; rw [hs]; norm_num
    rw [e1, e2, Path.target, Path.source]
  · rw [dif_neg hh, Path.trans_apply, dif_pos (by change 2 * (s : ℝ) - 1 ≤ 1 / 2; linarith)]
    congr 1
    apply Subtype.ext
    change 2 * (2 * (s : ℝ) - 1) = 4 * (s : ℝ) - 2
    ring

theorem quarter₃ (p₀ : Path a b) (p₁ : Path b c) (p₂ : Path c d) (p₃ : Path d a) (s : I)
    (h₀ : 3 / 4 ≤ (s : ℝ)) :
    ((p₀.trans p₁).trans (p₂.trans p₃)) s = p₃ ⟨4 * (s : ℝ) - 3, quarter_mem s 3 (by linarith) (by linarith [s.2.2])⟩ := by
  rw [Path.trans_apply, dif_neg (by linarith), Path.trans_apply]
  by_cases hh : 2 * (s : ℝ) - 1 ≤ 1 / 2
  · have hs : (s : ℝ) = 3 / 4 := by linarith
    rw [dif_pos (by change 2 * (s : ℝ) - 1 ≤ 1 / 2; exact hh)]
    have e1 : p₂ ⟨2 * (2 * (s : ℝ) - 1), by constructor <;> nlinarith⟩ = p₂ 1 := by
      congr 1; apply Subtype.ext; change 2 * (2 * (s : ℝ) - 1) = 1; rw [hs]; norm_num
    have e2 : p₃ ⟨4 * (s : ℝ) - 3, quarter_mem s 3 (by linarith) (by linarith [s.2.2])⟩ = p₃ 0 := by
      congr 1; apply Subtype.ext; change 4 * (s : ℝ) - 3 = 0; rw [hs]; norm_num
    rw [e1, e2, Path.target, Path.source]
  · rw [dif_neg (by change ¬ 2 * (s : ℝ) - 1 ≤ 1 / 2; exact hh)]
    congr 1
    apply Subtype.ext
    change 2 * (2 * (s : ℝ) - 1) - 1 = 4 * (s : ℝ) - 3
    ring

end Quarter

/-! ### The ∞-norm projection and the edge path of the square -/

/-- The `∞`-norm projection of a nonzero complex number onto the boundary of `[-1, 1]²`. -/
def sqdR (w : ℂ) : ℝ × ℝ := (w.re / max |w.re| |w.im|, w.im / max |w.re| |w.im|)

theorem squareDir_eq_sqdR (z : sphere (0 : ℂ) 1) : squareDir z = sqdR z := rfl

theorem max_pos_of_ne {w : ℂ} (hw : w ≠ 0) : 0 < max |w.re| |w.im| := by
  by_contra h
  push Not at h
  have h1 : |w.re| ≤ 0 := (le_max_left _ _).trans h
  have h2 : |w.im| ≤ 0 := (le_max_right _ _).trans h
  apply hw
  apply Complex.ext
  · simpa using abs_nonpos_iff.mp h1
  · simpa using abs_nonpos_iff.mp h2

theorem sqdR_bound {w : ℂ} (hw : w ≠ 0) : |(sqdR w).1| ≤ 1 ∧ |(sqdR w).2| ≤ 1 := by
  have hm := max_pos_of_ne hw
  constructor
  · change abs (w.re / max |w.re| |w.im|) ≤ 1
    rw [abs_div, abs_of_pos hm, div_le_one hm]
    exact le_max_left _ _
  · change abs (w.im / max |w.re| |w.im|) ≤ 1
    rw [abs_div, abs_of_pos hm, div_le_one hm]
    exact le_max_right _ _

theorem sqdR_ne_zero {w : ℂ} (hw : w ≠ 0) : sqdR w ≠ 0 := by
  have hm := max_pos_of_ne hw
  intro h
  have h1 : w.re / max |w.re| |w.im| = 0 := congrArg Prod.fst h
  have h2 : w.im / max |w.re| |w.im| = 0 := congrArg Prod.snd h
  rw [div_eq_zero_iff] at h1 h2
  apply hw
  apply Complex.ext
  · rcases h1 with h1 | h1
    · simpa using h1
    · exact absurd h1 hm.ne'
  · rcases h2 with h2 | h2
    · simpa using h2
    · exact absurd h2 hm.ne'

theorem continuousOn_sqdR : ContinuousOn sqdR {w : ℂ | w ≠ 0} := by
  unfold sqdR
  have hm : ContinuousOn (fun w : ℂ => max |w.re| |w.im|) {w : ℂ | w ≠ 0} := by fun_prop
  refine ContinuousOn.prodMk ?_ ?_
  · exact Complex.continuous_re.continuousOn.div hm (fun w hw => (max_pos_of_ne hw).ne')
  · exact Complex.continuous_im.continuousOn.div hm (fun w hw => (max_pos_of_ne hw).ne')

theorem sqdR_of_max_one {w : ℂ} (h : max |w.re| |w.im| = 1) : sqdR w = (w.re, w.im) := by
  simp [sqdR, h]

def edge₀ : Path ((-1 : ℂ) - Complex.I) (1 - Complex.I) :=
  { toFun := fun t => ((2 * (t : ℝ) - 1 : ℝ) : ℂ) - Complex.I
    continuous_toFun := by fun_prop
    source' := by simp
    target' := by norm_num }

def edge₁ : Path ((1 : ℂ) - Complex.I) (1 + Complex.I) :=
  { toFun := fun t => 1 + ((2 * (t : ℝ) - 1 : ℝ) : ℂ) * Complex.I
    continuous_toFun := by fun_prop
    source' := by simp; ring
    target' := by norm_num }

def edge₂ : Path ((1 : ℂ) + Complex.I) (-1 + Complex.I) :=
  { toFun := fun t => ((1 - 2 * (t : ℝ) : ℝ) : ℂ) + Complex.I
    continuous_toFun := by fun_prop
    source' := by simp
    target' := by norm_num }

def edge₃ : Path ((-1 : ℂ) + Complex.I) (-1 - Complex.I) :=
  { toFun := fun t => -1 + ((1 - 2 * (t : ℝ) : ℝ) : ℂ) * Complex.I
    continuous_toFun := by fun_prop
    source' := by simp
    target' := by norm_num; ring }

/-- The boundary of `[-1, 1]²`, counterclockwise from the corner `-1 - i`, one edge per quarter. -/
def squarePath : Path ((-1 : ℂ) - Complex.I) (-1 - Complex.I) := (edge₀.trans edge₁).trans (edge₂.trans edge₃)

theorem squarePath_max (s : I) : max |(squarePath s).re| |(squarePath s).im| = 1 := by
  have hs0 := s.2.1
  have hs1 := s.2.2
  by_cases h1 : (s : ℝ) ≤ 1 / 4
  · rw [squarePath, quarter₀ _ _ _ _ s h1]
    change max |(((2 * (4 * (s : ℝ) - 0) - 1 : ℝ) : ℂ) - Complex.I).re|
      |(((2 * (4 * (s : ℝ) - 0) - 1 : ℝ) : ℂ) - Complex.I).im| = 1
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero, Complex.sub_im,
      Complex.ofReal_im, Complex.I_im, zero_sub, abs_neg, abs_one]
    exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
  by_cases h2 : (s : ℝ) ≤ 1 / 2
  · rw [squarePath, quarter₁ _ _ _ _ s (by linarith) h2]
    change max |(1 + ((2 * (4 * (s : ℝ) - 1) - 1 : ℝ) : ℂ) * Complex.I).re|
      |(1 + ((2 * (4 * (s : ℝ) - 1) - 1 : ℝ) : ℂ) * Complex.I).im| = 1
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im,
      Complex.one_im, Complex.mul_im, mul_one, zero_add, abs_one]
    exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
  by_cases h3 : (s : ℝ) ≤ 3 / 4
  · rw [squarePath, quarter₂ _ _ _ _ s (by linarith) h3]
    change max |(((1 - 2 * (4 * (s : ℝ) - 2) : ℝ) : ℂ) + Complex.I).re|
      |(((1 - 2 * (4 * (s : ℝ) - 2) : ℝ) : ℂ) + Complex.I).im| = 1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero, Complex.add_im,
      Complex.ofReal_im, Complex.I_im, zero_add, abs_one]
    exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
  · rw [squarePath, quarter₃ _ _ _ _ s (by linarith)]
    change max |(-1 + ((1 - 2 * (4 * (s : ℝ) - 3) : ℝ) : ℂ) * Complex.I).re|
      |(-1 + ((1 - 2 * (4 * (s : ℝ) - 3) : ℝ) : ℂ) * Complex.I).im| = 1
    simp only [Complex.add_re, Complex.neg_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero,
      Complex.add_im, Complex.neg_im, Complex.one_im, Complex.mul_im, mul_one, zero_add, neg_zero,
      abs_neg, abs_one]
    exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem circle_exp_re_im (ψ : ℝ) :
    ((Circle.exp ψ : Circle) : ℂ).re = Real.cos ψ ∧ ((Circle.exp ψ : Circle) : ℂ).im = Real.sin ψ := by
  rw [Circle.coe_exp]
  exact ⟨Complex.exp_ofReal_mul_I_re ψ, Complex.exp_ofReal_mul_I_im ψ⟩

theorem combo_pos (t c : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc : 0 < c) : 0 < (1 - t) * c + t := by
  rcases eq_or_lt_of_le ht1 with h | h
  · subst h; norm_num
  · nlinarith [mul_pos (sub_pos.mpr h) hc]

/-- The circle point and the square point at the same parameter lie in a common quarter cone, so their
convex combinations never vanish. -/
theorem square_combo_ne (s t : I) :
    (1 - (t : ℝ)) • ((Circle.exp (2 * Real.pi * s - 3 * Real.pi / 4) : Circle) : ℂ) +
      (t : ℝ) • squarePath s ≠ 0 := by
  obtain ⟨hre, him⟩ := circle_exp_re_im (2 * Real.pi * s - 3 * Real.pi / 4)
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hs0 := s.2.1
  have hs1 := s.2.2
  have hπ := Real.pi_pos
  intro h0
  have hr := congrArg Complex.re h0
  have hi := congrArg Complex.im h0
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re, Complex.add_im, Complex.mul_im, add_zero, Complex.zero_im,
    hre, him] at hr hi
  by_cases h1 : (s : ℝ) ≤ 1 / 4
  · rw [squarePath, quarter₀ _ _ _ _ s h1] at hi
    change (1 - (t : ℝ)) * Real.sin _ + (t : ℝ) * ((((2 * (4 * (s : ℝ) - 0) - 1 : ℝ) : ℂ) - Complex.I).im) = 0 at hi
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.I_im, zero_sub] at hi
    have hsin : Real.sin (2 * Real.pi * s - 3 * Real.pi / 4) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith)
    have := combo_pos t _ ht0 ht1 (neg_pos.mpr hsin)
    linarith
  by_cases h2 : (s : ℝ) ≤ 1 / 2
  · rw [squarePath, quarter₁ _ _ _ _ s (by linarith) h2] at hr
    change (1 - (t : ℝ)) * Real.cos _ + (t : ℝ) * ((1 + ((2 * (4 * (s : ℝ) - 1) - 1 : ℝ) : ℂ) * Complex.I).re) = 0 at hr
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at hr
    have hcos : 0 < Real.cos (2 * Real.pi * s - 3 * Real.pi / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
    have := combo_pos t _ ht0 ht1 hcos
    linarith
  by_cases h3 : (s : ℝ) ≤ 3 / 4
  · rw [squarePath, quarter₂ _ _ _ _ s (by linarith) h3] at hi
    change (1 - (t : ℝ)) * Real.sin _ + (t : ℝ) * ((((1 - 2 * (4 * (s : ℝ) - 2) : ℝ) : ℂ) + Complex.I).im) = 0 at hi
    simp only [Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add] at hi
    have hsin : 0 < Real.sin (2 * Real.pi * s - 3 * Real.pi / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
    have := combo_pos t _ ht0 ht1 hsin
    linarith
  · rw [squarePath, quarter₃ _ _ _ _ s (by linarith)] at hr
    change (1 - (t : ℝ)) * Real.cos _ + (t : ℝ) * ((-1 + ((1 - 2 * (4 * (s : ℝ) - 3) : ℝ) : ℂ) * Complex.I).re) = 0 at hr
    simp only [Complex.add_re, Complex.neg_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at hr
    have hcos : Real.cos (2 * Real.pi * s - 3 * Real.pi / 4) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)
    have := combo_pos t _ ht0 ht1 (neg_pos.mpr hcos)
    linarith

/-! ### Groupoid algebra: the commutator dies -/

section Groupoid

variable {Y : Type*} [TopologicalSpace Y]

open Path.Homotopic.Quotient in
theorem q_cancel₁ {x y z : Y} (a : Path.Homotopic.Quotient x y) (b : Path.Homotopic.Quotient x z) :
    a.trans (a.symm.trans b) = b := by
  rw [← trans_assoc, trans_symm, refl_trans]

open Path.Homotopic.Quotient in
theorem q_cancel₂ {x y z : Y} (a : Path.Homotopic.Quotient y x) (b : Path.Homotopic.Quotient x z) :
    a.symm.trans (a.trans b) = b := by
  rw [← trans_assoc, symm_trans, refl_trans]

open Path.Homotopic.Quotient in
theorem q_conj_symm {x y : Y} {z : Path.Homotopic.Quotient x x} {k : Path.Homotopic.Quotient x y}
    {Z : Path.Homotopic.Quotient y y} (h : z.trans k = k.trans Z) : k.trans Z.symm = z.symm.trans k := by
  calc k.trans Z.symm = z.symm.trans ((z.trans k).trans Z.symm) := by
        rw [trans_assoc, q_cancel₂]
    _ = z.symm.trans ((k.trans Z).trans Z.symm) := by rw [h]
    _ = z.symm.trans k := by rw [trans_assoc, trans_symm, trans_refl]

open Path.Homotopic.Quotient in
/-- If `W` is conjugate (by the same `k`) to `Z` or `Z⁻¹`, the commutator `[Z, W]` is trivial. -/
theorem q_commutator {x y : Y} {z w : Path.Homotopic.Quotient x x} {k : Path.Homotopic.Quotient x y}
    {Z W : Path.Homotopic.Quotient y y} (hZ : z.trans k = k.trans Z) (hW : w.trans k = k.trans W)
    (hzw : w = z ∨ w = z.symm) :
    (Z.trans W).trans (Z.symm.trans W.symm) = Path.Homotopic.Quotient.refl y := by
  have hk : k.trans ((Z.trans W).trans (Z.symm.trans W.symm)) = k := by
    calc k.trans ((Z.trans W).trans (Z.symm.trans W.symm))
        = (k.trans Z).trans (W.trans (Z.symm.trans W.symm)) := by rw [trans_assoc, trans_assoc]
      _ = z.trans ((k.trans W).trans (Z.symm.trans W.symm)) := by rw [← hZ, trans_assoc, trans_assoc]
      _ = z.trans (w.trans ((k.trans Z.symm).trans W.symm)) := by rw [← hW, trans_assoc, trans_assoc]
      _ = z.trans (w.trans (z.symm.trans (k.trans W.symm))) := by rw [q_conj_symm hZ, trans_assoc]
      _ = z.trans (w.trans (z.symm.trans (w.symm.trans k))) := by rw [q_conj_symm hW]
      _ = k := by
        rcases hzw with rfl | rfl
        · rw [q_cancel₁ w (w.symm.trans k), q_cancel₁]
        · rw [q_cancel₁, q_cancel₁]
  calc (Z.trans W).trans (Z.symm.trans W.symm)
      = k.symm.trans (k.trans ((Z.trans W).trans (Z.symm.trans W.symm))) := (q_cancel₂ k _).symm
    _ = k.symm.trans k := by rw [hk]
    _ = Path.Homotopic.Quotient.refl y := symm_trans k

end Groupoid

/-! ### Based loops on the descended punctured face-B torus -/

/-- Angles off the puncture lattice. -/
def OffP (negative : Bool) (a : ℝ × ℝ) : Prop :=
  ¬ (Circle.exp a.1 = Circle.exp (facePuncture negative).1 ∧ Circle.exp a.2 = Circle.exp (facePuncture negative).2)

theorem exp_ne_of_abs (a b : ℝ) (h0 : 0 < |a - b|) (h1 : |a - b| < 2 * Real.pi) : Circle.exp a ≠ Circle.exp b := by
  rcases lt_or_gt_of_ne (abs_pos.mp h0) with h | h
  · have := exp_ne_of_sub a b (by linarith) (by rw [abs_of_neg h] at h1; linarith)
    exact this
  · have := exp_ne_of_sub b a (by linarith) (by rw [abs_of_pos h] at h1; linarith)
    exact fun e => this e.symm

theorem offP_fst (negative : Bool) (a : ℝ × ℝ) (h0 : 0 < |a.1 - (facePuncture negative).1|)
    (h1 : |a.1 - (facePuncture negative).1| < 2 * Real.pi) : OffP negative a :=
  fun h => exp_ne_of_abs _ _ h0 h1 h.1

theorem offP_snd (negative : Bool) (a : ℝ × ℝ) (h0 : 0 < |a.2 - (facePuncture negative).2|)
    (h1 : |a.2 - (facePuncture negative).2| < 2 * Real.pi) : OffP negative a :=
  fun h => exp_ne_of_abs _ _ h0 h1 h.2

theorem torusLoopPoint_congr (T : LevelTree) (v : Vertex T 1) (s : I) {a b : ℝ × ℝ}
    (h1 : Circle.exp a.1 = Circle.exp b.1) (h2 : Circle.exp a.2 = Circle.exp b.2) :
    torusLoopPoint T v s a = torusLoopPoint T v s b := by
  unfold torusLoopPoint faceTorusPoint
  rw [facePatch_eq_circle, facePatch_eq_circle, h1, h2]

theorem exp_int_shift (x : ℝ) (m : ℤ) : Circle.exp (x + m * (2 * Real.pi)) = Circle.exp x :=
  exp_add_two_pi_int x m

/-- The descended face-B torus point at angles off the puncture lattice, in `T₃ − C₁₋₂`. -/
def rootPt (T : LevelTree) (v : Vertex T 1) (s : I) (hs0 : 0 < (s : ℝ)) (hs : (s : ℝ) < 1) (a : ℝ × ℝ)
    (ha : OffP (T.sign 0 (parentOf T v) (kinkOf T v)) a) : ThreeStageLowSpineComplement T :=
  ⟨torusLoopPoint T v s a, torusLoopPoint_mem T v s a hs0 hs ha⟩

/-- A path of descended face-B torus points given by a path of angles off the puncture lattice. -/
def anglePathR (T : LevelTree) (v : Vertex T 1) (s : I) (hs0 : 0 < (s : ℝ)) (hs : (s : ℝ) < 1)
    (a₀ a₁ : ℝ × ℝ) (h₀ : OffP (T.sign 0 (parentOf T v) (kinkOf T v)) a₀)
    (h₁ : OffP (T.sign 0 (parentOf T v) (kinkOf T v)) a₁) (f : I → ℝ × ℝ) (hf : Continuous f)
    (hoff : ∀ t, OffP (T.sign 0 (parentOf T v) (kinkOf T v)) (f t))
    (e₀ : torusLoopPoint T v s (f 0) = torusLoopPoint T v s a₀)
    (e₁ : torusLoopPoint T v s (f 1) = torusLoopPoint T v s a₁) :
    Path (rootPt T v s hs0 hs a₀ h₀) (rootPt T v s hs0 hs a₁ h₁) where
  toFun t := rootPt T v s hs0 hs (f t) (hoff t)
  continuous_toFun := ((continuous_torusLoopPoint T v s).comp hf).subtype_mk _
  source' := Subtype.ext e₀
  target' := Subtype.ext e₁

theorem anglePathR_apply (T : LevelTree) (v : Vertex T 1) (s : I) (hs0 : 0 < (s : ℝ)) (hs : (s : ℝ) < 1)
    (a₀ a₁ : ℝ × ℝ) (h₀ h₁) (f : I → ℝ × ℝ) (hf hoff e₀ e₁) (t : I) :
    (anglePathR T v s hs0 hs a₀ a₁ h₀ h₁ f hf hoff e₀ e₁ t).val = torusLoopPoint T v s (f t) := rfl

theorem faceShear_zero_eq (negative : Bool) (u : ℝ) :
    faceShear negative u 0 = (u / 2, -BoundaryPeriodicLocal.epsilon negative * (u / 2)) := by
  cases negative <;> simp [faceShear, BoundaryPeriodicLocal.epsilon] <;> ring

theorem epsilon_cases (negative : Bool) :
    BoundaryPeriodicLocal.epsilon negative = 1 ∨ BoundaryPeriodicLocal.epsilon negative = -1 := by
  cases negative <;> simp [BoundaryPeriodicLocal.epsilon]

theorem abs_eps_mul (negative : Bool) (r : ℝ) : |BoundaryPeriodicLocal.epsilon negative * r| = |r| := by
  rcases epsilon_cases negative with h | h <;> rw [h] <;> simp

/-- The corner of the commutator square. -/
def cornerY (T : LevelTree) (v : Vertex T 1) : ℝ × ℝ :=
  facePuncture (T.sign 0 (parentOf T v) (kinkOf T v)) +
    (Real.pi, -BoundaryPeriodicLocal.epsilon (T.sign 0 (parentOf T v) (kinkOf T v)) * Real.pi)

theorem cross_sub (T : LevelTree) (v : Vertex T 1) :
    crossAngles T v - facePuncture (T.sign 0 (parentOf T v) (kinkOf T v)) =
      (tubeScale T v / 2, -BoundaryPeriodicLocal.epsilon (T.sign 0 (parentOf T v) (kinkOf T v)) * (tubeScale T v / 2)) := by
  rw [crossAngles, add_sub_cancel_left, faceShear_zero_eq]

theorem scale_bounds (T : LevelTree) (v : Vertex T 1) : 0 < tubeScale T v ∧ tubeScale T v ≤ 1 / 16 :=
  ⟨tubeScale_pos T v, tubeScale_le T v⟩


/-! ### The generator loops at the crossing and at the corner -/

section RootLoops

variable (T : LevelTree) (v : Vertex T 1) (s : I) (hs0 : 0 < (s : ℝ)) (hs : (s : ℝ) < 1)

theorem cross_fst : (crossAngles T v).1 = (facePuncture (T.sign 0 (parentOf T v) (kinkOf T v))).1 + tubeScale T v / 2 := by
  have h := congrArg Prod.fst (cross_sub T v)
  simp only [Prod.fst_sub] at h
  linarith

theorem cross_snd : (crossAngles T v).2 = (facePuncture (T.sign 0 (parentOf T v) (kinkOf T v))).2 -
    BoundaryPeriodicLocal.epsilon (T.sign 0 (parentOf T v) (kinkOf T v)) * (tubeScale T v / 2) := by
  have h := congrArg Prod.snd (cross_sub T v)
  simp only [Prod.snd_sub] at h
  linarith

theorem pi_bounds : (0 : ℝ) < Real.pi ∧ Real.pi < 2 * Real.pi := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩

/-- Points on the line from the crossing to the corner, shifted along `a₁`, are off the puncture. -/
theorem off_snd_line (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (t : ℝ) :
    OffP (T.sign 0 (parentOf T v) (kinkOf T v)) (crossAngles T v + τ • (cornerY T v - crossAngles T v) + (t, 0)) := by
  obtain ⟨hu0, hu1⟩ := scale_bounds T v
  have hπ := Real.two_le_pi
  apply offP_snd
  · have he : (crossAngles T v + τ • (cornerY T v - crossAngles T v) + (t, 0)).2 -
        (facePuncture (T.sign 0 (parentOf T v) (kinkOf T v))).2 =
        -BoundaryPeriodicLocal.epsilon (T.sign 0 (parentOf T v) (kinkOf T v)) *
          (tubeScale T v / 2 + τ * (Real.pi - tubeScale T v / 2)) := by
      simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, cross_snd, cornerY]
      ring
    rw [he, neg_mul, abs_neg, abs_eps_mul, abs_of_pos (by nlinarith)]
    nlinarith
  · have he : (crossAngles T v + τ • (cornerY T v - crossAngles T v) + (t, 0)).2 -
        (facePuncture (T.sign 0 (parentOf T v) (kinkOf T v))).2 =
        -BoundaryPeriodicLocal.epsilon (T.sign 0 (parentOf T v) (kinkOf T v)) *
          (tubeScale T v / 2 + τ * (Real.pi - tubeScale T v / 2)) := by
      simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, cross_snd, cornerY]
      ring
    rw [he, neg_mul, abs_neg, abs_eps_mul, abs_of_pos (by nlinarith)]
    nlinarith

theorem off_fst_line (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (t : ℝ) :
    OffP (T.sign 0 (parentOf T v) (kinkOf T v)) (crossAngles T v + τ • (cornerY T v - crossAngles T v) + (0, t)) := by
  obtain ⟨hu0, hu1⟩ := scale_bounds T v
  have hπ := Real.two_le_pi
  have he : (crossAngles T v + τ • (cornerY T v - crossAngles T v) + (0, t)).1 -
      (facePuncture (T.sign 0 (parentOf T v) (kinkOf T v))).1 =
      tubeScale T v / 2 + τ * (Real.pi - tubeScale T v / 2) := by
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, cross_fst, cornerY]
    ring
  apply offP_fst
  · rw [he, abs_of_pos (by nlinarith)]
    nlinarith
  · rw [he, abs_of_pos (by nlinarith)]
    nlinarith

theorem cross_off : OffP (T.sign 0 (parentOf T v) (kinkOf T v)) (crossAngles T v) := by
  have h := off_snd_line T v 0 le_rfl zero_le_one 0
  simpa [Prod.mk_zero_zero] using h

theorem corner_off : OffP (T.sign 0 (parentOf T v) (kinkOf T v)) (cornerY T v) := by
  have h := off_snd_line T v 1 zero_le_one le_rfl 0
  simpa [Prod.mk_zero_zero] using h

/-- The `ε`-th z-rotation at the crossing (the L4a start). -/
def zEps : Path (rootPt T v s hs0 hs _ (cross_off T v)) (rootPt T v s hs0 hs _ (cross_off T v)) :=
  anglePathR T v s hs0 hs _ _ (cross_off T v) (cross_off T v)
    (fun t => crossAngles T v + (BoundaryPeriodicLocal.epsilon (T.sign 0 (parentOf T v) (kinkOf T v)) *
      (2 * Real.pi * t), 0)) (by fun_prop)
    (fun t => by
      have h := off_snd_line T v 0 le_rfl zero_le_one
        (BoundaryPeriodicLocal.epsilon (T.sign 0 (parentOf T v) (kinkOf T v)) * (2 * Real.pi * t))
      rwa [zero_smul, add_zero] at h)
    (by simp [Prod.mk_zero_zero])
    (torusLoopPoint_congr T v s (by
      simp only [Prod.fst_add, Set.Icc.coe_one, mul_one]
      rw [← epsZ_cast]
      exact exp_int_shift _ _) (by simp))

/-- The z-rotation at the crossing. -/
def zCross : Path (rootPt T v s hs0 hs _ (cross_off T v)) (rootPt T v s hs0 hs _ (cross_off T v)) :=
  anglePathR T v s hs0 hs _ _ (cross_off T v) (cross_off T v)
    (fun t => crossAngles T v + (2 * Real.pi * t, 0)) (by fun_prop)
    (fun t => by
      have h := off_snd_line T v 0 le_rfl zero_le_one (2 * Real.pi * t)
      rwa [zero_smul, add_zero] at h)
    (by simp [Prod.mk_zero_zero])
    (torusLoopPoint_congr T v s (by
      simp only [Prod.fst_add, Set.Icc.coe_one, mul_one]
      have := exp_int_shift (crossAngles T v).1 1
      simpa using this) (by simp))

/-- The w-rotation at the crossing (the L4a end). -/
def wCross : Path (rootPt T v s hs0 hs _ (cross_off T v)) (rootPt T v s hs0 hs _ (cross_off T v)) :=
  anglePathR T v s hs0 hs _ _ (cross_off T v) (cross_off T v)
    (fun t => crossAngles T v + (0, 2 * Real.pi * t)) (by fun_prop)
    (fun t => by
      have h := off_fst_line T v 0 le_rfl zero_le_one (2 * Real.pi * t)
      rwa [zero_smul, add_zero] at h)
    (by simp [Prod.mk_zero_zero])
    (torusLoopPoint_congr T v s (by simp) (by
      simp only [Prod.snd_add, Set.Icc.coe_one, mul_one]
      have := exp_int_shift (crossAngles T v).2 1
      simpa using this))

/-- The straight path from the crossing to the corner. -/
def toCorner : Path (rootPt T v s hs0 hs _ (cross_off T v)) (rootPt T v s hs0 hs _ (corner_off T v)) :=
  anglePathR T v s hs0 hs _ _ (cross_off T v) (corner_off T v)
    (fun τ => crossAngles T v + (τ : ℝ) • (cornerY T v - crossAngles T v)) (by fun_prop)
    (fun τ => by
      have h := off_fst_line T v τ τ.2.1 τ.2.2 0
      simpa [Prod.mk_zero_zero] using h)
    (by simp [Prod.mk_zero_zero]) (by simp)

/-- The z-rotation at the corner. -/
def zCorner : Path (rootPt T v s hs0 hs _ (corner_off T v)) (rootPt T v s hs0 hs _ (corner_off T v)) :=
  anglePathR T v s hs0 hs _ _ (corner_off T v) (corner_off T v)
    (fun t => cornerY T v + (2 * Real.pi * t, 0)) (by fun_prop)
    (fun t => by
      have h := off_snd_line T v 1 zero_le_one le_rfl (2 * Real.pi * t)
      simpa [Prod.mk_zero_zero] using h)
    (by simp [Prod.mk_zero_zero])
    (torusLoopPoint_congr T v s (by
      simp only [Prod.fst_add, Set.Icc.coe_one, mul_one]
      have := exp_int_shift (cornerY T v).1 1
      simpa using this) (by simp))

/-- The w-rotation at the corner. -/
def wCorner : Path (rootPt T v s hs0 hs _ (corner_off T v)) (rootPt T v s hs0 hs _ (corner_off T v)) :=
  anglePathR T v s hs0 hs _ _ (corner_off T v) (corner_off T v)
    (fun t => cornerY T v + (0, 2 * Real.pi * t)) (by fun_prop)
    (fun t => by
      have h := off_fst_line T v 1 zero_le_one le_rfl (2 * Real.pi * t)
      simpa [Prod.mk_zero_zero] using h)
    (by simp [Prod.mk_zero_zero])
    (torusLoopPoint_congr T v s (by simp) (by
      simp only [Prod.snd_add, Set.Icc.coe_one, mul_one]
      have := exp_int_shift (cornerY T v).2 1
      simpa using this))

theorem coe_I_zero : (((0 : I) : ℝ) : loopCircle) = 0 := by simp
theorem coe_I_one : (((1 : I) : ℝ) : loopCircle) = 0 := by simp

/-- **Transport + nullity of the longitude.** The `ε`-th z-rotation and the w-rotation at the crossing are
path-homotopic. -/
theorem zEps_homotopic_wCross : (zEps T v s hs0 hs).Homotopic (wCross T v s hs0 hs) := by
  obtain ⟨H, h0, h1, htr⟩ := transport_holds T v s hs0 hs
  obtain ⟨H', h'0, x₀, h'1⟩ := longitudeNull_holds T v s hs0 hs
  have hH0 : H (0, 0) = rootPt T v s hs0 hs _ (cross_off T v) := by
    apply Subtype.ext
    have := h0 0
    simp only [mul_zero, Prod.mk_zero_zero, add_zero] at this
    exact this
  have hH1 : H (1, 0) = rootPt T v s hs0 hs _ (cross_off T v) := by
    apply Subtype.ext
    have := h1 0
    simp only [mul_zero, Prod.mk_zero_zero, add_zero] at this
    exact this
  let Λ : Path (rootPt T v s hs0 hs _ (cross_off T v)) (rootPt T v s hs0 hs _ (cross_off T v)) :=
    { toFun := fun τ => H (τ, 0)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := hH0
      target' := hH1 }
  have hsq := square_boundary_homotopic (zEps T v s hs0 hs) (wCross T v s hs0 hs) Λ Λ
    ⟨fun z : I × I => H (z.1, ((z.2 : ℝ) : loopCircle)), H.continuous.comp (continuous_fst.prodMk
      ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_subtype_val.comp continuous_snd)))⟩
    (fun t => Subtype.ext (h0 t)) (fun t => Subtype.ext (h1 t))
    (fun t => by change H (t, (((0 : I) : ℝ) : loopCircle)) = H (t, 0); rw [coe_I_zero])
    (fun t => by change H (t, (((1 : I) : ℝ) : loopCircle)) = H (t, 0); rw [coe_I_one])
  have hΛ : Λ.Homotopic (Path.refl _) := by
    apply (pathToCircle_nullhomotopic_iff Λ).mp
    let L : C(loopCircle, ThreeStageLowSpineComplement T) :=
      ⟨fun θ => H' (0, θ), H'.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have he : pathToCircle Λ = L := by
      ext θ
      obtain ⟨τ, rfl⟩ := unitInterval_to_loopCircle_surjective θ
      change (pathToCircle Λ ((τ : ℝ) : loopCircle)).val = (H' (0, ((τ : ℝ) : loopCircle))).val
      rw [pathToCircle_coe, h'0]
      exact htr τ
    rw [he]
    exact ⟨x₀, ⟨{ toContinuousMap := H', map_zero_left := fun _ => rfl, map_one_left := h'1 }⟩⟩
  apply Path.Homotopic.Quotient.eq.mp
  have h := Path.Homotopic.Quotient.eq.mpr hsq
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.eq.mpr hΛ, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] at h
  exact h

/-- The z-rotation conjugates along the corner path. -/
theorem zCross_conj : ((zCross T v s hs0 hs).trans (toCorner T v s hs0 hs)).Homotopic
    ((toCorner T v s hs0 hs).trans (zCorner T v s hs0 hs)) := by
  apply square_boundary_homotopic _ _ _ _
    ⟨fun z : I × I => rootPt T v s hs0 hs
        (crossAngles T v + (z.1 : ℝ) • (cornerY T v - crossAngles T v) + (2 * Real.pi * (z.2 : ℝ), 0))
        (off_snd_line T v z.1 z.1.2.1 z.1.2.2 _),
      ((continuous_torusLoopPoint T v s).comp (by fun_prop)).subtype_mk _⟩
  · intro t; apply Subtype.ext
    change torusLoopPoint T v s _ = torusLoopPoint T v s _
    congr 1; simp
  · intro t; apply Subtype.ext
    change torusLoopPoint T v s _ = torusLoopPoint T v s _
    congr 1; simp
  · intro t; apply Subtype.ext
    change torusLoopPoint T v s _ = torusLoopPoint T v s _
    congr 1; simp [Prod.mk_zero_zero]
  · intro t
    apply Subtype.ext
    change torusLoopPoint T v s _ = torusLoopPoint T v s _
    apply torusLoopPoint_congr
    · simp only [Prod.fst_add, Set.Icc.coe_one, mul_one]
      have := exp_int_shift (crossAngles T v + (t : ℝ) • (cornerY T v - crossAngles T v)).1 1
      simpa using this
    · simp

/-- The w-rotation conjugates along the corner path. -/
theorem wCross_conj : ((wCross T v s hs0 hs).trans (toCorner T v s hs0 hs)).Homotopic
    ((toCorner T v s hs0 hs).trans (wCorner T v s hs0 hs)) := by
  apply square_boundary_homotopic _ _ _ _
    ⟨fun z : I × I => rootPt T v s hs0 hs
        (crossAngles T v + (z.1 : ℝ) • (cornerY T v - crossAngles T v) + (0, 2 * Real.pi * (z.2 : ℝ)))
        (off_fst_line T v z.1 z.1.2.1 z.1.2.2 _),
      ((continuous_torusLoopPoint T v s).comp (by fun_prop)).subtype_mk _⟩
  · intro t; apply Subtype.ext
    change torusLoopPoint T v s _ = torusLoopPoint T v s _
    congr 1; simp
  · intro t; apply Subtype.ext
    change torusLoopPoint T v s _ = torusLoopPoint T v s _
    congr 1; simp
  · intro t; apply Subtype.ext
    change torusLoopPoint T v s _ = torusLoopPoint T v s _
    congr 1; simp [Prod.mk_zero_zero]
  · intro t
    apply Subtype.ext
    change torusLoopPoint T v s _ = torusLoopPoint T v s _
    apply torusLoopPoint_congr
    · simp
    · simp only [Prod.snd_add, Set.Icc.coe_one, mul_one]
      have := exp_int_shift (crossAngles T v + (t : ℝ) • (cornerY T v - crossAngles T v)).2 1
      simpa using this

/-- The `ε`-th z-rotation is the z-rotation or its reverse. -/
theorem zEps_cases : zEps T v s hs0 hs = zCross T v s hs0 hs ∨ zEps T v s hs0 hs = (zCross T v s hs0 hs).symm := by
  rcases epsilon_cases (T.sign 0 (parentOf T v) (kinkOf T v)) with h | h
  · left
    ext t
    change torusLoopPoint T v s _ = torusLoopPoint T v s _
    simp only [h, one_mul]
  · right
    ext t
    change torusLoopPoint T v s (crossAngles T v +
        (BoundaryPeriodicLocal.epsilon (T.sign 0 (parentOf T v) (kinkOf T v)) * (2 * Real.pi * (t : ℝ)), 0)) =
      torusLoopPoint T v s (crossAngles T v + (2 * Real.pi * ((σ t : I) : ℝ), 0))
    apply torusLoopPoint_congr
    · simp only [Prod.fst_add, h, unitInterval.coe_symm_eq]
      have e : (crossAngles T v).1 + 2 * Real.pi * (1 - (t : ℝ)) =
          ((crossAngles T v).1 + -1 * (2 * Real.pi * (t : ℝ))) + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [e, exp_int_shift]
    · simp

/-- **The commutator of the corner generators is null.** -/
theorem cornerCommutator_null : (((zCorner T v s hs0 hs).trans (wCorner T v s hs0 hs)).trans
    ((zCorner T v s hs0 hs).symm.trans (wCorner T v s hs0 hs).symm)).Homotopic (Path.refl _) := by
  apply Path.Homotopic.Quotient.eq.mp
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl]
  refine q_commutator (z := Path.Homotopic.Quotient.mk (zCross T v s hs0 hs))
    (w := Path.Homotopic.Quotient.mk (wCross T v s hs0 hs)) (k := Path.Homotopic.Quotient.mk (toCorner T v s hs0 hs))
    ?_ ?_ ?_
  · rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
    exact Path.Homotopic.Quotient.eq.mpr (zCross_conj T v s hs0 hs)
  · rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
    exact Path.Homotopic.Quotient.eq.mpr (wCross_conj T v s hs0 hs)
  · rw [← Path.Homotopic.Quotient.eq.mpr (zEps_homotopic_wCross T v s hs0 hs)]
    rcases zEps_cases T v s hs0 hs with h | h
    · left; rw [h]
    · right; rw [h, Path.Homotopic.Quotient.mk_symm]

/-- The commutator loop at the corner. -/
def cornerLoop : Path (rootPt T v s hs0 hs _ (corner_off T v)) (rootPt T v s hs0 hs _ (corner_off T v)) :=
  ((zCorner T v s hs0 hs).trans (wCorner T v s hs0 hs)).trans
    ((zCorner T v s hs0 hs).symm.trans (wCorner T v s hs0 hs).symm)

theorem exp_eq_of_diff (a b : ℝ) (m : ℤ) (h : a = b + m * (2 * Real.pi)) : Circle.exp a = Circle.exp b := by
  rw [h, exp_int_shift]

/-- The commutator loop traverses the boundary of the square of half-side `π` around the puncture. -/
theorem cornerLoop_eq (t : I) :
    (cornerLoop T v s hs0 hs t).val = torusLoopPoint T v s
      (facePuncture (T.sign 0 (parentOf T v) (kinkOf T v)) + Real.pi • sqdR (squarePath t)) := by
  rw [sqdR_of_max_one (squarePath_max t)]
  have ht0 := t.2.1
  have ht1 := t.2.2
  rcases epsilon_cases (T.sign 0 (parentOf T v) (kinkOf T v)) with hε | hε
  all_goals
    by_cases h1 : (t : ℝ) ≤ 1 / 4
    · rw [cornerLoop, quarter₀ _ _ _ _ t h1, squarePath, quarter₀ _ _ _ _ t h1]
      change torusLoopPoint T v s _ = torusLoopPoint T v s _
      apply torusLoopPoint_congr
      · first
          | (apply exp_eq_of_diff _ _ 0; (simp [cornerY, edge₀, hε]) <;> ring_nf <;> done)
          | (apply exp_eq_of_diff _ _ 1; (simp [cornerY, edge₀, hε]) <;> ring_nf <;> done)
          | (apply exp_eq_of_diff _ _ (-1); (simp [cornerY, edge₀, hε]) <;> ring_nf <;> done)
      · first
          | (apply exp_eq_of_diff _ _ 0; (simp [cornerY, edge₀, hε]) <;> ring_nf <;> done)
          | (apply exp_eq_of_diff _ _ 1; (simp [cornerY, edge₀, hε]) <;> ring_nf <;> done)
          | (apply exp_eq_of_diff _ _ (-1); (simp [cornerY, edge₀, hε]) <;> ring_nf <;> done)
    by_cases h2 : (t : ℝ) ≤ 1 / 2
    · rw [cornerLoop, quarter₁ _ _ _ _ t (by linarith) h2, squarePath, quarter₁ _ _ _ _ t (by linarith) h2]
      change torusLoopPoint T v s _ = torusLoopPoint T v s _
      apply torusLoopPoint_congr
      · first
          | (apply exp_eq_of_diff _ _ 0; (simp [cornerY, edge₁, hε]) <;> ring_nf <;> done)
          | (apply exp_eq_of_diff _ _ 1; (simp [cornerY, edge₁, hε]) <;> ring_nf <;> done)
          | (apply exp_eq_of_diff _ _ (-1); (simp [cornerY, edge₁, hε]) <;> ring_nf <;> done)
      · first
          | (apply exp_eq_of_diff _ _ 0; (simp [cornerY, edge₁, hε]) <;> ring_nf <;> done)
          | (apply exp_eq_of_diff _ _ 1; (simp [cornerY, edge₁, hε]) <;> ring_nf <;> done)
          | (apply exp_eq_of_diff _ _ (-1); (simp [cornerY, edge₁, hε]) <;> ring_nf <;> done)
    by_cases h3 : (t : ℝ) ≤ 3 / 4
    · rw [cornerLoop, quarter₂ _ _ _ _ t (by linarith) h3, squarePath, quarter₂ _ _ _ _ t (by linarith) h3]
      change torusLoopPoint T v s _ = torusLoopPoint T v s _
      apply torusLoopPoint_congr
      · first
          | (apply exp_eq_of_diff _ _ 0; (simp [cornerY, edge₂, hε]) <;> ring_nf <;> done)
          | (apply exp_eq_of_diff _ _ 1; (simp [cornerY, edge₂, hε]) <;> ring_nf <;> done)
          | (apply exp_eq_of_diff _ _ (-1); (simp [cornerY, edge₂, hε]) <;> ring_nf <;> done)
      · first
          | (apply exp_eq_of_diff _ _ 0; (simp [cornerY, edge₂, hε]) <;> ring_nf <;> done)
          | (apply exp_eq_of_diff _ _ 1; (simp [cornerY, edge₂, hε]) <;> ring_nf <;> done)
          | (apply exp_eq_of_diff _ _ (-1); (simp [cornerY, edge₂, hε]) <;> ring_nf <;> done)
    · rw [cornerLoop, quarter₃ _ _ _ _ t (by linarith), squarePath, quarter₃ _ _ _ _ t (by linarith)]
      change torusLoopPoint T v s _ = torusLoopPoint T v s _
      apply torusLoopPoint_congr
      · first
          | (apply exp_eq_of_diff _ _ 0; (simp [cornerY, edge₃, hε]) <;> ring_nf <;> done)
          | (apply exp_eq_of_diff _ _ 1; (simp [cornerY, edge₃, hε]) <;> ring_nf <;> done)
          | (apply exp_eq_of_diff _ _ (-1); (simp [cornerY, edge₃, hε]) <;> ring_nf <;> done)
      · first
          | (apply exp_eq_of_diff _ _ 0; (simp [cornerY, edge₃, hε]) <;> ring_nf <;> done)
          | (apply exp_eq_of_diff _ _ 1; (simp [cornerY, edge₃, hε]) <;> ring_nf <;> done)
          | (apply exp_eq_of_diff _ _ (-1); (simp [cornerY, edge₃, hε]) <;> ring_nf <;> done)

/-! ### The square loop is null -/

/-- The rotation putting the corner `-1 - i` at parameter zero. -/
def cornerPhase : Circle := Circle.exp (-(3 * Real.pi / 4))

theorem mem_unitSphere_of_sphere (z : sphere (0 : ℂ) 1) : (z : ℂ) ∈ Submonoid.unitSphere ℂ :=
  mem_unitSphere_of_norm (mem_sphere_zero_iff_norm.mp z.2)

/-- A unit vector as a point of `Circle`. -/
def sphereCircle (z : sphere (0 : ℂ) 1) : Circle := ⟨(z : ℂ), mem_unitSphere_of_sphere z⟩

theorem continuous_sphereCircle : Continuous sphereCircle := continuous_subtype_val.subtype_mk _

/-- The loop parameter of a unit vector, measured from the corner direction. -/
def sqAngle : C(sphere (0 : ℂ) 1, loopCircle) :=
  ⟨fun z => phaseCoordinate.symm (sphereCircle z * cornerPhase⁻¹),
    phaseCoordinate.symm.continuous.comp (continuous_sphereCircle.mul continuous_const)⟩

theorem sphere_eq_exp (z : sphere (0 : ℂ) 1) (t : I) (h : sqAngle z = ((t : ℝ) : loopCircle)) :
    (z : ℂ) = ((Circle.exp (2 * Real.pi * t - 3 * Real.pi / 4) : Circle) : ℂ) := by
  have h1 : sphereCircle z * cornerPhase⁻¹ = phaseCoordinate ((t : ℝ) : loopCircle) := by
    rw [← h]
    exact (Homeomorph.apply_symm_apply _ _).symm
  rw [phaseCoordinate_real] at h1
  have h2 : sphereCircle z = Circle.exp (2 * Real.pi * t) * cornerPhase := by
    rw [← h1, inv_mul_cancel_right]
  have h3 : (z : ℂ) = ((Circle.exp (2 * Real.pi * t) * cornerPhase : Circle) : ℂ) :=
    congrArg (fun u : Circle => (u : ℂ)) h2
  rw [h3, cornerPhase, ← Circle.exp_add]
  congr 2

theorem combo_ne (z : sphere (0 : ℂ) 1) (t : I) :
    (1 - (t : ℝ)) • (z : ℂ) + (t : ℝ) • pathToCircle squarePath (sqAngle z) ≠ 0 := by
  obtain ⟨u, hu⟩ := unitInterval_to_loopCircle_surjective (sqAngle z)
  change ((u : ℝ) : loopCircle) = sqAngle z at hu
  rw [← hu, pathToCircle_coe, sphere_eq_exp z u hu.symm]
  exact square_combo_ne u t

/-- The displacement of the deformation from the square loop to the commutator loop. -/
def sqDisp (p : I × sphere (0 : ℂ) 1) : ℝ × ℝ :=
  Real.pi • sqdR ((1 - (p.1 : ℝ)) • (p.2 : ℂ) + (p.1 : ℝ) • pathToCircle squarePath (sqAngle p.2))

theorem continuous_sqDisp : Continuous sqDisp := by
  have hw : Continuous fun p : I × sphere (0 : ℂ) 1 =>
      (1 - (p.1 : ℝ)) • (p.2 : ℂ) + (p.1 : ℝ) • pathToCircle squarePath (sqAngle p.2) :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        ((pathToCircle squarePath).continuous.comp (sqAngle.continuous.comp continuous_snd)))
  exact (continuousOn_sqdR.comp_continuous hw (fun p => combo_ne p.2 p.1)).const_smul Real.pi

theorem sqDisp_good (p : I × sphere (0 : ℂ) 1) :
    sqDisp p ≠ 0 ∧ |(sqDisp p).1| ≤ Real.pi ∧ |(sqDisp p).2| ≤ Real.pi := by
  have hw := combo_ne p.2 p.1
  obtain ⟨b1, b2⟩ := sqdR_bound hw
  have hπ := Real.pi_pos
  refine ⟨smul_ne_zero hπ.ne' (sqdR_ne_zero hw), ?_, ?_⟩
  · change |Real.pi * _| ≤ Real.pi
    rw [abs_mul, abs_of_pos hπ]
    nlinarith [abs_nonneg (sqdR ((1 - (p.1 : ℝ)) • (p.2 : ℂ) + (p.1 : ℝ) • pathToCircle squarePath (sqAngle p.2))).1]
  · change |Real.pi * _| ≤ Real.pi
    rw [abs_mul, abs_of_pos hπ]
    nlinarith [abs_nonneg (sqdR ((1 - (p.1 : ℝ)) • (p.2 : ℂ) + (p.1 : ℝ) • pathToCircle squarePath (sqAngle p.2))).2]

include hs0 hs in
/-- **The square loop is null.** Any loop of `T₃ − C₁₋₂` equal to the square loop is null. -/
theorem squareEnd_null (L : C(sphere (0 : ℂ) 1, ThreeStageLowSpineComplement T))
    (hL : ∀ z, (L z).val = squareLoop T v s z) : L.Nullhomotopic := by
  let G := angleFamily T v s hs0 hs sqDisp continuous_sqDisp sqDisp_good
  let F : ContinuousMap.Homotopy L ((pathToCircle (cornerLoop T v s hs0 hs)).comp sqAngle) :=
    { toContinuousMap := G
      map_zero_left := fun z => by
        apply Subtype.ext
        rw [hL]
        change torusLoopPoint T v s (_ + sqDisp (0, z)) = torusLoopPoint T v s (_ + Real.pi • squareDir z)
        simp [sqDisp, squareDir_eq_sqdR]
      map_one_left := fun z => by
        apply Subtype.ext
        obtain ⟨u, hu⟩ := unitInterval_to_loopCircle_surjective (sqAngle z)
        change ((u : ℝ) : loopCircle) = sqAngle z at hu
        change torusLoopPoint T v s (_ + sqDisp (1, z)) = (pathToCircle (cornerLoop T v s hs0 hs) (sqAngle z)).val
        rw [← hu, pathToCircle_coe, cornerLoop_eq]
        simp [sqDisp, ← hu, pathToCircle_coe] }
  exact nullhomotopic_of_homotopic ⟨F⟩
    (((pathToCircle_nullhomotopic_iff _).mpr (cornerCommutator_null T v s hs0 hs)).comp_left sqAngle)

end RootLoops

/-! ### L5: the CP2 meridian disk -/

/-- **CP2 (Freedman 1982, Lemma 4.1 final clause).** The second-core meridian bounds a disk in
`T₃ − C₁₋₂`. -/
theorem lemma41_meridian_filling : lemma41_meridian_filling_target := by
  intro T _ v
  let s : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hs0 : 0 < (s : ℝ) := by change (0 : ℝ) < 1 / 2; norm_num
  have hs : (s : ℝ) < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  obtain ⟨c, -, hdesc⟩ := tubeMeridian_holds T v (faceBPoint T v)
  obtain ⟨H₁, h₁0, h₁1⟩ := hdesc s hs
  obtain ⟨H₂, h₂0, h₂1⟩ := torusCommutator_holds T v c s hs0 hs
  let e₁ : C(sphere (0 : ℂ) 1, I × sphere (0 : ℂ) 1) := ⟨fun z => (1, z), by fun_prop⟩
  let A : ContinuousMap.Homotopy (secondCoreMeridian T v) (H₁.comp e₁) :=
    { toContinuousMap := H₁
      map_zero_left := fun z => Subtype.ext (h₁0 z)
      map_one_left := fun _ => rfl }
  let B : ContinuousMap.Homotopy (H₁.comp e₁) (H₂.comp e₁) :=
    { toContinuousMap := H₂
      map_zero_left := fun z => Subtype.ext ((h₂0 z).trans (h₁1 z).symm)
      map_one_left := fun _ => rfl }
  have hnull : (secondCoreMeridian T v).Nullhomotopic :=
    nullhomotopic_of_homotopic ⟨A.trans B⟩ (squareEnd_null T v s hs0 hs (H₂.comp e₁) h₂1)
  obtain ⟨u, hu⟩ := exists_continuous_closedBall_of_nullhomotopic hnull
  exact ⟨u, fun z => congrArg (fun g => g z) hu⟩

end Poincare4D.ThreeStageMeridian
