import ActualBoundaryPsiCellMaps

/-!
# E2.7o: the boundary loop of a coordinate rectangle

Same task (CL-ACTUAL-BOUNDARY-PSI). A generic tool for the Hopf-region cell maps. Fix `a < b` and `c < d`.
* The four sides are straight segments, each run in the direction of increasing coordinate:
  * `eL` is `re = a` and `eR` is `re = b`;
  * `eU` is `im = d` and `eD` is `im = c`.
* `rectLoop = eL · eU · eR⁻¹ · eD⁻¹` is a loop (`Schoenflies.IsLoop`), from `(a, c)` back to `(a, c)`.
* `image_rect`: its image is the boundary `bdSet` of the rectangle.
* `inside_rect`: its inside is the open rectangle.
* `closure_inside_rect`: its closed cell is the closed rectangle.

Not claimed: any map defined on the rectangle.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.OutsideCells.Rect

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open Poincare4D.CoreFramedTubeBridge
open Poincare4D.ActualBoundaryPsi.OutsideCells.Target (cseg cseg_re cseg_im cseg_zero cseg_one cseg_injective
  img_meet img_disj rp_isBounded range_toE')

local notation "rp" => GeneratorOutsideCutQuad.repr

/-! ### Rectangles and sides in `ℂ` -/

/-- The open rectangle `(a, b) × (c, d)`. -/
def oRect (a b c d : ℝ) : Set ℂ := {z | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d}
/-- The closed rectangle `[a, b] × [c, d]`. -/
def cRect (a b c d : ℝ) : Set ℂ := {z | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d}

/-- The vertical side `re = x`, `y₁ ≤ im ≤ y₂`. -/
def vSide (x y₁ y₂ : ℝ) : Set ℂ := {z | z.re = x ∧ y₁ ≤ z.im ∧ z.im ≤ y₂}
/-- The horizontal side `im = y`, `x₁ ≤ re ≤ x₂`. -/
def hSide (y x₁ x₂ : ℝ) : Set ℂ := {z | z.im = y ∧ x₁ ≤ z.re ∧ z.re ≤ x₂}

/-- The boundary of the rectangle. -/
def bdSet (a b c d : ℝ) : Set ℂ := vSide a c d ∪ hSide d a b ∪ vSide b c d ∪ hSide c a b

theorem range_vseg {x y₁ y₂ : ℝ} (h : y₁ < y₂) : range (cseg ⟨x, y₁⟩ ⟨x, y₂⟩) = vSide x y₁ y₂ := by
  ext z; constructor
  · rintro ⟨t, rfl⟩
    have := t.2.1; have := t.2.2
    simp only [vSide, mem_ofPred_eq, cseg_re, cseg_im]
    refine ⟨by ring, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3⟩
    have hd : 0 < y₂ - y₁ := by linarith
    refine ⟨⟨(z.im - y₁) / (y₂ - y₁), div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩,
      Complex.ext ?_ ?_⟩
    · simp only [cseg_re]; rw [h1]; ring
    · simp only [cseg_im]; rw [div_mul_cancel₀ _ hd.ne']; ring

theorem range_hseg {y x₁ x₂ : ℝ} (h : x₁ < x₂) : range (cseg ⟨x₁, y⟩ ⟨x₂, y⟩) = hSide y x₁ x₂ := by
  ext z; constructor
  · rintro ⟨t, rfl⟩
    have := t.2.1; have := t.2.2
    simp only [hSide, mem_ofPred_eq, cseg_re, cseg_im]
    refine ⟨by ring, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3⟩
    have hd : 0 < x₂ - x₁ := by linarith
    refine ⟨⟨(z.re - x₁) / (x₂ - x₁), div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩,
      Complex.ext ?_ ?_⟩
    · simp only [cseg_re]; rw [div_mul_cancel₀ _ hd.ne']; ring
    · simp only [cseg_im]; rw [h1]; ring

theorem vh_meet {x y y₁ y₂ x₁ x₂ : ℝ} : ∀ w ∈ vSide x y₁ y₂, w ∈ hSide y x₁ x₂ → w = ⟨x, y⟩ := by
  rintro w ⟨h1, -, -⟩ ⟨h2, -, -⟩; exact Complex.ext h1 h2

theorem vv_disj {x x' y₁ y₂ y₁' y₂' : ℝ} (h : x ≠ x') : ∀ w ∈ vSide x y₁ y₂, w ∉ vSide x' y₁' y₂' := by
  rintro w ⟨h1, -, -⟩ ⟨h2, -, -⟩; exact h (h1.symm.trans h2)

theorem hh_disj {y y' x₁ x₂ x₁' x₂' : ℝ} (h : y ≠ y') : ∀ w ∈ hSide y x₁ x₂, w ∉ hSide y' x₁' x₂' := by
  rintro w ⟨h1, -, -⟩ ⟨h2, -, -⟩; exact h (h1.symm.trans h2)

/-! ### The four sides as curves -/

/-- The side `re = a`, from `(a, c)` to `(a, d)`. -/
def eL (a _b c d : ℝ) : ℝ → E2 := lift (cseg ⟨a, c⟩ ⟨a, d⟩)
/-- The side `im = d`, from `(a, d)` to `(b, d)`. -/
def eU (a b _c d : ℝ) : ℝ → E2 := lift (cseg ⟨a, d⟩ ⟨b, d⟩)
/-- The side `re = b`, from `(b, c)` to `(b, d)`. -/
def eR (_a b c d : ℝ) : ℝ → E2 := lift (cseg ⟨b, c⟩ ⟨b, d⟩)
/-- The side `im = c`, from `(a, c)` to `(b, c)`. -/
def eD (a b c _d : ℝ) : ℝ → E2 := lift (cseg ⟨a, c⟩ ⟨b, c⟩)

/-- The boundary loop `eL · eU · eR⁻¹ · eD⁻¹`. -/
def rectLoop (a b c d : ℝ) : ℝ → E2 :=
  Schoenflies.concatenate (Schoenflies.concatenate (Schoenflies.concatenate (eL a b c d) (eU a b c d))
    (rev (eR a b c d))) (rev (eD a b c d))

theorem eL_apply (a b c d : ℝ) {t : ℝ} (ht : t ∈ unitInterval) : eL a b c d t = rp ⟨a, c + t * (d - c)⟩ := by
  rw [eL, lift_apply _ ht]; congr 1; apply Complex.ext <;> simp [cseg_re, cseg_im]
theorem eU_apply (a b c d : ℝ) {t : ℝ} (ht : t ∈ unitInterval) : eU a b c d t = rp ⟨a + t * (b - a), d⟩ := by
  rw [eU, lift_apply _ ht]; congr 1; apply Complex.ext <;> simp [cseg_re, cseg_im]
theorem eR_apply (a b c d : ℝ) {t : ℝ} (ht : t ∈ unitInterval) : eR a b c d t = rp ⟨b, c + t * (d - c)⟩ := by
  rw [eR, lift_apply _ ht]; congr 1; apply Complex.ext <;> simp [cseg_re, cseg_im]
theorem eD_apply (a b c d : ℝ) {t : ℝ} (ht : t ∈ unitInterval) : eD a b c d t = rp ⟨a + t * (b - a), c⟩ := by
  rw [eD, lift_apply _ ht]; congr 1; apply Complex.ext <;> simp [cseg_re, cseg_im]

theorem eL_zero (a b c d : ℝ) : eL a b c d 0 = rp ⟨a, c⟩ := by rw [eL, lift_zero, cseg_zero]
theorem eL_one (a b c d : ℝ) : eL a b c d 1 = rp ⟨a, d⟩ := by rw [eL, lift_one, cseg_one]
theorem eU_zero (a b c d : ℝ) : eU a b c d 0 = rp ⟨a, d⟩ := by rw [eU, lift_zero, cseg_zero]
theorem eU_one (a b c d : ℝ) : eU a b c d 1 = rp ⟨b, d⟩ := by rw [eU, lift_one, cseg_one]
theorem eR_zero (a b c d : ℝ) : eR a b c d 0 = rp ⟨b, c⟩ := by rw [eR, lift_zero, cseg_zero]
theorem eR_one (a b c d : ℝ) : eR a b c d 1 = rp ⟨b, d⟩ := by rw [eR, lift_one, cseg_one]
theorem eD_zero (a b c d : ℝ) : eD a b c d 0 = rp ⟨a, c⟩ := by rw [eD, lift_zero, cseg_zero]
theorem eD_one (a b c d : ℝ) : eD a b c d 1 = rp ⟨b, c⟩ := by rw [eD, lift_one, cseg_one]

theorem img_side {p q : ℂ} {S : Set ℂ} (h : range (cseg p q) = S) : lift (cseg p q) '' unitInterval = rp '' S := by
  rw [image_lift, range_toE', h]

variable {a b c d : ℝ} (hab : a < b) (hcd : c < d)
include hab hcd

omit hab in
theorem image_eL : eL a b c d '' unitInterval = rp '' vSide a c d := img_side (range_vseg hcd)
omit hcd in
theorem image_eU : eU a b c d '' unitInterval = rp '' hSide d a b := img_side (range_hseg hab)
omit hab in
theorem image_eR : eR a b c d '' unitInterval = rp '' vSide b c d := img_side (range_vseg hcd)
omit hcd in
theorem image_eD : eD a b c d '' unitInterval = rp '' hSide c a b := img_side (range_hseg hab)

omit hab in
theorem pa_eL : PA (eL a b c d) := PA.of_lift (cseg_injective fun h => by
  have := congrArg Complex.im h; simp only at this; linarith)
omit hcd in
theorem pa_eU : PA (eU a b c d) := PA.of_lift (cseg_injective fun h => by
  have := congrArg Complex.re h; simp only at this; linarith)
omit hab in
theorem pa_eR : PA (eR a b c d) := PA.of_lift (cseg_injective fun h => by
  have := congrArg Complex.im h; simp only at this; linarith)
omit hcd in
theorem pa_eD : PA (eD a b c d) := PA.of_lift (cseg_injective fun h => by
  have := congrArg Complex.re h; simp only at this; linarith)

omit hab hcd in
theorem LU_mid : eL a b c d 1 = eU a b c d 0 := by rw [eL_one, eU_zero]
omit hab hcd in
theorem LU_one : Schoenflies.concatenate (eL a b c d) (eU a b c d) 1 = rp ⟨b, d⟩ := by
  rw [Schoenflies.concatenate_one, eU_one]
omit hab hcd in
theorem LUR_mid : Schoenflies.concatenate (eL a b c d) (eU a b c d) 1 = rev (eR a b c d) 0 := by
  rw [LU_one, rev_zero, eR_one]
omit hab hcd in
theorem LUR_zero :
    Schoenflies.concatenate (Schoenflies.concatenate (eL a b c d) (eU a b c d)) (rev (eR a b c d)) 0 = rp ⟨a, c⟩ := by
  rw [Schoenflies.concatenate_zero, Schoenflies.concatenate_zero, eL_zero]
omit hab hcd in
theorem LUR_one :
    Schoenflies.concatenate (Schoenflies.concatenate (eL a b c d) (eU a b c d)) (rev (eR a b c d)) 1 = rp ⟨b, c⟩ := by
  rw [Schoenflies.concatenate_one, rev_one, eR_zero]

theorem pa_LU : PA (Schoenflies.concatenate (eL a b c d) (eU a b c d)) :=
  PA.cat (pa_eL hcd) (pa_eU hab) LU_mid (by
    rw [image_eL hcd, image_eU hab, eL_one]
    exact img_meet vh_meet)

theorem image_LUR :
    Schoenflies.concatenate (Schoenflies.concatenate (eL a b c d) (eU a b c d)) (rev (eR a b c d)) '' unitInterval =
      rp '' vSide a c d ∪ rp '' hSide d a b ∪ rp '' vSide b c d := by
  rw [Schoenflies.image_concatenate LUR_mid, Schoenflies.image_concatenate LU_mid, image_rev, image_eL hcd,
    image_eU hab, image_eR hcd]

theorem pa_LUR : PA (Schoenflies.concatenate (Schoenflies.concatenate (eL a b c d) (eU a b c d)) (rev (eR a b c d))) :=
  PA.cat (pa_LU hab hcd) (pa_eR hcd).rev LUR_mid (by
    rw [Schoenflies.image_concatenate LU_mid, image_eL hcd, image_eU hab, image_rev, image_eR hcd,
      LU_one]
    rintro z (hz | hz) hz'
    · exact (img_disj (vv_disj hab.ne) z hz hz').elim
    · exact img_meet (fun w hw hw' => vh_meet w hw' hw) z hz hz')

/-- **The rectangle boundary loop.** -/
theorem loop_rect : Schoenflies.IsLoop (rectLoop a b c d) := by
  have hp := pa_LUR hab hcd
  have hq : PA (rev (eD a b c d)) := (pa_eD hab).rev
  refine Schoenflies.IsLoop.concatenate hp.cont hp.inj hq.cont hq.inj (by rw [LUR_one, rev_zero, eD_one])
    (by rw [rev_one, eD_zero, LUR_zero]) ?_
  rw [image_LUR hab hcd, image_rev, image_eD hab, LUR_zero, LUR_one]
  rintro z ((hz | hz) | hz) hz'
  · exact Or.inl (img_meet vh_meet z hz hz')
  · exact (img_disj (hh_disj hcd.ne') z hz hz').elim
  · exact Or.inr (img_meet vh_meet z hz hz')

theorem image_rect : rectLoop a b c d '' unitInterval = rp '' bdSet a b c d := by
  rw [rectLoop, Schoenflies.image_concatenate (by rw [LUR_one, rev_zero, eD_one]), image_LUR hab hcd, image_rev,
    image_eD hab]
  simp only [bdSet, Set.image_union]

theorem jc_rect : Schoenflies.IsJordanCurve (rectLoop a b c d '' unitInterval) := ⟨_, loop_rect hab hcd, rfl⟩

/-! ### The inside is the open rectangle -/

omit hab hcd in
theorem isOpen_oRect : IsOpen (oRect a b c d) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter ((isOpen_lt Complex.continuous_re continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)))

omit hab hcd in
theorem isClosed_cRect : IsClosed (cRect a b c d) :=
  (isClosed_le continuous_const Complex.continuous_re).inter ((isClosed_le Complex.continuous_re continuous_const).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le Complex.continuous_im continuous_const)))

omit hab hcd in
theorem conv_lt {lo u v s t : ℝ} (hu : lo < u) (hv : lo < v) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    lo < s * u + t * v := by
  have e : s * u + t * v - lo = s * (u - lo) + t * (v - lo) := by linear_combination lo * hst
  rcases eq_or_lt_of_le hs with h | h
  · subst h
    have : t = 1 := by linarith
    subst this; linarith
  · have := mul_pos h (sub_pos.mpr hu); have := mul_nonneg ht (sub_pos.mpr hv).le; linarith

omit hab hcd in
theorem conv_gt {hi u v s t : ℝ} (hu : u < hi) (hv : v < hi) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    s * u + t * v < hi := by
  have := conv_lt (lo := -hi) (u := -u) (v := -v) (by linarith) (by linarith) hs ht hst
  linarith

omit hab hcd in
theorem convex_oRect : Convex ℝ (oRect a b c d) := by
  intro x hx y hy s t hs ht hst
  obtain ⟨h1, h2, h3, h4⟩ := hx
  obtain ⟨h5, h6, h7, h8⟩ := hy
  simp only [oRect, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  exact ⟨conv_lt h1 h5 hs ht hst, conv_gt h2 h6 hs ht hst, conv_lt h3 h7 hs ht hst, conv_gt h4 h8 hs ht hst⟩

omit hab hcd in
theorem isBounded_cRect : Bornology.IsBounded (cRect a b c d) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := |a| + |b| + (|c| + |d|))).subset ?_
  rintro z ⟨h1, h2, h3, h4⟩
  rw [mem_closedBall_zero_iff]
  have e1 : |z.re| ≤ |a| + |b| := abs_le.mpr ⟨by linarith [neg_abs_le a, abs_nonneg b], by
    linarith [le_abs_self b, abs_nonneg a]⟩
  have e2 : |z.im| ≤ |c| + |d| := abs_le.mpr ⟨by linarith [neg_abs_le c, abs_nonneg d], by
    linarith [le_abs_self d, abs_nonneg c]⟩
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add e1 e2)

omit hab hcd in
theorem oRect_sub : oRect a b c d ⊆ cRect a b c d := fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1.le, h2.le, h3.le, h4.le⟩

theorem bd_sub : bdSet a b c d ⊆ cRect a b c d := by
  rintro w (((⟨e, h1, h2⟩ | ⟨e, h1, h2⟩) | ⟨e, h1, h2⟩) | ⟨e, h1, h2⟩) <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

omit hab hcd in
theorem mem_bd_of {w : ℂ} (hw : w ∈ cRect a b c d) (hn : w ∉ oRect a b c d) : w ∈ bdSet a b c d := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  by_cases e1 : w.re = a
  · exact Or.inl (Or.inl (Or.inl ⟨e1, h3, h4⟩))
  by_cases e2 : w.im = d
  · exact Or.inl (Or.inl (Or.inr ⟨e2, h1, h2⟩))
  by_cases e3 : w.re = b
  · exact Or.inl (Or.inr ⟨e3, h3, h4⟩)
  by_cases e4 : w.im = c
  · exact Or.inr ⟨e4, h1, h2⟩
  exact absurd ⟨lt_of_le_of_ne h1 (Ne.symm e1), lt_of_le_of_ne h2 e3, lt_of_le_of_ne h3 (Ne.symm e4),
    lt_of_le_of_ne h4 e2⟩ hn

omit hab hcd in
theorem oRect_not_bd {w : ℂ} (hw : w ∈ oRect a b c d) : w ∉ bdSet a b c d := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  rintro (((⟨e, -, -⟩ | ⟨e, -, -⟩) | ⟨e, -, -⟩) | ⟨e, -, -⟩) <;> linarith

/-- **The inside of the rectangle loop is the open rectangle.** -/
theorem inside_rect : Schoenflies.inside (rectLoop a b c d '' unitInterval) = rp '' oRect a b c d := by
  set U : Set E2 := rp '' oRect a b c d with hU
  have hUo : IsOpen U := GeneratorOutsideCutQuad.repr.isOpenMap _ isOpen_oRect
  have hUc : IsPreconnected U :=
    convex_oRect.isPreconnected.image _ GeneratorOutsideCutQuad.repr.continuous.continuousOn
  have hsub : U ⊆ (rectLoop a b c d '' unitInterval)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩ h
    rw [image_rect hab hcd, GeneratorOutsideCutQuad.repr.injective.mem_set_image] at h
    exact oRect_not_bd hw h
  have hfr : frontier U ∩ (rectLoop a b c d '' unitInterval)ᶜ = ∅ := by
    ext z
    simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and, not_not]
    intro hz
    rw [hU, ← GeneratorOutsideCutQuad.repr.image_frontier, isOpen_oRect.frontier_eq] at hz
    obtain ⟨w, ⟨hw1, hw2⟩, rfl⟩ := hz
    rw [image_rect hab hcd, GeneratorOutsideCutQuad.repr.injective.mem_set_image]
    exact mem_bd_of (closure_minimal oRect_sub isClosed_cRect hw1) hw2
  have hx : rp ⟨(a + b) / 2, (c + d) / 2⟩ ∈ U :=
    ⟨_, ⟨show a < (a + b) / 2 by linarith, show (a + b) / 2 < b by linarith, show c < (c + d) / 2 by linarith,
      show (c + d) / 2 < d by linarith⟩, rfl⟩
  have hcomp := Schoenflies.Plane.connectedComponentIn_eq_of_frontier_disjoint hUo hUc hsub hfr hx
  have hbdd : Bornology.IsBounded U := (rp_isBounded isBounded_cRect).subset (image_mono oRect_sub)
  have hin : rp ⟨(a + b) / 2, (c + d) / 2⟩ ∈ Schoenflies.inside (rectLoop a b c d '' unitInterval) :=
    ⟨hsub hx, hcomp.symm ▸ hbdd⟩
  rw [← (Schoenflies.jordan_curve_theorem (jc_rect hab hcd)).connectedComponentIn_eq_inside hin, hcomp]

/-- **The closed cell of the rectangle loop is the closed rectangle.** -/
theorem closure_inside_rect :
    closure (Schoenflies.inside (rectLoop a b c d '' unitInterval)) = rp '' cRect a b c d := by
  rw [closure_inside_eq (jc_rect hab hcd), inside_rect hab hcd, image_rect hab hcd, ← Set.image_union]
  congr 1
  ext w; constructor
  · rintro (h | h)
    · exact oRect_sub h
    · exact bd_sub hab hcd h
  · intro h
    by_cases h' : w ∈ oRect a b c d
    · exact Or.inl h'
    · exact Or.inr (mem_bd_of h h')

end Poincare4D.ActualBoundaryPsi.OutsideCells.Rect
