import ActualBoundaryPsiTorusChartMid

/-!
# E2.5c: the first-quadrant chart of the floor page

Same task (CL-ACTUAL-BOUNDARY-PSI), route `E2-TORUS-ROUTE.md`, step 2. The chart is built in the actual floor
coordinates `q`: at `θF` the floor page is exactly `refPants` (holes at `±1`), and its axes are the plane traces.

* `pageQ = refPants ∩ {re ≥ 0, im ≥ 0}`; its lift cell `liftQ = [0, 1/4] × [-1/2, 0]` minus `|w| < 1/40` (corner `0`).
* `quadLift`: the ring inversion `1/(5q)` on `|q| ≥ 2`, the collar lift `collarX ρ - i α/2π` on `|q - 1| ≤ 1/4`, and the
  Schoenflies cell `midChart q - i` elsewhere. The three pieces agree on their seams (`quadLift_mid`).
* **`quadHomeo : pageQ ≃ₜ liftQ`** (continuous, injective, onto; compact to Hausdorff).
* The axis traces: `[0, 31/32]` (c1) goes to `Y = -1/2`, `[33/32, 8]` (a1) to `Y = 0`, `[0, 8i]` (a2) to `X = 0`, and
  conversely (`mem_c1_of_quadLift_im`, `mem_a1_of_quadLift_im`, `mem_a2_of_quadLift_re`).

Not claimed: the other quadrants, the band, the glued chart, `Z`, E2.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.TorusCore

open Complex Set Metric Topology Filter

/-! ### The middle cell chart, named -/

/-- The middle cell chart of `exists_midChart`. -/
def midChart : ℂ ≃ₜ ℂ := Classical.choose exists_midChart

theorem midChart_spec : midChart '' midQ = midT ∧
    (∀ τ ∈ unitInterval, midChart (mp1 τ) = tp1 τ) ∧ (∀ τ ∈ unitInterval, midChart (mp2 τ) = tp2 τ) ∧
    (∀ τ ∈ unitInterval, midChart (mp3 τ) = tp3 τ) ∧ (∀ τ ∈ unitInterval, midChart (mp4 τ) = tp4 τ) ∧
    (∀ τ ∈ unitInterval, midChart (mp5 τ) = tp5 τ) :=
  Classical.choose_spec exists_midChart

theorem midChart_image : midChart '' midQ = midT := midChart_spec.1

theorem midChart_mem {q : ℂ} (hq : q ∈ midQ) : midChart q ∈ midT := by
  rw [← midChart_image]; exact ⟨q, hq, rfl⟩

theorem midChart_mp1 {τ : ℝ} (h : τ ∈ unitInterval) : midChart (mp1 τ) = tp1 τ := midChart_spec.2.1 τ h
theorem midChart_mp2 {τ : ℝ} (h : τ ∈ unitInterval) : midChart (mp2 τ) = tp2 τ := midChart_spec.2.2.1 τ h
theorem midChart_mp3 {τ : ℝ} (h : τ ∈ unitInterval) : midChart (mp3 τ) = tp3 τ := midChart_spec.2.2.2.1 τ h
theorem midChart_mp4 {τ : ℝ} (h : τ ∈ unitInterval) : midChart (mp4 τ) = tp4 τ := midChart_spec.2.2.2.2.1 τ h
theorem midChart_mp5 {τ : ℝ} (h : τ ∈ unitInterval) : midChart (mp5 τ) = tp5 τ := midChart_spec.2.2.2.2.2 τ h

/-! ### Squared norms of the shifted point -/

theorem nsq_sub_one (q : ℂ) : ‖q - 1‖ ^ 2 = (q.re - 1) ^ 2 + q.im ^ 2 := by
  rw [nsq]; simp

theorem norm_le_of_sq {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : z.re ^ 2 + z.im ^ 2 ≤ r ^ 2) : ‖z‖ ≤ r := by
  have := nsq z; nlinarith [norm_nonneg z]

theorem le_norm_of_sq {z : ℂ} {r : ℝ} (_hr : 0 ≤ r) (h : r ^ 2 ≤ z.re ^ 2 + z.im ^ 2) : r ≤ ‖z‖ := by
  have := nsq z; nlinarith [norm_nonneg z]

/-! ### The collar lift and the ring lift -/

/-- The collar lift `1 + ρ e^{iα} ↦ collarX ρ - i α/2π` (for `0 ≤ α ≤ π` this is the upper collar half). -/
def collarLift (q : ℂ) : ℂ :=
  ((collarX ‖q - 1‖ : ℝ) : ℂ) + ((-(Complex.arg (q - 1)) / (2 * Real.pi) : ℝ) : ℂ) * I

theorem collarLift_re (q : ℂ) : (collarLift q).re = collarX ‖q - 1‖ := by
  rw [collarLift, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

theorem collarLift_im (q : ℂ) : (collarLift q).im = -(Complex.arg (q - 1)) / (2 * Real.pi) := by
  rw [collarLift, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]

theorem collarX_le_iff {a b : ℝ} : collarX a ≤ collarX b ↔ b ≤ a := by
  unfold collarX; constructor <;> intro h <;> linarith

/-- The inverse of `collarX`. -/
def collarXinv (X : ℝ) : ℝ := 1 / 32 + (1 / 4 - X) * (7 / 2)

theorem collarX_collarXinv (X : ℝ) : collarX (collarXinv X) = X := by unfold collarX collarXinv; ring

theorem ringLift_re (q : ℂ) : (ringLift q).re = q.re / (5 * Complex.normSq q) := by
  rw [ringLift, Complex.inv_re, Complex.normSq_mul]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  rw [show Complex.normSq (5 : ℂ) = 25 by rw [Complex.normSq_apply]; norm_num]
  field_simp
  ring

theorem ringLift_im (q : ℂ) : (ringLift q).im = -q.im / (5 * Complex.normSq q) := by
  rw [ringLift, Complex.inv_im, Complex.normSq_mul]
  simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
  rw [show Complex.normSq (5 : ℂ) = 25 by rw [Complex.normSq_apply]; norm_num]
  field_simp
  ring

theorem ringLift_ringLift {w : ℂ} (hw : w ≠ 0) : ringLift ((5 * w)⁻¹) = w := by
  unfold ringLift
  field_simp

theorem tp4_eq_ringLift (τ : ℝ) : tp4 τ = ringLift (mp4 τ) + I := by
  rw [tp4, mp4, arcPt, arcPt, ringLift]
  have hE : Complex.exp (((0 + τ * (-(Real.pi / 2) - 0) : ℝ) : ℂ) * I) =
      (Complex.exp (((0 + τ * (Real.pi / 2 - 0) : ℝ) : ℂ) * I))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  rw [hE]
  have hne : Complex.exp (((0 + τ * (Real.pi / 2 - 0) : ℝ) : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
  field_simp
  push_cast
  ring

theorem arg_real_mul_exp {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.arg ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) = θ := by
  rw [Complex.exp_mul_I]; exact Complex.arg_mul_cos_add_sin_mul_I hr hθ

theorem collarLift_mp2 {τ : ℝ} (hτ : τ ∈ unitInterval) : collarLift (mp2 τ) = tp2 τ - I := by
  have hsub : mp2 τ - 1 = ((1 / 4 : ℝ) : ℂ) * Complex.exp (((Real.pi + τ * (0 - Real.pi) : ℝ) : ℂ) * I) := by
    rw [mp2, arcPt]; ring
  have hn : ‖mp2 τ - 1‖ = 1 / 4 := by
    rw [hsub, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  have harg : Complex.arg (mp2 τ - 1) = Real.pi + τ * (0 - Real.pi) := by
    rw [hsub]
    exact arg_real_mul_exp (by norm_num) ⟨by nlinarith [hτ.2, Real.pi_pos], by nlinarith [hτ.1, Real.pi_pos]⟩
  apply Complex.ext
  · rw [collarLift_re, hn, collarX_edge, Complex.sub_re, tp2_re, Complex.I_re, sub_zero]
  · rw [collarLift_im, harg, Complex.sub_im, tp2_im, Complex.I_im]
    field_simp
    ring

/-! ### The quadrant and its pieces -/

/-- The first quadrant of the floor page, `refPants ∩ {re ≥ 0, im ≥ 0}`. -/
def pageQ : Set ℂ := {q | 0 ≤ q.re ∧ 0 ≤ q.im ∧ ‖q‖ ≤ 8 ∧ 1 / 32 ≤ ‖q - 1‖}

/-- Its ring piece. -/
def ringQ : Set ℂ := {q | 0 ≤ q.re ∧ 0 ≤ q.im ∧ 2 ≤ ‖q‖ ∧ ‖q‖ ≤ 8}

/-- Its collar piece (the upper collar half about hole I). -/
def collarQ : Set ℂ := {q | 0 ≤ q.im ∧ 1 / 32 ≤ ‖q - 1‖ ∧ ‖q - 1‖ ≤ 1 / 4}

/-- The lift cell: `[0, 1/4] × [-1/2, 0]` minus the open disk `|w| < 1/40` at the corner `0`. -/
def liftQ : Set ℂ :=
  {w | 0 ≤ w.re ∧ w.re ≤ 1 / 4 ∧ -(1 / 2) ≤ w.im ∧ w.im ≤ 0 ∧ 1 / 1600 ≤ w.re ^ 2 + w.im ^ 2}

/-- **The first-quadrant lift.** -/
def quadLift (q : ℂ) : ℂ :=
  if 2 ≤ ‖q‖ then ringLift q else if ‖q - 1‖ ≤ 1 / 4 then collarLift q else midChart q - I

theorem norm_le_of_collarQ {q : ℂ} (hq : q ∈ collarQ) : ‖q‖ ≤ 5 / 4 := by
  have := norm_sub_norm_le q 1; rw [norm_one] at this; linarith [hq.2.2]

theorem re_ge_of_collarQ {q : ℂ} (hq : q ∈ collarQ) : 3 / 4 ≤ q.re := by
  have := Complex.abs_re_le_norm (q - 1)
  rw [Complex.sub_re, Complex.one_re] at this
  have h := abs_le.mp (this.trans hq.2.2)
  linarith [h.1]

theorem pageQ_eq : pageQ = ringQ ∪ collarQ ∪ midQ := by
  ext q
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    by_cases hr : 2 ≤ ‖q‖
    · exact Or.inl (Or.inl ⟨h1, h2, hr, h3⟩)
    by_cases hc : ‖q - 1‖ ≤ 1 / 4
    · exact Or.inl (Or.inr ⟨h2, h4, hc⟩)
    refine Or.inr ⟨h1, h2, ?_, ?_⟩
    · have := nsq q; nlinarith [norm_nonneg q]
    · have := nsq_sub_one q; nlinarith [norm_nonneg (q - 1)]
  · rintro ((⟨h1, h2, h3, h4⟩ | hq) | ⟨h1, h2, h3, h4⟩)
    · refine ⟨h1, h2, h4, ?_⟩
      have := norm_sub_norm_le q 1; rw [norm_one] at this; linarith
    · exact ⟨by linarith [re_ge_of_collarQ hq], hq.1, by linarith [norm_le_of_collarQ hq], hq.2.1⟩
    · refine ⟨h1, h2, by linarith [norm_le_of_sq (by norm_num : (0 : ℝ) ≤ 2) (by linarith)], ?_⟩
      have : 1 / 4 ≤ ‖q - 1‖ := by
        apply le_norm_of_sq (by norm_num)
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]; linarith
      linarith

theorem quadLift_ring {q : ℂ} (hq : q ∈ ringQ) : quadLift q = ringLift q := ite_eq_left_iff.mpr fun h => absurd hq.2.2.1 h

theorem quadLift_collar {q : ℂ} (hq : q ∈ collarQ) : quadLift q = collarLift q := by
  have h2 : ¬ (2 ≤ ‖q‖) := by have := norm_le_of_collarQ hq; intro h; linarith
  unfold quadLift
  split_ifs with h h'
  · exact absurd h h2
  · rfl
  · exact absurd hq.2.2 h'

theorem quadLift_mid {q : ℂ} (hq : q ∈ midQ) : quadLift q = midChart q - I := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  unfold quadLift
  split_ifs with hr hc
  · have h4' : q ∈ MS4 := ⟨le_antisymm h3 (by have := nsq q; nlinarith [norm_nonneg q]), h1, h2⟩
    rw [← image_mp4] at h4'
    obtain ⟨τ, hτ, rfl⟩ := h4'
    rw [midChart_mp4 hτ, tp4_eq_ringLift τ]; ring
  · have h5 : q ∈ MS2 := ⟨le_antisymm (by have := nsq_sub_one q; nlinarith [norm_nonneg (q - 1)]) h4, h2⟩
    rw [← image_mp2] at h5
    obtain ⟨τ, hτ, rfl⟩ := h5
    rw [midChart_mp2 hτ, collarLift_mp2 hτ]
  · rfl

/-! ### Continuity -/

theorem isClosed_ringQ : IsClosed ringQ := by
  unfold ringQ
  simp only [Set.ofPred_and]
  exact (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)))

theorem isClosed_collarQ : IsClosed collarQ := by
  unfold collarQ
  simp only [Set.ofPred_and]
  exact (isClosed_le continuous_const Complex.continuous_im).inter
    ((isClosed_le continuous_const (by fun_prop)).inter (isClosed_le (by fun_prop) continuous_const))

theorem isClosed_pageQ : IsClosed pageQ := by
  rw [pageQ_eq]; exact (isClosed_ringQ.union isClosed_collarQ).union isClosed_midQ

theorem isCompact_pageQ : IsCompact pageQ := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_pageQ ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 8)).subset ?_
  intro q hq
  rw [Metric.mem_closedBall, dist_zero_right]; exact hq.2.2.1

theorem continuousOn_arg_upper : ContinuousOn Complex.arg {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := by
  intro z hz
  by_cases hs : z ∈ Complex.slitPlane
  · exact (Complex.continuousAt_arg hs).continuousWithinAt
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
    have hre : z.re < 0 := lt_of_le_of_ne hs.1 (fun h => hz.2 (Complex.ext h hs.2))
    exact (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero hre hs.2).mono (fun x hx => hx.1)

theorem continuousOn_collarLift : ContinuousOn collarLift collarQ := by
  have harg : ContinuousOn (fun q : ℂ => Complex.arg (q - 1)) collarQ := by
    refine continuousOn_arg_upper.comp (continuous_id.sub continuous_const).continuousOn ?_
    intro q hq
    refine ⟨by simpa using hq.1, fun h => ?_⟩
    have := hq.2.1
    rw [show q - 1 = 0 from h, norm_zero] at this
    norm_num at this
  unfold collarLift collarX
  refine ContinuousOn.add (Complex.continuous_ofReal.comp_continuousOn (by fun_prop)) ?_
  exact (Complex.continuous_ofReal.comp_continuousOn (harg.neg.div_const _)).mul continuousOn_const

theorem continuousOn_quadLift : ContinuousOn quadLift pageQ := by
  have hR : ContinuousOn quadLift ringQ := by
    refine (continuousOn_ringLift.mono ?_).congr (fun q hq => quadLift_ring hq)
    intro q hq h
    have := hq.2.2.1
    rw [show q = 0 from h, norm_zero] at this
    norm_num at this
  have hC : ContinuousOn quadLift collarQ := continuousOn_collarLift.congr (fun q hq => quadLift_collar hq)
  have hM : ContinuousOn quadLift midQ :=
    (midChart.continuous.sub continuous_const).continuousOn.congr (fun q hq => quadLift_mid hq)
  rw [pageQ_eq]
  exact (hR.union_of_isClosed hC isClosed_ringQ isClosed_collarQ).union_of_isClosed hM
    (isClosed_ringQ.union isClosed_collarQ) isClosed_midQ

/-! ### Injectivity -/

theorem injOn_union_of_cross {X Y : Type*} {f : X → Y} {A B : Set X} (hA : InjOn f A) (hB : InjOn f B)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, f x = f y → x = y) : InjOn f (A ∪ B) := by
  rintro x (hx | hx) y (hy | hy) h
  · exact hA hx hy h
  · exact hAB x hx y hy h
  · exact (hAB y hy x hx h.symm).symm
  · exact hB hx hy h

theorem collarX_ge_of_collarQ {q : ℂ} (hq : q ∈ collarQ) : 3 / 16 ≤ collarX ‖q - 1‖ := by
  rw [← collarX_edge, collarX_le_iff]; exact hq.2.2

theorem norm_ringLift_le {q : ℂ} (hq : 2 ≤ ‖q‖) : ‖ringLift q‖ ≤ 1 / 10 := by
  rw [norm_ringLift]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

theorem midQ_of_ringQ {q : ℂ} (hq : q ∈ ringQ) (h2 : ‖q‖ = 2) : q ∈ midQ := by
  have hs := nsq q
  have hre : q.re ≤ 2 := by have := Complex.re_le_norm q; linarith
  refine ⟨hq.1, hq.2.1, by nlinarith, by nlinarith⟩

theorem midQ_of_collarQ {q : ℂ} (hq : q ∈ collarQ) (h4 : ‖q - 1‖ = 1 / 4) : q ∈ midQ := by
  have hs := nsq_sub_one q
  have hn := norm_le_of_collarQ hq
  have hs2 := nsq q
  refine ⟨by linarith [re_ge_of_collarQ hq], hq.1, by nlinarith [norm_nonneg q], by nlinarith⟩

theorem injOn_quadLift : InjOn quadLift pageQ := by
  have hR : InjOn quadLift ringQ := fun x hx y hy h =>
    ringLift_injective (by rw [← quadLift_ring hx, ← quadLift_ring hy]; exact h)
  have hC : InjOn quadLift collarQ := by
    intro x hx y hy h
    rw [quadLift_collar hx, quadLift_collar hy] at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    rw [collarLift_re, collarLift_re] at hre
    rw [collarLift_im, collarLift_im] at him
    have hn : ‖x - 1‖ = ‖y - 1‖ := collarX_injective hre
    have ha : Complex.arg (x - 1) = Complex.arg (y - 1) := by
      have hp : (0 : ℝ) < 2 * Real.pi := by positivity
      field_simp at him; linarith
    have hx1 := Complex.norm_mul_exp_arg_mul_I (x - 1)
    have hy1 := Complex.norm_mul_exp_arg_mul_I (y - 1)
    rw [hn, ha] at hx1
    have : x - 1 = y - 1 := hx1.symm.trans hy1
    linear_combination this
  have hM : InjOn quadLift midQ := fun x hx y hy h =>
    midChart.injective (by rw [quadLift_mid hx, quadLift_mid hy] at h; linear_combination h)
  have hRC : ∀ x ∈ ringQ, ∀ y ∈ collarQ, quadLift x = quadLift y → x = y := by
    intro x hx y hy h
    rw [quadLift_ring hx, quadLift_collar hy] at h
    have h1 := Complex.re_le_norm (ringLift x)
    have h2 := norm_ringLift_le hx.2.2.1
    have h3 := collarX_ge_of_collarQ hy
    have h4 := congrArg Complex.re h
    rw [collarLift_re] at h4
    linarith
  have hRM : ∀ x ∈ ringQ, ∀ y ∈ midQ, quadLift x = quadLift y → x = y := by
    intro x hx y hy h
    have hmT := midChart_mem hy
    rw [quadLift_ring hx, quadLift_mid hy] at h
    have hge : 1 / 10 ≤ ‖ringLift x‖ := by
      rw [h]; apply le_norm_of_sq (by norm_num)
      simp only [Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, sub_zero]; linarith [hmT.2.2.2.2]
    have hle := norm_ringLift_le hx.2.2.1
    have h2 : ‖x‖ = 2 := by
      rw [norm_ringLift] at hge hle
      have hx0 : 0 < ‖x‖ := by linarith [hx.2.2.1]
      rw [le_div_iff₀ (by positivity)] at hge
      linarith [hx.2.2.1]
    have hxm := midQ_of_ringQ hx h2
    apply midChart.injective
    have := quadLift_mid hxm
    rw [quadLift_ring hx, h] at this
    linear_combination -this
  have hCM : ∀ x ∈ collarQ, ∀ y ∈ midQ, quadLift x = quadLift y → x = y := by
    intro x hx y hy h
    have hmT := midChart_mem hy
    rw [quadLift_collar hx, quadLift_mid hy] at h
    have hre := congrArg Complex.re h
    rw [collarLift_re, Complex.sub_re, Complex.I_re, sub_zero] at hre
    have h3 := collarX_ge_of_collarQ hx
    have h4 : ‖x - 1‖ = 1 / 4 := by
      have : collarX ‖x - 1‖ = collarX (1 / 4) := by rw [collarX_edge]; linarith [hmT.2.1]
      exact collarX_injective this
    have hxm := midQ_of_collarQ hx h4
    apply midChart.injective
    have := quadLift_mid hxm
    rw [quadLift_collar hx, h] at this
    linear_combination -this
  rw [pageQ_eq]
  refine injOn_union_of_cross (injOn_union_of_cross hR hC hRC) hM ?_
  rintro x (hx | hx) y hy h
  · exact hRM x hx y hy h
  · exact hCM x hx y hy h

/-! ### The image -/

theorem normSq_pos_of_ringQ {q : ℂ} (hq : q ∈ ringQ) : 0 < Complex.normSq q := by
  rw [Complex.normSq_pos]; intro h; have := hq.2.2.1; rw [h, norm_zero] at this; norm_num at this

theorem mapsTo_quadLift : MapsTo quadLift pageQ liftQ := by
  rw [pageQ_eq]
  rintro q ((hq | hq) | hq)
  · rw [quadLift_ring hq]
    have hn := norm_ringLift_le hq.2.2.1
    have hpos := normSq_pos_of_ringQ hq
    have hre := Complex.abs_re_le_norm (ringLift q)
    have him := Complex.abs_im_le_norm (ringLift q)
    have hlow : 1 / 40 ≤ ‖ringLift q‖ := by
      rw [norm_ringLift, le_div_iff₀ (by linarith [hq.2.2.1])]; linarith [hq.2.2.2]
    have hs := nsq (ringLift q)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [ringLift_re]; exact div_nonneg hq.1 (by positivity)
    · linarith [(abs_le.mp hre).2]
    · linarith [(abs_le.mp him).1]
    · rw [ringLift_im, neg_div]; exact neg_nonpos.mpr (div_nonneg hq.2.1 (by positivity))
    · nlinarith [norm_nonneg (ringLift q)]
  · rw [quadLift_collar hq]
    have h1 := collarX_ge_of_collarQ hq
    have h2 : collarX ‖q - 1‖ ≤ 1 / 4 := by rw [← collarX_hole, collarX_le_iff]; exact hq.2.1
    have ha0 : 0 ≤ Complex.arg (q - 1) := Complex.arg_nonneg_iff.mpr (by simpa using hq.1)
    have ha1 := Complex.arg_le_pi (q - 1)
    have hp := Real.pi_pos
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [collarLift_re]; linarith
    · rw [collarLift_re]; exact h2
    · rw [collarLift_im, neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]; linarith
    · rw [collarLift_im, neg_div]; exact neg_nonpos.mpr (div_nonneg ha0 (by positivity))
    · rw [collarLift_re]; nlinarith [sq_nonneg (collarLift q).im]
  · rw [quadLift_mid hq]
    obtain ⟨h1, h2, h3, h4, h5⟩ := midChart_mem hq
    have hr : (midChart q - I).re = (midChart q).re := by simp
    have hi : (midChart q - I).im = (midChart q).im - 1 := by simp
    exact ⟨by rw [hr]; exact h1, by rw [hr]; linarith, by rw [hi]; linarith, by rw [hi]; linarith,
      by rw [hr, hi]; linarith⟩

theorem surjOn_quadLift : SurjOn quadLift pageQ liftQ := by
  rintro w ⟨h1, h2, h3, h4, h5⟩
  by_cases hr : w.re ^ 2 + w.im ^ 2 ≤ 1 / 100
  · -- the ring
    have hw0 : w ≠ 0 := by intro h; rw [h] at h5; norm_num at h5
    have hnw : ‖w‖ ≤ 1 / 10 := norm_le_of_sq (by norm_num) (by linarith)
    have hnw' : 1 / 40 ≤ ‖w‖ := le_norm_of_sq (by norm_num) (by linarith)
    set q := (5 * w)⁻¹ with hq
    have hpos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw0
    have hnq : ‖q‖ = 1 / (5 * ‖w‖) := by rw [hq, norm_inv, norm_mul]; simp
    have hqR : q ∈ ringQ := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hq, Complex.inv_re, Complex.normSq_mul]
        simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
        exact div_nonneg (by linarith) (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      · rw [hq, Complex.inv_im, Complex.normSq_mul]
        simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
        rw [neg_div]
        exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith)
          (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)))
      · rw [hnq, le_div_iff₀ (by positivity)]; linarith
      · rw [hnq, div_le_iff₀ (by positivity)]; linarith
    refine ⟨q, ?_, ?_⟩
    · rw [pageQ_eq]; exact Or.inl (Or.inl hqR)
    · rw [quadLift_ring hqR, hq, ringLift_ringLift hw0]
  by_cases hc : 3 / 16 ≤ w.re
  · -- the collar
    set ρ := collarXinv w.re with hρ
    set α := -(2 * Real.pi * w.im) with hα
    have hρ1 : 1 / 32 ≤ ρ := by rw [hρ, collarXinv]; linarith
    have hρ2 : ρ ≤ 1 / 4 := by rw [hρ, collarXinv]; linarith
    have hα0 : 0 ≤ α := by rw [hα]; nlinarith [Real.pi_pos]
    have hα1 : α ≤ Real.pi := by rw [hα]; nlinarith [Real.pi_pos]
    set q := 1 + (ρ : ℂ) * Complex.exp ((α : ℂ) * I) with hq
    have hsub : q - 1 = (ρ : ℂ) * Complex.exp ((α : ℂ) * I) := by rw [hq]; ring
    have hn : ‖q - 1‖ = ρ := by
      rw [hsub, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have harg : Complex.arg (q - 1) = α := by
      rw [hsub]; exact arg_real_mul_exp (by linarith) ⟨by linarith [Real.pi_pos], hα1⟩
    have hqC : q ∈ collarQ := by
      refine ⟨?_, by rw [hn]; exact hρ1, by rw [hn]; exact hρ2⟩
      have : 0 ≤ (q - 1).im := by
        rw [← Complex.arg_nonneg_iff, harg]; exact hα0
      simpa using this
    refine ⟨q, ?_, ?_⟩
    · rw [pageQ_eq]; exact Or.inl (Or.inr hqC)
    · rw [quadLift_collar hqC]
      apply Complex.ext
      · rw [collarLift_re, hn, hρ, collarX_collarXinv]
      · rw [collarLift_im, harg, hα]; field_simp
  · -- the middle cell
    have hT : w + I ∈ midT := by
      simp only [midT, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, add_zero]
      refine ⟨h1, by linarith, by linarith, by linarith, by nlinarith⟩
    rw [← midChart_image] at hT
    obtain ⟨q, hqM, hqe⟩ := hT
    refine ⟨q, ?_, ?_⟩
    · rw [pageQ_eq]; exact Or.inr hqM
    · rw [quadLift_mid hqM, hqe]; ring

theorem bijOn_quadLift : BijOn quadLift pageQ liftQ := ⟨mapsTo_quadLift, injOn_quadLift, surjOn_quadLift⟩

/-- **The first-quadrant chart** `pageQ ≃ₜ liftQ`. -/
def quadHomeo : pageQ ≃ₜ liftQ := by
  haveI : CompactSpace pageQ := isCompact_iff_compactSpace.mp isCompact_pageQ
  exact (continuousOn_quadLift.mapsToRestrict mapsTo_quadLift).homeoOfEquivCompactToT2
    (f := bijOn_quadLift.equiv quadLift)

theorem quadHomeo_apply (q : pageQ) : (quadHomeo q : ℂ) = quadLift q := rfl

end Poincare4D.ActualBoundaryPsi.TorusCore
