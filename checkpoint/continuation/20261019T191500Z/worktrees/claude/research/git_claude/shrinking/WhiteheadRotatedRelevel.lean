import WhiteheadRotationPair
import WhiteheadSpanningDiskReLevel
import WhiteheadSpanningDiskFlat
import WhiteheadCantorExitDense

/-!
# The actual Cantor-valued height sub-induction on the rotated stages (CL-ROTATED-PAIR-RELEVEL, checkpoint 2)

Freedman 1982, pp. 408–409, for one disk and the chosen rotated descendant stages (`e6900cf9`, root decision
`1ab195bc`). Every ingredient is an actual object; no stage decomposition, limit height or avoidance is an input.

* **Pieces** (`paramPiece`): the images of the rotated pieces `pieceSet (hatchAngle h) w` under the original affine
  hatch parametrizations `hatchHomeoA/B` (`spanHatchLow 2 = hatchHomeoA '' closedBall 0 2`, likewise `B`). They are
  compact and nonempty, disjoint at equal depth (`paramPiece_disjoint`), each child lies in the interior of its parent
  (`paramPiece_append_subset_interior`), and `diam ≤ wtr^|w| / 16` (`diam_paramPiece_le`).
  `mem_rotStage_iff_paramPiece`: a hatch point lies in the depth-`j+1` rotated stage iff it lies in a depth-`j` piece.
* **Re-leveling** (`exists_relevel_finset`): several pieces at once, each with its own constant region.
* **One step** (`exists_stage_step`, invariant `StageInv`): child values are new actual Cantor exit levels within the
  step size of the parent value (`exists_exitLevels_near`). The next step size is
  `min (ε/2) (separation/8) (gap-free radius/4)`, the radius coming from `exists_ball_avoiding_gaps`.
* **The limit** (`stageSeq`, `exists_stage_limit`): geometric step sizes, tails `≤ 2 ε_q`, a continuous uniform limit.
* **`exists_rotated_subinduction`** delivers the limit height `θ`, with:
  * `|θ - θ₀| ≤ κ`, and `θ = θ₀` off the hatch interiors, so the boundary keeps level `L`;
  * full clasp separation, hence an embedded and flat (`IsFlatTwoCell`) lifted truncated disk;
  * all-depth stage-wise gap avoidance and open-box avoidance;
  * injectivity on the limit set of hatch points lying in all stages.

Not claimed: multi-disk families, the signed/ramified design, radial coherence across Cantor branches, the original
Casson pair/design identification, DET or the Poincaré theorem.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Real Topology

/-! ### The affine hatch parametrizations as homeomorphisms -/

theorem re_ofReal_add_mul_I (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
theorem im_ofReal_add_mul_I (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp

theorem wtε_mul_wtr_ne : wtε * wtr ≠ 0 := by unfold wtε wtr; norm_num
theorem four_mul_wtr_ne : 4 * wtr ≠ 0 := by unfold wtr; norm_num

/-- `z ↦ (1/8 + wtε·wtr·Re z, 4·wtr·Im z)` (hatch A, the definition of `spanHatchLow`). -/
def hatchHomeoA : ℂ ≃ₜ ℝ × ℝ where
  toFun z := ((1 / 8 : ℝ) + wtε * wtr * z.re, 4 * wtr * z.im)
  invFun p := (((p.1 - 1 / 8) / (wtε * wtr) : ℝ) : ℂ) + ((p.2 / (4 * wtr) : ℝ) : ℂ) * Complex.I
  left_inv z := by
    apply Complex.ext
    · show (((((1 / 8 + wtε * wtr * z.re) - 1 / 8) / (wtε * wtr) : ℝ) : ℂ) + ((4 * wtr * z.im / (4 * wtr) : ℝ) : ℂ) *
        Complex.I).re = z.re
      rw [re_ofReal_add_mul_I, add_sub_cancel_left, mul_div_cancel_left₀ _ wtε_mul_wtr_ne]
    · show (((((1 / 8 + wtε * wtr * z.re) - 1 / 8) / (wtε * wtr) : ℝ) : ℂ) + ((4 * wtr * z.im / (4 * wtr) : ℝ) : ℂ) *
        Complex.I).im = z.im
      rw [im_ofReal_add_mul_I, mul_div_cancel_left₀ _ four_mul_wtr_ne]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · show (1 / 8 : ℝ) + wtε * wtr * ((((p.1 - 1 / 8) / (wtε * wtr) : ℝ) : ℂ) + ((p.2 / (4 * wtr) : ℝ) : ℂ) *
        Complex.I).re = p.1
      rw [re_ofReal_add_mul_I, mul_div_cancel₀ _ wtε_mul_wtr_ne]; ring
    · show 4 * wtr * ((((p.1 - 1 / 8) / (wtε * wtr) : ℝ) : ℂ) + ((p.2 / (4 * wtr) : ℝ) : ℂ) * Complex.I).im = p.2
      rw [im_ofReal_add_mul_I, mul_div_cancel₀ _ four_mul_wtr_ne]
  continuous_toFun := (continuous_const.add (continuous_const.mul Complex.continuous_re)).prodMk
    (continuous_const.mul Complex.continuous_im)
  continuous_invFun := (Complex.continuous_ofReal.comp ((continuous_fst.sub continuous_const).div_const _)).add
    ((Complex.continuous_ofReal.comp (continuous_snd.div_const _)).mul continuous_const)

/-- `z ↦ (2π - 1/8 - wtε·wtr·Re z, -(4·wtr·Im z))` (hatch B, the definition of `spanHatchHigh`). -/
def hatchHomeoB : ℂ ≃ₜ ℝ × ℝ where
  toFun z := (2 * π - (1 / 8 : ℝ) - wtε * wtr * z.re, -(4 * wtr * z.im))
  invFun p := (((2 * π - 1 / 8 - p.1) / (wtε * wtr) : ℝ) : ℂ) + ((-p.2 / (4 * wtr) : ℝ) : ℂ) * Complex.I
  left_inv z := by
    apply Complex.ext
    · show (((((2 * π - 1 / 8) - (2 * π - 1 / 8 - wtε * wtr * z.re)) / (wtε * wtr) : ℝ) : ℂ) +
        ((-(-(4 * wtr * z.im)) / (4 * wtr) : ℝ) : ℂ) * Complex.I).re = z.re
      rw [re_ofReal_add_mul_I, sub_sub_cancel, mul_div_cancel_left₀ _ wtε_mul_wtr_ne]
    · show (((((2 * π - 1 / 8) - (2 * π - 1 / 8 - wtε * wtr * z.re)) / (wtε * wtr) : ℝ) : ℂ) +
        ((-(-(4 * wtr * z.im)) / (4 * wtr) : ℝ) : ℂ) * Complex.I).im = z.im
      rw [im_ofReal_add_mul_I, neg_neg, mul_div_cancel_left₀ _ four_mul_wtr_ne]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · show 2 * π - (1 / 8 : ℝ) - wtε * wtr * ((((2 * π - 1 / 8 - p.1) / (wtε * wtr) : ℝ) : ℂ) +
        ((-p.2 / (4 * wtr) : ℝ) : ℂ) * Complex.I).re = p.1
      rw [re_ofReal_add_mul_I, mul_div_cancel₀ _ wtε_mul_wtr_ne]; ring
    · show -(4 * wtr * ((((2 * π - 1 / 8 - p.1) / (wtε * wtr) : ℝ) : ℂ) +
        ((-p.2 / (4 * wtr) : ℝ) : ℂ) * Complex.I).im) = p.2
      rw [im_ofReal_add_mul_I, mul_div_cancel₀ _ four_mul_wtr_ne, neg_neg]
  continuous_toFun := ((continuous_const.sub continuous_const).sub (continuous_const.mul Complex.continuous_re)).prodMk
    (continuous_const.mul Complex.continuous_im).neg
  continuous_invFun := (Complex.continuous_ofReal.comp ((continuous_const.sub continuous_fst).div_const _)).add
    ((Complex.continuous_ofReal.comp (continuous_snd.neg.div_const _)).mul continuous_const)

theorem hatchHomeoA_apply (z : ℂ) : hatchHomeoA z = ((1 / 8 : ℝ) + wtε * wtr * z.re, 4 * wtr * z.im) := rfl
theorem hatchHomeoB_apply (z : ℂ) :
    hatchHomeoB z = (2 * π - (1 / 8 : ℝ) - wtε * wtr * z.re, -(4 * wtr * z.im)) := rfl

theorem spanHatchLow_eq_image (R : ℝ) : spanHatchLow R = hatchHomeoA '' closedBall (0 : ℂ) R := rfl
theorem spanHatchHigh_eq_image (R : ℝ) : spanHatchHigh R = hatchHomeoB '' closedBall (0 : ℂ) R := rfl

/-- Both hatch maps are `1/64`-Lipschitz (for the sup metric on `ℝ × ℝ`). -/
theorem dist_hatchHomeoA_le (z z' : ℂ) : dist (hatchHomeoA z) (hatchHomeoA z') ≤ 1 / 64 * dist z z' := by
  rw [Prod.dist_eq, hatchHomeoA_apply, hatchHomeoA_apply, Real.dist_eq, Real.dist_eq, dist_eq_norm]
  have hre := Complex.abs_re_le_norm (z - z')
  have him := Complex.abs_im_le_norm (z - z')
  rw [Complex.sub_re] at hre; rw [Complex.sub_im] at him
  refine max_le ?_ ?_
  · rw [show (1 / 8 : ℝ) + wtε * wtr * z.re - (1 / 8 + wtε * wtr * z'.re) = wtε * wtr * (z.re - z'.re) by ring, abs_mul,
      abs_of_pos (by unfold wtε wtr; norm_num)]
    unfold wtε wtr; nlinarith [abs_nonneg (z.re - z'.re)]
  · rw [show 4 * wtr * z.im - 4 * wtr * z'.im = 4 * wtr * (z.im - z'.im) by ring, abs_mul,
      abs_of_pos (by unfold wtr; norm_num)]
    unfold wtr; nlinarith [abs_nonneg (z.im - z'.im)]

theorem dist_hatchHomeoB_le (z z' : ℂ) : dist (hatchHomeoB z) (hatchHomeoB z') ≤ 1 / 64 * dist z z' := by
  rw [Prod.dist_eq, hatchHomeoB_apply, hatchHomeoB_apply, Real.dist_eq, Real.dist_eq, dist_eq_norm]
  have hre := Complex.abs_re_le_norm (z - z')
  have him := Complex.abs_im_le_norm (z - z')
  rw [Complex.sub_re] at hre; rw [Complex.sub_im] at him
  refine max_le ?_ ?_
  · rw [show 2 * π - (1 / 8 : ℝ) - wtε * wtr * z.re - (2 * π - 1 / 8 - wtε * wtr * z'.re) =
        -(wtε * wtr * (z.re - z'.re)) by ring, abs_neg, abs_mul, abs_of_pos (by unfold wtε wtr; norm_num)]
    unfold wtε wtr; nlinarith [abs_nonneg (z.re - z'.re)]
  · rw [show -(4 * wtr * z.im) - -(4 * wtr * z'.im) = -(4 * wtr * (z.im - z'.im)) by ring, abs_neg, abs_mul,
      abs_of_pos (by unfold wtr; norm_num)]
    unfold wtr; nlinarith [abs_nonneg (z.im - z'.im)]

/-! ### The parameter-plane pieces -/

/-- The hatch homeomorphism of a tag (`false`: hatch A, `true`: hatch B). -/
def hatchHomeo (h : Bool) : ℂ ≃ₜ ℝ × ℝ := if h then hatchHomeoB else hatchHomeoA

/-- The frame angle of a tag's hatch in the first rotated frame. -/
def hatchAngle (h : Bool) : ℝ := if h then 2 * π - 1 / 4 else π - 1 / 4

theorem hatchAngle_generic (h : Bool) : IsGenericAngle (hatchAngle h) := by
  cases h
  · exact hatchA_angle_generic
  · exact hatchB_angle_generic

/-- The parameter-plane piece of tag `h` and word `w`. -/
def paramPiece (i : Bool × List Bool) : Set (ℝ × ℝ) := hatchHomeo i.1 '' pieceSet (hatchAngle i.1) i.2

theorem isCompact_pieceSet (a : ℝ) (w : List Bool) : IsCompact (pieceSet a w) := isCompact_closedBall _ _

theorem pieceSet_nonempty (a : ℝ) (w : List Bool) : (pieceSet a w).Nonempty :=
  ⟨pieceCenter a w, mem_closedBall_self (by have := pow_nonneg wtr_pos'.le w.length; linarith)⟩

theorem isCompact_paramPiece (i : Bool × List Bool) : IsCompact (paramPiece i) :=
  (isCompact_pieceSet _ _).image (hatchHomeo i.1).continuous

theorem paramPiece_nonempty (i : Bool × List Bool) : (paramPiece i).Nonempty :=
  (pieceSet_nonempty _ _).image _

theorem dist_hatchHomeo_le (h : Bool) (z z' : ℂ) : dist (hatchHomeo h z) (hatchHomeo h z') ≤ 1 / 64 * dist z z' := by
  cases h
  · exact dist_hatchHomeoA_le z z'
  · exact dist_hatchHomeoB_le z z'

theorem diam_paramPiece_le (i : Bool × List Bool) : Metric.diam (paramPiece i) ≤ 1 / 16 * wtr ^ i.2.length := by
  have hb : Bornology.IsBounded (pieceSet (hatchAngle i.1) i.2) := isBounded_closedBall
  have hd := diam_pieceSet_le (hatchAngle i.1) i.2
  refine Metric.diam_le_of_forall_dist_le (mul_nonneg (by norm_num) (pow_nonneg wtr_pos'.le _)) ?_
  rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
  calc _ ≤ 1 / 64 * dist z z' := dist_hatchHomeo_le i.1 z z'
    _ ≤ 1 / 64 * (4 * wtr ^ i.2.length) :=
      mul_le_mul_of_nonneg_left ((Metric.dist_le_diam_of_mem hb hz hz').trans hd) (by norm_num)
    _ = 1 / 16 * wtr ^ i.2.length := by ring

/-- Distinct pieces of the same depth are disjoint (different tags: different hatches). -/
theorem paramPiece_disjoint {i j : Bool × List Bool} (hl : i.2.length = j.2.length) (hne : i ≠ j) :
    Disjoint (paramPiece i) (paramPiece j) := by
  obtain ⟨h, w⟩ := i
  obtain ⟨h', w'⟩ := j
  by_cases hh : h = h'
  · subst hh
    have hw : w ≠ w' := fun e => hne (by rw [e])
    exact (Set.disjoint_image_iff (hatchHomeo h).injective).2 (pieceSet_disjoint _ hl hw)
  · have hA : ∀ (g : Bool) (u : List Bool), paramPiece (g, u) ⊆ hatchHomeo g '' closedBall (0 : ℂ) 2 :=
      fun g u => image_mono (pieceSet_subset_closedBall _ u)
    have hdisj := disjoint_spanHatchLow_spanHatchHigh (le_refl (2 : ℝ))
    cases h <;> cases h'
    · exact absurd rfl hh
    · exact hdisj.mono (hA false w) (hA true w')
    · exact hdisj.symm.mono (hA true w) (hA false w')
    · exact absurd rfl hh

/-- **Interior nesting**: a child piece lies in the interior of its parent. -/
theorem paramPiece_append_subset_interior (h : Bool) (w : List Bool) (b : Bool) :
    paramPiece (h, w ++ [b]) ⊆ interior (paramPiece (h, w)) := by
  have hball := pieceSet_append_subset_ball (hatchAngle h) w b
  have hopen : IsOpen (hatchHomeo h '' ball (pieceCenter (hatchAngle h) w) (2 * wtr ^ w.length)) :=
    (hatchHomeo h).isOpenMap _ isOpen_ball
  refine (image_mono hball).trans (interior_maximal (image_mono ball_subset_closedBall) hopen)

/-- **The pieces of a depth are exactly the hatch points in the corresponding rotated stage.** -/
theorem mem_rotStage_iff_paramPiece (h : Bool) {z : ℂ} (hz : ‖z‖ ≤ 2) (j : ℕ) :
    spanMap (hatchHomeo h z) ∈ rotStage (j + 1) ↔ ∃ w : List Bool, w.length = j ∧ hatchHomeo h z ∈ paramPiece (h, w) := by
  have hiff : ∀ w : List Bool, hatchHomeo h z ∈ paramPiece (h, w) ↔ z ∈ pieceSet (hatchAngle h) w :=
    fun w => (hatchHomeo h).injective.mem_set_image
  simp only [hiff]
  cases h
  · exact hatchLow_mem_rotStage_iff hz j
  · exact hatchHigh_mem_rotStage_iff hz j

/-! ### Re-leveling over a finset, with a separate constant region for every piece -/

theorem exists_common_radius_finset {X : Type*} [MetricSpace X] {ι : Type*} (s : Finset ι) {K U : ι → Set X}
    (hK : ∀ i ∈ s, IsCompact (K i)) (hU : ∀ i ∈ s, IsOpen (U i)) (hKU : ∀ i ∈ s, K i ⊆ U i)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (K i) (K j)) :
    ∃ r, 0 < r ∧ (∀ i ∈ s, thickening r (K i) ⊆ U i) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (thickening r (K i)) (thickening r (K j)) := by
  have h1 : ∀ i : s, ∃ r : ℝ, 0 < r ∧ thickening r (K i) ⊆ U i := fun i =>
    (hK i i.2).exists_thickening_subset_open (hU i i.2) (hKU i i.2)
  choose r₁ hr₁ hr₁U using h1
  have h2 : ∀ p : s × s, ∃ δ : ℝ, 0 < δ ∧ ((p.1 : ι) ≠ p.2 → Disjoint (thickening δ (K p.1)) (thickening δ (K p.2))) := by
    intro p
    by_cases hp : (p.1 : ι) = p.2
    · exact ⟨1, one_pos, fun h => (h hp).elim⟩
    · obtain ⟨δ, hδ, h⟩ := (hdisj p.1 p.1.2 p.2 p.2.2 hp).exists_thickenings (hK p.1 p.1.2) (hK p.2 p.2.2).isClosed
      exact ⟨δ, hδ, fun _ => h⟩
  choose δ hδ hδdisj using h2
  obtain ⟨a, ha, hai⟩ := exists_pos_le_of_finite r₁ hr₁
  obtain ⟨b, hb, hbi⟩ := exists_pos_le_of_finite δ hδ
  refine ⟨min a b, lt_min ha hb, fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · exact (thickening_mono ((min_le_left _ _).trans (hai ⟨i, hi⟩)) _).trans (hr₁U ⟨i, hi⟩)
  · have := hδdisj (⟨i, hi⟩, ⟨j, hj⟩) hij
    exact this.mono (thickening_mono ((min_le_right _ _).trans (hbi _)) _)
      (thickening_mono ((min_le_right _ _).trans (hbi _)) _)

/-- **Re-leveling over a finset**: piece `i` is moved from the constant `c i` (valid on the open region `U i ⊇ K i`) to
`v i`; nothing changes off the disjoint thickenings, and the change is at most `M`. -/
theorem exists_relevel_finset {X : Type*} [MetricSpace X] {θ : X → ℝ} (hθ : Continuous θ) {ι : Type*}
    (s : Finset ι) {K U : ι → Set X} {c v : ι → ℝ} (hK : ∀ i ∈ s, IsCompact (K i)) (hKne : ∀ i ∈ s, (K i).Nonempty)
    (hU : ∀ i ∈ s, IsOpen (U i)) (hKU : ∀ i ∈ s, K i ⊆ U i) (hc : ∀ i ∈ s, ∀ x ∈ U i, θ x = c i)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (K i) (K j)) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i ∈ s, |v i - c i| ≤ M) :
    ∃ r, 0 < r ∧ (∀ i ∈ s, thickening r (K i) ⊆ U i) ∧
      ∃ θ' : X → ℝ, Continuous θ' ∧ (∀ i ∈ s, ∀ x ∈ K i, θ' x = v i) ∧
        (∀ x, (∀ i ∈ s, x ∉ thickening r (K i)) → θ' x = θ x) ∧ (∀ x, |θ' x - θ x| ≤ M) := by
  obtain ⟨r, hr, hrU, hrdisj⟩ := exists_common_radius_finset s hK hU hKU hdisj
  refine ⟨r, hr, hrU, fun x => θ x + ∑ i ∈ s, bump r (K i) x * (v i - c i),
    hθ.add (continuous_finsetSum _ fun i _ => (continuous_bump r (K i)).mul continuous_const), ?_, ?_, ?_⟩
  · intro i hi x hx
    show θ x + ∑ j ∈ s, bump r (K j) x * (v j - c j) = v i
    have hsum : ∑ j ∈ s, bump r (K j) x * (v j - c j) = bump r (K i) x * (v i - c i) := by
      refine Finset.sum_eq_single_of_mem i hi fun j hj hji => ?_
      have hxj : x ∉ thickening r (K j) := fun hxj =>
        Set.disjoint_left.1 (hrdisj i hi j hj (Ne.symm hji)) (self_subset_thickening hr _ hx) hxj
      rw [bump_of_not_mem_thickening hr (hKne j hj) hxj, zero_mul]
    rw [hsum, bump_of_mem r hx, one_mul, hc i hi x (hKU i hi hx)]
    ring
  · intro x hx
    show θ x + ∑ j ∈ s, bump r (K j) x * (v j - c j) = θ x
    rw [Finset.sum_eq_zero fun i hi => by rw [bump_of_not_mem_thickening hr (hKne i hi) (hx i hi), zero_mul], add_zero]
  · intro x
    show |θ x + ∑ j ∈ s, bump r (K j) x * (v j - c j) - θ x| ≤ M
    rw [add_sub_cancel_left]
    by_cases hx : ∃ i ∈ s, x ∈ thickening r (K i)
    · obtain ⟨i, hi, hxi⟩ := hx
      have hsum : ∑ j ∈ s, bump r (K j) x * (v j - c j) = bump r (K i) x * (v i - c i) := by
        refine Finset.sum_eq_single_of_mem i hi fun j hj hji => ?_
        have hxj : x ∉ thickening r (K j) := fun hxj => Set.disjoint_left.1 (hrdisj i hi j hj (Ne.symm hji)) hxi hxj
        rw [bump_of_not_mem_thickening hr (hKne j hj) hxj, zero_mul]
      rw [hsum, abs_mul, abs_of_nonneg (bump_nonneg r (K i) x)]
      calc bump r (K i) x * |v i - c i| ≤ 1 * M := mul_le_mul (bump_le_one hr _ x) (hM i hi) (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    · push Not at hx
      rw [Finset.sum_eq_zero fun i hi => by rw [bump_of_not_mem_thickening hr (hKne i hi) (hx i hi), zero_mul],
        abs_zero]
      exact hM0

/-! ### The stages of the sub-induction -/

section Stages

open DS045CantorGapIntervals Poincare4D.BingShrinking.Whitehead.CantorExit

/-- The indices of depth `q`: both tags, all words of length `q`. -/
def depthFinset (q : ℕ) : Finset (Bool × List Bool) :=
  ((Set.finite_univ (α := Bool)).prod (finite_words_length_eq q)).toFinset

theorem mem_depthFinset {q : ℕ} {i : Bool × List Bool} : i ∈ depthFinset q ↔ i.2.length = q := by
  simp [depthFinset]

/-- The parent index (drop the last letter). -/
def parentIdx (i : Bool × List Bool) : Bool × List Bool := (i.1, i.2.dropLast)

theorem parentIdx_length {q : ℕ} {i : Bool × List Bool} (hi : i.2.length = q + 1) : (parentIdx i).2.length = q := by
  simp [parentIdx, List.length_dropLast, hi]

theorem paramPiece_subset_interior_parent {q : ℕ} {i : Bool × List Bool} (hi : i.2.length = q + 1) :
    paramPiece i ⊆ interior (paramPiece (parentIdx i)) := by
  obtain ⟨h, w⟩ := i
  have hw : w ≠ [] := by intro e; subst e; simp at hi
  have := paramPiece_append_subset_interior h w.dropLast (w.getLast hw)
  rwa [List.dropLast_append_getLast hw] at this

/-- One stage: the height, the piece values and the next step size. -/
structure RelevelStage where
  θ : ℝ × ℝ → ℝ
  val : Bool × List Bool → ℝ
  ε : ℝ

/-- The invariant at depth `q` (base gap of depth `k`). -/
def StageInv (k q : ℕ) (D : RelevelStage) : Prop :=
  Continuous D.θ ∧
  (∀ i : Bool × List Bool, i.2.length = q → ∀ p ∈ paramPiece i, D.θ p = D.val i) ∧
  (∀ i : Bool × List Bool, i.2.length = q → D.val i ∈ cantorExitLevels) ∧
  0 < D.ε ∧
  (∀ i j : Bool × List Bool, i.2.length = q → j.2.length = q → i ≠ j → 8 * D.ε ≤ |D.val i - D.val j|) ∧
  (∀ i : Bool × List Bool, i.2.length = q → ∀ y, |y - D.val i| < 4 * D.ε → ∀ e : List Bool, e.length ≤ k + q + 1 →
    y ∉ closedGap e)

/-- The relation between consecutive stages. -/
def StageStep (q : ℕ) (D D' : RelevelStage) : Prop :=
  (∀ p, |D'.θ p - D.θ p| ≤ D.ε) ∧ D'.ε ≤ D.ε / 2 ∧
  (∀ p, (∀ i : Bool × List Bool, i.2.length = q → p ∉ interior (paramPiece i)) → D'.θ p = D.θ p)

/-- **The sub-induction step** (Freedman p. 408): re-level every depth-`q+1` piece to a nearby new exit level. -/
theorem exists_stage_step (k q : ℕ) (D : RelevelStage) (hD : StageInv k q D) :
    ∃ D' : RelevelStage, StageInv k (q + 1) D' ∧ StageStep q D D' := by
  obtain ⟨hcont, hconst, hexit, hε, hsep, -⟩ := hD
  -- injective sequences of exit levels near every parent value
  have hy : ∀ i : Bool × List Bool, ∃ y : ℕ → ℝ, i.2.length = q →
      Function.Injective y ∧ ∀ n, y n ∈ cantorExitLevels ∧ |y n - D.val i| < D.ε := by
    intro i
    by_cases hi : i.2.length = q
    · obtain ⟨y, hyinj, hyp⟩ := exists_exitLevels_near (hexit i hi).1.1 hε ∅
      exact ⟨y, fun _ => ⟨hyinj, fun n => ⟨(hyp n).1, (hyp n).2.1⟩⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hi⟩
  choose y hyspec using hy
  set newVal : Bool × List Bool → ℝ :=
    fun i => y (parentIdx i) (if i.2.getLast? = some true then 1 else 0) with hnewdef
  have hnew : ∀ i : Bool × List Bool, i.2.length = q + 1 →
      newVal i ∈ cantorExitLevels ∧ |newVal i - D.val (parentIdx i)| < D.ε := fun i hi =>
    (hyspec (parentIdx i) (parentIdx_length hi)).2 _
  -- distinct children get distinct values
  have hne : ∀ i j : Bool × List Bool, i.2.length = q + 1 → j.2.length = q + 1 → i ≠ j → newVal i ≠ newVal j := by
    intro i j hi hj hij heq
    by_cases hp : parentIdx i = parentIdx j
    · -- siblings: the last letters differ
      have hinj := (hyspec (parentIdx i) (parentIdx_length hi)).1
      have hlast : i.2.getLast? ≠ j.2.getLast? := by
        intro hl
        apply hij
        obtain ⟨h, w⟩ := i
        obtain ⟨h', w'⟩ := j
        simp only [parentIdx, Prod.mk.injEq] at hp
        obtain ⟨rfl, hd⟩ := hp
        have hw : w ≠ [] := by intro e; subst e; simp at hi
        have hw' : w' ≠ [] := by intro e; subst e; simp at hj
        rw [List.getLast?_eq_some_getLast hw, List.getLast?_eq_some_getLast hw', Option.some.injEq] at hl
        rw [← List.dropLast_append_getLast hw, ← List.dropLast_append_getLast hw', hd, hl]
      have heq' : y (parentIdx i) (if i.2.getLast? = some true then 1 else 0) =
          y (parentIdx i) (if j.2.getLast? = some true then 1 else 0) := by
        have := heq; simp only [hnewdef] at this; rw [hp] at this ⊢; exact this
      have := hinj heq'
      apply hlast
      obtain ⟨h, w⟩ := i
      obtain ⟨h', w'⟩ := j
      have hw : w ≠ [] := by intro e; subst e; simp at hi
      have hw' : w' ≠ [] := by intro e; subst e; simp at hj
      simp only [List.getLast?_eq_some_getLast hw, List.getLast?_eq_some_getLast hw', Option.some.injEq] at this ⊢
      cases hb : w.getLast hw <;> cases hb' : w'.getLast hw' <;> simp_all
    · have h1 := (hnew i hi).2
      have h2 := (hnew j hj).2
      have h3 := hsep _ _ (parentIdx_length hi) (parentIdx_length hj) hp
      rw [heq] at h1
      have : |D.val (parentIdx i) - D.val (parentIdx j)| < 2 * D.ε := by
        calc |D.val (parentIdx i) - D.val (parentIdx j)| ≤
              |newVal j - D.val (parentIdx i)| + |newVal j - D.val (parentIdx j)| := by
              rw [abs_sub_comm (newVal j)]; exact abs_sub_le _ _ _
          _ < D.ε + D.ε := add_lt_add h1 h2
          _ = 2 * D.ε := by ring
      linarith
  -- the re-leveling over the depth-(q+1) pieces
  obtain ⟨r, hr, hrU, θ', hθ'c, hθ'K, hθ'off, hθ'M⟩ :=
    exists_relevel_finset hcont (depthFinset (q + 1)) (K := paramPiece) (U := fun i => interior (paramPiece (parentIdx i)))
      (c := fun i => D.val (parentIdx i)) (v := newVal)
      (fun i _ => isCompact_paramPiece i) (fun i _ => paramPiece_nonempty i) (fun i _ => isOpen_interior)
      (fun i hi => paramPiece_subset_interior_parent (mem_depthFinset.1 hi))
      (fun i hi x hx => hconst _ (parentIdx_length (mem_depthFinset.1 hi)) x (interior_subset hx))
      (fun i hi j hj hij => paramPiece_disjoint (by rw [mem_depthFinset.1 hi, mem_depthFinset.1 hj]) hij)
      hε.le (fun i hi => (hnew i (mem_depthFinset.1 hi)).2.le)
  -- the gap-free radii of the new values (depth `≤ k + q + 1`)
  have hρ : ∀ i : depthFinset (q + 1), ∃ δ : ℝ, 0 < δ ∧
      ∀ z, |z - newVal i| < δ → ∀ e : List Bool, e.length < k + q + 3 → z ∉ closedGap e := fun i =>
    exists_ball_avoiding_gaps (hnew i (mem_depthFinset.1 i.2)).1 (k + q + 3)
  choose ρf hρpos hρf using hρ
  obtain ⟨ρ, hρ0, hρle⟩ := exists_pos_le_of_finite ρf hρpos
  -- the minimal separation of the new values
  set sepf : depthFinset (q + 1) × depthFinset (q + 1) → ℝ :=
    fun pq => if (pq.1 : Bool × List Bool) = pq.2 then 1 else |newVal pq.1 - newVal pq.2| with hsepf
  have hsepf_pos : ∀ pq, 0 < sepf pq := by
    intro pq
    simp only [hsepf]
    split_ifs with h
    · exact one_pos
    · exact abs_pos.2 (sub_ne_zero.2 (hne _ _ (mem_depthFinset.1 pq.1.2) (mem_depthFinset.1 pq.2.2) h))
  obtain ⟨σ, hσ0, hσle⟩ := exists_pos_le_of_finite sepf hsepf_pos
  set ε' := min (D.ε / 2) (min (σ / 8) (ρ / 4)) with hε'def
  have hε'0 : 0 < ε' := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hε'1 : ε' ≤ D.ε / 2 := min_le_left _ _
  have hε'2 : ε' ≤ σ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hε'3 : ε' ≤ ρ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨⟨θ', newVal, ε'⟩, ⟨hθ'c, fun i hi p hp => hθ'K i (mem_depthFinset.2 hi) p hp,
    fun i hi => (hnew i hi).1, hε'0, ?_, ?_⟩, ⟨fun p => hθ'M p, hε'1, ?_⟩⟩
  · intro i j hi hj hij
    have := hσle (⟨i, mem_depthFinset.2 hi⟩, ⟨j, mem_depthFinset.2 hj⟩)
    simp only [hsepf, hij, ↓reduceIte] at this
    show 8 * ε' ≤ |newVal i - newVal j|
    linarith
  · intro i hi z hz e he
    exact hρf ⟨i, mem_depthFinset.2 hi⟩ z (by have := hρle ⟨i, mem_depthFinset.2 hi⟩; show |z - newVal i| < _; linarith)
      e (by omega)
  · intro p hp
    refine hθ'off p fun i hi hpi => hp (parentIdx i) (parentIdx_length (mem_depthFinset.1 hi)) (hrU i hi hpi)

end Stages

/-! ### The stage sequence and its limit -/

section Sequence

open DS045CantorGapIntervals Poincare4D.BingShrinking.Whitehead.CantorExit

/-- The stages, by recursion (each step chosen by `exists_stage_step`). -/
noncomputable def stageSeq (k : ℕ) (D₀ : RelevelStage) (h₀ : StageInv k 0 D₀) :
    (q : ℕ) → {D : RelevelStage // StageInv k q D}
  | 0 => ⟨D₀, h₀⟩
  | q + 1 => ⟨Classical.choose (exists_stage_step k q (stageSeq k D₀ h₀ q).1 (stageSeq k D₀ h₀ q).2),
      (Classical.choose_spec (exists_stage_step k q (stageSeq k D₀ h₀ q).1 (stageSeq k D₀ h₀ q).2)).1⟩

variable {k : ℕ} {D₀ : RelevelStage} {h₀ : StageInv k 0 D₀}

theorem stageSeq_succ (q : ℕ) :
    (stageSeq k D₀ h₀ (q + 1)).1 =
      Classical.choose (exists_stage_step k q (stageSeq k D₀ h₀ q).1 (stageSeq k D₀ h₀ q).2) := rfl

theorem stageSeq_step (q : ℕ) : StageStep q (stageSeq k D₀ h₀ q).1 (stageSeq k D₀ h₀ (q + 1)).1 := by
  rw [stageSeq_succ]
  exact (Classical.choose_spec (exists_stage_step k q (stageSeq k D₀ h₀ q).1 (stageSeq k D₀ h₀ q).2)).2

theorem stageSeq_zero : (stageSeq k D₀ h₀ 0).1 = D₀ := rfl

theorem stageSeq_eps_pos (q : ℕ) : 0 < (stageSeq k D₀ h₀ q).1.ε := (stageSeq k D₀ h₀ q).2.2.2.2.1

theorem stageSeq_eps_le' (q j : ℕ) : (stageSeq k D₀ h₀ (q + j)).1.ε ≤ (stageSeq k D₀ h₀ q).1.ε / 2 ^ j := by
  induction j with
  | zero => simp only [Nat.add_zero, pow_zero, div_one, le_refl]
  | succ j ih =>
    have h := (stageSeq_step (k := k) (D₀ := D₀) (h₀ := h₀) (q + j)).2.1
    calc (stageSeq k D₀ h₀ (q + (j + 1))).1.ε ≤ (stageSeq k D₀ h₀ (q + j)).1.ε / 2 := h
      _ ≤ (stageSeq k D₀ h₀ q).1.ε / 2 ^ j / 2 := by linarith
      _ = (stageSeq k D₀ h₀ q).1.ε / 2 ^ (j + 1) := by rw [pow_succ]; ring

theorem stageSeq_eps_le (q j : ℕ) : (stageSeq k D₀ h₀ (j + q)).1.ε ≤ (stageSeq k D₀ h₀ q).1.ε / 2 ^ j := by
  rw [Nat.add_comm j q]; exact stageSeq_eps_le' q j

theorem summable_stageSeq_eps : Summable fun q => (stageSeq k D₀ h₀ q).1.ε := by
  refine Summable.of_nonneg_of_le (fun q => (stageSeq_eps_pos q).le) (fun q => ?_)
    ((summable_geometric_two).mul_left (stageSeq k D₀ h₀ 0).1.ε)
  have := stageSeq_eps_le' (k := k) (D₀ := D₀) (h₀ := h₀) 0 q
  rw [Nat.zero_add] at this
  calc _ ≤ (stageSeq k D₀ h₀ 0).1.ε / 2 ^ q := this
    _ = (stageSeq k D₀ h₀ 0).1.ε * (1 / 2) ^ q := by rw [one_div_pow]; ring

/-- The tails are at most twice the current step size. -/
theorem tsum_stageSeq_eps_le (q : ℕ) :
    ∑' j, (stageSeq k D₀ h₀ (j + q)).1.ε ≤ 2 * (stageSeq k D₀ h₀ q).1.ε := by
  have hs : Summable fun j => (stageSeq k D₀ h₀ q).1.ε * (1 / 2) ^ j := (summable_geometric_two).mul_left _
  calc ∑' j, (stageSeq k D₀ h₀ (j + q)).1.ε ≤ ∑' j, (stageSeq k D₀ h₀ q).1.ε * (1 / 2) ^ j := by
        refine Summable.tsum_le_tsum (fun j => ?_) ?_ hs
        · have := stageSeq_eps_le (k := k) (D₀ := D₀) (h₀ := h₀) q j
          calc _ ≤ (stageSeq k D₀ h₀ q).1.ε / 2 ^ j := this
            _ = _ := by rw [one_div_pow]; ring
        · exact Summable.of_nonneg_of_le (fun j => (stageSeq_eps_pos _).le)
            (fun j => by
              have := stageSeq_eps_le (k := k) (D₀ := D₀) (h₀ := h₀) q j
              calc _ ≤ (stageSeq k D₀ h₀ q).1.ε / 2 ^ j := this
                _ = _ := by rw [one_div_pow]; ring) hs
    _ = 2 * (stageSeq k D₀ h₀ q).1.ε := by rw [tsum_mul_left, tsum_geometric_two]; ring

/-- **The limit height** exists, is continuous, and is within `2 ε_q` of stage `q`. -/
theorem exists_stage_limit :
    ∃ θl : ℝ × ℝ → ℝ, Continuous θl ∧ ∀ q x, |θl x - (stageSeq k D₀ h₀ q).1.θ x| ≤ 2 * (stageSeq k D₀ h₀ q).1.ε := by
  obtain ⟨θl, hc, hb⟩ := exists_uniform_limit (fun q => (stageSeq k D₀ h₀ q).1.θ)
    (fun q => (stageSeq k D₀ h₀ q).2.1) (fun q => (stageSeq k D₀ h₀ q).1.ε) summable_stageSeq_eps
    (fun q x => (stageSeq_step q).1 x)
  exact ⟨θl, hc, fun q x => (hb q x).trans (tsum_stageSeq_eps_le q)⟩

end Sequence

/-! ### The assembled sub-induction on the original spanning disk -/

section Assembly

open DS045CantorGapIntervals Poincare4D.BingShrinking.Whitehead.CantorExit

/-- Points of the truncated boundary never lie in the OPEN `2`-tube (they sit at normal radius exactly `2`). -/
theorem spanMap_truncEdge_not_mem_openTube {p : ℝ × ℝ} (hp : p ∈ truncEdge 2) :
    spanMap p ∉ tubeChart '' (univ ×ˢ ball (0 : ℂ) 2) := by
  have hmem : boxLift 0 0 p ∈ boxLift 0 0 '' truncEdge 2 := ⟨p, hp, rfl⟩
  rw [boxLift_image_truncEdge (by norm_num) le_rfl 0 0] at hmem
  obtain ⟨u, hu⟩ := hmem
  have hsp : spanMap p = tubeChart (u, ((2 : ℝ) : ℂ) * collarNormal u) := by
    have h1 := congrArg Prod.fst hu
    have h2 := congrArg (fun x : Ambient => x.2.2) hu
    exact Prod.ext h1.symm h2.symm
  rintro ⟨y, ⟨-, hy⟩, hyx⟩
  have hnu := norm_inner_normal (R := 2) (by norm_num) u
  have hyR : ‖y.2‖ < 2 := mem_ball_zero_iff.1 hy
  have := tubeChart.injOn (mem_tubeChart_source_of_norm_le le_rfl hyR.le)
    (mem_tubeChart_source_of_norm_le le_rfl hnu.le) (hyx.trans hsp)
  rw [this, hnu] at hyR
  exact lt_irrefl _ hyR

theorem paramPiece_subset_hatch (i : Bool × List Bool) :
    paramPiece i ⊆ (if i.1 then spanHatchHigh 2 else spanHatchLow 2) := by
  obtain ⟨h, w⟩ := i
  cases h
  · exact image_mono (pieceSet_subset_closedBall _ w)
  · exact image_mono (pieceSet_subset_closedBall _ w)

/-- **The actual height sub-induction on the original spanning disk, for the rotated descendant stages**
(Freedman 1982, pp. 408–409, one disk). For a gap `v` of depth `k = |v|`, an exit tolerance `ε > 0` and a perturbation
budget `κ > 0`, there are `W` (with both exits `gapCentre v ∓ W` actual Cantor exit levels) and a continuous height `θ`
on the capsule plane with:
* `|θ - (L + boxHeight W)| ≤ κ`, and `θ = L + boxHeight W` off the interiors of the two hatched disks
  (`L = gapCentre v`); in particular `θ = L` on the truncated boundary (the inner-circle longitude is unchanged);
* full clasp separation, hence an embedded lift, and a flat 2-cell `heightLift θ '' truncDisk 2`;
* **all-depth box avoidance**: a hatch point lying in the depth-`j+1` rotated stage has level outside every closed
  Cantor gap of depth `≤ k + j + 1` (Freedman's (1) together with the upper diagonal boxes, note `9b636269`), and the
  lifted disk misses the open box `int tube × (L - w, L + w)`;
* **injectivity on the limit set**: `θ` is injective on the hatch points lying in all rotated stages.
Not claimed: multi-disk families, the signed/ramified design, radial coherence, the Casson pair. -/
theorem exists_rotated_subinduction (v : List Bool) (ε κ : ℝ) (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ W : ℝ, ∃ θ : ℝ × ℝ → ℝ,
      gapHalfWidth v < W ∧ W < gapHalfWidth v + ε ∧
      gapCentre v - W ∈ cantorExitLevels ∧ gapCentre v + W ∈ cantorExitLevels ∧
      Continuous θ ∧
      (∀ p, |θ p - (gapCentre v + boxHeight W p)| ≤ κ) ∧
      (∀ p, p ∉ interior (spanHatchLow 2) → p ∉ interior (spanHatchHigh 2) → θ p = gapCentre v + boxHeight W p) ∧
      (∀ p ∈ truncEdge 2, θ p = gapCentre v) ∧
      (∀ r ∈ Icc (-(1 / 8) : ℝ) (1 / 8), θ (r, 0) ≠ θ (r + 2 * π, 0)) ∧
      InjOn (heightLift θ) spanDomain ∧
      IsFlatTwoCell (heightLift θ '' truncDisk 2) ∧
      (∀ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 → ∀ j : ℕ, spanMap (hatchHomeo h z) ∈ rotStage (j + 1) →
        ∀ e : List Bool, e.length ≤ v.length + j + 1 → θ (hatchHomeo h z) ∉ closedGap e) ∧
      Disjoint (heightLift θ '' truncDisk 2) (spanOpenBox 2 (gapCentre v) (gapHalfWidth v)) ∧
      InjOn θ {p | ∃ h : Bool, ∃ z : ℂ, ‖z‖ ≤ 2 ∧ p = hatchHomeo h z ∧ ∀ j : ℕ, spanMap p ∈ rotStage (j + 1)} := by
  have hπ := pi_gt'
  -- the exits
  obtain ⟨η, hη, hηε, -, hl, hr⟩ := exists_symmetric_cantor_exits v ε hε
  set L := gapCentre v with hLdef
  set w := gapHalfWidth v with hwdef
  set W := w + η with hWdef
  have hw0 : 0 < w := gapHalfWidth_pos v
  have hW0 : 0 < W := by linarith
  have hLlo : L - W = leftEndpoint v - η := by rw [hLdef, hWdef, ← gapCentre_sub]; ring
  have hLhi : L + W = rightEndpoint v + η := by rw [hLdef, hWdef, ← gapCentre_add]; ring
  rw [← hLlo] at hl
  rw [← hLhi] at hr
  set k := v.length with hkdef
  -- gap-free radii of the two exits
  obtain ⟨δA, hδA, hδAf⟩ := exists_ball_avoiding_gaps hl (k + 2)
  obtain ⟨δB, hδB, hδBf⟩ := exists_ball_avoiding_gaps hr (k + 2)
  -- the clasp margin of the base height
  set f : ℝ → ℝ := fun r => boxHeight W (r + 2 * π, 0) - boxHeight W (r, 0) with hfdef
  have hfc : Continuous f := ((continuous_boxHeight W).comp ((continuous_id.add continuous_const).prodMk
    continuous_const)).sub ((continuous_boxHeight W).comp (continuous_id.prodMk continuous_const))
  obtain ⟨r₀, hr₀, hmin⟩ := (isCompact_Icc (a := (-(1 / 8) : ℝ)) (b := 1 / 8)).exists_isMinOn
    ⟨0, by norm_num, by norm_num⟩ hfc.continuousOn
  set g := f r₀ with hgdef
  have hg : 0 < g := by
    have := boxHeight_clasp_lt hW0 hr₀
    simp only [hgdef, hfdef]; linarith
  -- the initial step size
  set ε₀ := min (W / 4) (min (δA / 4) (min (δB / 4) (min (g / 8) (min (η / 4) (κ / 2))))) with hε₀def
  have hε₀ : 0 < ε₀ := by
    simp only [hε₀def]
    refine lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith)
      (lt_min (by linarith) (by linarith)))))
  have hε₀W : ε₀ ≤ W / 4 := min_le_left _ _
  have hε₀A : ε₀ ≤ δA / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀B : ε₀ ≤ δB / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₀g : ε₀ ≤ g / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε₀η : ε₀ ≤ η / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hε₀κ : ε₀ ≤ κ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  -- the base stage
  set θ₀ : ℝ × ℝ → ℝ := fun p => L + boxHeight W p with hθ₀def
  set D₀ : RelevelStage := ⟨θ₀, fun i => if i.1 then L + W else L - W, ε₀⟩ with hD₀def
  have hpiece0 : ∀ i : Bool × List Bool, i.2.length = 0 →
      paramPiece i = (if i.1 then spanHatchHigh 2 else spanHatchLow 2) := by
    rintro ⟨h, w'⟩ hw'
    rw [List.length_eq_zero_iff] at hw'
    subst hw'
    have : pieceSet (hatchAngle h) [] = closedBall (0 : ℂ) 2 := by simp [pieceSet, pieceCenter]
    cases h
    · show hatchHomeoA '' pieceSet (hatchAngle false) [] = _; rw [this]; rfl
    · show hatchHomeoB '' pieceSet (hatchAngle true) [] = _; rw [this]; rfl
  have h₀ : StageInv k 0 D₀ := by
    refine ⟨continuous_const.add (continuous_boxHeight W), ?_, ?_, hε₀, ?_, ?_⟩
    · rintro ⟨h, w'⟩ hi p hp
      rw [hpiece0 (h, w') hi] at hp
      show L + boxHeight W p = if h then L + W else L - W
      cases h
      · simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
        rw [boxHeight_of_hatchLow W le_rfl hp]; ring
      · simp only [↓reduceIte] at hp ⊢
        rw [boxHeight_of_hatchHigh W le_rfl hp]
    · intro i _
      show (if i.1 then L + W else L - W) ∈ cantorExitLevels
      split_ifs
      · exact hr
      · exact hl
    · rintro ⟨h, w'⟩ ⟨h', w''⟩ hi hj hij
      simp only [List.length_eq_zero_iff] at hi hj
      subst hi hj
      have hh : h ≠ h' := fun e => hij (by rw [e])
      show 8 * ε₀ ≤ |(if h then L + W else L - W) - (if h' then L + W else L - W)|
      cases h <;> cases h'
      · exact absurd rfl hh
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show L - W - (L + W) = -(2 * W) by ring, abs_neg, abs_of_pos (by linarith)]; linarith
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show L + W - (L - W) = 2 * W by ring, abs_of_pos (by linarith)]; linarith
      · exact absurd rfl hh
    · intro i _ y hy e he
      show y ∉ closedGap e
      by_cases hh : i.1 = true
      · have hy' : |y - (L + W)| < δB := by
          have : |y - D₀.val i| < 4 * ε₀ := hy
          simp only [hD₀def, hh, ↓reduceIte] at this; linarith
        exact hδBf y hy' e (by omega)
      · have hy' : |y - (L - W)| < δA := by
          have : |y - D₀.val i| < 4 * ε₀ := hy
          simp only [hD₀def, hh, Bool.false_eq_true, ↓reduceIte] at this; linarith
        exact hδAf y hy' e (by omega)
  -- the stages and the limit
  obtain ⟨θl, hθlc, hθlb⟩ := exists_stage_limit (k := k) (D₀ := D₀) (h₀ := h₀)
  set S := stageSeq k D₀ h₀ with hSdef
  have hS0 : (S 0).1 = D₀ := rfl
  have hεq : ∀ q, (S q).1.ε ≤ ε₀ / 2 ^ q := fun q => by
    have := stageSeq_eps_le' (k := k) (D₀ := D₀) (h₀ := h₀) 0 q
    rw [Nat.zero_add] at this; exact this
  -- the total perturbation
  have hθlθ₀ : ∀ p, |θl p - θ₀ p| ≤ 2 * ε₀ := fun p => hθlb 0 p
  -- off the hatch interiors nothing changes
  have hoff : ∀ p, p ∉ interior (spanHatchLow 2) → p ∉ interior (spanHatchHigh 2) → ∀ q, (S q).1.θ p = θ₀ p := by
    intro p hpA hpB q
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [(stageSeq_step (k := k) (D₀ := D₀) (h₀ := h₀) q).2.2 p fun i _ hpi => ?_, ih]
      have hsub := interior_mono (paramPiece_subset_hatch i) hpi
      cases hh : i.1 <;> rw [hh] at hsub
      · exact hpA hsub
      · exact hpB hsub
  have hlim_off : ∀ p, p ∉ interior (spanHatchLow 2) → p ∉ interior (spanHatchHigh 2) → θl p = θ₀ p := by
    intro p hpA hpB
    by_contra hne
    have hpos : 0 < |θl p - θ₀ p| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < |θl p - θ₀ p| / (2 * ε₀ + 1))
      (by norm_num : (1 / 2 : ℝ) < 1)
    have h1 := hθlb q p
    rw [hoff p hpA hpB q] at h1
    have h2 : 2 * (S q).1.ε ≤ 2 * ε₀ * (1 / 2) ^ q := by
      have := hεq q; rw [one_div_pow]; rw [div_eq_mul_one_div] at this; linarith [this]
    have h3 : 2 * ε₀ * (1 / 2) ^ q < |θl p - θ₀ p| := by
      have hb : (1 / 2 : ℝ) ^ q * (2 * ε₀ + 1) < |θl p - θ₀ p| := by
        rwa [lt_div_iff₀ (by positivity)] at hq
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) q]
    linarith
  -- clasp separation
  have hsep : ∀ r ∈ Icc (-(1 / 8) : ℝ) (1 / 8), θl (r, 0) ≠ θl (r + 2 * π, 0) := by
    intro r hr heq
    have hfr : g ≤ f r := hmin hr
    have e1 := abs_le.1 (hθlθ₀ (r, 0))
    have e2 := abs_le.1 (hθlθ₀ (r + 2 * π, 0))
    simp only [hθ₀def, hfdef] at e1 e2 hfr
    linarith
  -- the hatch points in a stage lie in a piece of that depth
  have hstage : ∀ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 → ∀ j : ℕ, spanMap (hatchHomeo h z) ∈ rotStage (j + 1) →
      ∃ w' : List Bool, w'.length = j ∧ hatchHomeo h z ∈ paramPiece (h, w') :=
    fun h z hz j hj => (mem_rotStage_iff_paramPiece h hz j).1 hj
  refine ⟨W, θl, by linarith, by linarith, hl, hr, hθlc, fun p => (hθlθ₀ p).trans (by linarith), hlim_off,
    ?_, hsep, (injOn_heightLift_iff θl).2 hsep, isFlatTwoCell_heightLift_truncDisk (by norm_num) le_rfl hθlc hsep,
    ?_, ?_, ?_⟩
  · -- the boundary longitude keeps level `L`
    intro p hp
    have hnot : ∀ (S' : Set (ℝ × ℝ)), S' ⊆ truncInner 2 → p ∉ interior S' := fun S' hS' hpi =>
      Set.disjoint_left.1 (disjoint_truncInner_truncEdge 2) (hS' (interior_subset hpi)) hp
    rw [hlim_off p (hnot _ (spanHatchLow_subset_truncInner le_rfl)) (hnot _ (spanHatchHigh_subset_truncInner le_rfl))]
    show L + boxHeight W p = L
    rw [boxHeight_of_truncEdge W (by norm_num) le_rfl hp, add_zero]
  · -- all-depth gap avoidance
    intro h z hz j hj e he
    obtain ⟨w', hw', hpw⟩ := hstage h z hz j hj
    obtain ⟨-, hconst, -, -, -, hgap⟩ := (S j).2
    have hval := hconst (h, w') hw' _ hpw
    have hb := hθlb j (hatchHomeo h z)
    rw [hval] at hb
    exact hgap (h, w') hw' _ (by linarith [stageSeq_eps_pos (k := k) (D₀ := D₀) (h₀ := h₀) j]) e he
  · -- the open box
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨hpt, hlev⟩
    have hpT : spanMap p ∈ spanClosedTube 2 := by
      obtain ⟨y, ⟨-, hy⟩, hyx⟩ := hpt
      exact ⟨y, ⟨mem_univ _, ball_subset_closedBall hy⟩, hyx⟩
    have hmem : p ∈ truncDisk 2 ∩ spanMap ⁻¹' spanClosedTube 2 := ⟨hp, hpT⟩
    rw [truncDisk_inter_preimage (by norm_num) le_rfl] at hmem
    have hlev' : θl p ∈ Ioo (L - w) (L + w) := hlev
    rcases hmem with (hE | hA) | hB
    · exact spanMap_truncEdge_not_mem_openTube hE hpt
    · have e1 := abs_le.1 (hθlθ₀ p)
      have hb := boxHeight_of_hatchLow W le_rfl hA
      simp only [hθ₀def, hb] at e1
      have := hlev'.1
      linarith
    · have e1 := abs_le.1 (hθlθ₀ p)
      have hb := boxHeight_of_hatchHigh W le_rfl hB
      simp only [hθ₀def, hb] at e1
      have := hlev'.2
      linarith
  · -- injectivity on the limit set
    rintro p ⟨h, z, hz, rfl, hall⟩ p' ⟨h', z', hz', rfl, hall'⟩ heq
    by_contra hne
    have hd : 0 < dist (hatchHomeo h z) (hatchHomeo h' z') := dist_pos.2 hne
    obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 16 * dist (hatchHomeo h z) (hatchHomeo h' z'))
      (by unfold wtr; norm_num : wtr < 1)
    obtain ⟨w₁, hw₁, hp₁⟩ := hstage h z hz q (hall q)
    obtain ⟨w₂, hw₂, hp₂⟩ := hstage h' z' hz' q (hall' q)
    have hij : ((h, w₁) : Bool × List Bool) ≠ (h', w₂) := by
      intro e
      rw [← e] at hp₂
      have := Metric.dist_le_diam_of_mem (isCompact_paramPiece (h, w₁)).isBounded hp₁ hp₂
      have hdiam := diam_paramPiece_le (h, w₁)
      simp only [hw₁] at hdiam
      linarith
    obtain ⟨-, hc1, -, -, hsep1, -⟩ := (S q).2
    have hv : 8 * (S q).1.ε ≤ |(S q).1.val (h, w₁) - (S q).1.val (h', w₂)| := hsep1 _ _ hw₁ hw₂ hij
    have hsep' : 3 * (2 * (S q).1.ε) ≤ |(S q).1.θ (hatchHomeo h z) - (S q).1.θ (hatchHomeo h' z')| := by
      rw [hc1 _ hw₁ _ hp₁, hc1 _ hw₂ _ hp₂]; linarith [stageSeq_eps_pos (k := k) (D₀ := D₀) (h₀ := h₀) q]
    exact limit_ne_of_separated (hθlb q _) (hθlb q _) hsep'
      (by linarith [stageSeq_eps_pos (k := k) (D₀ := D₀) (h₀ := h₀) q]) heq

end Assembly

end Poincare4D.BingShrinking.Whitehead
