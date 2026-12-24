import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_70A_NativeSingleKink4D
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

set_option maxSynthPendingDepth 3

noncomputable section


/-! The pure Euclidean part of the vendored A8_MultiKinkStage model,
adapted to the active Lean package without its unregistered OAI
topological-tower dependencies. The framed model and exact double-point
formulas are independent of those dependencies. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000
noncomputable section
namespace CdxUltra25NativeKink
open Set Function Filter Topology Metric Module Finset
open scoped ContDiff BigOperators

abbrev unitCircle := Metric.sphere (0 : ℂ) 1

/-- Integer power map `u ↦ u ^ m` on `unitCircle`. -/
def circlePow (m : ℤ) (u : unitCircle) : unitCircle :=
  u ^ m

lemma circlePow_val (m : ℤ) (u : unitCircle) : (circlePow m u).val = u.val ^ m := by
  have hmul : ∀ a b : unitCircle, (a * b).val = a.val * b.val := fun _ _ => rfl
  induction m using Int.induction_on with
  | zero => simp [circlePow]
  | succ n ih =>
    have : circlePow (↑n + 1) u = circlePow (↑n) u * u := by
      simp [circlePow, zpow_add_one]
    rw [this, hmul, ih, zpow_add_one₀ (unitSphere.ne u)]
  | pred n ih =>
    have : circlePow (-↑n - 1) u = circlePow (-↑n) u * u⁻¹ := by
      simp [circlePow, zpow_sub_one]
    rw [this, hmul, ih, zpow_sub_one₀ (unitSphere.ne u)]
    rfl

lemma circlePow_add (m n : ℤ) (u : unitCircle) :
    circlePow (m + n) u = circlePow m u * circlePow n u := by
  simp [circlePow, zpow_add]

lemma circlePow_neg (m : ℤ) (u : unitCircle) :
    circlePow (-m) u = (circlePow m u)⁻¹ := by
  simp [circlePow, zpow_neg]

lemma circlePow_zero (u : unitCircle) : circlePow 0 u = 1 := by
  simp [circlePow]


def rotateNormal (a : unitCircle → unitCircle) (z : complexTwoSpace) : complexTwoSpace :=
  (z.1, (a (radialDirection z.1)).val * z.2)

/-! ## Section 2 — Multi-kink centers, radius, core immersion, and framed model -/

/-- `k` evenly spaced centers on `[-1/4, 1/4] ⊂ ℂ`. -/
def multiKinkCenter (k : ℕ) (i : Fin k) : ℂ :=
  toComplex (((i : ℝ) / (k : ℝ) - 1 / 2) * (1 / 2)) 0

/-- Safe radius `1 / (8 * (k + 1))` ensuring `2 * r`-balls around centers are pairwise disjoint
inside `ball 0 (1/2)`. -/
def multiKinkRadius (k : ℕ) : ℝ :=
  1 / (8 * ((k : ℝ) + 1))

/-- The two double-point preimages (`true` = upper, `false` = lower) of the `i`-th kink. -/
def multiKinkDP (k : ℕ) (i : Fin k) (b : Bool) : ℂ :=
  multiKinkCenter k i + (if b then (1 : ℝ) else -1) • ((multiKinkRadius k / 4) • Complex.I)

/-- Signed sum `k_+ - k_-` of a Boolean sign assignment `σ : Fin k → Bool`. -/
def boolSignSum {k : ℕ} (σ : Fin k → Bool) : ℤ :=
  ∑ i : Fin k, if σ i then (1 : ℤ) else -1

lemma multiKinkRadius_pos (k : ℕ) : 0 < multiKinkRadius k := by
  unfold multiKinkRadius; positivity

lemma multiKinkRadius_le_eighth (k : ℕ) : multiKinkRadius k ≤ 1 / 8 := by
  unfold multiKinkRadius
  have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma multiKinkCenter_norm_le (k : ℕ) (i : Fin k) : ‖multiKinkCenter k i‖ ≤ 1 / 4 := by
  unfold multiKinkCenter
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  have hi_lt : (i : ℝ) < (k : ℝ) := Nat.cast_lt.mpr i.isLt
  have hdiv_nonneg : 0 ≤ (i : ℝ) / (k : ℝ) := div_nonneg hi_nonneg hk_pos.le
  have hdiv_le : (i : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hi_lt.le
  have htc : ‖toComplex (((i : ℝ) / (k : ℝ) - 1 / 2) * (1 / 2)) 0‖ =
      |((i : ℝ) / (k : ℝ) - 1 / 2) * (1 / 2)| := by
    have hns : Complex.normSq (toComplex (((i : ℝ) / (k : ℝ) - 1 / 2) * (1 / 2)) 0) =
        (((i : ℝ) / (k : ℝ) - 1 / 2) * (1 / 2)) ^ 2 := by
      simp [Complex.normSq_apply]; ring
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, hns, Real.sqrt_sq_eq_abs]
  rw [htc, abs_le]
  constructor <;> linarith

lemma multiKinkCenter_dist_ge {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    1 / (2 * (k : ℝ)) ≤ ‖multiKinkCenter k i - multiKinkCenter k j‖ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  have hre : (multiKinkCenter k i - multiKinkCenter k j).re = ((i : ℝ) - (j : ℝ)) / (2 * (k : ℝ)) := by
    simp only [multiKinkCenter, Complex.sub_re, toComplex_re]; field_simp [hk_pos.ne']; ring
  have him : (multiKinkCenter k i - multiKinkCenter k j).im = 0 := by
    simp [multiKinkCenter]
  have hnorm : ‖multiKinkCenter k i - multiKinkCenter k j‖ = |((i : ℝ) - (j : ℝ)) / (2 * (k : ℝ))| := by
    have hns : Complex.normSq (multiKinkCenter k i - multiKinkCenter k j) =
        (((i : ℝ) - (j : ℝ)) / (2 * (k : ℝ))) ^ 2 := by
      rw [Complex.normSq_apply, hre, him]; ring
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, hns, Real.sqrt_sq_eq_abs]
  rw [hnorm, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
  have hdiff : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  exact div_le_div_of_nonneg_right hdiff (by positivity)

lemma multiKink_disks_disjoint {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    Disjoint (closedBall (multiKinkCenter k i) (2 * multiKinkRadius k))
      (closedBall (multiKinkCenter k j) (2 * multiKinkRadius k)) := by
  refine disjoint_left.mpr fun z hi hj => ?_
  have h1 : ‖z - multiKinkCenter k i‖ ≤ 2 * multiKinkRadius k := by simpa [dist_eq_norm] using hi
  have h2 : ‖z - multiKinkCenter k j‖ ≤ 2 * multiKinkRadius k := by simpa [dist_eq_norm] using hj
  have htri : ‖multiKinkCenter k i - multiKinkCenter k j‖ ≤
      ‖z - multiKinkCenter k i‖ + ‖z - multiKinkCenter k j‖ := by
    calc ‖multiKinkCenter k i - multiKinkCenter k j‖
        = ‖(z - multiKinkCenter k j) - (z - multiKinkCenter k i)‖ := by ring_nf
      _ ≤ ‖z - multiKinkCenter k j‖ + ‖z - multiKinkCenter k i‖ := norm_sub_le _ _
      _ = ‖z - multiKinkCenter k i‖ + ‖z - multiKinkCenter k j‖ := add_comm _ _
  have hdist := multiKinkCenter_dist_ge hij
  have h4r : 4 * multiKinkRadius k < 1 / (2 * (k : ℝ)) := by
    unfold multiKinkRadius
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
    have h4eq : 4 * (1 / (8 * ((k : ℝ) + 1))) = 1 / (2 * ((k : ℝ) + 1)) := by
      field_simp; ring
    rw [h4eq]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

lemma multiKink_disks_disjoint_single {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    Disjoint (closedBall (multiKinkCenter k i) (multiKinkRadius k))
      (closedBall (multiKinkCenter k j) (multiKinkRadius k)) :=
  (multiKink_disks_disjoint hij).mono
    (closedBall_subset_closedBall (by linarith [multiKinkRadius_pos k]))
    (closedBall_subset_closedBall (by linarith [multiKinkRadius_pos k]))

lemma multiKink_disk_subset_half {k : ℕ} (i : Fin k) :
    closedBall (multiKinkCenter k i) (multiKinkRadius k) ⊆ ball (0 : ℂ) (1 / 2) := by
  intro z hz
  rw [mem_ball_zero_iff]
  have h1 : ‖z - multiKinkCenter k i‖ ≤ multiKinkRadius k := by simpa [dist_eq_norm] using hz
  have h2 := multiKinkCenter_norm_le k i
  have h3 := multiKinkRadius_le_eighth k
  calc ‖z‖ = ‖(z - multiKinkCenter k i) + multiKinkCenter k i‖ := by ring_nf
    _ ≤ ‖z - multiKinkCenter k i‖ + ‖multiKinkCenter k i‖ := norm_add_le _ _
    _ < 1 / 2 := by linarith

open Classical in
/-- Local multi-kink core immersion `ℂ → ℂ × ℂ` supported in `⋃ i, closedBall c_i r ⊂ ball 0 (1/2)`. -/
def multiKinkCore {k : ℕ} (σ : Fin k → Bool) (z : ℂ) : complexTwoSpace :=
  if h : ∃ i : Fin k, z ∈ closedBall (multiKinkCenter k i) (multiKinkRadius k) then
    let i := h.choose
    let c := multiKinkCenter k i
    let r := multiKinkRadius k
    let q := kinkCore (σ i) (r⁻¹ • (z - c))
    (c + r • q.1, r • q.2)
  else
    (z, 0)

lemma multiKinkCore_on_disk {k : ℕ} (σ : Fin k → Bool) {i : Fin k} {z : ℂ}
    (hz : z ∈ closedBall (multiKinkCenter k i) (multiKinkRadius k)) :
    let c := multiKinkCenter k i
    let r := multiKinkRadius k
    let q := kinkCore (σ i) (r⁻¹ • (z - c))
    multiKinkCore σ z = (c + r • q.1, r • q.2) := by
  have hex : ∃ j : Fin k, z ∈ closedBall (multiKinkCenter k j) (multiKinkRadius k) := ⟨i, hz⟩
  unfold multiKinkCore
  rw [dite_eq_left hex]
  have heq : hex.choose = i := by
    by_contra hne
    exact disjoint_left.mp (multiKink_disks_disjoint_single hne) hex.choose_spec hz
  simp only [heq]

lemma multiKinkCore_eq_plane_of_outside {k : ℕ} (σ : Fin k → Bool) {z : ℂ}
    (hz : ∀ i : Fin k, (3 / 4) * multiKinkRadius k ≤ ‖z - multiKinkCenter k i‖) :
    multiKinkCore σ z = (z, 0) := by
  unfold multiKinkCore
  split_ifs with hex
  · set i := hex.choose
    set c := multiKinkCenter k i
    set r := multiKinkRadius k
    have hr : 0 < r := multiKinkRadius_pos k
    have hge : 3 / 4 ≤ ‖r⁻¹ • (z - c)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul, le_div_iff₀ hr]
      exact hz i
    dsimp only
    rw [kinkCore_eq_plane hge]
    apply Prod.ext
    · simp [c, hr.ne']
    · simp
  · rfl

lemma multiKinkCore_eq_plane_of_half {k : ℕ} (σ : Fin k → Bool) {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) :
    multiKinkCore σ z = (z, 0) := by
  refine multiKinkCore_eq_plane_of_outside σ fun i => ?_
  by_contra hlt
  push Not at hlt
  have hmem : z ∈ closedBall (multiKinkCenter k i) (multiKinkRadius k) := by
    rw [mem_closedBall, dist_eq_norm]
    linarith [multiKinkRadius_pos k]
  have hsub := multiKink_disk_subset_half i hmem
  rw [mem_ball_zero_iff] at hsub
  linarith

lemma contDiff_multiKinkCore {k : ℕ} (σ : Fin k → Bool) : ContDiff ℝ ∞ (multiKinkCore σ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  set r := multiKinkRadius k
  have hr : 0 < r := multiKinkRadius_pos k
  by_cases hex : ∃ i : Fin k, z ∈ ball (multiKinkCenter k i) r
  · obtain ⟨i, hi⟩ := hex
    set c := multiKinkCenter k i
    let loc : ℂ → complexTwoSpace := fun u =>
      let q := kinkCore (σ i) (r⁻¹ • (u - c))
      (c + r • q.1, r • q.2)
    have hloc_cd : ContDiff ℝ ∞ loc := by
      have hq : ContDiff ℝ ∞ (fun u : ℂ => kinkCore (σ i) (r⁻¹ • (u - c))) :=
        (contDiff_kinkCore (σ i)).comp ((contDiff_const (c := r⁻¹)).smul (contDiff_id.sub contDiff_const))
      exact (contDiff_const.add ((contDiff_const (c := r)).smul (contDiff_fst.comp hq))).prodMk
        ((contDiff_const (c := r)).smul (contDiff_snd.comp hq))
    refine hloc_cd.contDiffAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hi) fun u hu => ?_)
    exact multiKinkCore_on_disk σ (ball_subset_closedBall hu)
  · push Not at hex
    have hopen : IsOpen {u : ℂ | ∀ i : Fin k, (3 / 4) * r < ‖u - multiKinkCenter k i‖} := by
      have heq : {u : ℂ | ∀ i : Fin k, (3 / 4) * r < ‖u - multiKinkCenter k i‖} =
          ⋂ i : Fin k, {u : ℂ | (3 / 4) * r < ‖u - multiKinkCenter k i‖} := by ext u; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
    have hz_mem : z ∈ {u : ℂ | ∀ i : Fin k, (3 / 4) * r < ‖u - multiKinkCenter k i‖} := fun i => by
      have hge : r ≤ ‖z - multiKinkCenter k i‖ := by
        have hni := hex i
        rwa [mem_ball, dist_eq_norm, not_lt] at hni
      linarith
    have hpl : ContDiff ℝ ∞ (fun u : ℂ => (u, (0 : ℂ))) := contDiff_id.prodMk contDiff_const
    refine hpl.contDiffAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds hz_mem) fun u hu => ?_)
    exact multiKinkCore_eq_plane_of_outside σ fun i => le_of_lt (hu i)

lemma multiKinkCore_maps_disk {k : ℕ} (σ : Fin k → Bool) {i : Fin k} {z : ℂ}
    (hz : z ∈ closedBall (multiKinkCenter k i) (multiKinkRadius k)) :
    (multiKinkCore σ z).1 ∈ closedBall (multiKinkCenter k i) (multiKinkRadius k) ∧
    ‖(multiKinkCore σ z).2‖ < multiKinkRadius k / 2 := by
  rw [multiKinkCore_on_disk σ hz]
  set r := multiKinkRadius k
  have hr : 0 < r := multiKinkRadius_pos k
  constructor
  · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    have h1 := kinkCore_norm_fst_le (σ i) (r⁻¹ • (z - multiKinkCenter k i))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at h1
    have hz' : ‖z - multiKinkCenter k i‖ ≤ r := by simpa [dist_eq_norm] using hz
    calc r * ‖(kinkCore (σ i) (r⁻¹ • (z - multiKinkCenter k i))).1‖
        ≤ r * (r⁻¹ * ‖z - multiKinkCenter k i‖) := mul_le_mul_of_nonneg_left h1 hr.le
      _ = ‖z - multiKinkCenter k i‖ := by field_simp [hr.ne']
      _ ≤ r := hz'
  · rw [norm_smul, Real.norm_of_nonneg hr.le]
    have h2 := kinkCore_norm_snd_lt_half (σ i) (r⁻¹ • (z - multiKinkCenter k i))
    nlinarith

lemma multiKinkDP_mem_ball {k : ℕ} (i : Fin k) (b : Bool) :
    multiKinkDP k i b ∈ ball (multiKinkCenter k i) (multiKinkRadius k) := by
  rw [mem_ball, dist_eq_norm]
  unfold multiKinkDP
  rw [add_sub_cancel_left, norm_smul, norm_smul, Complex.norm_I, mul_one]
  have hr := multiKinkRadius_pos k
  have hs : ‖if b then (1 : ℝ) else -1‖ = 1 := by cases b <;> simp
  rw [hs, one_mul, Real.norm_of_nonneg (by positivity)]
  linarith

lemma multiKinkDP_mem_unitBall {k : ℕ} (i : Fin k) (b : Bool) :
    multiKinkDP k i b ∈ ball (0 : ℂ) 1 := by
  have h1 := multiKink_disk_subset_half i (ball_subset_closedBall (multiKinkDP_mem_ball i b))
  exact ball_subset_ball (by norm_num) h1

lemma multiKinkDP_ne {k : ℕ} (i : Fin k) :
    multiKinkDP k i true ≠ multiKinkDP k i false := by
  intro h
  unfold multiKinkDP at h
  simp only [↓reduceIte, Bool.false_eq_true, one_smul, neg_smul] at h
  have h1 := add_left_cancel h
  have h2 := congrArg Complex.im h1
  simp only [Complex.neg_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero] at h2
  linarith [multiKinkRadius_pos k]

lemma scale_multiKinkDP {k : ℕ} (i : Fin k) (b : Bool) :
    (multiKinkRadius k)⁻¹ • (multiKinkDP k i b - multiKinkCenter k i) =
      (if b then (1 : ℝ) else -1) • ((1 / 4 : ℝ) • Complex.I) := by
  have hr : (multiKinkRadius k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (multiKinkRadius_pos k).ne'
  cases b <;>
    · simp only [multiKinkDP, add_sub_cancel_left, Bool.false_eq_true, ↓reduceIte,
        one_smul, neg_smul, Complex.real_smul]
      push_cast
      field_simp [hr]

lemma eq_multiKinkDP_of_scale {k : ℕ} (i : Fin k) (b : Bool) {z : ℂ}
    (h : (multiKinkRadius k)⁻¹ • (z - multiKinkCenter k i) =
      (if b then (1 : ℝ) else -1) • ((1 / 4 : ℝ) • Complex.I)) :
    z = multiKinkDP k i b := by
  have hr := (multiKinkRadius_pos k).ne'
  have h1 := congrArg (fun u : ℂ => multiKinkCenter k i + multiKinkRadius k • u) h
  have h2 : multiKinkCenter k i + multiKinkRadius k • ((multiKinkRadius k)⁻¹ • (z - multiKinkCenter k i)) = z := by
    rw [smul_smul, mul_inv_cancel₀ hr, one_smul, add_sub_cancel]
  rw [h2] at h1
  refine h1.trans ?_
  cases b <;>
    · simp only [multiKinkDP, Bool.false_eq_true, ↓reduceIte, one_smul, neg_smul,
        smul_neg, Complex.real_smul]
      push_cast; ring

/-- Exact classification of ALL double points of `multiKinkCore σ` on `ℂ`. -/
lemma multiKinkCore_eq_iff {k : ℕ} (σ : Fin k → Bool) {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) :
    multiKinkCore σ z₁ = multiKinkCore σ z₂ ↔
      ∃ i : Fin k, (z₁ = multiKinkDP k i true ∧ z₂ = multiKinkDP k i false) ∨
        (z₁ = multiKinkDP k i false ∧ z₂ = multiKinkDP k i true) := by
  set r := multiKinkRadius k
  have hr : 0 < r := multiKinkRadius_pos k
  constructor
  · intro heq
    by_cases h1 : ∃ i : Fin k, z₁ ∈ closedBall (multiKinkCenter k i) r
    · obtain ⟨i, hi1⟩ := h1
      have hfst1 := (multiKinkCore_maps_disk σ hi1).1
      have hi2 : z₂ ∈ closedBall (multiKinkCenter k i) r := by
        by_cases h2 : ∃ j : Fin k, z₂ ∈ closedBall (multiKinkCenter k j) r
        · obtain ⟨j, hj2⟩ := h2
          have hfst2 := (multiKinkCore_maps_disk σ hj2).1
          rw [← heq] at hfst2
          by_contra hne_ij
          have hji : i ≠ j := fun h => hne_ij (h ▸ hj2)
          exact disjoint_left.mp (multiKink_disks_disjoint_single hji) hfst1 hfst2
        · push Not at h2
          have h2eq : multiKinkCore σ z₂ = (z₂, 0) := by
            unfold multiKinkCore; rw [dite_eq_right (by push Not; exact h2)]
          rw [h2eq] at heq
          have hfst_eq : (multiKinkCore σ z₁).1 = z₂ := congrArg Prod.fst heq
          exact (h2 i (hfst_eq ▸ hfst1)).elim
      rw [multiKinkCore_on_disk σ hi1, multiKinkCore_on_disk σ hi2] at heq
      have hq1 : (kinkCore (σ i) (r⁻¹ • (z₁ - multiKinkCenter k i))).1 =
          (kinkCore (σ i) (r⁻¹ • (z₂ - multiKinkCenter k i))).1 :=
        smul_right_injective ℂ hr.ne' (add_left_cancel (congrArg Prod.fst heq))
      have hq2 : (kinkCore (σ i) (r⁻¹ • (z₁ - multiKinkCenter k i))).2 =
          (kinkCore (σ i) (r⁻¹ • (z₂ - multiKinkCenter k i))).2 :=
        smul_right_injective ℂ hr.ne' (congrArg Prod.snd heq)
      have hq : kinkCore (σ i) (r⁻¹ • (z₁ - multiKinkCenter k i)) =
          kinkCore (σ i) (r⁻¹ • (z₂ - multiKinkCenter k i)) := Prod.ext hq1 hq2
      have hu_ne : r⁻¹ • (z₁ - multiKinkCenter k i) ≠ r⁻¹ • (z₂ - multiKinkCenter k i) := by
        intro h
        exact hne (sub_left_inj.mp (smul_right_injective ℂ (inv_ne_zero hr.ne') h))
      rw [kinkCore_eq_iff (σ i) hu_ne] at hq
      refine ⟨i, ?_⟩
      rcases hq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left
        exact ⟨eq_multiKinkDP_of_scale i true (by simpa using ha),
               eq_multiKinkDP_of_scale i false (by simpa using hb)⟩
      · right
        exact ⟨eq_multiKinkDP_of_scale i false (by simpa using ha),
               eq_multiKinkDP_of_scale i true (by simpa using hb)⟩
    · push Not at h1
      have h1eq : multiKinkCore σ z₁ = (z₁, 0) := by
        unfold multiKinkCore; rw [dite_eq_right (by push Not; exact h1)]
      by_cases h2 : ∃ j : Fin k, z₂ ∈ closedBall (multiKinkCenter k j) r
      · obtain ⟨j, hj2⟩ := h2
        have hfst2 := (multiKinkCore_maps_disk σ hj2).1
        rw [← heq, h1eq] at hfst2
        exact (h1 j hfst2).elim
      · push Not at h2
        have h2eq : multiKinkCore σ z₂ = (z₂, 0) := by
          unfold multiKinkCore; rw [dite_eq_right (by push Not; exact h2)]
        rw [h1eq, h2eq] at heq
        exact (hne (congrArg Prod.fst heq)).elim
  · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [multiKinkCore_on_disk σ (ball_subset_closedBall (multiKinkDP_mem_ball i true)),
        multiKinkCore_on_disk σ (ball_subset_closedBall (multiKinkDP_mem_ball i false))]
      have h1 : r⁻¹ • (multiKinkDP k i true - multiKinkCenter k i) = (1 / 4 : ℝ) • Complex.I := by
        simpa using scale_multiKinkDP i true
      have h2 : r⁻¹ • (multiKinkDP k i false - multiKinkCenter k i) = -((1 / 4 : ℝ) • Complex.I) := by
        simpa using scale_multiKinkDP i false
      rw [h1, h2]
      have hk := (kinkCore_eq_iff (σ i) (by intro h; have := congrArg Complex.im h; simp at this; linarith)).mpr
        (Or.inl ⟨rfl, rfl⟩)
      rw [hk]
    · rw [multiKinkCore_on_disk σ (ball_subset_closedBall (multiKinkDP_mem_ball i false)),
        multiKinkCore_on_disk σ (ball_subset_closedBall (multiKinkDP_mem_ball i true))]
      have h1 : r⁻¹ • (multiKinkDP k i true - multiKinkCenter k i) = (1 / 4 : ℝ) • Complex.I := by
        simpa using scale_multiKinkDP i true
      have h2 : r⁻¹ • (multiKinkDP k i false - multiKinkCenter k i) = -((1 / 4 : ℝ) • Complex.I) := by
        simpa using scale_multiKinkDP i false
      rw [h1, h2]
      have hk := (kinkCore_eq_iff (σ i) (by intro h; have := congrArg Complex.im h; simp at this; linarith)).mpr
        (Or.inl ⟨rfl, rfl⟩)
      rw [hk]

lemma multiKinkCore_DP_injective {k : ℕ} (σ : Fin k → Bool) :
    Function.Injective (fun i : Fin k => multiKinkCore σ (multiKinkDP k i true)) := by
  intro i j hij
  dsimp only at hij
  by_contra hne
  have h1 := (multiKinkCore_maps_disk σ (ball_subset_closedBall (multiKinkDP_mem_ball i true))).1
  have h2 := (multiKinkCore_maps_disk σ (ball_subset_closedBall (multiKinkDP_mem_ball j true))).1
  rw [← hij] at h2
  exact disjoint_left.mp (multiKink_disks_disjoint_single hne) h1 h2

/-- Exact derivatives of `multiKinkCore σ` at the `i`-th double point (independent of `r`!). -/
lemma fderiv_multiKinkCore_DP {k : ℕ} (σ : Fin k → Bool) (i : Fin k) :
    let s : ℝ := if σ i then 1 else -1
    fderiv ℝ (multiKinkCore σ) (multiKinkDP k i true) 1 = (1, toComplex 0 (s / 2)) ∧
    fderiv ℝ (multiKinkCore σ) (multiKinkDP k i true) Complex.I = (Complex.I, toComplex (-1 / 2) 0) ∧
    fderiv ℝ (multiKinkCore σ) (multiKinkDP k i false) 1 = (1, toComplex 0 (-s / 2)) ∧
    fderiv ℝ (multiKinkCore σ) (multiKinkDP k i false) Complex.I = (Complex.I, toComplex (1 / 2) 0) := by
  set c := multiKinkCenter k i
  set r := multiKinkRadius k
  have hr : 0 < r := multiKinkRadius_pos k
  let A : ℂ → ℂ := fun u => r⁻¹ • (u - c)
  let B : complexTwoSpace → complexTwoSpace := fun q => (c + r • q.1, r • q.2)
  have hcomp : ∀ z ∈ ball c r, ∀ v : ℂ,
      fderiv ℝ (multiKinkCore σ) z v = fderiv ℝ (kinkCore (σ i)) (A z) v := by
    intro z hz v
    have hev : multiKinkCore σ =ᶠ[𝓝 z] (B ∘ kinkCore (σ i) ∘ A) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun u hu =>
        multiKinkCore_on_disk σ (ball_subset_closedBall hu)
    rw [hev.fderiv_eq]
    have hA_fd : HasFDerivAt A (realScaleCLE r⁻¹ (inv_ne_zero hr.ne')).toContinuousLinearMap z := by
      have h1 : HasFDerivAt (fun u : ℂ => u - c) (ContinuousLinearMap.id ℝ ℂ) z :=
        (hasFDerivAt_id z).sub_const c
      have h2 := (realScaleCLE r⁻¹ (inv_ne_zero hr.ne')).hasFDerivAt.comp z h1
      exact h2.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
    have hB_fd : HasFDerivAt B
        ((realScaleCLE r hr.ne').prodCongr (realScaleCLE r hr.ne')).toContinuousLinearMap
        (kinkCore (σ i) (A z)) := by
      let S := (realScaleCLE r hr.ne').prodCongr (realScaleCLE r hr.ne')
      have h1 : HasFDerivAt (fun q : complexTwoSpace => (c, (0 : ℂ)) + S q) S.toContinuousLinearMap
          (kinkCore (σ i) (A z)) :=
        ((hasFDerivAt_const ((c, (0 : ℂ)) : complexTwoSpace) _).add S.hasFDerivAt).congr_fderiv
          (ContinuousLinearMap.ext fun _ => by simp)
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by
        apply Prod.ext <;> simp [B, S])
    have hk_fd := ((contDiff_kinkCore (σ i)).differentiable (by simp) (A z)).hasFDerivAt
    have htot := hB_fd.comp z (hk_fd.comp z hA_fd)
    rw [htot.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.prodCongr_apply, realScaleCLE_apply, map_smul]
    apply Prod.ext <;> simp [hr.ne']
  have hA1 : A (multiKinkDP k i true) = (1 / 4 : ℝ) • Complex.I := by
    simpa [A, c, r] using scale_multiKinkDP i true
  have hA2 : A (multiKinkDP k i false) = -((1 / 4 : ℝ) • Complex.I) := by
    simpa [A, c, r] using scale_multiKinkDP i false
  obtain ⟨h1, h2, h3, h4⟩ := fderiv_kinkCore_I_neg_I (σ i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcomp _ (multiKinkDP_mem_ball i true), hA1]; exact h1
  · rw [hcomp _ (multiKinkDP_mem_ball i true), hA1]; exact h2
  · rw [hcomp _ (multiKinkDP_mem_ball i false), hA2]; exact h3
  · rw [hcomp _ (multiKinkDP_mem_ball i false), hA2]; exact h4

/-! ### Global `C^∞` normal framing `multiKinkFramed` -/

/-- Directional squared factor `(u / ‖u‖)^{±2}` (smooth away from `0`, norm `1`). -/
def kinkDirFactor (s : Bool) (u : ℂ) : ℂ :=
  if s then (radialDirection u).val ^ 2 else (starRingEnd ℂ (radialDirection u).val) ^ 2

lemma kinkDirFactor_norm {s : Bool} {u : ℂ} : ‖kinkDirFactor s u‖ = 1 := by
  unfold kinkDirFactor
  cases s <;> simp [norm_pow]

lemma kinkDirFactor_ne_zero (s : Bool) (u : ℂ) : kinkDirFactor s u ≠ 0 := by
  intro h; have := kinkDirFactor_norm (s := s) (u := u); rw [h, norm_zero] at this; norm_num at this

lemma kinkDirFactor_smul_pos (s : Bool) {c : ℝ} (hc : 0 < c) (u : ℂ) :
    kinkDirFactor s (c • u) = kinkDirFactor s u := by
  unfold kinkDirFactor
  rw [radialDirection_smul hc u]

lemma contDiffAt_kinkDirFactor (s : Bool) {u : ℂ} (hu : u ≠ 0) :
    ContDiffAt ℝ ∞ (kinkDirFactor s) u := by
  have hr : ContDiffAt ℝ ∞ (fun v : ℂ => (radialDirection v).val) u :=
    radialDirection_val_contDiffAt hu
  unfold kinkDirFactor
  cases s
  · exact (Complex.conjCLE.contDiff.contDiffAt.comp u hr).pow 2
  · exact hr.pow 2

lemma kinkDirFactor_eq_circlePow (s : Bool) (u : ℂ) :
    kinkDirFactor s u = (circlePow (if s then 2 else -2) (radialDirection u)).val := by
  rw [circlePow_val]
  cases s
  · simp only [kinkDirFactor, Bool.false_eq_true, ↓reduceIte]
    have hconj : starRingEnd ℂ (radialDirection u).val = ((radialDirection u).val)⁻¹ := by
      have h1 : (radialDirection u).val * starRingEnd ℂ (radialDirection u).val = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, unitSphere.unit]; norm_num
      exact eq_inv_of_mul_eq_one_right h1
    rw [hconj, show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, inv_pow]
  · simp [kinkDirFactor]

/-- Smooth angle offset `θ_j(z) = arctan ((1 - c_j / z).im / (1 - c_j / z).re)` on `‖z‖ > 1/2`. -/
def multiKinkAngleOffset (k : ℕ) (j : Fin k) (z : ℂ) : ℝ :=
  let u : ℂ := 1 - multiKinkCenter k j / z
  Real.arctan (u.im / u.re)

lemma multiKinkOffset_re_pos {k : ℕ} (j : Fin k) {z : ℂ} (hz : 1 / 2 < ‖z‖) :
    0 < (1 - multiKinkCenter k j / z).re := by
  have hz_pos : 0 < ‖z‖ := by linarith
  have hdiv : ‖multiKinkCenter k j / z‖ < 1 / 2 := by
    rw [norm_div]
    have hc := multiKinkCenter_norm_le k j
    rw [div_lt_iff₀ hz_pos]; linarith
  have hre : |(multiKinkCenter k j / z).re| ≤ ‖multiKinkCenter k j / z‖ :=
    Complex.abs_re_le_norm _
  simp only [Complex.sub_re, Complex.one_re]
  linarith [(abs_le.mp hre).2]

lemma exp_multiKinkAngleOffset {k : ℕ} (j : Fin k) {z : ℂ} (hz : 1 / 2 < ‖z‖) :
    Complex.exp ((multiKinkAngleOffset k j z : ℂ) * Complex.I) =
      (radialDirection (1 - multiKinkCenter k j / z)).val := by
  set u : ℂ := 1 - multiKinkCenter k j / z
  have hre : 0 < u.re := multiKinkOffset_re_pos j hz
  have hu_ne : u ≠ 0 := fun h => by simp [h] at hre
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hsq : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hcos : Real.cos (Real.arctan (u.im / u.re)) = u.re / ‖u‖ := by
    rw [Real.cos_arctan]
    have h1 : 1 + (u.im / u.re) ^ 2 = ‖u‖ ^ 2 / u.re ^ 2 := by
      field_simp [hre.ne']; linarith
    rw [h1, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hnorm_pos.le, Real.sqrt_sq hre.le]
    field_simp [hre.ne', hnorm_pos.ne']
  have hsin : Real.sin (Real.arctan (u.im / u.re)) = u.im / ‖u‖ := by
    rw [Real.sin_arctan]
    have h1 : 1 + (u.im / u.re) ^ 2 = ‖u‖ ^ 2 / u.re ^ 2 := by
      field_simp [hre.ne']; linarith
    rw [h1, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hnorm_pos.le, Real.sqrt_sq hre.le]
    field_simp [hre.ne', hnorm_pos.ne']
  rw [multiKinkAngleOffset, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    hcos, hsin, radialDirection_val hu_ne]
  apply Complex.ext
  · simp [Complex.real_smul, div_eq_inv_mul]
  · simp [Complex.real_smul, div_eq_inv_mul]

/-- Smooth outer angular straightening multiplier `1` for `‖z‖ ≤ 3/4` and cancelling the
off-center phase shift `c_j` for `‖z‖ ≥ 7/8`. -/
def multiKinkStraighten {k : ℕ} (σ : Fin k → Bool) (z : ℂ) : ℂ :=
  if 1 / 2 < ‖z‖ then
    let β : ℝ := Real.smoothTransition (((z.re ^ 2 + z.im ^ 2) - 9 / 16) / (3 / 16))
    let ang : ℝ := -β * ∑ j : Fin k, (if σ j then (2 : ℝ) else -2) * multiKinkAngleOffset k j z
    Complex.exp ((ang : ℂ) * Complex.I)
  else
    1

lemma multiKinkStraighten_eq_one {k : ℕ} (σ : Fin k → Bool) {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) :
    multiKinkStraighten σ z = 1 := by
  unfold multiKinkStraighten
  split_ifs with h
  · have hsq : z.re ^ 2 + z.im ^ 2 ≤ 9 / 16 := by
      have : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      nlinarith [norm_nonneg z]
    have hle : ((z.re ^ 2 + z.im ^ 2) - 9 / 16) / (3 / 16) ≤ 0 := by linarith
    rw [Real.smoothTransition.zero_of_nonpos hle]
    simp
  · rfl

lemma multiKinkStraighten_norm {k : ℕ} (σ : Fin k → Bool) (z : ℂ) :
    ‖multiKinkStraighten σ z‖ = 1 := by
  unfold multiKinkStraighten
  split_ifs
  · exact Complex.norm_exp_ofReal_mul_I _
  · simp

lemma multiKinkStraighten_ne_zero {k : ℕ} (σ : Fin k → Bool) (z : ℂ) :
    multiKinkStraighten σ z ≠ 0 := by
  intro h; have := multiKinkStraighten_norm σ z; rw [h, norm_zero] at this; norm_num at this

lemma contDiff_multiKinkStraighten {k : ℕ} (σ : Fin k → Bool) :
    ContDiff ℝ ∞ (multiKinkStraighten σ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases h : ‖z‖ < 3 / 4
  · refine (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds h) fun w hw => ?_)
    exact multiKinkStraighten_eq_one σ (le_of_lt hw)
  · push Not at h
    have hhalf : 1 / 2 < ‖z‖ := by linarith
    have hop : IsOpen {w : ℂ | (1 / 2 : ℝ) < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hre : ContDiff ℝ ∞ (fun w : ℂ => w.re) := Complex.reCLM.contDiff
    have him : ContDiff ℝ ∞ (fun w : ℂ => w.im) := Complex.imCLM.contDiff
    have hβ : ContDiff ℝ ∞ (fun w : ℂ =>
        Real.smoothTransition (((w.re ^ 2 + w.im ^ 2) - 9 / 16) / (3 / 16))) :=
      Real.smoothTransition.contDiff.comp
        ((((hre.pow 2).add (him.pow 2)).sub contDiff_const).div_const (3 / 16))
    have hθ : ∀ j : Fin k, ContDiffAt ℝ ∞ (multiKinkAngleOffset k j) z := fun j => by
      have hz_ne : z ≠ 0 := norm_pos_iff.mp (by linarith)
      have hdiv_c : ContDiffAt ℂ ∞ (fun w : ℂ => multiKinkCenter k j / w) z :=
        (contDiffAt_const (c := multiKinkCenter k j)).div contDiffAt_id hz_ne
      have hu : ContDiffAt ℝ ∞ (fun w : ℂ => 1 - multiKinkCenter k j / w) z :=
        contDiffAt_const.sub (hdiv_c.restrict_scalars ℝ)
      have hre_u := Complex.reCLM.contDiff.contDiffAt.comp z hu
      have him_u := Complex.imCLM.contDiff.contDiffAt.comp z hu
      have hpos := multiKinkOffset_re_pos j hhalf
      exact Real.contDiff_arctan.contDiffAt.comp z (him_u.div hre_u hpos.ne')
    have hsum : ContDiffAt ℝ ∞ (fun w : ℂ =>
        ∑ j : Fin k, (if σ j then (2 : ℝ) else -2) * multiKinkAngleOffset k j w) z := by
      have : ∀ s : Finset (Fin k), ContDiffAt ℝ ∞ (fun w : ℂ =>
          ∑ j ∈ s, (if σ j then (2 : ℝ) else -2) * multiKinkAngleOffset k j w) z := fun s => by
        induction s using Finset.induction_on with
        | empty => simpa using contDiffAt_const (c := (0 : ℝ))
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (contDiffAt_const.mul (hθ a)).add ih
      exact this Finset.univ
    have hang : ContDiffAt ℝ ∞ (fun w : ℂ =>
        -(Real.smoothTransition (((w.re ^ 2 + w.im ^ 2) - 9 / 16) / (3 / 16))) *
          ∑ j : Fin k, (if σ j then (2 : ℝ) else -2) * multiKinkAngleOffset k j w) z :=
      hβ.neg.contDiffAt.mul hsum
    have hexp : ContDiffAt ℝ ∞ (fun w : ℂ =>
        Complex.exp (((( -(Real.smoothTransition (((w.re ^ 2 + w.im ^ 2) - 9 / 16) / (3 / 16))) *
          ∑ j : Fin k, (if σ j then (2 : ℝ) else -2) * multiKinkAngleOffset k j w) : ℝ) : ℂ) * Complex.I)) z :=
      ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).contDiffAt.comp z
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp z hang).mul contDiffAt_const)
    refine hexp.congr_of_eventuallyEq (Filter.eventually_of_mem (hop.mem_nhds hhalf) fun w hw => ?_)
    unfold multiKinkStraighten
    rw [ite_eq_left (show (1 / 2 : ℝ) < ‖w‖ from hw)]

lemma multiKinkStraighten_mul_prod_outer {k : ℕ} (σ : Fin k → Bool) {z : ℂ} (hz : 7 / 8 ≤ ‖z‖) :
    multiKinkStraighten σ z * (∏ j : Fin k, kinkDirFactor (σ j) (z - multiKinkCenter k j)) =
      (circlePow (2 * boolSignSum σ) (radialDirection z)).val := by
  have hhalf : 1 / 2 < ‖z‖ := by linarith
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hβ : Real.smoothTransition (((z.re ^ 2 + z.im ^ 2) - 9 / 16) / (3 / 16)) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    nlinarith [norm_nonneg z]
  have hstr : multiKinkStraighten σ z =
      ∏ j : Fin k, Complex.exp (((-(if σ j then (2 : ℝ) else -2) * multiKinkAngleOffset k j z : ℝ) : ℂ) * Complex.I) := by
    unfold multiKinkStraighten
    rw [ite_eq_left hhalf, hβ]
    dsimp only
    rw [neg_one_mul]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [← Finset.sum_mul, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hstr, ← Finset.prod_mul_distrib]
  have hterm : ∀ j : Fin k,
      Complex.exp (((-(if σ j then (2 : ℝ) else -2) * multiKinkAngleOffset k j z : ℝ) : ℂ) * Complex.I) *
        kinkDirFactor (σ j) (z - multiKinkCenter k j) =
      (circlePow (if σ j then 2 else -2) (radialDirection z)).val := fun j => by
    set u : ℂ := 1 - multiKinkCenter k j / z
    have hre : 0 < u.re := multiKinkOffset_re_pos j hhalf
    have hu_ne : u ≠ 0 := fun h => by simp [h] at hre
    have hzu : z - multiKinkCenter k j = z * u := by
      dsimp only [u]; field_simp [hz_ne]
    have hrad_mul : (radialDirection (z - multiKinkCenter k j)).val =
        (radialDirection z).val * (radialDirection u).val := by
      rw [hzu, radialDirection_val (mul_ne_zero hz_ne hu_ne),
        radialDirection_val hz_ne, radialDirection_val hu_ne, norm_mul, mul_inv]
      simp [Complex.real_smul]; ring
    have hexp_u := exp_multiKinkAngleOffset j hhalf
    have hunit_u : (radialDirection u).val * starRingEnd ℂ (radialDirection u).val = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, unitSphere.unit]; norm_num
    have hunit_u' : starRingEnd ℂ (radialDirection u).val * (radialDirection u).val = 1 := by
      rw [mul_comm]; exact hunit_u
    cases hs : σ j
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_neg, kinkDirFactor, circlePow_val]
      have hexp2 : Complex.exp (((2 * multiKinkAngleOffset k j z : ℝ) : ℂ) * Complex.I) =
          (radialDirection u).val ^ 2 := by
        rw [show (((2 * multiKinkAngleOffset k j z : ℝ) : ℂ) * Complex.I) =
            (2 : ℕ) * ((multiKinkAngleOffset k j z : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_nat_mul, hexp_u]
      rw [hexp2, hrad_mul, map_mul, mul_pow]
      have hconj_z : starRingEnd ℂ (radialDirection z).val = ((radialDirection z).val)⁻¹ := by
        have h1 : (radialDirection z).val * starRingEnd ℂ (radialDirection z).val = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, unitSphere.unit]; norm_num
        exact eq_inv_of_mul_eq_one_right h1
      rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, ← inv_pow, ← hconj_z]
      calc (radialDirection u).val ^ 2 * ((starRingEnd ℂ (radialDirection z).val) ^ 2 *
              (starRingEnd ℂ (radialDirection u).val) ^ 2)
          = (starRingEnd ℂ (radialDirection z).val) ^ 2 *
              ((radialDirection u).val * starRingEnd ℂ (radialDirection u).val) ^ 2 := by ring
        _ = (starRingEnd ℂ (radialDirection z).val) ^ 2 := by rw [hunit_u]; ring
    · simp only [↓reduceIte, kinkDirFactor, circlePow_val]
      have hexp_neg : Complex.exp (((-(2 : ℝ) * multiKinkAngleOffset k j z : ℝ) : ℂ) * Complex.I) =
          ((radialDirection u).val)⁻¹ ^ 2 := by
        rw [show (((-(2 : ℝ) * multiKinkAngleOffset k j z : ℝ) : ℂ) * Complex.I) =
            -((2 : ℕ) * ((multiKinkAngleOffset k j z : ℂ) * Complex.I)) by push_cast; ring,
          Complex.exp_neg, Complex.exp_nat_mul, hexp_u, inv_pow]
      rw [hexp_neg, hrad_mul, mul_pow, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
      have hinv_u : ((radialDirection u).val)⁻¹ * (radialDirection u).val = 1 :=
        inv_mul_cancel₀ (unitSphere.ne _)
      calc ((radialDirection u).val)⁻¹ ^ 2 * ((radialDirection z).val ^ 2 * (radialDirection u).val ^ 2)
          = (radialDirection z).val ^ 2 * (((radialDirection u).val)⁻¹ * (radialDirection u).val) ^ 2 := by ring
        _ = (radialDirection z).val ^ 2 := by rw [hinv_u]; ring
  rw [Finset.prod_congr rfl fun j _ => hterm j]
  have hprod_pow : ∀ s : Finset (Fin k),
      (∏ j ∈ s, (circlePow (if σ j then 2 else -2) (radialDirection z)).val) =
      (circlePow (∑ j ∈ s, if σ j then (2 : ℤ) else -2) (radialDirection z)).val := fun s => by
    have hmul : ∀ a b : unitCircle, (a * b).val = a.val * b.val := fun _ _ => rfl
    induction s using Finset.induction_on with
    | empty => simp [circlePow_zero]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, circlePow_add, hmul]
  rw [hprod_pow Finset.univ]
  congr 2
  unfold boolSignSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by cases σ j <;> norm_num

open Classical in
/-- Global `C^∞` framed multi-kink immersion `ℂ × ℂ → ℂ × ℂ`. -/
def multiKinkFramed {k : ℕ} (σ : Fin k → Bool) (p : complexTwoSpace) : complexTwoSpace :=
  if h : ∃ i : Fin k, p.1 ∈ closedBall (multiKinkCenter k i) (multiKinkRadius k) then
    let i := h.choose
    let c := multiKinkCenter k i
    let r := multiKinkRadius k
    let Ψ : ℂ := ∏ j ∈ Finset.univ.erase i, kinkDirFactor (σ j) (p.1 - multiKinkCenter k j)
    let q := kinkFramed (σ i) (r⁻¹ • (p.1 - c), r⁻¹ • (Ψ * p.2))
    (c + r • q.1, r • q.2)
  else
    (p.1, multiKinkStraighten σ p.1 * (∏ j : Fin k, kinkDirFactor (σ j) (p.1 - multiKinkCenter k j)) * p.2)

lemma multiKinkFramed_zero {k : ℕ} (σ : Fin k → Bool) (z : ℂ) :
    multiKinkFramed σ (z, 0) = multiKinkCore σ z := by
  unfold multiKinkFramed multiKinkCore
  split_ifs with h
  · simp [kinkFramed_zero]
  · simp

lemma multiKinkFramed_on_disk {k : ℕ} (σ : Fin k → Bool) {i : Fin k} {z w : ℂ}
    (hz : z ∈ closedBall (multiKinkCenter k i) (multiKinkRadius k)) :
    let c := multiKinkCenter k i
    let r := multiKinkRadius k
    let Ψ : ℂ := ∏ j ∈ Finset.univ.erase i, kinkDirFactor (σ j) (z - multiKinkCenter k j)
    let q := kinkFramed (σ i) (r⁻¹ • (z - c), r⁻¹ • (Ψ * w))
    multiKinkFramed σ (z, w) = (c + r • q.1, r • q.2) := by
  have hex : ∃ j : Fin k, z ∈ closedBall (multiKinkCenter k j) (multiKinkRadius k) := ⟨i, hz⟩
  unfold multiKinkFramed
  rw [dite_eq_left hex]
  have heq : hex.choose = i := by
    by_contra hne
    exact disjoint_left.mp (multiKink_disks_disjoint_single hne) hex.choose_spec hz
  simp only [heq]

lemma multiKinkFramed_outside_formula {k : ℕ} (σ : Fin k → Bool) {z w : ℂ}
    (hz : ∀ i : Fin k, (3 / 4) * multiKinkRadius k < ‖z - multiKinkCenter k i‖) :
    multiKinkFramed σ (z, w) =
      (z, multiKinkStraighten σ z * (∏ j : Fin k, kinkDirFactor (σ j) (z - multiKinkCenter k j)) * w) := by
  unfold multiKinkFramed
  split_ifs with hex
  · set i := hex.choose
    set c := multiKinkCenter k i
    set r := multiKinkRadius k
    have hr : 0 < r := multiKinkRadius_pos k
    have hgt : 3 / 4 < ‖r⁻¹ • (z - c)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul, lt_div_iff₀ hr]
      exact hz i
    have hstr : multiKinkStraighten σ z = 1 := by
      apply multiKinkStraighten_eq_one σ
      have hmem := multiKink_disk_subset_half i hex.choose_spec
      rw [mem_ball_zero_iff] at hmem; linarith
    dsimp only
    rw [kinkFramed_outer hgt, hstr, one_mul]
    apply Prod.ext
    · simp [c, hr.ne']
    · have hrad : radialDirection (r⁻¹ • (z - c)) = radialDirection (z - c) :=
        radialDirection_smul (inv_pos.mpr hr) (z - c)
      rw [hrad]
      have hfac : (if σ i then (radialDirection (z - c)).val ^ 2
          else (starRingEnd ℂ (radialDirection (z - c)).val) ^ 2) = kinkDirFactor (σ i) (z - c) := rfl
      rw [hfac]
      have hprod := Finset.mul_prod_erase Finset.univ
        (fun j : Fin k => kinkDirFactor (σ j) (z - multiKinkCenter k j)) (Finset.mem_univ i)
      rw [← hprod]
      dsimp only [c]
      simp only [Complex.real_smul, Complex.ofReal_inv]
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      field_simp [hrC]
  · rfl

lemma multiKinkFramed_outer {k : ℕ} (σ : Fin k → Bool) {z w : ℂ} (hz : 7 / 8 ≤ ‖z‖) :
    multiKinkFramed σ (z, w) = rotateNormal (circlePow (2 * boolSignSum σ)) (z, w) := by
  have hout : ∀ i : Fin k, (3 / 4) * multiKinkRadius k < ‖z - multiKinkCenter k i‖ := fun i => by
    by_contra hle; push Not at hle
    have hmem : z ∈ closedBall (multiKinkCenter k i) (multiKinkRadius k) := by
      rw [mem_closedBall, dist_eq_norm]; linarith [multiKinkRadius_pos k]
    have hhalf := multiKink_disk_subset_half i hmem
    rw [mem_ball_zero_iff] at hhalf; linarith
  rw [multiKinkFramed_outside_formula σ hout, multiKinkStraighten_mul_prod_outer σ hz]
  rfl

lemma contDiff_multiKinkFramed {k : ℕ} (σ : Fin k → Bool) :
    ContDiff ℝ ∞ (multiKinkFramed σ) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨z, w⟩
  set r := multiKinkRadius k
  have hr : 0 < r := multiKinkRadius_pos k
  by_cases hex : ∃ i : Fin k, z ∈ ball (multiKinkCenter k i) r
  · obtain ⟨i, hi⟩ := hex
    set c := multiKinkCenter k i
    have hΨ_cd : ContDiffAt ℝ ∞ (fun u : ℂ =>
        ∏ j ∈ Finset.univ.erase i, kinkDirFactor (σ j) (u - multiKinkCenter k j)) z := by
      have hne_j : ∀ j ∈ Finset.univ.erase i, z - multiKinkCenter k j ≠ 0 := fun j hj => by
        have hij : j ≠ i := Finset.ne_of_mem_erase hj
        intro h0
        have hz_eq : z = multiKinkCenter k j := sub_eq_zero.mp h0
        have hmem_j : z ∈ closedBall (multiKinkCenter k j) r := by simp [hz_eq, hr.le]
        exact disjoint_left.mp (multiKink_disks_disjoint_single hij) hmem_j (ball_subset_closedBall hi)
      have hfin : ∀ s : Finset (Fin k), (∀ j ∈ s, z - multiKinkCenter k j ≠ 0) →
          ContDiffAt ℝ ∞ (fun u : ℂ => ∏ j ∈ s, kinkDirFactor (σ j) (u - multiKinkCenter k j)) z := fun s => by
        induction s using Finset.induction_on with
        | empty => intro _; simpa using contDiffAt_const (c := (1 : ℂ))
        | @insert a s ha ih =>
          intro hs
          simp only [Finset.prod_insert ha]
          have ha_cd : ContDiffAt ℝ ∞ (fun u : ℂ => kinkDirFactor (σ a) (u - multiKinkCenter k a)) z :=
            (contDiffAt_kinkDirFactor (σ a) (hs a (Finset.mem_insert_self a s))).comp z
              (contDiffAt_id.sub contDiffAt_const)
          exact ha_cd.mul (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
      exact hfin _ hne_j
    let Ψfun : ℂ → ℂ := fun u => ∏ j ∈ Finset.univ.erase i, kinkDirFactor (σ j) (u - multiKinkCenter k j)
    let loc : complexTwoSpace → complexTwoSpace := fun p =>
      let q := kinkFramed (σ i) (r⁻¹ • (p.1 - c), r⁻¹ • (Ψfun p.1 * p.2))
      (c + r • q.1, r • q.2)
    have hloc_cd : ContDiffAt ℝ ∞ loc (z, w) := by
      have h1 : ContDiffAt ℝ ∞ (fun p : complexTwoSpace => r⁻¹ • (p.1 - c)) (z, w) :=
        ((contDiff_const (c := r⁻¹)).smul (contDiff_fst.sub contDiff_const)).contDiffAt
      have hΨp : ContDiffAt ℝ ∞ (fun p : complexTwoSpace => Ψfun p.1) (z, w) :=
        ContDiffAt.comp (g := Ψfun) (f := Prod.fst) (z, w) hΨ_cd contDiffAt_fst
      have h2 : ContDiffAt ℝ ∞ (fun p : complexTwoSpace => r⁻¹ • (Ψfun p.1 * p.2)) (z, w) :=
        (contDiffAt_const (c := r⁻¹)).smul (hΨp.mul contDiffAt_snd)
      have hq : ContDiffAt ℝ ∞ (fun p : complexTwoSpace =>
          kinkFramed (σ i) (r⁻¹ • (p.1 - c), r⁻¹ • (Ψfun p.1 * p.2))) (z, w) :=
        (contDiff_kinkFramed (σ i)).contDiffAt.comp (z, w) (h1.prodMk h2)
      exact (contDiffAt_const.add ((contDiffAt_const (c := r)).smul (contDiff_fst.contDiffAt.comp (z, w) hq))).prodMk
        ((contDiffAt_const (c := r)).smul (contDiff_snd.contDiffAt.comp (z, w) hq))
    have hop : IsOpen {p : complexTwoSpace | p.1 ∈ ball c r} := isOpen_ball.preimage continuous_fst
    refine hloc_cd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hop.mem_nhds hi) fun p hp => ?_)
    exact multiKinkFramed_on_disk σ (ball_subset_closedBall hp)
  · push Not at hex
    have hopen : IsOpen {p : complexTwoSpace | ∀ i : Fin k, (3 / 4) * r < ‖p.1 - multiKinkCenter k i‖} := by
      have heq : {p : complexTwoSpace | ∀ i : Fin k, (3 / 4) * r < ‖p.1 - multiKinkCenter k i‖} =
          ⋂ i : Fin k, {p : complexTwoSpace | (3 / 4) * r < ‖p.1 - multiKinkCenter k i‖} := by
        ext p; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.sub continuous_const))
    have hz_mem : (z, w) ∈ {p : complexTwoSpace | ∀ i : Fin k, (3 / 4) * r < ‖p.1 - multiKinkCenter k i‖} :=
      fun i => by
        have hge : r ≤ ‖z - multiKinkCenter k i‖ := by
          have hni := hex i; rwa [mem_ball, dist_eq_norm, not_lt] at hni
        linarith
    let Pfun : ℂ → ℂ := fun u => ∏ j : Fin k, kinkDirFactor (σ j) (u - multiKinkCenter k j)
    have hprod_cd : ContDiffAt ℝ ∞ Pfun z := by
      have hne_j : ∀ j : Fin k, z - multiKinkCenter k j ≠ 0 := fun j =>
        norm_pos_iff.mp (by linarith [hz_mem j])
      have hfin : ∀ s : Finset (Fin k),
          ContDiffAt ℝ ∞ (fun u : ℂ => ∏ j ∈ s, kinkDirFactor (σ j) (u - multiKinkCenter k j)) z := fun s => by
        induction s using Finset.induction_on with
        | empty => simpa using contDiffAt_const (c := (1 : ℂ))
        | @insert a s ha ih =>
          simp only [Finset.prod_insert ha]
          exact ((contDiffAt_kinkDirFactor (σ a) (hne_j a)).comp z
            (contDiffAt_id.sub contDiffAt_const)).mul ih
      exact hfin Finset.univ
    have hstr_p : ContDiffAt ℝ ∞ (fun p : complexTwoSpace => multiKinkStraighten σ p.1) (z, w) :=
      ContDiffAt.comp (g := multiKinkStraighten σ) (f := Prod.fst) (z, w)
        (contDiff_multiKinkStraighten σ).contDiffAt contDiffAt_fst
    have hprod_p : ContDiffAt ℝ ∞ (fun p : complexTwoSpace => Pfun p.1) (z, w) :=
      ContDiffAt.comp (g := Pfun) (f := Prod.fst) (z, w) hprod_cd contDiffAt_fst
    have hloc_cd : ContDiffAt ℝ ∞ (fun p : complexTwoSpace =>
        (p.1, multiKinkStraighten σ p.1 * Pfun p.1 * p.2)) (z, w) :=
      contDiffAt_fst.prodMk ((hstr_p.mul hprod_p).mul contDiffAt_snd)
    refine hloc_cd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds hz_mem) fun p hp => ?_)
    exact multiKinkFramed_outside_formula σ hp

lemma multiKinkFramed_fderiv_bijective {k : ℕ} (σ : Fin k → Bool) (z : ℂ) :
    Function.Bijective (fderiv ℝ (multiKinkFramed σ) (z, 0)) := by
  set r := multiKinkRadius k
  have hr : 0 < r := multiKinkRadius_pos k
  by_cases hex : ∃ i : Fin k, z ∈ ball (multiKinkCenter k i) r
  · obtain ⟨i, hi⟩ := hex
    set c := multiKinkCenter k i
    let Ψ : ℂ → ℂ := fun u => ∏ j ∈ Finset.univ.erase i, kinkDirFactor (σ j) (u - multiKinkCenter k j)
    let A : complexTwoSpace → complexTwoSpace := fun p => (r⁻¹ • (p.1 - c), r⁻¹ • (Ψ p.1 * p.2))
    let B : complexTwoSpace → complexTwoSpace := fun q => (c + r • q.1, r • q.2)
    have hop : IsOpen {p : complexTwoSpace | p.1 ∈ ball c r} := isOpen_ball.preimage continuous_fst
    have hev : multiKinkFramed σ =ᶠ[𝓝 (z, (0 : ℂ))] (B ∘ kinkFramed (σ i) ∘ A) :=
      Filter.eventually_of_mem (hop.mem_nhds hi) fun p hp =>
        multiKinkFramed_on_disk σ (ball_subset_closedBall hp)
    rw [hev.fderiv_eq]
    have hΨ_ne : Ψ z ≠ 0 := by
      dsimp only [Ψ]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => kinkDirFactor_ne_zero _ _
    have hΨ_diff : DifferentiableAt ℝ Ψ z := by
      have hne_j : ∀ j ∈ Finset.univ.erase i, z - multiKinkCenter k j ≠ 0 := fun j hj => by
        have hij : j ≠ i := Finset.ne_of_mem_erase hj
        intro h0
        have hmem_j : z ∈ closedBall (multiKinkCenter k j) r := by
          simp [sub_eq_zero.mp h0, hr.le]
        exact disjoint_left.mp (multiKink_disks_disjoint_single hij) hmem_j (ball_subset_closedBall hi)
      have hfin : ∀ s : Finset (Fin k), (∀ j ∈ s, z - multiKinkCenter k j ≠ 0) →
          DifferentiableAt ℝ (fun u : ℂ => ∏ j ∈ s, kinkDirFactor (σ j) (u - multiKinkCenter k j)) z := fun s => by
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hs
          simp only [Finset.prod_insert ha]
          have ha_d : DifferentiableAt ℝ (fun u : ℂ => kinkDirFactor (σ a) (u - multiKinkCenter k a)) z :=
            ((contDiffAt_kinkDirFactor (σ a) (hs a (Finset.mem_insert_self a s))).differentiableAt (by simp)).comp z
              (differentiableAt_id.sub (differentiableAt_const _))
          exact ha_d.mul (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
      exact hfin _ hne_j
    let M_Ψ : ℂ ≃L[ℝ] ℂ :=
      { toFun := fun v => (r⁻¹ • Ψ z) * v
        invFun := fun v => (r⁻¹ • Ψ z)⁻¹ * v
        left_inv := fun v => by
          have hne : (r⁻¹ • Ψ z : ℂ) ≠ 0 := by
            simp [Complex.real_smul, hr.ne', hΨ_ne]
          dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        right_inv := fun v => by
          have hne : (r⁻¹ • Ψ z : ℂ) ≠ 0 := by
            simp [Complex.real_smul, hr.ne', hΨ_ne]
          dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
        map_add' := fun x y => mul_add _ x y
        map_smul' := fun t x => by simp [Complex.real_smul]; ring
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }
    let LA : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
      (realScaleCLE r⁻¹ (inv_ne_zero hr.ne')).prodCongr M_Ψ
    have hA_fd : HasFDerivAt A LA.toContinuousLinearMap (z, 0) := by
      have h1 : HasFDerivAt (fun p : complexTwoSpace => r⁻¹ • (p.1 - c))
          ((realScaleCLE r⁻¹ (inv_ne_zero hr.ne')).toContinuousLinearMap ∘L ContinuousLinearMap.fst ℝ ℂ ℂ) (z, 0) := by
        have := (realScaleCLE r⁻¹ (inv_ne_zero hr.ne')).hasFDerivAt.comp (z, (0 : ℂ))
          ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.sub_const c)
        exact this
      have h2 : HasFDerivAt (fun p : complexTwoSpace => r⁻¹ • (Ψ p.1 * p.2))
          (M_Ψ.toContinuousLinearMap ∘L ContinuousLinearMap.snd ℝ ℂ ℂ) (z, 0) := by
        have hΨp : DifferentiableAt ℝ (fun p : complexTwoSpace => r⁻¹ • Ψ p.1) (z, 0) :=
          (DifferentiableAt.comp (g := Ψ) (f := Prod.fst) (z, (0 : ℂ)) hΨ_diff differentiableAt_fst).const_smul r⁻¹
        have hmul := hΨp.hasFDerivAt.mul (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt
        have heq_f : (fun p : complexTwoSpace => r⁻¹ • (Ψ p.1 * p.2)) =
            (fun p : complexTwoSpace => (r⁻¹ • Ψ p.1) * p.2) :=
          funext fun p => by simp [Complex.real_smul, mul_assoc]
        have heq_d : (r⁻¹ • Ψ z) • ContinuousLinearMap.snd ℝ ℂ ℂ +
            (ContinuousLinearMap.snd ℝ ℂ ℂ) (z, (0 : ℂ)) •
              fderiv ℝ (fun p : complexTwoSpace => r⁻¹ • Ψ p.1) (z, 0) =
            M_Ψ.toContinuousLinearMap ∘L ContinuousLinearMap.snd ℝ ℂ ℂ :=
          ContinuousLinearMap.ext fun p => by simp [M_Ψ]
        rw [heq_f]
        rw [heq_d] at hmul
        exact hmul
      have hp := h1.prodMk h2
      have heq_LA : ((realScaleCLE r⁻¹ (inv_ne_zero hr.ne')).toContinuousLinearMap ∘L ContinuousLinearMap.fst ℝ ℂ ℂ).prod
          (M_Ψ.toContinuousLinearMap ∘L ContinuousLinearMap.snd ℝ ℂ ℂ) = LA.toContinuousLinearMap :=
        ContinuousLinearMap.ext fun ⟨u, v⟩ => rfl
      rw [heq_LA] at hp
      exact hp
    have hA0 : A (z, 0) = (r⁻¹ • (z - c), 0) := by simp [A]
    let LB : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
      (realScaleCLE r hr.ne').prodCongr (realScaleCLE r hr.ne')
    have hB_fd : HasFDerivAt B LB.toContinuousLinearMap (kinkFramed (σ i) (A (z, 0))) := by
      have h1 : HasFDerivAt (fun q : complexTwoSpace => (c, (0 : ℂ)) + LB q) LB.toContinuousLinearMap
          (kinkFramed (σ i) (A (z, 0))) :=
        ((hasFDerivAt_const ((c, (0 : ℂ)) : complexTwoSpace) _).add LB.hasFDerivAt).congr_fderiv
          (ContinuousLinearMap.ext fun _ => by simp)
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by
        apply Prod.ext <;> simp [B, LB])
    have hk_fd := ((contDiff_kinkFramed (σ i)).differentiable (by simp) (A (z, 0))).hasFDerivAt
    have htot := hB_fd.comp (z, 0) (hk_fd.comp (z, 0) hA_fd)
    rw [htot.fderiv, hA0]
    exact LB.bijective.comp ((kinkFramed_fderiv_bijective (σ i) _).comp LA.bijective)
  · push Not at hex
    have hopen : IsOpen {p : complexTwoSpace | ∀ i : Fin k, (3 / 4) * r < ‖p.1 - multiKinkCenter k i‖} := by
      have heq : {p : complexTwoSpace | ∀ i : Fin k, (3 / 4) * r < ‖p.1 - multiKinkCenter k i‖} =
          ⋂ i : Fin k, {p : complexTwoSpace | (3 / 4) * r < ‖p.1 - multiKinkCenter k i‖} := by
        ext p; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.sub continuous_const))
    have hz_mem : (z, (0 : ℂ)) ∈ {p : complexTwoSpace | ∀ i : Fin k, (3 / 4) * r < ‖p.1 - multiKinkCenter k i‖} :=
      fun i => by
        have hge : r ≤ ‖z - multiKinkCenter k i‖ := by
          have hni := hex i; rwa [mem_ball, dist_eq_norm, not_lt] at hni
        linarith
    let Λ : ℂ → ℂ := fun u =>
      multiKinkStraighten σ u * (∏ j : Fin k, kinkDirFactor (σ j) (u - multiKinkCenter k j))
    have hev : multiKinkFramed σ =ᶠ[𝓝 (z, (0 : ℂ))] fun p => (p.1, Λ p.1 * p.2) :=
      Filter.eventually_of_mem (hopen.mem_nhds hz_mem) fun p hp =>
        multiKinkFramed_outside_formula σ hp
    rw [hev.fderiv_eq]
    have hΛ_ne : Λ z ≠ 0 :=
      mul_ne_zero (multiKinkStraighten_ne_zero σ z)
        (Finset.prod_ne_zero_iff.mpr fun j _ => kinkDirFactor_ne_zero _ _)
    have hΛ_diff : DifferentiableAt ℝ Λ z := by
      have hne_j : ∀ j : Fin k, z - multiKinkCenter k j ≠ 0 := fun j =>
        norm_pos_iff.mp (by linarith [hz_mem j])
      have hprod : DifferentiableAt ℝ (fun u : ℂ =>
          ∏ j : Fin k, kinkDirFactor (σ j) (u - multiKinkCenter k j)) z := by
        have hfin : ∀ s : Finset (Fin k),
            DifferentiableAt ℝ (fun u : ℂ => ∏ j ∈ s, kinkDirFactor (σ j) (u - multiKinkCenter k j)) z := fun s => by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            simp only [Finset.prod_insert ha]
            exact (((contDiffAt_kinkDirFactor (σ a) (hne_j a)).differentiableAt (by simp)).comp z
              (differentiableAt_id.sub (differentiableAt_const _))).mul ih
        exact hfin Finset.univ
      exact ((contDiff_multiKinkStraighten σ).differentiable (by simp) z).mul hprod
    let M_Λ : ℂ ≃L[ℝ] ℂ :=
      { toFun := fun v => Λ z * v
        invFun := fun v => (Λ z)⁻¹ * v
        left_inv := fun v => by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hΛ_ne, one_mul]
        right_inv := fun v => by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hΛ_ne, one_mul]
        map_add' := fun x y => mul_add _ x y
        map_smul' := fun t x => by simp [Complex.real_smul]; ring
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }
    let L : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
      (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr M_Λ
    have hfd : HasFDerivAt (fun p : complexTwoSpace => (p.1, Λ p.1 * p.2))
        L.toContinuousLinearMap (z, 0) := by
      have hΛp : DifferentiableAt ℝ (fun p : complexTwoSpace => Λ p.1) (z, 0) :=
        DifferentiableAt.comp (g := Λ) (f := Prod.fst) (z, (0 : ℂ)) hΛ_diff differentiableAt_fst
      have h2 := hΛp.hasFDerivAt.mul (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt
      have heq_d : Λ z • ContinuousLinearMap.snd ℝ ℂ ℂ +
          (ContinuousLinearMap.snd ℝ ℂ ℂ) (z, (0 : ℂ)) •
            fderiv ℝ (fun p : complexTwoSpace => Λ p.1) (z, 0) =
          M_Λ.toContinuousLinearMap ∘L ContinuousLinearMap.snd ℝ ℂ ℂ :=
        ContinuousLinearMap.ext fun p => by simp [M_Λ]
      rw [heq_d] at h2
      have hp := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.prodMk h2
      have heq_L : (ContinuousLinearMap.fst ℝ ℂ ℂ).prod
          (M_Λ.toContinuousLinearMap ∘L ContinuousLinearMap.snd ℝ ℂ ℂ) = L.toContinuousLinearMap :=
        ContinuousLinearMap.ext fun ⟨u, v⟩ => rfl
      rw [heq_L] at hp
      exact hp
    rw [hfd.fderiv]
    exact L.bijective


theorem balancedMultiKinkFramed_outer {z w : ℂ} (hz : 7 / 8 ≤ ‖z‖) :
    multiKinkFramed (![true,false] : Fin 2 → Bool) (z,w) = (z,w) := by
  rw [multiKinkFramed_outer _ hz]
  have hs : boolSignSum (![true,false] : Fin 2 → Bool) = 0 := by
    simp [boolSignSum, Fin.sum_univ_two]
  rw [hs, mul_zero]
  simp [rotateNormal, circlePow]

#print axioms multiKinkFramed_fderiv_bijective
#print axioms multiKinkCore_eq_iff
#print axioms fderiv_multiKinkCore_DP
#print axioms balancedMultiKinkFramed_outer
end CdxUltra25NativeKink
