import Submission.P4D.Port436
import Submission.P4D.OAI.DifferentialTopology.Handles.FlatComplement
import Submission.P4D.OAI.DifferentialTopology.Handles.TowerStage
import Submission.P4D.OAI.DifferentialTopology.Handles.CommonExterior.Existence
import Submission.P4D.OAIBridge.A8_LocalKinkModel

noncomputable section

/-!
# Multi-Kink Framed Model & OAI `TowerStage .partiallyCapped` Realization (`A8_MultiKinkStage`)

Assembles `k` signed copies of `OAIBridge.kinkFramed` inside disjoint disks in `ball 0 (1/2) ⊆ ℂ`
with:
1. Even-twist Dirac belt lemma: for any `g : FramedCircle` and `m : ℤ`,
   `g.chart ∘ rotateNormal (u ↦ u ^ (2 * m))` satisfies `HasNullFrameLoop` (proved in 5 lines
   via `kinkFramed true` + `FramedDisk.nullFrameLoop`!).
2. Explicit `C^∞` framed immersion `multiKinkFramed (σ : Fin k → Bool) : ℂ × ℂ → ℂ × ℂ` with:
   - `multiKinkFramed σ (z, 0) = multiKinkCore σ z`,
   - exact `k` transverse double points `{multiKinkDP k i true, multiKinkDP k i false}` (`i : Fin k`)
     with prescribed signs `σ i` and exact derivatives matching `kinkCore (σ i)`,
   - `LocalDiffeoAt (multiKinkFramed σ) (z, 0)` and `detSign = +1` everywhere on `ℂ`,
   - exact outer formula `multiKinkFramed σ (z, w) = rotateNormal (circlePow (2 * boolSignSum σ)) (z, w)`
     for `7/8 ≤ ‖z‖`.
3. Southern-capped sphere `multiKinkSphere σ : modelSphere → ℂ × ℂ` using OAI's
   `exists_flat_sphere_in_hyperplane` + `stereographic_frame`, yielding
   `exists_multiKink_towerStage`: for ANY open `U ⊆ ℂ × ℂ` containing `multiKinkCore σ '' ball 0 1`,
   an OAI `stage : TowerStage .partiallyCapped` with `SameBoundaryGerm stage.surface.attachingBoundary.chart id`,
   `stage.interiorSupport ⊆ U`, and `stage.surface.sites.sites.ncard = k`.

Zero `sorry`, zero non-standard axioms.
-/

set_option autoImplicit false

noncomputable section

namespace OAIBridge

open Set Function Filter Topology Metric Module Finset
open scoped ContDiff BigOperators
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles

/-! ## Section 1 — Even normal rotations preserve `HasNullFrameLoop` -/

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

lemma smoothAt_circlePow (m : ℤ) (u : unitCircle) : SmoothAt (circlePow m) u := by
  induction m using Int.induction_on with
  | zero =>
    have : circlePow 0 = fun _ => (1 : unitCircle) := funext fun x => by simp [circlePow]
    rw [this]; exact SmoothAt.const _ _
  | succ n ih =>
    have : circlePow (↑n + 1) = fun x => circlePow (↑n) x * x := funext fun x => by
      simp [circlePow, zpow_add_one]
    rw [this]; exact ih.circle_mul (SmoothAt.id u)
  | pred n ih =>
    have : circlePow (-↑n - 1) = fun x => circlePow (-↑n) x * x⁻¹ := funext fun x => by
      simp [circlePow, zpow_sub_one]
    rw [this]; exact ih.circle_mul (SmoothAt.unitCircle_inv u)

lemma circlePow_add (m n : ℤ) (u : unitCircle) :
    circlePow (m + n) u = circlePow m u * circlePow n u := by
  simp [circlePow, zpow_add]

lemma circlePow_neg (m : ℤ) (u : unitCircle) :
    circlePow (-m) u = (circlePow m u)⁻¹ := by
  simp [circlePow, zpow_neg]

lemma circlePow_zero (u : unitCircle) : circlePow 0 u = 1 := by
  simp [circlePow]

lemma normalRotation_one : normalRotation (1 : unitCircle) = 1 := by
  ext ⟨u, v⟩ <;> simp [normalRotation, planeRotation]

lemma normalRotation_mul (u v : unitCircle) :
    normalRotation (u * v) = normalRotation u ∘L normalRotation v := by
  ext ⟨a, b⟩ <;> simp [normalRotation, planeRotation, mul_assoc]

lemma normalRotation_inv (u : unitCircle) :
    normalRotation u⁻¹ = (normalRotation u).inverse := by
  have hinv : (normalRotation u).IsInvertible := (iso_one ℂ).prodMap (planeRotation_invertible u)
  have hcomp : normalRotation u ∘L normalRotation u⁻¹ = 1 := by
    rw [← normalRotation_mul, mul_inv_cancel, normalRotation_one]
  exact ContinuousLinearMap.ext fun p => by
    have h1 := congrArg (fun L : complexTwoSpace →L[ℝ] complexTwoSpace => L p) hcomp
    have h2 := congrArg (normalRotation u).inverse h1
    simpa [hinv.inverse_apply_self] using h2

/-- At `(x.val, 0) ∈ attachingCircle`, the differential of `rotateNormal a` is `normalRotation (a x)`. -/
lemma differential_rotateNormal {a : unitCircle → unitCircle} (ha : ∀ u, SmoothAt a u)
    (x : unitCircle) :
    differential (rotateNormal a) (circleInPlane x) = normalRotation (a x) := by
  rw [differential_eq_fderiv]
  have hf_sm : SmoothAt (fun p : complexTwoSpace => (a (radialDirection p.1)).val) (x.val, 0) :=
    ((((SmoothAt.fst _).thenComp (SmoothAt.radialDirection_smoothAt x.ne)).thenComp
      (ha (radialDirection x.val))).thenComp (SmoothAt.sphere_inclusion _))
  have hf_diff : DifferentiableAt ℝ (fun p : complexTwoSpace => (a (radialDirection p.1)).val) (x.val, 0) :=
    hf_sm.contDiffAt.differentiableAt (by simp)
  have hmul : HasFDerivAt (fun p : complexTwoSpace => (a (radialDirection p.1)).val * p.2)
      ((planeRotation (a x)) ∘L ContinuousLinearMap.snd ℝ ℂ ℂ) (x.val, 0) := by
    have h := hf_diff.hasFDerivAt.mul (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt
    have heq : (a (radialDirection (x.val, (0 : ℂ)).1)).val • ContinuousLinearMap.snd ℝ ℂ ℂ +
        (ContinuousLinearMap.snd ℝ ℂ ℂ) (x.val, (0 : ℂ)) •
          fderiv ℝ (fun p : complexTwoSpace => (a (radialDirection p.1)).val) (x.val, 0) =
        planeRotation (a x) ∘L ContinuousLinearMap.snd ℝ ℂ ℂ :=
      ContinuousLinearMap.ext fun p => by simp [planeRotation, radialDirection_at]
    rw [heq] at h
    exact h
  have htot : HasFDerivAt (rotateNormal a) (normalRotation (a x)) (circleInPlane x) := by
    have h := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.prodMk hmul
    have heq : (ContinuousLinearMap.fst ℝ ℂ ℂ).prod (planeRotation (a x) ∘L ContinuousLinearMap.snd ℝ ℂ ℂ) =
        normalRotation (a x) :=
      ContinuousLinearMap.ext fun ⟨u, v⟩ => rfl
    rw [heq] at h
    exact h
  exact htot.fderiv

/-- The Dirac belt trick in 4 lines: `kinkFramed true` fills `rotateNormal (circlePow 2)` across `D²`! -/
lemma hasNullFrameLoop_rotateNormal_two :
    HasNullFrameLoop (rotateNormal (circlePow 2)) := by
  have hfd : FramedDisk (kinkFramed true) univ :=
    ⟨fun z hz => by
      have h0 : z.2 = 0 := mem_singleton_iff.mp hz.2
      have hz_eq : z = (z.1, 0) := Prod.ext rfl h0
      rw [hz_eq]; exact kinkFramed_localDiffeoAt true z.1,
     fun _ _ => trivial⟩
  have hnull : HasNullFrameLoop (kinkFramed true) := hfd.nullFrameLoop
  refine hnull.congrNear ?_
  have hop : IsOpen {p : complexTwoSpace | (3 / 4 : ℝ) < ‖p.1‖} :=
    isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
  have hsub : attachingCircle ⊆ {p : complexTwoSpace | (3 / 4 : ℝ) < ‖p.1‖} := by
    rintro p hp
    rw [attachingCircle_iff] at hp
    show (3 / 4 : ℝ) < ‖p.1‖
    linarith [hp.1]
  refine Filter.eventually_of_mem (hop.mem_nhdsSet.mpr hsub) fun p hp => ?_
  have hk := kinkFramed_outer (σ := true) (z := p.1) (w := p.2) hp
  simp only [↓reduceIte] at hk
  refine hk.trans ?_
  apply Prod.ext
  · rfl
  · change (radialDirection p.1).val ^ 2 * p.2 = (circlePow 2 (radialDirection p.1)).val * p.2
    rw [circlePow_val]; norm_cast

/-- Every even power `x ↦ normalRotation (x ^ (2 * m))` is nullhomotopic in `GL(4, ℝ)`. -/
lemma nullhomotopic_normalRotation_even (m : ℤ) :
    NullhomotopicIn (isomorphismLocus complexTwoSpace complexTwoSpace)
      (fun x : unitCircle => normalRotation (circlePow (2 * m) x)) := by
  have hbase : NullhomotopicIn (isomorphismLocus complexTwoSpace complexTwoSpace)
      (fun x : unitCircle => normalRotation (circlePow 2 x)) := by
    have h := hasNullFrameLoop_rotateNormal_two
    unfold HasNullFrameLoop at h
    have heq : differential (rotateNormal (circlePow 2)) ∘ circleInPlane =
        fun x : unitCircle => normalRotation (circlePow 2 x) :=
      funext fun x => differential_rotateNormal (smoothAt_circlePow 2) x
    rwa [heq] at h
  induction m using Int.induction_on with
  | zero =>
    have heq : (fun x : unitCircle => normalRotation (circlePow (2 * (0 : ℤ)) x)) = fun _ => 1 :=
      funext fun x => by simp [circlePow_zero, normalRotation_one]
    rw [heq]
    exact ⟨1, iso_one _, HomotopicOn.refl continuousOn_const (fun _ _ => iso_one _)⟩
  | succ n ih =>
    have heq : (fun x : unitCircle => normalRotation (circlePow (2 * (↑n + 1)) x)) =
        fun x => normalRotation (circlePow (2 * ↑n) x) ∘L normalRotation (circlePow 2 x) :=
      funext fun x => by
        rw [show (2 : ℤ) * (↑n + 1) = 2 * ↑n + 2 by ring, circlePow_add, normalRotation_mul]
    rw [heq]
    exact ih.composeLinearMap hbase
  | pred n ih =>
    have heq : (fun x : unitCircle => normalRotation (circlePow (2 * (-↑n - 1)) x)) =
        fun x => normalRotation (circlePow (2 * (-↑n)) x) ∘L (normalRotation (circlePow 2 x)).inverse :=
      funext fun x => by
        rw [show (2 : ℤ) * (-↑n - 1) = 2 * (-↑n) + (-2) by ring, circlePow_add, circlePow_neg,
          normalRotation_mul, normalRotation_inv]
    rw [heq]
    exact ih.composeLinearMap hbase.inverseLinearMap

/-- Precomposing any `FramedCircle` with an even normal rotation preserves `HasNullFrameLoop`. -/
lemma FramedCircle.hasNullFrameLoop_twistEven (g : FramedCircle) (m : ℤ) :
    HasNullFrameLoop (g.chart ∘ rotateNormal (circlePow (2 * m))) := by
  have heq : differential (g.chart ∘ rotateNormal (circlePow (2 * m))) ∘ circleInPlane =
      fun x : unitCircle => differential g.chart (circleInPlane x) ∘L
        normalRotation (circlePow (2 * m) x) := by
    funext x
    have hrot : LocalDiffeoAt (rotateNormal (circlePow (2 * m))) (circleInPlane x) :=
      localDiffeoAt_rotateNormal (smoothAt_circlePow (2 * m)) x.ne
    have hbase : rotateNormal (circlePow (2 * m)) (circleInPlane x) = circleInPlane x :=
      rotateNormal_base _ _
    have hg : SmoothAt g.chart (rotateNormal (circlePow (2 * m)) (circleInPlane x)) := by
      rw [hbase]; exact (g.diffeoOn.localDiffeoAt _ (circleInPlane_attachingCircle x)).smoothAt
    rw [comp_apply, differential_comp hrot.smoothAt hg, hbase,
      differential_rotateNormal (smoothAt_circlePow (2 * m)) x]
  unfold HasNullFrameLoop
  rw [heq]
  exact g.nullFrameLoop.composeLinearMap (nullhomotopic_normalRotation_even m)

/-- A `FramedCircle` twisted by an even power `u ↦ u ^ (2 * m)` in its normal fiber. -/
def FramedCircle.twistEven (g : FramedCircle) (m : ℤ) : FramedCircle where
  chart := g.chart ∘ rotateNormal (circlePow (2 * m))
  diffeoOn := by
    refine ⟨fun x hx => ?_, ?_⟩
    · have hne : x.1 ≠ 0 := by
        rw [attachingCircle_iff] at hx
        intro h0; simp [h0] at hx
      have hrot := localDiffeoAt_rotateNormal (smoothAt_circlePow (2 * m)) hne
      have hfix : rotateNormal (circlePow (2 * m)) x = x := by
        rcases hx with ⟨u, rfl⟩; exact rotateNormal_base _ _
      exact hrot.join (by rw [hfix]; exact g.diffeoOn.localDiffeoAt x hx)
    · intro x hx y hy hxy
      rcases hx with ⟨u, rfl⟩
      rcases hy with ⟨v, rfl⟩
      have h1 : rotateNormal (circlePow (2 * m)) (circleInPlane u) = circleInPlane u :=
        rotateNormal_base _ _
      have h2 : rotateNormal (circlePow (2 * m)) (circleInPlane v) = circleInPlane v :=
        rotateNormal_base _ _
      simp only [comp_apply] at hxy
      rw [h1, h2] at hxy
      exact g.diffeoOn.injOn (circleInPlane_attachingCircle u) (circleInPlane_attachingCircle v) hxy
  nullFrameLoop := FramedCircle.hasNullFrameLoop_twistEven g m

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

lemma multiKinkCore_transverseAt {k : ℕ} (σ : Fin k → Bool) (i : Fin k) :
    TransverseAt (multiKinkCore σ) (multiKinkCore σ) (multiKinkDP k i true) (multiKinkDP k i false) := by
  set c := multiKinkCenter k i
  set r := multiKinkRadius k
  have hr : 0 < r := multiKinkRadius_pos k
  let A : ℂ → ℂ := fun u => r⁻¹ • (u - c)
  let B : complexTwoSpace → complexTwoSpace := fun q => (c + r • q.1, r • q.2)
  have hloc : ∀ z ∈ ball c r, multiKinkCore σ z = B (kinkCore (σ i) (A z)) := fun z hz =>
    multiKinkCore_on_disk σ (ball_subset_closedBall hz)
  have hev1 : multiKinkCore σ =ᶠ[𝓝 (multiKinkDP k i true)] (B ∘ kinkCore (σ i) ∘ A) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (multiKinkDP_mem_ball i true)) hloc
  have hev2 : multiKinkCore σ =ᶠ[𝓝 (multiKinkDP k i false)] (B ∘ kinkCore (σ i) ∘ A) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (multiKinkDP_mem_ball i false)) hloc
  have hA1 : A (multiKinkDP k i true) = (1 / 4 : ℝ) • Complex.I := by
    simpa [A, c, r] using scale_multiKinkDP i true
  have hA2 : A (multiKinkDP k i false) = -((1 / 4 : ℝ) • Complex.I) := by
    simpa [A, c, r] using scale_multiKinkDP i false
  have hA_diffeo : ∀ u, LocalDiffeoAt A u := fun u => by
    have htr : LocalDiffeoAt (fun x : ℂ => x - c) u :=
      (InverseGerms.translate (-c) u).localDiffeoAt.congrNear
        (Filter.Eventually.of_forall fun x => by simp [sub_eq_add_neg])
    exact htr.join (LocalDiffeoAt.lin (realScaleCLE r⁻¹ (inv_ne_zero hr.ne')) _)
  have hB_diffeo : ∀ q, LocalDiffeoAt B q := fun q => by
    let S : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
      (realScaleCLE r hr.ne').prodCongr (realScaleCLE r hr.ne')
    have htr : LocalDiffeoAt (fun p : complexTwoSpace => (c, (0 : ℂ)) + p) (S q) :=
      (InverseGerms.translate (c, (0 : ℂ)) (S q)).localDiffeoAt.congrNear
        (Filter.Eventually.of_forall fun p => by simp [add_comm])
    exact ((LocalDiffeoAt.lin S q).join htr).congrNear
      (Filter.Eventually.of_forall fun p => by apply Prod.ext <;> simp [B, S])
  have ht0 : TransverseAt (kinkCore (σ i)) (kinkCore (σ i))
      (A (multiKinkDP k i true)) (A (multiKinkDP k i false)) := by
    rw [hA1, hA2]; exact kinkCore_transverseAt (σ i)
  have ht1 : TransverseAt (kinkCore (σ i) ∘ A) (kinkCore (σ i) ∘ A)
      (multiKinkDP k i true) (multiKinkDP k i false) :=
    ((ht0.front (hA_diffeo _).smoothAt (hA_diffeo _).surjectiveDifferential).swap.front
      (hA_diffeo _).smoothAt (hA_diffeo _).surjectiveDifferential).swap
  have ht2 : TransverseAt (B ∘ kinkCore (σ i) ∘ A) (B ∘ kinkCore (σ i) ∘ A)
      (multiKinkDP k i true) (multiKinkDP k i false) :=
    ht1.join (hB_diffeo _).smoothAt (hB_diffeo _).surjectiveDifferential
  exact ht2.congrNear hev1 hev2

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
    (radialDirection_val_smoothAt hu).contDiffAt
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

lemma multiKinkFramed_detSign {k : ℕ} (σ : Fin k → Bool) (z : ℂ) :
    detSign (differential (multiKinkFramed σ) (z, 0)) = 1 := by
  have hcd := contDiff_multiKinkFramed σ
  let f : ℂ → complexTwoSpace →L[ℝ] complexTwoSpace :=
    fun u => differential (multiKinkFramed σ) (u, 0)
  have hf_cont : Continuous f := by
    have heq : f = fun u => fderiv ℝ (multiKinkFramed σ) (u, 0) :=
      funext fun u => differential_eq_fderiv _ _
    rw [heq]
    exact (hcd.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)
  have hf_inv : MapsTo f univ (isomorphismLocus complexTwoSpace complexTwoSpace) := fun u _ => by
    change (differential (multiKinkFramed σ) (u, 0)).IsInvertible
    rw [differential_eq_fderiv]
    exact ⟨(LinearEquiv.ofBijective _ (multiKinkFramed_fderiv_bijective σ u)).toContinuousLinearEquiv, rfl⟩
  have h1 : differential (multiKinkFramed σ) ((1 : ℂ), 0) = 1 := by
    have hop : IsOpen {p : complexTwoSpace | (7 / 8 : ℝ) < ‖p.1‖} :=
      isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
    have h1_mem : ((1 : ℂ), (0 : ℂ)) ∈ {p : complexTwoSpace | (7 / 8 : ℝ) < ‖p.1‖} := by
      show (7 / 8 : ℝ) < ‖(1 : ℂ)‖; norm_num
    have hev : multiKinkFramed σ =ᶠ[𝓝 ((1 : ℂ), (0 : ℂ))]
        rotateNormal (circlePow (2 * boolSignSum σ)) :=
      Filter.eventually_of_mem (hop.mem_nhds h1_mem) fun p hp =>
        multiKinkFramed_outer σ (le_of_lt hp)
    rw [differential_congrNear hev]
    have h1eq : ((1 : ℂ), (0 : ℂ)) = circleInPlane (1 : unitCircle) := rfl
    rw [h1eq, differential_rotateNormal (smoothAt_circlePow (2 * boolSignSum σ)) 1]
    simp [circlePow, normalRotation_one]
  exact (detSign_along isPreconnected_univ hf_cont.continuousOn hf_inv (mem_univ z) (mem_univ 1)).trans
    (by dsimp only [f]; rw [h1, detSign_one])

lemma multiKinkFramed_localDiffeoAt {k : ℕ} (σ : Fin k → Bool) (z : ℂ) :
    LocalDiffeoAt (multiKinkFramed σ) (z, 0) := by
  have hcd := contDiff_multiKinkFramed σ
  let A : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
    (LinearEquiv.ofBijective (fderiv ℝ (multiKinkFramed σ) (z, 0)).toLinearMap
      (multiKinkFramed_fderiv_bijective σ z)).toContinuousLinearEquiv
  exact LocalDiffeoAt.of_local_inverse
    ⟨OAI.GeometricTopology.SmoothEmbedding.SmoothNear.of hcd, A,
      (hcd.differentiable (by simp) (z, 0)).hasFDerivAt⟩

lemma multiKinkFramed_thickeningAt {k : ℕ} (σ : Fin k → Bool) (z : ℂ) :
    ThickeningAt (multiKinkFramed σ) (multiKinkCore σ) z :=
  ⟨multiKinkFramed_localDiffeoAt σ z, Filter.Eventually.of_forall (multiKinkFramed_zero σ)⟩

/-! ## Section 3 — Southern-capped sphere & `exists_multiKink_towerStage` -/

/-- Rescaling the second coordinate of `exists_flat_sphere_in_hyperplane` produces an embedded
`modelSphere → ℂ × ℂ` agreeing with `(z, 0)` near `closedUnitDisk` whose complementary disk stays
strictly outside `closedBall 0 (1/2) × closedBall 0 (1/2)`. -/
lemma exists_tall_flat_sphere :
    ∃ J : modelSphere → complexTwoSpace,
      EmbeddingOn J univ ∧
      J ∘ splitSphere.stereographic =ᶠ[𝓝ˢ closedUnitDisk] (fun z => (z, 0)) ∧
      ∀ x ∈ complementaryDisk, ‖(J x).1‖ ≤ 1 / 2 → 1 / 2 ≤ ‖(J x).2‖ := by
  obtain ⟨J₀, hJ₀_emb, hJ₀_eq, _⟩ := exists_flat_sphere_in_hyperplane
  -- `K := {x ∈ complementaryDisk | ‖(J₀ x).1‖ ≤ 1/2}` is compact and `‖(J₀ x).2‖ > 0` on `K`.
  let K : Set modelSphere := {x | x ∈ complementaryDisk ∧ ‖(J₀ x).1‖ ≤ 1 / 2}
  have hK_closed : IsClosed K :=
    isCompact_complementaryDisk.isClosed.inter
      (isClosed_le (continuous_norm.comp (continuous_fst.comp (continuousOn_univ.mp hJ₀_emb.cont))) continuous_const)
  have hK_compact : IsCompact K := hK_closed.isCompact
  have hpos_on_K : ∀ x ∈ K, 0 < ‖(J₀ x).2‖ := by
    intro x ⟨hx_comp, hx_le⟩
    by_contra h0
    have hzero : (J₀ x).2 = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg _))
    have hmem_D : (J₀ x).1 ∈ closedUnitDisk := by
      rw [mem_closedUnitDisk_iff]; linarith
    have hJ0_val : J₀ (splitSphere.stereographic (J₀ x).1) = ((J₀ x).1, 0) :=
      (hJ₀_eq.self_of_nhdsSet hmem_D)
    have hJ0_eq' : J₀ (splitSphere.stereographic (J₀ x).1) = J₀ x :=
      hJ0_val.trans (Prod.ext rfl hzero.symm)
    have hx_eq : splitSphere.stereographic (J₀ x).1 = x :=
      hJ₀_emb.injOn trivial trivial hJ0_eq'
    have hmem_open : x ∈ openHemisphere := by
      rw [← hx_eq]
      exact mem_image_of_mem _ (mem_ball_zero_iff.mpr (by linarith))
    exact hx_comp hmem_open
  obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, δ ≤ ‖(J₀ x).2‖ := by
    by_cases hne : K.Nonempty
    · have hcont : ContinuousOn (fun x => ‖(J₀ x).2‖) K :=
        (continuous_norm.comp (continuous_snd.comp (continuousOn_univ.mp hJ₀_emb.cont))).continuousOn
      obtain ⟨x₀, hx₀, hmin⟩ := hK_compact.exists_isMinOn hne hcont
      exact ⟨‖(J₀ x₀).2‖, hpos_on_K x₀ hx₀, fun x hx => hmin hx⟩
    · exact ⟨1, one_pos, fun x hx => (hne ⟨x, hx⟩).elim⟩
  let M : ℝ := max 1 (1 / (2 * δ))
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  let S : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
    (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr (realScaleCLE M hM_pos.ne')
  refine ⟨S ∘ J₀,
    hJ₀_emb.join ⟨fun _ _ => (LocalDiffeoAt.lin S _).toImmersionAt, S.injective.injOn⟩ (mapsTo_univ _ _),
    ?_, ?_⟩
  · filter_upwards [hJ₀_eq] with z hz
    change S ((J₀ ∘ splitSphere.stereographic) z) = (z, 0)
    rw [hz]
    apply Prod.ext <;> simp [S]
  · intro x hx hfst
    have hxK : x ∈ K := ⟨hx, hfst⟩
    have hle := hδ_le x hxK
    change 1 / 2 ≤ ‖M • (J₀ x).2‖
    rw [norm_smul, Real.norm_of_nonneg hM_pos.le]
    have hM_ge : 1 / (2 * δ) ≤ M := le_max_right _ _
    calc (1 / 2 : ℝ) = (1 / (2 * δ)) * δ := by field_simp [hδ_pos.ne']
      _ ≤ M * ‖(J₀ x).2‖ := mul_le_mul hM_ge hle hδ_pos.le hM_pos.le

/-- **Main OAI multi-kink stage realization**: for any `k` signs `σ : Fin k → Bool` and any open
set `U ⊆ ℂ × ℂ` containing `multiKinkCore σ '' ball 0 1`, there is a `TowerStage .partiallyCapped`
in `ℂ × ℂ` with `SameBoundaryGerm stage.surface.attachingBoundary.chart id`,
`stage.interiorSupport ⊆ U`, and EXACTLY `k` handle sites (`stage.surface.sites.sites.ncard = k`). -/
theorem exists_multiKink_towerStage {k : ℕ} (σ : Fin k → Bool)
    {U : Set complexTwoSpace} (hU_open : IsOpen U)
    (hU_sub : MapsTo (multiKinkCore σ) (ball 0 1) U) :
    ∃ stage : TowerStage .partiallyCapped,
      SameBoundaryGerm stage.surface.attachingBoundary.chart id ∧
      stage.interiorSupport ⊆ U ∧
      stage.surface.sites.sites.ncard = k := by
  classical
  obtain ⟨J, hJ_emb, hJ_eq, hJ_tall⟩ := exists_tall_flat_sphere
  let F : modelSphere → complexTwoSpace := fun x =>
    if x ∈ openHemisphere then multiKinkCore σ (splitSphere.projection x) else J x
  -- `F` agrees with `J` on the open set `E := (splitSphere.stereographic '' closedBall 0 (1/2))ᶜ`:
  let E : Set modelSphere := (splitSphere.stereographic '' closedBall (0 : ℂ) (1 / 2))ᶜ
  have hE_open : IsOpen E :=
    ((isCompact_closedBall (0 : ℂ) (1 / 2)).image_of_continuousOn
      (splitSphere.diffeoOn_stereographic.cont.mono (subset_univ _))).isClosed.isOpen_compl
  have hcomp_sub_E : complementaryDisk ⊆ E := by
    intro x hx hmem
    obtain ⟨z, hz, rfl⟩ := hmem
    exact hx (mem_image_of_mem _ (mem_ball_zero_iff.mpr (by
      have := mem_closedBall_zero_iff.mp hz; linarith)))
  have hF_eq_J_on_E : EqOn F J E := by
    intro x hx
    dsimp only [F]
    split_ifs with hoh
    · obtain ⟨z, hz, rfl⟩ := hoh
      rw [splitSphere.projection_stereographic]
      have hz_ge : 1 / 2 ≤ ‖z‖ := by
        by_contra hlt; push Not at hlt
        exact hx (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hlt.le))
      rw [multiKinkCore_eq_plane_of_half σ hz_ge]
      exact (hJ_eq.self_of_nhdsSet (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz).le)).symm
    · rfl
  have hF_stereo : ∀ z ∈ ball (0 : ℂ) 1, F (splitSphere.stereographic z) = multiKinkCore σ z := by
    intro z hz
    dsimp only [F]
    rw [ite_eq_left (show splitSphere.stereographic z ∈ openHemisphere from mem_image_of_mem _ hz),
      splitSphere.projection_stereographic]
  -- Verify `ImmersionWithDoublePoints F`:
  have hImm : ImmersionWithDoublePoints F := by
    refine ⟨?_, ?_⟩
    · intro x
      by_cases hoh : x ∈ openHemisphere
      · obtain ⟨z, hz, rfl⟩ := hoh
        have hev : F =ᶠ[𝓝 (splitSphere.stereographic z)] (multiKinkCore σ ∘ splitSphere.projection) :=
          Filter.eventually_of_mem (isOpen_hemisphere.mem_nhds (mem_image_of_mem _ hz)) fun y hy => by
            dsimp only [F]; rw [ite_eq_left hy]; rfl
        have hproj : LocalDiffeoAt splitSphere.projection (splitSphere.stereographic z) :=
          (splitSphere.inverseGerms_stereographic z).flip.localDiffeoAt
        have hcore : ImmersionAt (multiKinkCore σ) (splitSphere.projection (splitSphere.stereographic z)) := by
          rw [splitSphere.projection_stereographic]
          exact (multiKinkFramed_thickeningAt σ z).immersionAt
        exact (hproj.toImmersionAt.join hcore).congrNear hev
      · have hxE : x ∈ E := hcomp_sub_E hoh
        have hev : F =ᶠ[𝓝 x] J := Filter.eventually_of_mem (hE_open.mem_nhds hxE) hF_eq_J_on_E
        exact (hJ_emb.immersionAt x trivial).congrNear hev
    · intro x y hne hxy
      -- Helper: if `x ∈ complementaryDisk` and `y ∈ openHemisphere`, `F x ≠ F y`:
      have hno_cross : ∀ u ∈ complementaryDisk, ∀ v ∈ openHemisphere, F u ≠ F v := by
        intro u hu v hv heq_uv
        obtain ⟨z, hz, rfl⟩ := hv
        have hFu : F u = J u := by dsimp only [F]; rw [ite_eq_right hu]
        have hFv : F (splitSphere.stereographic z) = multiKinkCore σ z := hF_stereo z hz
        rw [hFu, hFv] at heq_uv
        by_cases hdisk : ∃ i : Fin k, z ∈ closedBall (multiKinkCenter k i) (multiKinkRadius k)
        · obtain ⟨i, hi⟩ := hdisk
          obtain ⟨hfst, hsnd⟩ := multiKinkCore_maps_disk σ hi
          have h1 : ‖(J u).1‖ ≤ 1 / 2 := by
            rw [heq_uv]
            have hhalf := multiKink_disk_subset_half i hfst
            exact (mem_ball_zero_iff.mp hhalf).le
          have h2 := hJ_tall u hu h1
          rw [heq_uv] at h2
          linarith [multiKinkRadius_le_eighth k]
        · push Not at hdisk
          have hpl : multiKinkCore σ z = (z, 0) := by
            unfold multiKinkCore; rw [dite_eq_right (by push Not; exact hdisk)]
          rw [hpl] at heq_uv
          have hJz : J (splitSphere.stereographic z) = (z, 0) :=
            hJ_eq.self_of_nhdsSet (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz).le)
          have hu_eq := hJ_emb.injOn trivial trivial (heq_uv.trans hJz.symm)
          exact hu (hu_eq ▸ mem_image_of_mem _ hz)
      have hx_oh : x ∈ openHemisphere := by
        by_contra hx_comp
        by_cases hy_oh : y ∈ openHemisphere
        · exact hno_cross x hx_comp y hy_oh hxy
        · have hFx : F x = J x := by dsimp only [F]; rw [ite_eq_right hx_comp]
          have hFy : F y = J y := by dsimp only [F]; rw [ite_eq_right hy_oh]
          rw [hFx, hFy] at hxy
          exact hne (hJ_emb.injOn trivial trivial hxy)
      have hy_oh : y ∈ openHemisphere := by
        by_contra hy_comp
        exact hno_cross y hy_comp x hx_oh hxy.symm
      obtain ⟨z₁, hz₁, rfl⟩ := hx_oh
      obtain ⟨z₂, hz₂, rfl⟩ := hy_oh
      have hz_ne : z₁ ≠ z₂ := fun h => hne (by rw [h])
      have hcore_eq : multiKinkCore σ z₁ = multiKinkCore σ z₂ := by
        rwa [hF_stereo z₁ hz₁, hF_stereo z₂ hz₂] at hxy
      rw [multiKinkCore_eq_iff σ hz_ne] at hcore_eq
      obtain ⟨i, hpair⟩ := hcore_eq
      refine ⟨mem_image_of_mem _ hz₁, ?_, ?_⟩
      · -- Transversality:
        have hev1 : F =ᶠ[𝓝 (splitSphere.stereographic z₁)] (multiKinkCore σ ∘ splitSphere.projection) :=
          Filter.eventually_of_mem (isOpen_hemisphere.mem_nhds (mem_image_of_mem _ hz₁)) fun w hw => by
            dsimp only [F]; rw [ite_eq_left hw]; rfl
        have hev2 : F =ᶠ[𝓝 (splitSphere.stereographic z₂)] (multiKinkCore σ ∘ splitSphere.projection) :=
          Filter.eventually_of_mem (isOpen_hemisphere.mem_nhds (mem_image_of_mem _ hz₂)) fun w hw => by
            dsimp only [F]; rw [ite_eq_left hw]; rfl
        have htr_core : TransverseAt (multiKinkCore σ) (multiKinkCore σ)
            (splitSphere.projection (splitSphere.stereographic z₁))
            (splitSphere.projection (splitSphere.stereographic z₂)) := by
          rw [splitSphere.projection_stereographic, splitSphere.projection_stereographic]
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact multiKinkCore_transverseAt σ i
          · exact (multiKinkCore_transverseAt σ i).swap
        have hproj1 := (splitSphere.inverseGerms_stereographic z₁).flip.localDiffeoAt
        have hproj2 := (splitSphere.inverseGerms_stereographic z₂).flip.localDiffeoAt
        have htr_comp := ((htr_core.front hproj1.smoothAt hproj1.surjectiveDifferential).swap.front
          hproj2.smoothAt hproj2.surjectiveDifferential).swap
        exact htr_comp.congrNear hev1 hev2
      · -- No triple points:
        intro w hwx
        by_cases hw_oh : w ∈ openHemisphere
        · obtain ⟨z₃, hz₃, rfl⟩ := hw_oh
          by_cases h13 : z₃ = z₁
          · left; rw [h13]
          · right
            have heq31 : multiKinkCore σ z₃ = multiKinkCore σ z₁ := by
              rwa [hF_stereo z₃ hz₃, hF_stereo z₁ hz₁] at hwx
            rw [multiKinkCore_eq_iff σ h13] at heq31
            obtain ⟨j, hpair3⟩ := heq31
            have hj_eq : j = i := by
              have hmem_j : z₁ ∈ closedBall (multiKinkCenter k j) (multiKinkRadius k) := by
                rcases hpair3 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
                  exact ball_subset_closedBall (multiKinkDP_mem_ball j _)
              have hmem_i : z₁ ∈ closedBall (multiKinkCenter k i) (multiKinkRadius k) := by
                rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                  exact ball_subset_closedBall (multiKinkDP_mem_ball i _)
              by_contra hji
              exact disjoint_left.mp (multiKink_disks_disjoint_single hji) hmem_j hmem_i
            subst hj_eq
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hpair3 with ⟨rfl, h⟩ | ⟨rfl, h⟩
            · exact (multiKinkDP_ne j h).elim
            · rfl
            · rfl
            · exact (multiKinkDP_ne j h.symm).elim
        · exact (hno_cross w hw_oh _ (mem_image_of_mem _ hz₁) hwx).elim
  -- Exact double point set and its cardinality `k`:
  have hDP_eq : doublePoints F = range (fun i : Fin k => multiKinkCore σ (multiKinkDP k i true)) := by
    ext q
    constructor
    · rintro ⟨x, y, hne, rfl, hxy⟩
      have hx := (hImm.transversePairs x y hne hxy.symm).1
      have hy := (hImm.transversePairs y x hne.symm hxy).1
      obtain ⟨z₁, hz₁, rfl⟩ := hx
      obtain ⟨z₂, hz₂, rfl⟩ := hy
      have hz_ne : z₁ ≠ z₂ := fun h => hne (by rw [h])
      have heq : multiKinkCore σ z₁ = multiKinkCore σ z₂ := by
        rw [← hF_stereo z₁ hz₁, ← hF_stereo z₂ hz₂]; exact hxy.symm
      rw [multiKinkCore_eq_iff σ hz_ne] at heq
      obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := heq
      · exact ⟨i, (hF_stereo _ hz₁).symm⟩
      · refine ⟨i, ?_⟩
        have hpair_eq := (multiKinkCore_eq_iff σ (multiKinkDP_ne i)).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
        dsimp only; rw [hF_stereo _ hz₁, hpair_eq]
    · rintro ⟨i, rfl⟩
      have hpair_eq := (multiKinkCore_eq_iff σ (multiKinkDP_ne i)).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
      exact ⟨splitSphere.stereographic (multiKinkDP k i true),
        splitSphere.stereographic (multiKinkDP k i false),
        fun h => multiKinkDP_ne i (splitSphere.stereographic_inj h),
        hF_stereo _ (multiKinkDP_mem_unitBall i true),
        (hF_stereo _ (multiKinkDP_mem_unitBall i false)).trans hpair_eq.symm⟩
  have hDP_ncard : (doublePoints F).ncard = k := by
    rw [hDP_eq, Set.ncard_range_of_injective (multiKinkCore_DP_injective σ), Nat.card_fin]
  -- Thickening `j` on `complementaryDisk` via `stereographic_frame`:
  have hJ_thick : ∀ z ∈ closedUnitDisk, ThickeningAt id (J ∘ splitSphere.stereographic) z := fun z hz =>
    ⟨LocalDiffeoAt.id (z, 0),
     (hJ_eq.filter_mono (nhds_le_nhdsSet hz)).symm⟩
  obtain ⟨j, hj_thick_J, hj_germ⟩ := stereographic_frame hJ_emb hJ_thick
  have hj_thick_F : ∀ x ∈ complementaryDisk, ThickeningAt j F x := fun x hx => by
    have hev : F =ᶠ[𝓝 x] J := Filter.eventually_of_mem (hE_open.mem_nhds (hcomp_sub_E hx)) hF_eq_J_on_E
    exact (hj_thick_J x).first hev.symm
  have hnull_id : HasNullFrameLoop (id : ambientSelfMap) :=
    (show FramedDisk id univ from ⟨fun z _ => LocalDiffeoAt.id z, fun _ _ => trivial⟩).nullFrameLoop
  have hj_null : HasNullFrameLoop (j ∘ Prod.map splitSphere.stereographic id) :=
    hnull_id.congrNear hj_germ.symm
  -- MapsTo `openHemisphere` into `U`:
  have hF_maps : MapsTo F openHemisphere U := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hF_stereo z hz]
    exact hU_sub hz
  -- Run the OAI resolution pipeline while retaining `w.bijOn` for exact site count `k`:
  obtain ⟨l⟩ := show Nonempty SlitCompactification by infer_instance
  obtain ⟨C, κ, e_iso, w⟩ := hImm.exists_matchedSites l
  obtain ⟨χ, t⟩ := w.exists_slitEmbedding hImm (U := U) (by
    rintro _ ⟨x, y, hne, rfl, hxy⟩
    exact hU_open.mem_nhds (hF_maps (hImm.transversePairs _ _ hne hxy.symm).1))
  obtain ⟨g, d, u⟩ := t.exists_embeddedResolution
  have hcaps : EmbeddedCaps F U (C := C) g d := u.embeddedCaps_of_resolution w.isotopy hF_maps
  obtain ⟨v, hl, hq, ho⟩ := hcaps.prescribe_all_rims hj_thick_F
  obtain ⟨y, hs⟩ := C.exists_framedParametrization
    (thickeningAt_diffeoOn (K := C.surface) (fun x _ => hl x) ((hcaps.surfaceEmbedding.mono (subset_univ _)).injOn))
    {i | IsFreeFactor .partiallyCapped i.2}
  choose yarn sky one ca art using hcaps.exists_framed_outlets (m := .partiallyCapped) hs ho
  let surf : FramedSurface :=
    ⟨C, y, hs.chart, hj_null.congrNear (hq.trans hs.boundary), yarn, fun p _ => sky p,
     fun p hi r => (art p r hi).1⟩
  have hbase : ∀ x, x ∈ surf.sites.surface → surf.parametrization x = g x := fun x hx =>
    (hs.agreesOn (show (x, 0) ∈ C.zeroSection from ⟨hx, rfl⟩)).symm.trans (hl x).apply_zero
  have hpp : ∀ {p} (hi : p ∈ C.sites),
      (ca p .first).sites.sites = ∅ ∧
      SameBoundaryGerm (ca p .first).attachingBoundary.chart (surf.outgoingBoundary (⟨p, hi⟩, .first)).chart ∧
      (ca p .first).image = d p '' closedUnitDisk := fun {p} hi =>
    (art p .first hi).2 inessential_attachingRegion
  have hkk : ∀ {p} (hi : p ∈ C.sites), (ca p .first).interiorImage ⊆ d p '' closedUnitDisk :=
    fun hi _ hm => (hpp hi).2.2 ▸ hm.1
  let st : TowerStage .partiallyCapped :=
    { surface := surf
      freeFactorUntwisted := fun i => one _ _
      cap := fun p => ca p .first
      capsHaveNoSites := fun _ _ hi => (hpp hi).1
      boundaryMatches := fun _ p => (hpp p.2).2.1
      disjointCaps := fun _ _ hi _ hj hw => (hcaps.disjointCaps hi hj hw).mono (hkk hi) (hkk hj)
      disjointFromSurface := fun _ p hi => by
        refine disjoint_left.mpr ?_
        rintro q ⟨x, hx, rfl⟩ hmem
        obtain ⟨z₁, hz₁, hc⟩ := hkk hi hmem
        obtain ⟨u₀, rfl, rfl⟩ := hcaps.intersections _ hi _ _ hz₁ ((hbase x hx).symm.trans hc.symm)
        apply hmem.2
        rw [SameBoundaryGerm.framedCircle_image_eq (hpp hi).2.1, FramedCircle.image_eq_range_circle,
          surf.circle_outgoingBoundary]
        exact mem_range_self u₀ }
  refine ⟨st, ((hq.trans hs.boundary).symm).trans hj_germ, ?_, ?_⟩
  · rintro q (H | ⟨_, p, hi, hmem⟩)
    · change q ∈ surf.interiorImage at H
      rw [surf.interiorImage_eq_image] at H
      obtain ⟨x, hx, rfl⟩ := H
      rw [hbase x hx.1]
      exact hcaps.interiorSubset hx
    · exact image_subset_iff.mpr (hcaps.caps_mapTo _ hi) (hkk hi hmem)
  · -- `st.surface.sites.sites = C.sites`, and `w.bijOn : BijOn κ C.sites (doublePoints F)`!
    change C.sites.ncard = k
    rw [← hDP_ncard, Set.ncard_def, Set.ncard_def]
    exact Nat.card_congr (w.bijOn.equiv κ)

/-- Non-vacuity witness: a balanced 2-kink (`k_+ = 1, k_- = 1`) `TowerStage .partiallyCapped` in
`ball 0 1 × ball 0 (1/2) ⊆ ℂ × ℂ` with exact untwisted boundary germ `id` and `2` handle sites. -/
theorem exists_multiKink_towerStage_balanced_nonvacuous :
    let σ : Fin 2 → Bool := ![true, false]
    boolSignSum σ = 0 ∧
    ∃ stage : TowerStage .partiallyCapped,
      SameBoundaryGerm stage.surface.attachingBoundary.chart id ∧
      stage.interiorSupport ⊆ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) (1 / 2) ∧
      stage.surface.sites.sites.ncard = 2 := by
  intro σ
  constructor
  · simp [boolSignSum, σ, Fin.sum_univ_two]
  · refine exists_multiKink_towerStage σ (isOpen_ball.prod isOpen_ball) ?_
    intro z hz
    by_cases hex : ∃ i : Fin 2, z ∈ closedBall (multiKinkCenter 2 i) (multiKinkRadius 2)
    · obtain ⟨i, hi⟩ := hex
      obtain ⟨hfst, hsnd⟩ := multiKinkCore_maps_disk σ hi
      exact ⟨ball_subset_ball (by norm_num) (multiKink_disk_subset_half i hfst),
        mem_ball_zero_iff.mpr (lt_of_lt_of_le hsnd (by linarith [multiKinkRadius_le_eighth 2]))⟩
    · push Not at hex
      have hpl : multiKinkCore σ z = (z, 0) := by
        unfold multiKinkCore; rw [dite_eq_right (by push Not; exact hex)]
      rw [hpl]
      exact ⟨hz, mem_ball_zero_iff.mpr (by norm_num)⟩

end OAIBridge

#print axioms OAIBridge.FramedCircle.hasNullFrameLoop_twistEven
#print axioms OAIBridge.multiKinkFramed_localDiffeoAt
#print axioms OAIBridge.multiKinkFramed_detSign
#print axioms OAIBridge.multiKinkFramed_outer
#print axioms OAIBridge.exists_multiKink_towerStage
#print axioms OAIBridge.exists_multiKink_towerStage_balanced_nonvacuous
