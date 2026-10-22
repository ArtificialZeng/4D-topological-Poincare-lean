import JunctionDisk

/-!
# CL-ACTUAL-SEAM-JUNCTION-ATLAS: the junction chart in the ORIGINAL quotient

For a depth-2 vertex `w` and a junction `j`, the source is `jSW = jSrc (seamDelta T w) (jEta T w j) j`. Here
`jEta ≤ 1/32` comes from the analytic box `JBox2`. The chart `jChart` is:
- on `Im x ≥ 0`: the ORIGINAL child outside point at the unchanged `childCoord`;
- on `Im x ≤ 0`: the ORIGINAL parent block point `cdisk (k, j)` at the port disk point `jDisk (jPolarC x)`.

**Seam.** At `Im x = 0` the child value is the ORIGINAL `correctedMark` (`cm_jPoint`). The parent value is the
ORIGINAL `explicitAttachMap` (`eam_jPoint`):
- outside side (`s_j X ≤ 0`): through `outsideArcFormula_holds` at the lifted parameter `x + 1` (`0 ≡ 1`, using the
  circle period) or `x` (`1/2`), with `parent_base_free` placing the point outside the port disks;
- local side: through `localArcFormula` and `patchCoord_jLocal`.
The two values are identified by the ORIGINAL quotient relation `Edge.seam` (`jSeam_agree`).

**Proved here.** Continuity (two closed pieces), the exact parent `diskChart`/child `outsideChart`/seam
`correctedMark` values, injectivity (child inverse in the phase window around `2πτ_j`; parent via `cdisk`, `jDisk` and
closed injectivity of `jPolarC`), the range in `threeStagePrefix \ lowSpine`, coverage of every junction seam point,
and both half-coordinate inverses. The parent inverse composes the inverse-function-theorem inverse of `jPolar` with
the explicit `jDiskInv`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology Filter
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian (threeStagePrefix lowSpine ThreeStageLowSpineComplement)
open BoundaryPeriodicLocal (gap epsilon phaseConstant leftParameter rightParameter)

theorem JBox_mono {negative j : Bool} {δ η η' : ℝ} (h : η' ≤ η) (hb : JBox negative j δ η) : JBox negative j δ η' :=
  fun ξ hξ => hb ξ (jSrc_mono h hξ)

theorem JBox2_mono {negative j : Bool} {δ η η' : ℝ} (h : η' ≤ η) (hb : JBox2 negative j δ η) : JBox2 negative j δ η' :=
  ⟨JBox_mono h hb.1, fun q hq => hb.2 q (jSrc_mono h hq)⟩

/-! ### The windowed child inverse -/

/-- The child inverse with the phase read in the window around `c`. -/
def childInvJ (nC : ℕ) (m : ℤ) (δ c : ℝ) (y : ℂ × ℂ) : ℂ × ℂ :=
  (((argAt c y.1 / (2 * Real.pi) : ℝ) : ℂ) + ((outerRadius nC - ‖y.1‖ : ℝ) : ℂ) * Complex.I,
    (δ / normalRadius) • (eArg (argAt c y.1 / (2 * Real.pi)) ^ (-m) * y.2))

theorem eArg_argAt (c : ℝ) (z : ℂ) : eArg (argAt c z / (2 * Real.pi)) = (Circle.exp (argAt c z) : ℂ) := by
  unfold eArg
  have hπ := Real.pi_pos
  congr 2
  field_simp

theorem childCoord_childInvJ (nC : ℕ) (m : ℤ) {δ : ℝ} (hδ : 0 < δ) (c : ℝ) (y : ℂ × ℂ) :
    childCoord nC m δ (childInvJ nC m δ c y) = y := by
  have hnR : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  unfold childCoord childInvJ
  refine Prod.ext ?_ ?_
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_add, Complex.add_re, Complex.mul_re, sub_zero, add_zero]
    rw [eArg_argAt, show outerRadius nC - (outerRadius nC - ‖y.1‖) = ‖y.1‖ by ring]
    exact norm_smul_argAt c y.1
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, add_zero, zero_mul]
    rw [smul_smul, div_mul_div_cancel₀ hδ.ne', div_self hnR.ne', one_smul, ← mul_assoc, ← zpow_add₀ (eArg_ne_zero _),
      add_neg_cancel, zpow_zero, one_mul]

theorem childInvJ_childCoord (nC : ℕ) (m : ℤ) {δ : ℝ} (hδ : 0 < δ) {c : ℝ} {q : ℂ × ℂ}
    (hre : |2 * Real.pi * q.1.re - c| < Real.pi) (hR : q.1.im < outerRadius nC) :
    childInvJ nC m δ c (childCoord nC m δ q) = q := by
  have hnR : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  have hpos : 0 < outerRadius nC - q.1.im := by linarith
  have hπ := Real.pi_pos
  have hb : (childCoord nC m δ q).1 = (outerRadius nC - q.1.im) • (Circle.exp (2 * Real.pi * q.1.re) : ℂ) := rfl
  have harg : argAt c (childCoord nC m δ q).1 = 2 * Real.pi * q.1.re := by rw [hb]; exact argAt_polar hpos hre
  have hτ : argAt c (childCoord nC m δ q).1 / (2 * Real.pi) = q.1.re := by rw [harg]; field_simp
  have hn : ‖(childCoord nC m δ q).1‖ = outerRadius nC - q.1.im := by
    rw [hb, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hpos.le]
  unfold childInvJ
  rw [hτ, hn]
  refine Prod.ext ?_ ?_
  · apply Complex.ext <;> simp
  · change (δ / normalRadius) • (eArg q.1.re ^ (-m) * (eArg q.1.re ^ m * ((normalRadius / δ) • q.2))) = q.2
    rw [← mul_assoc, ← zpow_add₀ (eArg_ne_zero _), neg_add_cancel, zpow_zero, one_mul, smul_smul,
      div_mul_div_cancel₀ hnR.ne', div_self hδ.ne', one_smul]

/-- The phase-window domain of the windowed child inverse. -/
def childDomJ (c : ℝ) : Set (ℂ × ℂ) := {y | y.1 * (Circle.exp (-c) : ℂ) ∈ Complex.slitPlane}

theorem isOpen_childDomJ (c : ℝ) : IsOpen (childDomJ c) :=
  Complex.isOpen_slitPlane.preimage (continuous_fst.mul continuous_const)

theorem contDiffOn_childInvJ (nC : ℕ) (m : ℤ) (δ c : ℝ) : ContDiffOn ℝ ∞ (childInvJ nC m δ c) (childDomJ c) := by
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  have hb0 : y.1 ≠ 0 := fun h => Complex.slitPlane_ne_zero hy (by rw [h, zero_mul])
  have harg : ContDiffAt ℝ ∞ (fun y : ℂ × ℂ => argAt c y.1) y :=
    ContDiffAt.comp (g := argAt c) (f := fun y : ℂ × ℂ => y.1) y (cda_argAt c hy) contDiffAt_fst
  have hθ : ContDiffAt ℝ ∞ (fun y : ℂ × ℂ => argAt c y.1 / (2 * Real.pi)) y := harg.div_const _
  have hnorm : ContDiffAt ℝ ∞ (fun y : ℂ × ℂ => ‖y.1‖) y := (contDiffAt_norm ℝ hb0).comp y contDiffAt_fst
  unfold childInvJ
  refine ((Complex.ofRealCLM.contDiff.contDiffAt.comp y hθ).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp y (contDiffAt_const.sub hnorm)).mul contDiffAt_const)).prodMk ?_
  exact (((contDiff_eArg_zpow (-m)).contDiffAt.comp y hθ).mul contDiffAt_snd).const_smul (δ / normalRadius)

theorem childCoord_mem_domJ (nC : ℕ) (m : ℤ) (δ : ℝ) {c : ℝ} {q : ℂ × ℂ}
    (hre : |2 * Real.pi * q.1.re - c| < Real.pi / 2) (hR : q.1.im < outerRadius nC) :
    childCoord nC m δ q ∈ childDomJ c := by
  have hpos : 0 < outerRadius nC - q.1.im := by linarith
  change ((outerRadius nC - q.1.im) • (Circle.exp (2 * Real.pi * q.1.re) : ℂ)) * (Circle.exp (-c) : ℂ) ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff]
  left
  rw [Complex.real_smul, mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, Complex.re_ofReal_mul, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re]
  exact mul_pos hpos (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hre).1], by linarith [(abs_lt.mp hre).2]⟩)

section chart

variable (T : LevelTree) (w : Vertex T 2) (j : Bool)

/-- The sign of the parent kink carrying the seam of `w`. -/
abbrev jNeg : Bool := T.sign 1 (T.children 1 w).1 (T.children 1 w).2

/-- The port label of the junction. -/
abbrev jLab : Label (T.kinkCount 1 (T.children 1 w).1) := ((T.children 1 w).2, j)

/-- The junction box size: from the analytic box, capped by `1/32`. -/
def jEta : ℝ := min (exists_box2 (jNeg T w) j (seamDelta_lt T w)).choose (1 / 32)

theorem jEta_pos : 0 < jEta T w j :=
  lt_min (exists_box2 (jNeg T w) j (seamDelta_lt T w)).choose_spec.1 (by norm_num)

theorem jEta_le : jEta T w j ≤ 1 / 32 := min_le_right _ _

theorem jBox : JBox2 (jNeg T w) j (seamDelta T w) (jEta T w j) :=
  JBox2_mono (min_le_left _ _) (exists_box2 (jNeg T w) j (seamDelta_lt T w)).choose_spec.2

/-- The junction source. -/
abbrev jSW := jSrc (seamDelta T w) (jEta T w j) j

theorem jSW_facts {q : ℂ × ℂ} (hq : q ∈ jSW T w j) :
    |q.1.re - jTau j| < 1 / 32 ∧ |q.1.im| < 1 / 32 ∧ ‖q.2‖ < seamDelta T w ∧ |q.2.re| < 1 / 16 := by
  have h := jEta_le T w j
  exact ⟨hq.1.trans_le h, hq.2.1.trans_le h, hq.2.2,
    (Complex.abs_re_le_norm _).trans_lt (hq.2.2.trans (seamDelta_lt T w))⟩

/-- The closed parent point in the closed port disk region. -/
theorem jPP_mem {q : ℂ × ℂ} (hq : q ∈ jSW T w j) (him : q.1.im ≤ 0) :
    jDisk (jNeg T w) (center (jLab T w j)) (jPolarC (jNeg T w) j q) ∈ cReg (jLab T w j) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := jPolarC_OK (jNeg T w) j (jBox T w j) hq
  have hr : 0 < (jPolarC (jNeg T w) j q).1.re := lt_trans (by norm_num [normalRadius]) h1
  have hdist : dist (jDisk (jNeg T w) (center (jLab T w j)) (jPolarC (jNeg T w) j q)).1 (center (jLab T w j)) =
      (jPolarC (jNeg T w) j q).1.re := by
    unfold jDisk
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_expI, mul_one, Real.norm_of_nonneg hr.le]
  have hw : ‖(jDisk (jNeg T w) (center (jLab T w j)) (jPolarC (jNeg T w) j q)).2‖ = (jPolarC (jNeg T w) j q).1.im := by
    unfold jDisk
    rw [norm_smul, norm_expI, mul_one, Real.norm_of_nonneg h3.le]
  refine ⟨by rw [hdist]; exact h1, by rw [hdist]; exact h2, ?_⟩
  rw [hw]
  rcases him.lt_or_eq with h | h
  · exact (jPolarC_rho_lt (jNeg T w) j (jBox T w j) hq h).le
  · exact (jPolarC_rho_zero (jNeg T w) j (jBox T w j) hq h).le

/-- The child half as an ORIGINAL outside point of block `w`. -/
def jChildOut {q : ℂ × ℂ} (hq : q ∈ jSW T w j) (h : 0 ≤ q.1.im) : FiniteKinkPorts.Outside (T.kinkCount 2 w) :=
  (⟨(childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q).1,
      (child_base_mem (T.kinkCount 2 w) h (by linarith [(abs_lt.mp (jSW_facts T w j hq).2.1).2])).1⟩,
    ⟨(childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q).2, by
      rw [mem_closedBall_zero_iff]
      change ‖eArg q.1.re ^ _ * ((normalRadius / seamDelta T w) • q.2)‖ ≤ normalRadius
      rw [norm_mul, norm_zpow, norm_eArg, one_zpow, one_mul, norm_smul,
        Real.norm_of_nonneg (div_pos (by norm_num [normalRadius]) (seamDelta_pos T w)).le]
      calc normalRadius / seamDelta T w * ‖q.2‖ ≤ normalRadius / seamDelta T w * seamDelta T w :=
            mul_le_mul_of_nonneg_left (jSW_facts T w j hq).2.2.1.le (div_pos (by norm_num [normalRadius]) (seamDelta_pos T w)).le
        _ = normalRadius := div_mul_cancel₀ _ (seamDelta_pos T w).ne'⟩)

/-- **The junction chart.** -/
def jChart (q : jSW T w j) : BlockUnion T :=
  if h : 0 ≤ (q : ℂ × ℂ).1.im then
    blockIn T 2 w (FiniteKinkPlumbing.outsideInclusion (T.sign 2 w) (jChildOut T w j q.2 h))
  else
    blockIn T 1 (T.children 1 w).1 (cdisk (T.sign 1 (T.children 1 w).1) (jLab T w j)
      ⟨_, jPP_mem T w j q.2 (not_le.mp h).le⟩)

/-- The corrected-mark parameter of a junction seam point. -/
def jPoint (q : ℂ × ℂ) (hq : q ∈ jSW T w j) : FiniteKinkPorts.OuterTorus (T.kinkCount 2 w) :=
  ((FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm ((q.1.re : ℝ) : loopCircle),
    ⟨(normalRadius / seamDelta T w) • q.2, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_pos (by norm_num [normalRadius]) (seamDelta_pos T w)).le]
      calc normalRadius / seamDelta T w * ‖q.2‖ ≤ normalRadius / seamDelta T w * seamDelta T w :=
            mul_le_mul_of_nonneg_left hq.2.2.le (div_pos (by norm_num [normalRadius]) (seamDelta_pos T w)).le
        _ = normalRadius := div_mul_cancel₀ _ (seamDelta_pos T w).ne'⟩)

theorem cm_jPoint {q : ℂ × ℂ} (hq : q ∈ jSW T w j) (him : q.1.im = 0) :
    cmW T w (jPoint T w j q hq) = FiniteKinkPlumbing.outsideInclusion (T.sign 2 w) (jChildOut T w j hq him.ge) := by
  change FiniteKinkPlumbing.outsideInclusion (T.sign 2 w)
    (FiniteKinkPorts.outerMark (FiniteCorrectedOuterMark.markingTwist (T.sign 2 w) (jPoint T w j q hq))) = _
  congr 1
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change ((FiniteCorrectedOuterMark.markingTwist (T.sign 2 w) (jPoint T w j q hq)).1 : Plane) =
      (outerRadius (T.kinkCount 2 w) - q.1.im) • eArg q.1.re
    rw [FiniteCorrectedOuterMark.markingTwist_base, him, sub_zero]
    change ((FiniteOuterCoordinates.circleCoordinate _).symm ((q.1.re : ℝ) : loopCircle) : Plane) = _
    rw [FiniteOuterCoordinates.circleCoordinate_symm_coe, phase_eq_eArg]
  · change ((FiniteCorrectedOuterMark.markingTwist (T.sign 2 w) (jPoint T w j q hq)).2 : Plane) =
      eArg q.1.re ^ FiniteCorrectedOuterMark.correction (T.sign 2 w) * ((normalRadius / seamDelta T w) • q.2)
    rw [FiniteCorrectedOuterMark.markingTwist_normal]
    change ((FiniteOuterTorusTwist.phaseCoordinate (FiniteOuterCoordinates.circleCoordinate _
      ((FiniteOuterCoordinates.circleCoordinate _).symm ((q.1.re : ℝ) : loopCircle))) ^ _ : Circle) : ℂ) * _ = _
    rw [Homeomorph.apply_symm_apply, Circle.coe_zpow]
    congr 2
    exact phase_eq_eArg q.1.re


theorem jDist_PP {q : ℂ × ℂ} (hq : q ∈ jSW T w j) :
    dist (jDisk (jNeg T w) (center (jLab T w j)) (jPolarC (jNeg T w) j q)).1 (center (jLab T w j)) =
      (jPolarC (jNeg T w) j q).1.re := by
  obtain ⟨h1, -⟩ := jPolarC_OK (jNeg T w) j (jBox T w j) hq
  have hr : 0 < (jPolarC (jNeg T w) j q).1.re := lt_trans (by norm_num [normalRadius]) h1
  unfold jDisk
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_expI, mul_one, Real.norm_of_nonneg hr.le]

theorem loop_lift (j : Bool) (q : ℂ × ℂ) : (((q + jLift j).1.re : ℝ) : loopCircle) = ((q.1.re : ℝ) : loopCircle) := by
  cases j
  · simp only [jLift, Bool.false_eq_true, ite_false, Prod.fst_add, Complex.add_re, Complex.one_re]
    exact AddCircle.coe_add_period 1 q.1.re
  · simp [jLift]

/-- **The parent seam value is the ORIGINAL attaching map** (outside side through `outsideArcFormula`, local side
through `localArcFormula`). -/
theorem eam_jPoint {q : ℂ × ℂ} (hq : q ∈ jSW T w j) (him : q.1.im = 0) :
    eamW T w (jPoint T w j q hq) =
      cdisk (T.sign 1 (T.children 1 w).1) (jLab T w j) ⟨_, jPP_mem T w j hq him.le⟩ := by
  have hδ := seamDelta_pos T w
  have hnR : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  have hf := jSW_facts T w j hq
  have hback : (seamDelta T w / normalRadius) • (((jPoint T w j q hq).2 : closedBall (0 : ℂ) normalRadius) : ℂ) = q.2 := by
    change (seamDelta T w / normalRadius) • ((normalRadius / seamDelta T w) • q.2) = q.2
    rw [smul_smul, div_mul_div_cancel₀ hnR.ne', div_self hδ.ne', one_smul]
  by_cases hside : jSide j * (q.1.re - jTau j) ≤ 0
  · -- the outside side
    have hpol : jPolarC (jNeg T w) j q = jOut (jNeg T w) j q := by
      unfold jPolarC; rw [jWC_out j hside, one_smul, add_sub_cancel]
    have hτ : (q + jLift j).1.re ∈ Icc (1 / 2 : ℝ) 1 := by
      have := abs_lt.mp hf.1
      cases j <;> simp [jLift, jSide, jTau] at hside this ⊢ <;> constructor <;> linarith
    obtain ⟨o, ho, hco⟩ := outsideArcFormula_holds _ (T.sign 1 (T.children 1 w).1) (fun _ => T.kinkCount 2 w)
      (T.children 1 w).2 (q + jLift j).1.re hτ (jPoint T w j q hq).2
    have hq1 : (((q + jLift j).1.re : ℝ) : ℂ) = (q + jLift j).1 := by
      cases j <;> apply Complex.ext <;> simp [jLift, him]
    have hback' : (ExplicitFiniteGeneratorTubes.radius (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 / normalRadius) •
        (((jPoint T w j q hq).2 : closedBall (0 : ℂ) normalRadius) : ℂ) = q.2 := hback
    rw [hback', hq1] at hco
    have hpc := jDisk_jOut (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 j q
    have hdist : portRadius ≤ dist (jDisk (jNeg T w) (center (jLab T w j)) (jPolarC (jNeg T w) j q)).1
        (center (jLab T w j)) := by
      rw [jDist_PP T w j hq, hpol]
      rcases hside.lt_or_eq with hlt | heq
      · have ht : jOutT j q ∈ Ioo (0 : ℝ) 1 := by
          have := abs_lt.mp hf.1
          cases j <;> simp [jOutT, jSide, jTau] at hlt this ⊢ <;> constructor <;> linarith
        have hfree := (parent_base_free (T.children 1 w).2 ht
          ((Complex.abs_re_le_norm _).trans_lt (hf.2.2.1.trans (seamDelta_lt_outsideWidth T w))) hf.2.2.2.le).2.2
          (jLab T w j)
        rw [center_eq, dist_eq_norm] at hfree
        unfold jOut
        simp only
        convert hfree.le using 2
        ring
      · have hX0 : q.1.re - jTau j = 0 := by
          have hs := jSide_sq j
          have : jSide j * (jSide j * (q.1.re - jTau j)) = 0 := by rw [heq, mul_zero]
          rwa [← mul_assoc, hs, one_mul] at this
        rw [slice_eq him hX0]
        unfold jOut
        simp only
        rw [jz_slice_norm]
    have hpt : jPoint T w j q hq = ((FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
        (((q + jLift j).1.re : ℝ) : loopCircle), (jPoint T w j q hq).2) := by
      refine Prod.ext ?_ rfl
      change (FiniteOuterCoordinates.circleCoordinate _).symm ((q.1.re : ℝ) : loopCircle) = _
      rw [loop_lift]
    have ho' : eamW T w (jPoint T w j q hq) = FiniteKinkPlumbing.outsideInclusion (T.sign 1 (T.children 1 w).1) o := by
      rw [hpt]; exact ho
    rw [ho', cdisk_out _ _ _ hdist]
    have hql : q + jLift j = ((q + jLift j).1, q.2) := Prod.ext rfl (by simp [jLift])
    congr 1
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (o.1 : Plane) = (jDisk (jNeg T w) (center (jLab T w j)) (jPolarC (jNeg T w) j q)).1
      rw [hpol, hpc, hql]
      exact congrArg Prod.fst hco
    · change (o.2 : Plane) = (jDisk (jNeg T w) (center (jLab T w j)) (jPolarC (jNeg T w) j q)).2
      rw [hpol, hpc, hql]
      exact congrArg Prod.snd hco
  · -- the local side
    have hpos : 0 < jSide j * (q.1.re - jTau j) := not_le.mp hside
    have hpol : jPolarC (jNeg T w) j q = jLocal (jNeg T w) j q := by
      unfold jPolarC; rw [jWC_loc j hpos (by rw [him]; linarith), zero_smul, add_zero]
    have hτ : q.1.re ∈ Icc (0 : ℝ) (1 / 2) := by
      have := abs_lt.mp hf.1
      cases j <;> simp [jSide, jTau] at hpos this ⊢ <;> constructor <;> linarith
    obtain ⟨hmem, ho⟩ := localArcFormula (T.sign 1 (T.children 1 w).1) (fun _ => T.kinkCount 2 w) (T.children 1 w).2
      q.1.re hτ (jPoint T w j q hq).2
    have hdist : dist (jDisk (jNeg T w) (center (jLab T w j)) (jPolarC (jNeg T w) j q)).1 (center (jLab T w j)) ≤
        portRadius := by
      rw [jDist_PP T w j hq, hpol, jLocal_r_seam (jNeg T w) j (seamDelta_lt T w) (jBox T w j) hq him]
      have := jRL_pos' (jNeg T w)
      nlinarith
    have ho' : eamW T w (jPoint T w j q hq) = FiniteKinkPlumbing.localInclusion (T.sign 1 (T.children 1 w).1)
        (T.children 1 w).2 ((KinkyPlumbing.closedPlumbingHomeomorph (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
          (by norm_num : normalRadius ≤ portRadius)).symm ⟨_, hmem⟩) := ho
    rw [ho', cdisk_le _ _ _ hdist]
    congr 2
    apply Subtype.ext
    change collarReal _ ((q.1.re, (seamDelta T w / normalRadius) • ((jPoint T w j q hq).2 : ℂ)), 0) =
      patchCoord _ _ (jDisk (jNeg T w) (center (jLab T w j)) (jPolarC (jNeg T w) j q))
    rw [hpol, hback, patchCoord_jLocal]
    unfold crossParent
    rw [him, neg_zero]

/-- **Seam agreement through the ORIGINAL quotient relation `Edge.seam`.** -/
theorem jSeam_agree {q : ℂ × ℂ} (hq : q ∈ jSW T w j) (him : q.1.im = 0) :
    blockIn T 2 w (FiniteKinkPlumbing.outsideInclusion (T.sign 2 w) (jChildOut T w j hq him.ge)) =
      blockIn T 1 (T.children 1 w).1 (cdisk (T.sign 1 (T.children 1 w).1) (jLab T w j) ⟨_, jPP_mem T w j hq him.le⟩) := by
  rw [← cm_jPoint T w j hq him, ← eam_jPoint T w j hq him]
  exact (Quotient.sound (Relation.EqvGen.rel _ _
    (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge.seam 1 w (jPoint T w j q hq)))).symm

theorem jChart_child (q : jSW T w j) (h : 0 ≤ (q : ℂ × ℂ).1.im) :
    jChart T w j q = blockIn T 2 w (FiniteKinkPlumbing.outsideInclusion (T.sign 2 w) (jChildOut T w j q.2 h)) :=
  dite_eq_left h

theorem jChart_parent (q : jSW T w j) (h : (q : ℂ × ℂ).1.im ≤ 0) :
    jChart T w j q = blockIn T 1 (T.children 1 w).1 (cdisk (T.sign 1 (T.children 1 w).1) (jLab T w j)
      ⟨_, jPP_mem T w j q.2 h⟩) := by
  by_cases h0 : 0 ≤ (q : ℂ × ℂ).1.im
  · rw [jChart_child T w j q h0]
    exact jSeam_agree T w j q.2 (le_antisymm h h0)
  · exact dite_eq_right h0


theorem continuous_jChart : Continuous (jChart T w j) := by
  let s₁ : Set (jSW T w j) := {q | 0 ≤ (q : ℂ × ℂ).1.im}
  let s₂ : Set (jSW T w j) := {q | (q : ℂ × ℂ).1.im ≤ 0}
  have him : Continuous fun q : jSW T w j => (q : ℂ × ℂ).1.im := contDiff_im_fst.continuous.comp continuous_subtype_val
  have hs₁ : IsClosed s₁ := isClosed_le continuous_const him
  have hs₂ : IsClosed s₂ := isClosed_le him continuous_const
  have hc := (contDiff_childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w))
    (seamDelta T w)).continuous
  have h₁ : ContinuousOn (jChart T w j) s₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : s₁.domRestrict (jChart T w j) = fun q : s₁ => blockIn T 2 w (FiniteKinkPlumbing.outsideInclusion (T.sign 2 w)
        (jChildOut T w j q.1.2 q.2)) := by
      funext q; exact jChart_child T w j q.1 q.2
    rw [this]
    refine (blockIn T 2 w).continuous.comp ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion _).continuous.comp ?_)
    exact (((continuous_fst.comp hc).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).prodMk
      (((continuous_snd.comp hc).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
  have h₂ : ContinuousOn (jChart T w j) s₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : s₂.domRestrict (jChart T w j) = fun q : s₂ => blockIn T 1 (T.children 1 w).1
        (cdisk (T.sign 1 (T.children 1 w).1) (jLab T w j) ⟨_, jPP_mem T w j q.1.2 q.2⟩) := by
      funext q; exact jChart_parent T w j q.1 q.2
    rw [this]
    refine (blockIn T 1 _).continuous.comp ((continuous_cdisk _ _).comp ?_)
    apply Continuous.subtype_mk
    have hP : ContinuousOn (jPolarC (jNeg T w) j) (jParC (seamDelta T w) (jEta T w j) j) :=
      continuousOn_jPolarC (jNeg T w) j (seamDelta_lt T w) (jBox T w j).1
    have hP' : Continuous fun q : s₂ => jPolarC (jNeg T w) j ((q.1 : jSW T w j) : ℂ × ℂ) :=
      hP.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) (fun q => ⟨q.1.2, q.2⟩)
    exact (contDiff_jDisk _ _).continuous.comp hP'
  have hu : s₁ ∪ s₂ = univ := eq_univ_of_forall fun q => (le_total 0 ((q : ℂ × ℂ).1.im) : _)
  rw [← continuousOn_univ, ← hu]
  exact h₁.union_of_isClosed h₂ hs₁ hs₂

/-! ### Values -/

theorem jChart_parent_value (q : jSW T w j) (him : (q : ℂ × ℂ).1.im < 0) :
    ∃ h : jParent T w j q ∈ diskSource (jLab T w j),
      jChart T w j q = blockIn T 1 (T.children 1 w).1 (diskChart (T.sign 1 (T.children 1 w).1) (jLab T w j) ⟨_, h⟩) := by
  have hpar : jParent T w j q = jDisk (jNeg T w) (center (jLab T w j)) (jPolarC (jNeg T w) j q) := by
    rw [jPolarC_of_neg _ _ him]; rfl
  have hmem := jPP_mem T w j q.2 him.le
  have hw : ‖(jDisk (jNeg T w) (center (jLab T w j)) (jPolarC (jNeg T w) j q)).2‖ < normalRadius := by
    obtain ⟨-, -, h3, -, -⟩ := jPolarC_OK (jNeg T w) j (jBox T w j) q.2
    unfold jDisk
    rw [norm_smul, norm_expI, mul_one, Real.norm_of_nonneg h3.le]
    exact jPolarC_rho_lt (jNeg T w) j (jBox T w j) q.2 him
  have hsrc : jParent T w j q ∈ diskSource (jLab T w j) := by rw [hpar]; exact ⟨hmem.2.1, hw⟩
  refine ⟨hsrc, ?_⟩
  rw [jChart_parent T w j q him.le, cdisk_eq_diskChart _ _ _ (by
    change jDisk (jNeg T w) (center (jLab T w j)) (jPolarC (jNeg T w) j q) ∈ _; rw [← hpar]; exact hsrc)]
  congr 2
  exact Subtype.ext hpar.symm

theorem jChart_child_value (q : jSW T w j) (him : 0 < (q : ℂ × ℂ).1.im) :
    ∃ h : childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q ∈
        FiniteNormalGerms.outsideSource (T.kinkCount 2 w),
      jChart T w j q = blockIn T 2 w (FiniteNormalGerms.outsideChart (T.sign 2 w) ⟨_, h⟩) := by
  have hf := jSW_facts T w j q.2
  have hδ := seamDelta_pos T w
  refine ⟨⟨(child_base_mem (T.kinkCount 2 w) him.le (by linarith [(abs_lt.mp hf.2.1).2])
    (re := (q : ℂ × ℂ).1.re)).2 him, ?_⟩, ?_⟩
  · change ‖eArg (q : ℂ × ℂ).1.re ^ _ * ((normalRadius / seamDelta T w) • (q : ℂ × ℂ).2)‖ < normalRadius
    rw [norm_mul, norm_zpow, norm_eArg, one_zpow, one_mul, norm_smul,
      Real.norm_of_nonneg (div_pos (by norm_num [normalRadius]) hδ).le]
    have : normalRadius / seamDelta T w * ‖(q : ℂ × ℂ).2‖ < normalRadius / seamDelta T w * seamDelta T w :=
      mul_lt_mul_of_pos_left hf.2.2.1 (div_pos (by norm_num [normalRadius]) hδ)
    rwa [div_mul_cancel₀ _ hδ.ne'] at this
  · rw [jChart_child T w j q him.le]
    rfl

theorem jChart_seam_value (q : jSW T w j) (him : (q : ℂ × ℂ).1.im = 0) :
    ∃ a : FiniteKinkPorts.OuterTorus (T.kinkCount 2 w),
      a.1 = (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (((q : ℂ × ℂ).1.re : ℝ) : loopCircle) ∧
      (a.2 : ℂ) = (normalRadius / seamDelta T w) • (q : ℂ × ℂ).2 ∧
      jChart T w j q = blockIn T 2 w (FiniteCorrectedOuterMark.correctedMark (T.sign 2 w) a) :=
  ⟨jPoint T w j q q.2, rfl, rfl,
    (jChart_child T w j q him.ge).trans (congrArg (blockIn T 2 w) (cm_jPoint T w j q.2 him).symm)⟩

/-! ### Injectivity and range -/

theorem jPP_interior (q : jSW T w j) (him : (q : ℂ × ℂ).1.im < 0) :
    cdisk (T.sign 1 (T.children 1 w).1) (jLab T w j) ⟨_, jPP_mem T w j q.2 him.le⟩ ∈
      blockInterior (T.sign 1 (T.children 1 w).1) := by
  rw [cdisk_interior_iff]
  obtain ⟨-, -, h3, -, -⟩ := jPolarC_OK (jNeg T w) j (jBox T w j) q.2
  change ‖(jDisk _ _ _).2‖ < _
  unfold jDisk
  rw [norm_smul, norm_expI, mul_one, Real.norm_of_nonneg h3.le]
  exact jPolarC_rho_lt (jNeg T w) j (jBox T w j) q.2 him

theorem injective_jChart : Injective (jChart T w j) := by
  have hδ := seamDelta_pos T w
  intro q q' hqq
  have key : ∀ (q q' : jSW T w j), 0 ≤ (q : ℂ × ℂ).1.im → (q' : ℂ × ℂ).1.im < 0 → jChart T w j q ≠ jChart T w j q' := by
    intro q q' hq hq' he
    rw [jChart_child T w j q hq, jChart_parent T w j q' hq'.le] at he
    exact child_ne_parent T w rfl _ _ (jPP_interior T w j q' hq') he
  by_cases hq : 0 ≤ (q : ℂ × ℂ).1.im <;> by_cases hq' : 0 ≤ (q' : ℂ × ℂ).1.im
  · rw [jChart_child T w j q hq, jChart_child T w j q' hq'] at hqq
    have h1 := (DistinguishedTorus.isEmbedding_blockIn T 2 w).injective hqq
    have h2 := outsideCoords_eq ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion _).injective h1)
    have h3 : childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q =
        childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q' := h2
    have hwin : ∀ q : jSW T w j, |2 * Real.pi * (q : ℂ × ℂ).1.re - 2 * Real.pi * jTau j| < Real.pi := by
      intro q
      have := (jSW_facts T w j q.2).1
      rw [show 2 * Real.pi * (q : ℂ × ℂ).1.re - 2 * Real.pi * jTau j = 2 * Real.pi * ((q : ℂ × ℂ).1.re - jTau j) by ring,
        abs_mul, abs_of_pos (by positivity)]
      nlinarith [Real.pi_pos]
    have hR : ∀ q : jSW T w j, (q : ℂ × ℂ).1.im < outerRadius (T.kinkCount 2 w) := by
      intro q
      have hf := jSW_facts T w j q.2
      have : (4 : ℝ) ≤ outerRadius (T.kinkCount 2 w) := by
        unfold outerRadius; have : (0 : ℝ) ≤ (T.kinkCount 2 w : ℝ) := Nat.cast_nonneg _; linarith
      linarith [(abs_lt.mp hf.2.1).2]
    apply Subtype.ext
    rw [← childInvJ_childCoord _ _ hδ (hwin q) (hR q), h3, childInvJ_childCoord _ _ hδ (hwin q') (hR q')]
  · exact absurd hqq (key q q' hq (not_le.mp hq'))
  · exact absurd hqq.symm (key q' q hq' (not_le.mp hq))
  · rw [jChart_parent T w j q (not_le.mp hq).le, jChart_parent T w j q' (not_le.mp hq').le] at hqq
    have h1 := (DistinguishedTorus.isEmbedding_blockIn T 1 _).injective hqq
    have h2 := congrArg Subtype.val (cdisk_injective _ _ h1)
    have h3 := jDisk_injOn (jNeg T w) (center (jLab T w j)) (jPolarC_OK (jNeg T w) j (jBox T w j) q.2)
      (jPolarC_OK (jNeg T w) j (jBox T w j) q'.2) h2
    exact Subtype.ext (injOn_jPolarC (jNeg T w) j (seamDelta_lt T w) (jBox T w j).1
      ⟨q.2, show (q : ℂ × ℂ).1.im ≤ 0 from (not_le.mp hq).le⟩ ⟨q'.2, show (q' : ℂ × ℂ).1.im ≤ 0 from (not_le.mp hq').le⟩ h3)

/-- **The junction chart lies in `T₃ − C₁₋₂`.** -/
theorem jChart_mem (q : jSW T w j) : jChart T w j q ∈ threeStagePrefix T \ lowSpine T := by
  by_cases h0 : 0 ≤ (q : ℂ × ℂ).1.im
  · rw [jChart_child T w j q h0]
    exact ThreeStageMeridian.depth2_mem T w _
  · have him : (q : ℂ × ℂ).1.im < 0 := not_le.mp h0
    rw [jChart_parent T w j q him.le]
    apply ThreeStageMeridian.child_mem
    apply cdisk_not_core
    obtain ⟨-, -, h3, -, -⟩ := jPolarC_OK (jNeg T w) j (jBox T w j) q.2
    intro h
    have hn := congrArg norm h
    change ‖(jDisk _ _ _).2‖ = ‖(0 : ℂ)‖ at hn
    unfold jDisk at hn
    rw [norm_smul, norm_expI, mul_one, Real.norm_of_nonneg h3.le, norm_zero] at hn
    linarith


/-! ### The half-coordinate maps and their inverses -/

theorem contDiffOn_jDiskInv' : ContDiffOn ℝ ∞ (jDiskInv (jNeg T w) (center (jLab T w j))) (jDiskDom (center (jLab T w j))) :=
  fun _ hx => (cda_jDiskInv _ _ hx).contDiffWithinAt

theorem jParent_eq (q : ℂ × ℂ) : jParent T w j q = jDisk (jNeg T w) (center (jLab T w j)) (jPolar (jNeg T w) j q) := rfl

theorem contDiffOn_jParent : ContDiffOn ℝ ∞ (jParent T w j) (jSW T w j ∩ {q | q.1.im < 0}) :=
  (contDiff_jDisk _ _).comp_contDiffOn (contDiffOn_jPolar (jNeg T w) j (jBox T w j).1)

theorem jPolar_OK {q : ℂ × ℂ} (hq : q ∈ jSW T w j ∩ {q | q.1.im < 0}) : jPolarOK (jNeg T w) (jPolar (jNeg T w) j q) := by
  rw [← jPolarC_of_neg _ _ hq.2]; exact jPolarC_OK (jNeg T w) j (jBox T w j) hq.1

theorem jParent_image_eq : jParent T w j '' (jSW T w j ∩ {q | q.1.im < 0}) =
    jDiskDom (center (jLab T w j)) ∩ jDiskInv (jNeg T w) (center (jLab T w j)) ⁻¹'
      (jPolar (jNeg T w) j '' (jSW T w j ∩ {q | q.1.im < 0})) := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨jDisk_mem_dom _ _ (jPolar_OK T w j hq), q, hq, (jDiskInv_jDisk _ _ (jPolar_OK T w j hq)).symm⟩
  · rintro ⟨-, q, hq, he⟩
    exact ⟨q, hq, by rw [jParent_eq, he, jDisk_jDiskInv]⟩

theorem jParent_inverse : ∃ Q : Ambient → ℂ × ℂ,
    IsOpen (jParent T w j '' (jSW T w j ∩ {q | q.1.im < 0})) ∧
    ContDiffOn ℝ ∞ Q (jParent T w j '' (jSW T w j ∩ {q | q.1.im < 0})) ∧
    ∀ q ∈ jSW T w j ∩ {q | q.1.im < 0}, Q (jParent T w j q) = q := by
  have hU := isOpen_jPar (seamDelta T w) (jEta T w j) j
  obtain ⟨hop, hinv⟩ := ift_package_on hU (contDiffOn_jPolar (jNeg T w) j (jBox T w j).1)
    (fun _ ha => isInvertible_jPolar (jNeg T w) j (jBox T w j).1 ha)
  obtain ⟨G, hG, hGl⟩ := hinv (injOn_jPolar (jNeg T w) j (jBox T w j).1)
  have hO : IsOpen (jPolar (jNeg T w) j '' (jSW T w j ∩ {q | q.1.im < 0})) := hop _ subset_rfl hU
  refine ⟨G ∘ jDiskInv (jNeg T w) (center (jLab T w j)), ?_, ?_, fun q hq => ?_⟩
  · rw [jParent_image_eq]
    exact ((contDiffOn_jDiskInv' T w j).continuousOn).isOpen_inter_preimage (isOpen_jDiskDom _) hO
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := hx
    have hdom := jDisk_mem_dom (jNeg T w) (center (jLab T w j)) (jPolar_OK T w j hq)
    have hD := cda_jDiskInv (jNeg T w) (center (jLab T w j)) hdom
    have hinvq : jDiskInv (jNeg T w) (center (jLab T w j)) (jParent T w j q) = jPolar (jNeg T w) j q :=
      jDiskInv_jDisk _ _ (jPolar_OK T w j hq)
    have hGa : ContDiffAt ℝ ∞ G (jDiskInv (jNeg T w) (center (jLab T w j)) (jParent T w j q)) := by
      rw [hinvq]; exact hG.contDiffAt (hO.mem_nhds ⟨q, hq, rfl⟩)
    exact (hGa.comp _ hD).contDiffWithinAt
  · simp only [Function.comp_apply]
    rw [jParent_eq, jDiskInv_jDisk _ _ (jPolar_OK T w j hq)]
    exact hGl q hq

theorem jChild_inverse : ∃ Q : ℂ × ℂ → ℂ × ℂ,
    IsOpen (childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) ''
      (jSW T w j ∩ {q | 0 < q.1.im})) ∧
    ContDiffOn ℝ ∞ Q (childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) ''
      (jSW T w j ∩ {q | 0 < q.1.im})) ∧
    ∀ q ∈ jSW T w j ∩ {q | 0 < q.1.im},
      Q (childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q) = q := by
  have hδ := seamDelta_pos T w
  set c := 2 * Real.pi * jTau j with hc
  have hwin : ∀ q ∈ jSW T w j, |2 * Real.pi * q.1.re - c| < Real.pi / 2 := by
    intro q hq
    have := (jSW_facts T w j hq).1
    rw [hc, show 2 * Real.pi * q.1.re - 2 * Real.pi * jTau j = 2 * Real.pi * (q.1.re - jTau j) by ring,
      abs_mul, abs_of_pos (by positivity)]
    nlinarith [Real.pi_pos]
  have hR : ∀ q ∈ jSW T w j, q.1.im < outerRadius (T.kinkCount 2 w) := by
    intro q hq
    have hf := jSW_facts T w j hq
    have : (4 : ℝ) ≤ outerRadius (T.kinkCount 2 w) := by
      unfold outerRadius; have : (0 : ℝ) ≤ (T.kinkCount 2 w : ℝ) := Nat.cast_nonneg _; linarith
    linarith [(abs_lt.mp hf.2.1).2]
  have himage : childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) ''
      (jSW T w j ∩ {q | 0 < q.1.im}) = childDomJ c ∩
        childInvJ (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) c ⁻¹'
          (jSW T w j ∩ {q | 0 < q.1.im}) := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨childCoord_mem_domJ _ _ _ (hwin q hq.1) (hR q hq.1), ?_⟩
      rw [mem_preimage, childInvJ_childCoord _ _ hδ (by linarith [hwin q hq.1, Real.pi_pos]) (hR q hq.1)]
      exact hq
    · rintro ⟨-, hy⟩
      exact ⟨_, hy, childCoord_childInvJ _ _ hδ c y⟩
  refine ⟨childInvJ (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) c, ?_, ?_,
    fun q hq => childInvJ_childCoord _ _ hδ (by linarith [hwin q hq.1, Real.pi_pos]) (hR q hq.1)⟩
  · rw [himage]
    exact (contDiffOn_childInvJ _ _ _ c).continuousOn.isOpen_inter_preimage (isOpen_childDomJ c)
      ((isOpen_jSrc _ _ j).inter (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)))
  · rw [himage]
    exact (contDiffOn_childInvJ _ _ _ c).mono inter_subset_left

/-! ### Coverage of the junction -/

theorem jChart_cover (a : FiniteKinkPorts.OuterTorus (T.kinkCount 2 w)) (ha : ‖(a.2 : ℂ)‖ < normalRadius)
    (ha1 : a.1 = (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm ((jTau j : ℝ) : loopCircle)) :
    blockIn T 2 w (FiniteCorrectedOuterMark.correctedMark (T.sign 2 w) a) ∈ range (jChart T w j) := by
  have hδ := seamDelta_pos T w
  have hnR : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  have hq : (((jTau j : ℂ), (seamDelta T w / normalRadius) • (a.2 : ℂ)) : ℂ × ℂ) ∈ jSW T w j := by
    refine ⟨by simpa using jEta_pos T w j, by simpa using jEta_pos T w j, ?_⟩
    change ‖(seamDelta T w / normalRadius) • (a.2 : ℂ)‖ < seamDelta T w
    rw [norm_smul, Real.norm_of_nonneg (div_pos hδ hnR).le]
    calc seamDelta T w / normalRadius * ‖(a.2 : ℂ)‖ < seamDelta T w / normalRadius * normalRadius :=
          mul_lt_mul_of_pos_left ha (div_pos hδ hnR)
      _ = seamDelta T w := div_mul_cancel₀ _ hnR.ne'
  have him : (((jTau j : ℂ), (seamDelta T w / normalRadius) • (a.2 : ℂ)) : ℂ × ℂ).1.im = 0 := Complex.ofReal_im _
  have hpt : jPoint T w j _ hq = a := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change (FiniteOuterCoordinates.circleCoordinate _).symm ((((jTau j : ℂ)).re : ℝ) : loopCircle) = a.1
      rw [Complex.ofReal_re, ha1]
    · change (normalRadius / seamDelta T w) • ((seamDelta T w / normalRadius) • (a.2 : ℂ)) = a.2
      rw [smul_smul, div_mul_div_cancel₀ hδ.ne', div_self hnR.ne', one_smul]
  exact ⟨⟨_, hq⟩, ((jChart_child T w j ⟨_, hq⟩ him.ge).trans
    (congrArg (blockIn T 2 w) (cm_jPoint T w j hq him).symm)).trans (congrArg (fun b => blockIn T 2 w (cmW T w b)) hpt)⟩

end chart

end Poincare4D.ThreeStageSmoothAtlas
