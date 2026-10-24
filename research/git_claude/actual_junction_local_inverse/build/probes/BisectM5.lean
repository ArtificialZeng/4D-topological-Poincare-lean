import JunctionLocalInvFreeze

/-! # CL-RESUME-JUNCTION-LOCAL-INVERSE: the proof

The chart is `φ = lChartDiffeo (ieFamily T v) (junctionIndex T w j)`, with source `jSW` and value `jChart`. The literal
track value is `Y (t, τ) = truncC3Map (Sum.inr ⟨(t, circleCoordinate.symm τ), ht⟩)`.

1. **Containment and ε-control (topology).** `Y (0, jTau j) = φ (endpointCoord j 0)` (Codex-2's committed
   `endpoint_readout`). `(t, τ) ↦ Y` is continuous (through a time clamp), `φ.target` is open and `φ.symm` is continuous
   on it. So a small square around `(0, jTau j)` maps into `φ.target ∩ φ.symm ⁻¹' ball (endpointCoord j 0) ε`, and
   `q = φ.symm Y` lies in `jSW` with `φ q = Y`.
2. **The track as a parent patch point.** My `fullLocalArcTarget_holds` gives `Y = blockIn T 1 v (localInclusion k p)` with
   `closedRealization p = (A e^{iθ₁}, B e^{iθ₂})`. On the local half near the junction (`δ ≤ 1/100`) the angles are the
   end-piece constants and the large radius exceeds `normalRadius` (`arc_left`/`arc_right`).
3. **`q.1.im ≤ 0`.**
   - For `t > 0` the small radius `(1-t)/8 < normalRadius`, so `localInclusion p` is a parent INTERIOR point
     (`localInclusion_interior_iff`), and `jChart_eq_parent_interior` gives `q.1.im < 0`.
   - For `t = 0` the track is the ORIGINAL attach value `localInclusion (arcPatch)`, which equals `jChart (τ, 0)` by
     `jChart_parent` + `eam_jPoint`. Chart injectivity gives `q = (τ, 0)`.
4. **Exact phase.** `jChart_parent`, `blockIn` injectivity and `cdisk_injective` give `jDisk c (jPolarC q) = diskPoint p`;
   `jDiskInv_jDisk` (`jPolarC_OK`) gives `jPolarC q = jDiskInv c (diskPoint p)`. Its angles are exactly `(π/2, 0)` by
   `argAt_polar` (`port_polar`, `jDiskInv_angles`): the left port is the identity, and the right port is `signedSwap`,
   with conjugation for the negative sign. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.ActualJunctionLocalInverse
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ThreeStageSmoothAtlas
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily FIndex fSrc fMap fVal)
open ActualTruncatedThirdCoreIncidence (truncC3Map truncC3Map_inr t₁)
open ActualJunctionTrackPieceCover (junctionIndex endpointCoord junctionReadout junctionLocalInverseTarget)
open ActualFullLocalArcFormula (arcLongitudinal arcCoordinates arcLongitudinal_eq)
open BoundaryPeriodicLocal (epsilon phaseConstant)

/-! ### Angles -/

theorem exp_half : ((Circle.exp (Real.pi / 2) : Circle) : ℂ) = Complex.I := by
  rw [Circle.coe_exp]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

theorem exp_three_half : ((Circle.exp (3 * Real.pi / 2) : Circle) : ℂ) = -Complex.I := by
  rw [Circle.coe_exp]
  have h : ((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I + Real.pi / 2 * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  ring

/-- The end-piece angle at the right junction. -/
def rightAngle (s : Bool) : ℝ := if s then 3 * Real.pi / 2 else Real.pi / 2

/-- The plane twist turns the right-end angle into `π/2`. -/
theorem twist_right (s : Bool) (r : ℝ) :
    KinkyPlumbing.planeTwist s (r • ((Circle.exp (rightAngle s) : Circle) : ℂ)) =
      r • ((Circle.exp (Real.pi / 2) : Circle) : ℂ) := by
  cases s
  · simp [KinkyPlumbing.planeTwist, rightAngle]
  · simp only [KinkyPlumbing.planeTwist, rightAngle, ↓reduceIte, exp_three_half, exp_half]
    change (starRingEnd ℂ) (r • -Complex.I) = r • Complex.I
    rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, map_neg, Complex.conj_I, neg_neg]

/-- **Exact junction polar angles** of a port-disk point on the `π/2` rays. -/
theorem jDiskInv_angles (s : Bool) (c : ℂ) (x : Ambient) {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (h1 : x.1 - c = R • ((Circle.exp (Real.pi / 2) : Circle) : ℂ))
    (h2 : x.2 = r • ((Circle.exp (Real.pi / 2) : Circle) : ℂ)) :
    (jDiskInv s c x).2 = (Real.pi / 2 : ℂ) := by
  have hπ := Real.pi_pos
  have ha : argAt (Real.pi / 2) (x.1 - c) = Real.pi / 2 := by
    rw [h1]; exact argAt_polar hR (by rw [sub_self, abs_zero]; exact hπ)
  have hb : argAt (Real.pi / 2) x.2 = Real.pi / 2 := by
    rw [h2]; exact argAt_polar hr (by rw [sub_self, abs_zero]; exact hπ)
  change (⟨argAt (Real.pi / 2) (x.1 - c),
    argAt (Real.pi / 2) x.2 + epsilon s * argAt (Real.pi / 2) (x.1 - c) - phaseConstant s⟩ : ℂ) = _
  rw [ha, hb]
  apply Complex.ext
  · simp
  · cases s <;> simp [epsilon, phaseConstant]

/-! ### The arc near each junction -/

/-- Left end (`0 ≤ τ ≤ 1/100`): both angles `π/2` and `σ ∈ [1/8 - 9τ, 1/8]`. -/
theorem arc_left (s : Bool) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1/100) :
    (arcCoordinates s τ).2.1 = Real.pi / 2 ∧ (arcCoordinates s τ).2.2 = Real.pi / 2 ∧
      1/8 - 9 * τ ≤ (arcCoordinates s τ).1 ∧ (arcCoordinates s τ).1 ≤ 1/8 := by
  have hL := arcLongitudinal_eq s τ
  have hπ := Real.pi_le_four
  have hπ' := Real.pi_pos
  cases s
  · rw [ActualFullLocalArcFormula.left_false, ActualFullLocalArcFormula.right_false] at hL
    simp only [arcCoordinates, ActualFullLocalArcFormula.localCoordinates_false_axis]
    refine ⟨trivial, trivial, ?_, ?_⟩ <;> nlinarith
  · rw [ActualFullLocalArcFormula.left_true, ActualFullLocalArcFormula.right_true] at hL
    have hle : arcLongitudinal true τ ≤ Real.pi / 2 := by rw [hL]; nlinarith
    simp only [arcCoordinates]
    rw [ActualFullLocalArcFormula.localCoordinates_true_left hle]
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> nlinarith

/-- Right end (`1/2 - 1/100 ≤ τ ≤ 1/2`): both angles `rightAngle s` and `-σ ∈ [1/8 - 9(1/2 - τ), 1/8]`. -/
theorem arc_right (s : Bool) {τ : ℝ} (h0 : 1/2 - 1/100 ≤ τ) (h1 : τ ≤ 1/2) :
    (arcCoordinates s τ).2.1 = rightAngle s ∧ (arcCoordinates s τ).2.2 = rightAngle s ∧
      1/8 - 9 * (1/2 - τ) ≤ -(arcCoordinates s τ).1 ∧ -(arcCoordinates s τ).1 ≤ 1/8 := by
  have hL := arcLongitudinal_eq s τ
  have hπ := Real.pi_le_four
  have hπ' := Real.pi_pos
  cases s
  · rw [ActualFullLocalArcFormula.left_false, ActualFullLocalArcFormula.right_false] at hL
    simp only [arcCoordinates, ActualFullLocalArcFormula.localCoordinates_false_axis, rightAngle,
      Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, trivial, ?_, ?_⟩ <;> nlinarith
  · rw [ActualFullLocalArcFormula.left_true, ActualFullLocalArcFormula.right_true] at hL
    have hge : 3 * Real.pi / 2 ≤ arcLongitudinal true τ := by rw [hL]; nlinarith
    simp only [arcCoordinates, rightAngle, ↓reduceIte]
    rw [ActualFullLocalArcFormula.localCoordinates_true_right hge]
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> nlinarith

/-! ### The track as a parent patch point near the junction -/

/-- The port-disk point of a patch point, read off its closed realization. -/
theorem cdisk_diskPoint {n : ℕ} (sign : Fin n → Bool) (a : Label n) (p : GlobalSelfPlumbing.LocalPatch (sign a.1))
    (hreg : diskPoint sign a p ∈ cReg a) :
    cdisk sign a ⟨diskPoint sign a p, hreg⟩ = FiniteKinkPlumbing.localInclusion sign a.1 p := by
  rw [cdisk_le sign a _ (diskPoint_dist sign a p)]
  congr 1
  apply (homeo sign a.1).injective
  rw [Homeomorph.apply_symm_apply]
  exact Subtype.ext (patchCoord_diskPoint sign a p)

/-- The large radius near a junction, in a CLEAN context (so `nlinarith` sees only these facts). -/
theorem big_radius_bounds {t τ sg : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1/100) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1/100)
    (hlo : 1/8 - 9 * τ ≤ sg) (hhi : sg ≤ 1/8) :
    normalRadius < (1 - t) / 8 + (1 + t) * sg ∧ (1 - t) / 8 + (1 + t) * sg < 1/2 := by
  have h1 : 0 ≤ (1 + t) * (sg - (1/8 - 9 * τ)) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (1 + t) * (1/8 - sg) := mul_nonneg (by linarith) (by linarith)
  have h3 : t * τ ≤ 1/100 * (1/100) := mul_le_mul ht1 hτ1 hτ0 (by norm_num)
  constructor
  · norm_num [normalRadius]
    nlinarith
  · nlinarith

/-- **The track near a junction, on the local half**: a parent patch point whose port-disk point lies on the `π/2`
rays, with large radius `R ∈ (normalRadius, 1/2)` and small radius `(1 - t)/8`. -/
theorem track_port (T : LevelTree) (w : Vertex T 2) (j : Bool) (t : I) (ht1 : (t : ℝ) ≤ 1/100) (τ : ℝ)
    (hτ : |τ - jTau j| ≤ 1/100) (hloc : 0 ≤ jSide j * (τ - jTau j)) :
    τ ∈ Icc (0 : ℝ) (1/2) ∧
      ∃ p : GlobalSelfPlumbing.LocalPatch (T.sign 1 (T.children 1 w).1 (T.children 1 w).2),
      ActualThirdCoreTrack.thirdCoreTrack T w t
          ((FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)) =
        blockIn T 1 (T.children 1 w).1
          (FiniteKinkPlumbing.localInclusion (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 p) ∧
      (‖(KinkyPlumbing.closedRealization _ (by norm_num : normalRadius ≤ portRadius) p).1‖ = (1 - (t : ℝ)) / 8 ∨
        ‖(KinkyPlumbing.closedRealization _ (by norm_num : normalRadius ≤ portRadius) p).2‖ = (1 - (t : ℝ)) / 8) ∧
      ∃ R : ℝ, normalRadius < R ∧ R < 1/2 ∧
        (diskPoint (T.sign 1 (T.children 1 w).1) (jLab T w j) p).1 - center (jLab T w j) =
          R • ((Circle.exp (Real.pi / 2) : Circle) : ℂ) ∧
        (diskPoint (T.sign 1 (T.children 1 w).1) (jLab T w j) p).2 =
          ((1 - (t : ℝ)) / 8) • ((Circle.exp (Real.pi / 2) : Circle) : ℂ) := by
  have hb := abs_le.mp hτ
  have ht0 := t.2.1
  have hρ : 0 ≤ (1 - (t : ℝ)) / 8 := by linarith
  cases j
  · -- the LEFT junction: `0 ≤ τ ≤ 1/100`, port map the identity
    simp only [jTau, jSide, Bool.false_eq_true, ↓reduceIte, one_mul, sub_zero] at hb hloc
    have hτI : τ ∈ Icc (0 : ℝ) (1/2) := ⟨hloc, by linarith [hb.2]⟩
    obtain ⟨p, htr, hreal⟩ := ActualFullLocalArcFormula.fullLocalArcTarget_holds T w τ hτI t
    obtain ⟨hθ1, hθ2, hsglo, hsghi⟩ := arc_left (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) hloc hb.2
    set sg := (arcCoordinates (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) τ).1 with hsg
    have hsg0 : 0 ≤ sg := by linarith [hb.2]
    rw [hθ1, hθ2, max_eq_left hsg0, max_eq_right (show -sg ≤ 0 by linarith), mul_zero, add_zero] at hreal
    obtain ⟨hR, hR2⟩ := big_radius_bounds ht0 ht1 hloc hb.2 hsglo hsghi
    refine ⟨hτI, p, htr, Or.inr ?_, (1 - (t : ℝ)) / 8 + (1 + (t : ℝ)) * sg, hR, hR2, ?_, ?_⟩
    · rw [hreal]; exact ActualC3NegativeCornerFormula.norm_smul_exp _ _ hρ
    · change ((portMap (T.sign 1 (T.children 1 w).1) ((T.children 1 w).2, false))
        (KinkyPlumbing.closedRealization _ (by norm_num : normalRadius ≤ portRadius) p) +
          (center (((T.children 1 w).2, false) : Label _), 0)).1 - center (((T.children 1 w).2, false) : Label _) = _
      rw [hreal]
      simp [portMap]
    · change ((portMap (T.sign 1 (T.children 1 w).1) ((T.children 1 w).2, false))
        (KinkyPlumbing.closedRealization _ (by norm_num : normalRadius ≤ portRadius) p) +
          (center (((T.children 1 w).2, false) : Label _), 0)).2 = _
      rw [hreal]
      simp [portMap]
  · -- the RIGHT junction: `1/2 - 1/100 ≤ τ ≤ 1/2`, port map the signed swap
    simp only [jTau, jSide, ↓reduceIte] at hb hloc
    have hτ2 : τ ≤ 1/2 := by linarith
    have hτI : τ ∈ Icc (0 : ℝ) (1/2) := ⟨by linarith [hb.1], hτ2⟩
    obtain ⟨p, htr, hreal⟩ := ActualFullLocalArcFormula.fullLocalArcTarget_holds T w τ hτI t
    obtain ⟨hθ1, hθ2, hsglo, hsghi⟩ := arc_right (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
      (by linarith [hb.1]) hτ2
    set sg := (arcCoordinates (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) τ).1 with hsg
    have hsg0 : sg ≤ 0 := by linarith [hb.1]
    rw [hθ1, hθ2, max_eq_right hsg0, max_eq_left (show 0 ≤ -sg by linarith), mul_zero, add_zero] at hreal
    obtain ⟨hR, hR2⟩ := big_radius_bounds ht0 ht1 (by linarith) (by linarith [hb.1]) hsglo hsghi
    refine ⟨hτI, p, htr, Or.inl ?_, (1 - (t : ℝ)) / 8 + (1 + (t : ℝ)) * -sg, hR, hR2, ?_, ?_⟩
    · rw [hreal]; exact ActualC3NegativeCornerFormula.norm_smul_exp _ _ hρ
    · change ((portMap (T.sign 1 (T.children 1 w).1) ((T.children 1 w).2, true))
        (KinkyPlumbing.closedRealization _ (by norm_num : normalRadius ≤ portRadius) p) +
          (center (((T.children 1 w).2, true) : Label _), 0)).1 - center (((T.children 1 w).2, true) : Label _) = _
      rw [hreal]
      simp only [portMap, ↓reduceIte, Prod.fst_add, add_sub_cancel_right]
      change KinkyPlumbing.planeTwist _ (((1 - (t : ℝ)) / 8 + (1 + (t : ℝ)) * -sg) •
        ((Circle.exp (rightAngle (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)) : Circle) : ℂ)) = _
      exact twist_right _ _
    · change ((portMap (T.sign 1 (T.children 1 w).1) ((T.children 1 w).2, true))
        (KinkyPlumbing.closedRealization _ (by norm_num : normalRadius ≤ portRadius) p) +
          (center (((T.children 1 w).2, true) : Label _), 0)).2 = _
      rw [hreal]
      simp only [portMap, ↓reduceIte, Prod.snd_add, add_zero]
      change KinkyPlumbing.planeTwist _ (((1 - (t : ℝ)) / 8) •
        ((Circle.exp (rightAngle (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)) : Circle) : ℂ)) = _
      exact twist_right _ _

/-- At `t = 0` the track IS the ORIGINAL attach value `localInclusion (arcPatch)`. -/
theorem track_zero (T : LevelTree) (w : Vertex T 2) (τ : ℝ) (hτI : τ ∈ Icc (0 : ℝ) (1/2)) :
    ActualThirdCoreTrack.thirdCoreTrack T w 0
        ((FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)) =
      blockIn T 1 (T.children 1 w).1 (FiniteKinkPlumbing.localInclusion (T.sign 1 (T.children 1 w).1)
        (T.children 1 w).2 (ActualFullLocalArcFormula.arcPatch _ τ hτI)) := by
  obtain ⟨p, htr, hreal⟩ := ActualFullLocalArcFormula.fullLocalArcTarget_holds T w τ hτI 0
  rw [htr]
  congr 2
  apply (KinkyPlumbing.closedPlumbingHomeomorph _ (by norm_num : normalRadius ≤ portRadius)).injective
  apply Subtype.ext
  change KinkyPlumbing.closedRealization _ (by norm_num : normalRadius ≤ portRadius) p =
    KinkyPlumbing.closedRealization _ (by norm_num : normalRadius ≤ portRadius) (ActualFullLocalArcFormula.arcPatch _ τ hτI)
  rw [hreal, ActualFullLocalArcFormula.arc_realization]
  simp only [BoundaryPeriodicLocal.polarMap, LocalPlumbingBoundary.firstRadius, LocalPlumbingBoundary.secondRadius,
    Set.Icc.coe_zero]
  norm_num [normalRadius]

/-- **The seam readout at `t = 0`**: the junction chart at `(τ, 0)` is the literal original time-zero value. -/
theorem seam_readout (T : LevelTree) (w : Vertex T 2) (j : Bool) (τ : ℝ) (hτI : τ ∈ Icc (0 : ℝ) (1/2))
    (hqs : ((⟨τ, 0⟩ : ℂ), (0 : ℂ)) ∈ jSW T w j) (ht : ((0 : I) : ℝ) ≤ t₁) :
    fMap T (T.children 1 w).1 (junctionIndex T w j) ⟨((⟨τ, 0⟩ : ℂ), (0 : ℂ)), hqs⟩ =
      truncC3Map T w (Sum.inr ⟨(0, (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
        (τ : loopCircle)), ht⟩) := by
  have him : (((⟨τ, 0⟩ : ℂ), (0 : ℂ)) : ℂ × ℂ).1.im = 0 := rfl
  apply Subtype.ext
  apply Subtype.ext
  change jChart T w j ⟨_, hqs⟩ = ActualThirdCoreTrack.thirdCoreTrack T w 0 _
  rw [jChart_parent T w j ⟨_, hqs⟩ him.le, ← eam_jPoint T w j hqs him, track_zero T w τ hτI,
    ← ActualFullLocalArcFormula.original_attach_arc _ _ _ τ hτI]
  apply congrArg (blockIn T 1 (T.children 1 w).1)
  apply congrArg (CoreFramedTubeBridge.explicitAttachMap (T.sign 1 (T.children 1 w).1) (fun _ => T.kinkCount 2 w)
    (T.children 1 w).2)
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (normalRadius / seamDelta T w) • (0 : ℂ) = 0
    rw [smul_zero]

/-! ### The continuous track and the time clamp -/

/-- The time clamp into `[0, t₁]`. -/
def clampI (x : ℝ) : I :=
  ⟨max 0 (min x t₁), le_max_left _ _, max_le zero_le_one ((min_le_right _ _).trans (by norm_num [t₁]))⟩

theorem clampI_le (x : ℝ) : ((clampI x : I) : ℝ) ≤ t₁ := max_le (by norm_num [t₁]) (min_le_right _ _)

theorem continuous_clampI : Continuous clampI :=
  Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _

theorem clampI_coe (t : I) (ht : (t : ℝ) ≤ t₁) : clampI t = t :=
  Subtype.ext (by change max 0 (min (t : ℝ) t₁) = t; rw [min_eq_left ht, max_eq_right t.2.1])

/-- The literal track on the time-clamped parameter plane. -/
def trackG (T : LevelTree) (w : Vertex T 2) (x : ℝ × ℝ) : ieSet T (T.children 1 w).1 :=
  truncC3Map T w (Sum.inr ⟨(clampI x.1,
    (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm ((x.2 : ℝ) : loopCircle)), clampI_le x.1⟩)

theorem continuous_trackG (T : LevelTree) (w : Vertex T 2) : Continuous (trackG T w) := by
  have hcirc : Continuous (fun x : ℝ × ℝ =>
      (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm ((x.2 : ℝ) : loopCircle)) :=
    (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm.continuous.comp
      (continuous_quotient_mk'.comp continuous_snd)
  exact (ActualTruncatedThirdCoreIncidence.continuous_truncC3Map T w).comp
    (continuous_inr.comp (Continuous.subtype_mk ((continuous_clampI.comp continuous_fst).prodMk hcirc) _))

theorem trackG_eq (T : LevelTree) (w : Vertex T 2) (t : I) (ht : (t : ℝ) ≤ t₁) (τ : ℝ) :
    trackG T w ((t : ℝ), τ) = truncC3Map T w (Sum.inr ⟨(t,
      (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)), ht⟩) := by
  have h : (⟨(clampI (t : ℝ), (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)),
      clampI_le (t : ℝ)⟩ : {p : I × ActualTruncatedThirdCoreIncidence.ThirdCircle T w // (p.1 : ℝ) ≤ t₁}) =
      ⟨(t, (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)), ht⟩ :=
    Subtype.ext (Prod.ext (clampI_coe t ht) rfl)
  change truncC3Map T w (Sum.inr ⟨(clampI (t : ℝ),
    (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)), clampI_le (t : ℝ)⟩) = _
  rw [h]

/-! ### The frozen target -/

/-- **Codex-2's frozen `junctionLocalInverseTarget` holds**, with exactly its type. -/
theorem junctionLocalInverseTarget_holds : junctionLocalInverseTarget := by
  intro T w j ε hε
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  let φ := lChartDiffeo (ieFamily T (T.children 1 w).1) (junctionIndex T w j)
  have hsrc : φ.toPartialEquiv.source = fSrc T (T.children 1 w).1 (junctionIndex T w j) :=
    lChartDiffeo_source (ieFamily T (T.children 1 w).1) (junctionIndex T w j)
  have happ : ∀ (q : ℂ × ℂ) (hq : q ∈ fSrc T (T.children 1 w).1 (junctionIndex T w j)),
      φ.toPartialEquiv q = fMap T (T.children 1 w).1 (junctionIndex T w j) ⟨q, hq⟩ :=
    fun q hq => lChartDiffeo_apply (ieFamily T (T.children 1 w).1) (junctionIndex T w j) q hq
  have hη := jEta_pos T w j
  -- the endpoint at time zero (Codex-2's committed `endpoint_readout`)
  have hm0 : endpointCoord j 0 ∈ fSrc T (T.children 1 w).1 (junctionIndex T w j) :=
    ActualJunctionTrackPieceCover.endpoint_mem T w j 0 le_rfl (by linarith)
  have ht00 : ((0 : I) : ℝ) ≤ t₁ := by norm_num [t₁]
  have hY0 : φ.toPartialEquiv (endpointCoord j 0) = trackG T w (((0 : I) : ℝ), jTau j) := by
    rw [happ _ hm0, trackG_eq T w 0 ht00 (jTau j)]
    exact ActualJunctionTrackPieceCover.endpoint_readout T w j 0 ht00 hm0
  have hs0 : endpointCoord j 0 ∈ φ.toPartialEquiv.source := by rw [hsrc]; exact hm0
  -- the open neighbourhood of the endpoint value
  have hO : IsOpen (φ.toPartialEquiv.target ∩ φ.toPartialEquiv.symm ⁻¹' ball (endpointCoord j 0) ε) :=
    φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage φ.open_target isOpen_ball
  have hmemO : trackG T w (((0 : I) : ℝ), jTau j) ∈
      φ.toPartialEquiv.target ∩ φ.toPartialEquiv.symm ⁻¹' ball (endpointCoord j 0) ε := by
    rw [← hY0]
    refine ⟨φ.toPartialEquiv.map_source hs0, ?_⟩
    change φ.toPartialEquiv.symm (φ.toPartialEquiv (endpointCoord j 0)) ∈ ball (endpointCoord j 0) ε
    rw [φ.toPartialEquiv.left_inv hs0]
    exact mem_ball_self hε
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hO.preimage (continuous_trackG T w)) _ hmemO
  set δ := min (min (r / 2) (1 / 100)) (jEta T w j / 2) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min (by linarith) (by norm_num)) (by linarith)
  have hδr : δ < r := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hδc : δ ≤ 1 / 100 := (min_le_left _ _).trans (min_le_right _ _)
  have hδη : δ < jEta T w j := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨δ, hδ0, by change δ < 1/4; linarith, by linarith, ?_⟩
  intro t htδ τ hτ hloc ht
  -- containment and ε-control
  have hin : trackG T w ((t : ℝ), τ) ∈
      φ.toPartialEquiv.target ∩ φ.toPartialEquiv.symm ⁻¹' ball (endpointCoord j 0) ε := by
    apply hball
    rw [mem_ball, Prod.dist_eq]
    refine max_lt ?_ ?_
    · change dist (t : ℝ) ((0 : I) : ℝ) < r
      rw [Real.dist_eq, show ((0 : I) : ℝ) = 0 from rfl, sub_zero, abs_of_nonneg t.2.1]
      linarith
    · rw [Real.dist_eq]
      linarith
  rw [trackG_eq T w t ht τ] at hin
  obtain ⟨htgt, hdist⟩ := hin
  have hqsrc := φ.toPartialEquiv.map_target htgt
  have hqf : φ.toPartialEquiv.symm (truncC3Map T w (Sum.inr ⟨(t,
      (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)), ht⟩)) ∈
      fSrc T (T.children 1 w).1 (junctionIndex T w j) := by
    rw [← hsrc]; exact hqsrc
  have hφq : fMap T (T.children 1 w).1 (junctionIndex T w j) ⟨_, hqf⟩ =
      truncC3Map T w (Sum.inr ⟨(t, (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
        (τ : loopCircle)), ht⟩) := by
    rw [← happ _ hqf]
    exact φ.toPartialEquiv.right_inv htgt
  -- the track as a parent patch point
  obtain ⟨hτI, p, htrack, hsmall, R, hR1, hR2, hx1, hx2⟩ :=
    track_port T w j t (htδ.trans hδc) τ (hτ.trans hδc) hloc
  have hchart : jChart T w j ⟨_, hqf⟩ =
      blockIn T 1 (T.children 1 w).1 (FiniteKinkPlumbing.localInclusion (T.sign 1 (T.children 1 w).1)
        (T.children 1 w).2 p) := by
    have h1 : fVal T (T.children 1 w).1 (fMap T (T.children 1 w).1 (junctionIndex T w j) ⟨_, hqf⟩) =
        jChart T w j ⟨_, hqf⟩ := rfl
    rw [← h1, hφq, truncC3Map_inr]
    exact htrack
  -- `q.1.im ≤ 0`
  have him : (φ.toPartialEquiv.symm (truncC3Map T w (Sum.inr ⟨(t,
      (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)), ht⟩))).1.im ≤ 0 := by
    rcases t.2.1.eq_or_lt with h0 | hpos
    · -- `t = 0`: the seam point
      have ht0 : t = 0 := Subtype.ext h0.symm
      subst ht0
      have hqs : ((⟨τ, 0⟩ : ℂ), (0 : ℂ)) ∈ jSW T w j := by
        change |τ - jTau j| < jEta T w j ∧ |(0 : ℝ)| < jEta T w j ∧ ‖(0 : ℂ)‖ < seamDelta T w
        refine ⟨hτ.trans_lt hδη, by rw [abs_zero]; exact hη, by simpa using seamDelta_pos T w⟩
      have hseam := seam_readout T w j τ hτI hqs ht
      have hsq : ((⟨τ, 0⟩ : ℂ), (0 : ℂ)) ∈ φ.toPartialEquiv.source := by rw [hsrc]; exact hqs
      rw [← hseam, ← happ _ hqs, φ.toPartialEquiv.left_inv hsq]
    · -- `t > 0`: a parent interior point
      have hx : FiniteKinkPlumbing.localInclusion (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 p ∈
          blockInterior (T.sign 1 (T.children 1 w).1) := by
        rw [localInclusion_interior_iff]
        have hlt : (1 - (t : ℝ)) / 8 < normalRadius := by norm_num [normalRadius]; linarith
        rcases hsmall with h | h
        · exact Or.inl (h.trans_lt hlt)
        · exact Or.inr (h.trans_lt hlt)
      exact (jChart_eq_parent_interior T w j rfl ⟨_, hqf⟩ _ hx hchart.symm).le
  -- the exact phase
  have hphase : (jPolarC (jNeg T w) j (φ.toPartialEquiv.symm (truncC3Map T w (Sum.inr ⟨(t,
      (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)), ht⟩)))).2 =
      (Real.pi / 2 : ℂ) := by
    have hc := (jChart_parent T w j ⟨_, hqf⟩ him).symm.trans hchart
    have hc' := (DistinguishedTorus.isEmbedding_blockIn T 1 (T.children 1 w).1).injective hc
    have hreg : diskPoint (T.sign 1 (T.children 1 w).1) (jLab T w j) p ∈ cReg (jLab T w j) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [dist_eq_norm, hx1, ActualC3NegativeCornerFormula.norm_smul_exp _ _ (by linarith [hR1, show (0:ℝ) < normalRadius by norm_num [normalRadius]])]
        exact hR1
      · rw [dist_eq_norm, hx1, ActualC3NegativeCornerFormula.norm_smul_exp _ _ (by linarith [hR1, show (0:ℝ) < normalRadius by norm_num [normalRadius]])]
        exact hR2
      · rw [hx2, ActualC3NegativeCornerFormula.norm_smul_exp _ _ (by linarith [t.2.2])]
        norm_num [normalRadius]
        linarith [t.2.1]
    have hcd : cdisk (T.sign 1 (T.children 1 w).1) (jLab T w j) ⟨_, hreg⟩ =
        FiniteKinkPlumbing.localInclusion (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 p :=
      cdisk_diskPoint (T.sign 1 (T.children 1 w).1) (jLab T w j) p hreg
    have hX : (⟨jDisk (jNeg T w) (center (jLab T w j)) (jPolarC (jNeg T w) j _), jPP_mem T w j hqf him⟩ :
        cReg (jLab T w j)) = ⟨_, hreg⟩ :=
      cdisk_injective (T.sign 1 (T.children 1 w).1) (jLab T w j) (hc'.trans hcd.symm)
    have hX' : jDisk (jNeg T w) (center (jLab T w j)) (jPolarC (jNeg T w) j _) =
        diskPoint (T.sign 1 (T.children 1 w).1) (jLab T w j) p := congrArg Subtype.val hX
    rw [← jDiskInv_jDisk (jNeg T w) (center (jLab T w j)) (jPolarC_OK (jNeg T w) j (jBox T w j) hqf)]
    change (jDiskInv (jNeg T w) (center (jLab T w j))
      (jDisk (jNeg T w) (center (jLab T w j)) (jPolarC (jNeg T w) j _))).2 = _
    rw [hX']
    have hR0 : 0 < R := lt_trans (by norm_num [normalRadius]) hR1
    have hρ0 : 0 < (1 - (t : ℝ)) / 8 := by linarith [htδ.trans hδc]
    exact jDiskInv_angles (jNeg T w) (center (jLab T w j)) _ hR0 hρ0 hx1 hx2
  exact ⟨hqf, hφq, him, hphase, hdist⟩

/-- The literal raw consumer, applied to the real producer. -/
theorem junctionLocalInverse_exact : junctionLocalInverseTarget :=
  junctionLocalInverseRaw junctionLocalInverseTarget_holds

end Poincare4D.ActualJunctionLocalInverse
#print axioms Poincare4D.ActualJunctionLocalInverse.junctionLocalInverseTarget_holds
