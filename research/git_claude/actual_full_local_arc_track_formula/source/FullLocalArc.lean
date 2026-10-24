import FullLocalArcTarget
import NegativeCorner

/-! # CL-RESUME-FULL-LOCAL-ARC-FORMULA: the proof

This is my `CornerFormula`/`NegativeCorner` chain with the radial parameter replaced by the WHOLE closed arc, and with
GENERIC `σ` and arbitrary circle phases.
1. **Core circle (`original_coreCircle_arc`).**
   - `coreCircle_apply` and `periodicFamily_interval` reduce to `closedPath = Path.trans`.
   - For `τ ≤ 1/2`, INCLUDING `τ = 1/2`, this is the first half at `2τ`: `localBoundaryPoint`, whose ambient value is
     `polarMap (localCoordinates s (longitudinal s (2τ), 0, 0))`. Here `longitudinal s (2τ)` is `arcLongitudinal s τ`
     by definition.
2. **Attach (`original_attach_arc`).** `explicitAttach_core_eq_block` and `circleCoordinate ∘ circleCoordinate.symm = id`.
3. **Generic SDR (`generic_track`).** For ANY `σ` with `|σ| ≤ 1/8` and ANY phases, `polarMap (σ, θ₁, θ₂)` has radii
   `(1/8 + max σ 0, 1/8 + max (-σ) 0)`. The clipped SDR `homotopyAmbient C` (`C = 2`) has coefficients
   `(2σ/(1/8+σ), 0)` for `σ ≥ 0` and `(0, -2σ/(1/8-σ))` for `σ ≤ 0`. This gives the displayed radii.
4. **Bound.** `|σ| ≤ 1/8` on the arc, for both signs, from the ORIGINAL `localCoordinates`: positive `σ = -L`; negative
   `σ = (graph L - L)/2` on the three graph branches.
5. **Pieces.** The positive axis is computed for EVERY `L`. The negative axis uses my `localCoordinates_true_axis` with the
   ORIGINAL `graph_left`/`graph_middle`/`graph_right`. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFullLocalArcFormula
open Set Metric Topology unitInterval
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ThreeStageMeridian (explicitAttach_core_eq_block)
open ActualThirdCoreTrack (thirdCoreTrack)
open ActualC3NegativeCornerFormula (norm_smul_exp localCoordinates_true_axis)

theorem gap_eq : BoundaryPeriodicLocal.gap = 1/8 := by
  norm_num [BoundaryPeriodicLocal.gap, portRadius, normalRadius]

/-! ### The arc parameters and the actual pieces -/

theorem left_false : BoundaryPeriodicLocal.leftParameter false = -1/8 := by
  simp only [BoundaryPeriodicLocal.leftParameter, Bool.false_eq_true, ↓reduceIte, gap_eq]
  norm_num

theorem right_false : BoundaryPeriodicLocal.rightParameter false = 1/8 := by
  simp only [BoundaryPeriodicLocal.rightParameter, Bool.false_eq_true, ↓reduceIte, gap_eq]

theorem left_true : BoundaryPeriodicLocal.leftParameter true = Real.pi / 2 - 1/8 := by
  simp only [BoundaryPeriodicLocal.leftParameter, ↓reduceIte, gap_eq]

theorem right_true : BoundaryPeriodicLocal.rightParameter true = 3 * Real.pi / 2 + 1/8 := by
  simp only [BoundaryPeriodicLocal.rightParameter, ↓reduceIte, gap_eq]

/-- Positive sign: ONE piece, for every `L`. -/
theorem localCoordinates_false_axis (L : ℝ) :
    BoundaryPeriodicLocal.localCoordinates false (L, 0, 0) = (-L, Real.pi / 2, Real.pi / 2) := by
  change BoundaryPeriodicLocal.angleMap false (-L, Real.pi/2+0/2, 0) = _
  ext <;> simp [BoundaryPeriodicLocal.angleMap, BoundaryPeriodicLocal.epsilon,
    BoundaryPeriodicLocal.phaseConstant]
  ring

/-- Negative sign, LEFT piece. -/
theorem localCoordinates_true_left {L : ℝ} (h : L ≤ Real.pi / 2) :
    BoundaryPeriodicLocal.localCoordinates true (L, 0, 0) = (Real.pi / 2 - L, Real.pi / 2, Real.pi / 2) := by
  rw [localCoordinates_true_axis, BoundaryLocalFlowbox.graph_left h]
  ext <;> simp
  ring

/-- Negative sign, MIDDLE piece. -/
theorem localCoordinates_true_middle {L : ℝ} (h1 : Real.pi / 2 ≤ L) (h2 : L ≤ 3 * Real.pi / 2) :
    BoundaryPeriodicLocal.localCoordinates true (L, 0, 0) = (0, L, L) := by
  rw [localCoordinates_true_axis, BoundaryLocalFlowbox.graph_middle h1 h2]
  ext <;> simp

/-- Negative sign, RIGHT piece. -/
theorem localCoordinates_true_right {L : ℝ} (h : 3 * Real.pi / 2 ≤ L) :
    BoundaryPeriodicLocal.localCoordinates true (L, 0, 0) =
      (3 * Real.pi / 2 - L, 3 * Real.pi / 2, 3 * Real.pi / 2) := by
  rw [localCoordinates_true_axis, BoundaryLocalFlowbox.graph_right h]
  ext <;> simp
  ring

theorem arcLongitudinal_eq (s : Bool) (τ : ℝ) :
    arcLongitudinal s τ = 2 * τ * (BoundaryPeriodicLocal.rightParameter s - BoundaryPeriodicLocal.leftParameter s) +
      BoundaryPeriodicLocal.leftParameter s := by
  simp only [arcLongitudinal, AffineMap.lineMap_apply_ring']

/-- **The arc stays in the closed local box** `|σ| ≤ gap = 1/8`, for both signs. -/
theorem sigma_bound (s : Bool) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) (1/2)) : |(arcCoordinates s τ).1| ≤ 1/8 := by
  have h0 := hτ.1
  have h1 := hτ.2
  cases s with
  | false =>
    have hL := arcLongitudinal_eq false τ
    rw [left_false, right_false] at hL
    simp only [arcCoordinates, localCoordinates_false_axis]
    rw [abs_le]
    constructor <;> nlinarith
  | true =>
    have hL := arcLongitudinal_eq true τ
    rw [left_true, right_true] at hL
    have hπ := Real.pi_pos
    have hlo : Real.pi / 2 - 1/8 ≤ arcLongitudinal true τ := by rw [hL]; nlinarith
    have hhi : arcLongitudinal true τ ≤ 3 * Real.pi / 2 + 1/8 := by rw [hL]; nlinarith
    simp only [arcCoordinates]
    by_cases ha : arcLongitudinal true τ ≤ Real.pi / 2
    · rw [localCoordinates_true_left ha, abs_le]
      constructor <;> linarith
    · by_cases hb : arcLongitudinal true τ ≤ 3 * Real.pi / 2
      · rw [localCoordinates_true_middle (le_of_lt (not_le.mp ha)) hb]
        norm_num
      · rw [localCoordinates_true_right (le_of_lt (not_le.mp hb)), abs_le]
        constructor <;> linarith

/-! ### The original attach map on the whole closed arc -/

/-- The polar point of ANY local coordinate with `|σ| ≤ 1/8` lies in the closed cross. -/
theorem polar_mem (q : BoundaryPeriodicLocal.Coordinates) (h : |q.1| ≤ 1/8) :
    BoundaryPeriodicLocal.polarMap q ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  obtain ⟨sg, θ₁, θ₂⟩ := q
  have hb := abs_le.mp h
  rcases le_total 0 sg with hsg | hsg
  · have e1 : max sg 0 = sg := max_eq_left hsg
    have e2 : max (-sg) 0 = 0 := max_eq_right (by linarith)
    left
    refine ⟨?_, ?_⟩
    · change ‖LocalPlumbingBoundary.firstRadius normalRadius sg • (Circle.exp θ₁ : ℂ)‖ ≤ portRadius
      rw [norm_smul_exp _ _ (by simp only [LocalPlumbingBoundary.firstRadius, e1]; norm_num [normalRadius]; linarith)]
      simp only [LocalPlumbingBoundary.firstRadius, e1]
      norm_num [normalRadius, portRadius]
      linarith [hb.2]
    · change ‖LocalPlumbingBoundary.secondRadius normalRadius sg • (Circle.exp θ₂ : ℂ)‖ ≤ normalRadius
      rw [norm_smul_exp _ _ (by simp only [LocalPlumbingBoundary.secondRadius, e2]; norm_num [normalRadius])]
      simp only [LocalPlumbingBoundary.secondRadius, e2, add_zero, le_refl]
  · have e1 : max sg 0 = 0 := max_eq_right hsg
    have e2 : max (-sg) 0 = -sg := max_eq_left (by linarith)
    right
    refine ⟨?_, ?_⟩
    · change ‖LocalPlumbingBoundary.firstRadius normalRadius sg • (Circle.exp θ₁ : ℂ)‖ ≤ normalRadius
      rw [norm_smul_exp _ _ (by simp only [LocalPlumbingBoundary.firstRadius, e1]; norm_num [normalRadius])]
      simp only [LocalPlumbingBoundary.firstRadius, e1, add_zero, le_refl]
    · change ‖LocalPlumbingBoundary.secondRadius normalRadius sg • (Circle.exp θ₂ : ℂ)‖ ≤ portRadius
      rw [norm_smul_exp _ _ (by simp only [LocalPlumbingBoundary.secondRadius, e2]; norm_num [normalRadius]; linarith)]
      simp only [LocalPlumbingBoundary.secondRadius, e2]
      norm_num [normalRadius, portRadius]
      linarith [hb.1]

/-- The time-zero patch point on the arc. -/
def arcPatch (s : Bool) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) (1/2)) : GlobalSelfPlumbing.LocalPatch s :=
  (KinkyPlumbing.closedPlumbingHomeomorph s (by norm_num : normalRadius ≤ portRadius)).symm
    ⟨BoundaryPeriodicLocal.polarMap (arcCoordinates s τ), polar_mem _ (sigma_bound s τ hτ)⟩

theorem arc_realization (s : Bool) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) (1/2)) :
    KinkyPlumbing.closedRealization s (by norm_num : normalRadius ≤ portRadius) (arcPatch s τ hτ) =
      BoundaryPeriodicLocal.polarMap (arcCoordinates s τ) :=
  congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph s
    (by norm_num : normalRadius ≤ portRadius)).apply_symm_apply _)

/-- **The ORIGINAL periodic core circle on the whole closed arc** `0 ≤ τ ≤ 1/2`, both signs. -/
theorem original_coreCircle_arc (s : Bool) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) (1/2)) :
    (BoundaryPeriodicFamily.coreCircle s ((τ : ℝ) : loopCircle) : GlobalSelfPlumbing.Space s) =
      GlobalSelfPlumbing.localInclusion s (arcPatch s τ hτ) := by
  have ht : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, by linarith [hτ.2]⟩
  have h2 : 2 * τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  rw [show ((τ : ℝ) : loopCircle) = (((⟨τ, ht⟩ : I) : ℝ) : loopCircle) from rfl,
    BoundaryPeriodicFamily.coreCircle_apply, BoundaryPeriodicFamily.periodicFamily_interval]
  unfold ParametricCirclePasting.closedPath
  rw [Path.trans_apply, dite_eq_left (show ((⟨τ, ht⟩ : I) : ℝ) ≤ 1/2 from hτ.2)]
  have heq : (⟨2 * ((⟨τ, ht⟩ : I) : ℝ), by
      constructor <;> linarith [hτ.1, hτ.2]⟩ : I) = ⟨2 * τ, h2⟩ := Subtype.ext rfl
  rw [heq]
  apply congrArg (GlobalSelfPlumbing.localInclusion s)
  apply (KinkyPlumbing.closedPlumbingHomeomorph s (by norm_num : normalRadius ≤ portRadius)).injective
  dsimp only [GlobalPlumbingBoundaryLoop.localBoundaryPoint]
  rw [Homeomorph.apply_symm_apply]
  unfold arcPatch
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  change BoundaryPeriodicLocal.polarMap (BoundaryPeriodicLocal.localCoordinates s
    (BoundaryPeriodicLocal.longitudinal s ⟨2 * τ, h2⟩, 0, 0)) = _
  rfl

/-- **The ORIGINAL attach map on the whole closed arc.** -/
theorem original_attach_arc {n : ℕ} (sign : Fin n → Bool) (m : ℕ) (k : Fin n) (τ : ℝ)
    (hτ : τ ∈ Icc (0 : ℝ) (1/2)) :
    CoreFramedTubeBridge.explicitAttachMap sign (fun _ => m) k
      ((FiniteOuterCoordinates.circleCoordinate m).symm ((τ : ℝ) : loopCircle), GlobalPlumbingCore.normalZero) =
      FiniteKinkPlumbing.localInclusion sign k (arcPatch (sign k) τ hτ) := by
  rw [explicitAttach_core_eq_block]
  simp only [Homeomorph.apply_symm_apply]
  rw [original_coreCircle_arc (sign k) τ hτ]
  rfl

/-! ### The actual SDR for GENERIC `σ` and arbitrary phases -/

/-- **The clipped SDR on ANY local boundary point** with `|σ| ≤ 1/8`. -/
theorem generic_track (t : I) (q : BoundaryPeriodicLocal.Coordinates) (h : |q.1| ≤ 1/8) :
    LocalPlumbingRetraction.homotopyAmbient GlobalPlumbingRetraction.C (t, BoundaryPeriodicLocal.polarMap q) =
      (((1 - (t : ℝ)) / 8 + (1 + (t : ℝ)) * max q.1 0) • (Circle.exp q.2.1 : ℂ),
       ((1 - (t : ℝ)) / 8 + (1 + (t : ℝ)) * max (-q.1) 0) • (Circle.exp q.2.2 : ℂ)) := by
  obtain ⟨sg, θ₁, θ₂⟩ := q
  have hb := abs_le.mp h
  have hC : GlobalPlumbingRetraction.C = 2 := by
    norm_num [GlobalPlumbingRetraction.C, normalRadius, portRadius]
  have hn : (normalRadius : ℝ) = 1/8 := rfl
  change LocalPlumbingRetraction.homotopyAmbient GlobalPlumbingRetraction.C
    (t, ((LocalPlumbingBoundary.firstRadius normalRadius sg) • (Circle.exp θ₁ : ℂ),
      (LocalPlumbingBoundary.secondRadius normalRadius sg) • (Circle.exp θ₂ : ℂ))) =
    (((1 - (t : ℝ)) / 8 + (1 + (t : ℝ)) * max sg 0) • (Circle.exp θ₁ : ℂ),
       ((1 - (t : ℝ)) / 8 + (1 + (t : ℝ)) * max (-sg) 0) • (Circle.exp θ₂ : ℂ))
  simp only [LocalPlumbingBoundary.firstRadius, LocalPlumbingBoundary.secondRadius, hn]
  rcases le_total 0 sg with hsg | hsg
  · simp only [max_eq_left hsg, max_eq_right (show -sg ≤ 0 by linarith), mul_zero, add_zero]
    have hq : 0 < 1/8 + sg := by linarith
    have n1 : ‖(1/8 + sg) • (Circle.exp θ₁ : ℂ)‖ = 1/8 + sg := norm_smul_exp _ _ hq.le
    have n2 : ‖(1/8 : ℝ) • (Circle.exp θ₂ : ℂ)‖ = 1/8 := norm_smul_exp _ _ (by norm_num)
    have hc1 : LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C (1/8 + sg) (1/8) =
        2 * sg / (1/8 + sg) := by
      have hpos : 0 ≤ 2 * sg / (1/8 + sg) := div_nonneg (by linarith) hq.le
      have hle : 2 * sg / (1/8 + sg) ≤ 1 := (div_le_iff₀ hq).mpr (by linarith [hb.2])
      simp only [LocalPlumbingRetraction.coefficient, hC]
      rw [show (2 : ℝ) * (1/8 + sg - 1/8) / (1/8 + sg) = 2 * sg / (1/8 + sg) by ring,
        max_eq_right hpos, min_eq_right hle]
    have hc2 : LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C (1/8) (1/8 + sg) = 0 := by
      simp only [LocalPlumbingRetraction.coefficient, hC]
      rw [max_eq_left (show (2 : ℝ) * (1/8 - (1/8 + sg)) / (1/8) ≤ 0 by linarith)]
      norm_num
    have hR : LocalPlumbingRetraction.retractionAmbient GlobalPlumbingRetraction.C
        ((1/8 + sg) • (Circle.exp θ₁ : ℂ), (1/8 : ℝ) • (Circle.exp θ₂ : ℂ)) =
        ((2 * sg) • (Circle.exp θ₁ : ℂ), 0) := by
      apply Prod.ext
      · change LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C
          ‖(1/8 + sg) • (Circle.exp θ₁ : ℂ)‖ ‖(1/8 : ℝ) • (Circle.exp θ₂ : ℂ)‖ • ((1/8 + sg) • (Circle.exp θ₁ : ℂ)) =
          (2 * sg) • (Circle.exp θ₁ : ℂ)
        rw [n1, n2, hc1, smul_smul, div_mul_cancel₀ _ hq.ne']
      · change LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C
          ‖(1/8 : ℝ) • (Circle.exp θ₂ : ℂ)‖ ‖(1/8 + sg) • (Circle.exp θ₁ : ℂ)‖ • ((1/8 : ℝ) • (Circle.exp θ₂ : ℂ)) = 0
        rw [n1, n2, hc2, zero_smul]
    rw [LocalPlumbingRetraction.homotopyAmbient, AffineMap.lineMap_apply_module, hR]
    apply Prod.ext
    · change (1 - (t : ℝ)) • ((1/8 + sg) • (Circle.exp θ₁ : ℂ)) + (t : ℝ) • ((2 * sg) • (Circle.exp θ₁ : ℂ)) = _
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1
      ring
    · change (1 - (t : ℝ)) • ((1/8 : ℝ) • (Circle.exp θ₂ : ℂ)) + (t : ℝ) • (0 : ℂ) = _
      rw [smul_zero, add_zero, smul_smul]
      congr 1
      ring
  · simp only [max_eq_right hsg, max_eq_left (show 0 ≤ -sg by linarith), mul_zero, add_zero]
    have hq : 0 < 1/8 + -sg := by linarith
    have n1 : ‖(1/8 : ℝ) • (Circle.exp θ₁ : ℂ)‖ = 1/8 := norm_smul_exp _ _ (by norm_num)
    have n2 : ‖(1/8 + -sg) • (Circle.exp θ₂ : ℂ)‖ = 1/8 + -sg := norm_smul_exp _ _ hq.le
    have hc1 : LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C (1/8) (1/8 + -sg) = 0 := by
      simp only [LocalPlumbingRetraction.coefficient, hC]
      rw [max_eq_left (show (2 : ℝ) * (1/8 - (1/8 + -sg)) / (1/8) ≤ 0 by linarith)]
      norm_num
    have hc2 : LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C (1/8 + -sg) (1/8) =
        2 * (-sg) / (1/8 + -sg) := by
      have hpos : 0 ≤ 2 * (-sg) / (1/8 + -sg) := div_nonneg (by linarith) hq.le
      have hle : 2 * (-sg) / (1/8 + -sg) ≤ 1 := (div_le_iff₀ hq).mpr (by linarith [hb.1])
      simp only [LocalPlumbingRetraction.coefficient, hC]
      rw [show (2 : ℝ) * (1/8 + -sg - 1/8) / (1/8 + -sg) = 2 * (-sg) / (1/8 + -sg) by ring,
        max_eq_right hpos, min_eq_right hle]
    have hR : LocalPlumbingRetraction.retractionAmbient GlobalPlumbingRetraction.C
        ((1/8 : ℝ) • (Circle.exp θ₁ : ℂ), (1/8 + -sg) • (Circle.exp θ₂ : ℂ)) =
        (0, (2 * (-sg)) • (Circle.exp θ₂ : ℂ)) := by
      apply Prod.ext
      · change LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C
          ‖(1/8 : ℝ) • (Circle.exp θ₁ : ℂ)‖ ‖(1/8 + -sg) • (Circle.exp θ₂ : ℂ)‖ • ((1/8 : ℝ) • (Circle.exp θ₁ : ℂ)) = 0
        rw [n1, n2, hc1, zero_smul]
      · change LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C
          ‖(1/8 + -sg) • (Circle.exp θ₂ : ℂ)‖ ‖(1/8 : ℝ) • (Circle.exp θ₁ : ℂ)‖ • ((1/8 + -sg) • (Circle.exp θ₂ : ℂ)) =
          (2 * (-sg)) • (Circle.exp θ₂ : ℂ)
        rw [n1, n2, hc2, smul_smul, div_mul_cancel₀ _ hq.ne']
    rw [LocalPlumbingRetraction.homotopyAmbient, AffineMap.lineMap_apply_module, hR]
    apply Prod.ext
    · change (1 - (t : ℝ)) • ((1/8 : ℝ) • (Circle.exp θ₁ : ℂ)) + (t : ℝ) • (0 : ℂ) = _
      rw [smul_zero, add_zero, smul_smul]
      congr 1
      ring
    · change (1 - (t : ℝ)) • ((1/8 + -sg) • (Circle.exp θ₂ : ℂ)) + (t : ℝ) • ((2 * (-sg)) • (Circle.exp θ₂ : ℂ)) = _
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1
      ring

/-! ### The frozen targets -/

/-- **The main target holds**: the exact SDR polar formula on the whole closed arc, both signs. -/
theorem fullLocalArcTarget_holds : fullLocalArcTarget := by
  intro T w τ hτ t
  let negative := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
  refine ⟨GlobalPlumbingRetraction.localHomotopy negative (t, arcPatch negative τ hτ), ?_, ?_⟩
  · unfold thirdCoreTrack
    rw [original_attach_arc _ _ _ τ hτ, FiniteKinkRetraction.homotopyFun_local]
  · change ((KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius)
      (GlobalPlumbingRetraction.localHomotopy negative (t, arcPatch negative τ hτ))) :
        KinkyPlumbing.Ambient) = _
    rw [GlobalPlumbingRetraction.localHomotopy, Homeomorph.apply_symm_apply]
    change LocalPlumbingRetraction.homotopyAmbient GlobalPlumbingRetraction.C
      (t, KinkyPlumbing.closedRealization negative _ (arcPatch negative τ hτ)) = _
    rw [arc_realization]
    exact generic_track t _ (sigma_bound negative τ hτ)

/-- **The pieces target holds.** -/
theorem localArcPiecesTarget_holds : localArcPiecesTarget :=
  ⟨left_false, right_false, localCoordinates_false_axis, left_true, right_true,
    fun _ h => localCoordinates_true_left h, fun _ h1 h2 => localCoordinates_true_middle h1 h2,
    fun _ h => localCoordinates_true_right h, sigma_bound⟩

/-- **The frozen full target holds.** -/
theorem fullLocalArcFormulaTarget_holds : fullLocalArcFormulaTarget :=
  ⟨fullLocalArcTarget_holds, localArcPiecesTarget_holds⟩

/-- The frozen literal raw consumer, applied to the real producer. -/
theorem fullLocalArcFormula_exact : fullLocalArcFormulaTarget :=
  fullLocalArcFormulaExactRaw fullLocalArcFormulaTarget_holds

end Poincare4D.ActualFullLocalArcFormula
#print axioms Poincare4D.ActualFullLocalArcFormula.fullLocalArcFormulaTarget_holds
