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

/-- Negative sign, LEFT piece. -/
theorem localCoordinates_true_left {L : ℝ} (h : L ≤ Real.pi / 2) :
    BoundaryPeriodicLocal.localCoordinates true (L, 0, 0) = (Real.pi / 2 - L, Real.pi / 2, Real.pi / 2) := by
  rw [localCoordinates_true_axis, BoundaryLocalFlowbox.graph_left h]
  ext <;> simp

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
  change LocalPlumbingRetraction.homotopyAmbient GlobalPlumbingRetraction.C
    (t, ((LocalPlumbingBoundary.firstRadius normalRadius sg) • (Circle.exp θ₁ : ℂ),
      (LocalPlumbingBoundary.secondRadius normalRadius sg) • (Circle.exp θ₂ : ℂ))) = _
  simp only [LocalPlumbingBoundary.firstRadius, LocalPlumbingBoundary.secondRadius]
  rcases le_total 0 sg with hsg | hsg
  · have e1 : max sg 0 = sg := max_eq_left hsg
    have e2 : max (-sg) 0 = 0 := max_eq_right (by linarith)
    have hq : 0 < normalRadius + sg := by norm_num [normalRadius]; linarith
    have n1 : ‖(normalRadius + max sg 0) • (Circle.exp θ₁ : ℂ)‖ = normalRadius + sg := by
      rw [e1]; exact norm_smul_exp _ _ hq.le
    have n2 : ‖(normalRadius + max (-sg) 0) • (Circle.exp θ₂ : ℂ)‖ = normalRadius := by
      rw [e2, add_zero]; exact norm_smul_exp _ _ (by norm_num [normalRadius])
    have hc1 : LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C (normalRadius + sg) normalRadius =
        2 * sg / (normalRadius + sg) := by
      have hpos : 0 ≤ 2 * sg / (normalRadius + sg) := div_nonneg (by linarith) hq.le
      have hle : 2 * sg / (normalRadius + sg) ≤ 1 := (div_le_iff₀ hq).mpr (by norm_num [normalRadius]; linarith)
      have hform : GlobalPlumbingRetraction.C * (normalRadius + sg - normalRadius) / (normalRadius + sg) =
          2 * sg / (normalRadius + sg) := by
        norm_num [GlobalPlumbingRetraction.C, normalRadius, portRadius]
      simp only [LocalPlumbingRetraction.coefficient]
      rw [hform, max_eq_right hpos, min_eq_right hle]
    have hc2 : LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C normalRadius (normalRadius + sg) = 0 := by
      have hn : GlobalPlumbingRetraction.C * (normalRadius - (normalRadius + sg)) / normalRadius ≤ 0 := by
        norm_num [GlobalPlumbingRetraction.C, normalRadius, portRadius]; linarith
      simp only [LocalPlumbingRetraction.coefficient]
      rw [max_eq_left hn]
      norm_num
    simp only [LocalPlumbingRetraction.homotopyAmbient, AffineMap.lineMap_apply_module,
      LocalPlumbingRetraction.retractionAmbient, LocalPlumbingRetraction.scaled,
      Prod.fst_swap, Prod.snd_swap, n1, n2, hc1, hc2, e1, e2]
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_smul,
      ← add_smul, zero_smul, smul_zero, add_zero, mul_zero] <;> congr 1
    · field_simp
      norm_num [normalRadius]
      ring
    · norm_num [normalRadius]
      ring
  · have e1 : max sg 0 = 0 := max_eq_right hsg
    have e2 : max (-sg) 0 = -sg := max_eq_left (by linarith)
    have hq : 0 < normalRadius - sg := by norm_num [normalRadius]; linarith
    have n1 : ‖(normalRadius + max sg 0) • (Circle.exp θ₁ : ℂ)‖ = normalRadius := by
      rw [e1, add_zero]; exact norm_smul_exp _ _ (by norm_num [normalRadius])
    have n2 : ‖(normalRadius + max (-sg) 0) • (Circle.exp θ₂ : ℂ)‖ = normalRadius - sg := by
      rw [e2, ← sub_eq_add_neg]; exact norm_smul_exp _ _ hq.le
    have hc1 : LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C normalRadius (normalRadius - sg) = 0 := by
      have hn : GlobalPlumbingRetraction.C * (normalRadius - (normalRadius - sg)) / normalRadius ≤ 0 := by
        norm_num [GlobalPlumbingRetraction.C, normalRadius, portRadius]; linarith
      simp only [LocalPlumbingRetraction.coefficient]
      rw [max_eq_left hn]
      norm_num
    have hc2 : LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C (normalRadius - sg) normalRadius =
        2 * (-sg) / (normalRadius - sg) := by
      have hpos : 0 ≤ 2 * (-sg) / (normalRadius - sg) := div_nonneg (by linarith) hq.le
      have hle : 2 * (-sg) / (normalRadius - sg) ≤ 1 := (div_le_iff₀ hq).mpr (by norm_num [normalRadius]; linarith)
      have hform : GlobalPlumbingRetraction.C * (normalRadius - sg - normalRadius) / (normalRadius - sg) =
          2 * (-sg) / (normalRadius - sg) := by
        norm_num [GlobalPlumbingRetraction.C, normalRadius, portRadius]
        ring
      simp only [LocalPlumbingRetraction.coefficient]
      rw [hform, max_eq_right hpos, min_eq_right hle]
    simp only [LocalPlumbingRetraction.homotopyAmbient, AffineMap.lineMap_apply_module,
      LocalPlumbingRetraction.retractionAmbient, LocalPlumbingRetraction.scaled,
      Prod.fst_swap, Prod.snd_swap, n1, n2, hc1, hc2, e1, e2]
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_smul,
      ← add_smul, zero_smul, smul_zero, add_zero, mul_zero] <;> congr 1
    · norm_num [normalRadius]
      ring
    · field_simp
      norm_num [normalRadius]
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
