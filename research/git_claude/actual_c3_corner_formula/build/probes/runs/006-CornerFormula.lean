import CornerTarget

/-! # Stage 1 proof: the exact two-sided positive-sign formula of the ORIGINAL track

This is root's radial chain (`ThirdCoreRadialSource.lean` / `ThirdCoreRadialFormula.lean`, `2d055245d`), extended
for the POSITIVE sign from `1/8 < r` to the whole interval `0 < r < 1/4`, through BOTH branches of every `max`.
1. **Local time.** `radialLocalTime false r = 4r`, which lies in `[0, 1]` (`gap = 1/8`).
2. **Original core circle.** At `radialSource`, the ORIGINAL periodic core circle is
   `polarMap (localCoordinates (longitudinal …))`. With `localCoordinates (r - 1/8, 0, 0) = (1/8 - r, facePuncture)`,
   this is `cornerAmbient r`: the radii `(1/8 + max (1/8-r) 0, 1/8 + max (r-1/8) 0)` on the original crossing angles.
3. **Original attach map.** `explicitAttach_core_eq_block` carries this to the ORIGINAL attach map, as in root's
   `original_attach_radial`.
4. **SDR.** The actual SDR `homotopyFun_local` / `localHomotopy` gives the clipped ambient homotopy
   `homotopyAmbient C` (`C = 2`). Its coefficients are computed on each side of `r = 1/8`:
   - `r ≤ 1/8`: radii `(1/4 - r, 1/8)`, coefficients `(2(1/8-r)/(1/4-r), 0)`;
   - `r ≥ 1/8`: radii `(1/8, r)`, coefficients `(0, 2(r-1/8)/r)`.
   In both cases this gives `cornerRadii (t, r)`. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualC3CornerFormula
open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ThreeStageMeridian
open ActualThirdCoreTrack (thirdCoreTrack radialSource crossingAngles radialLocalTime radialLongitudinal)

/-- The time-zero radii: the polar radii at `s = 1/8 - r`. -/
def cornerStart (r : ℝ) : ℝ × ℝ := (1/8 + max (1/8 - r) 0, 1/8 + max (r - 1/8) 0)

/-- The time-zero ambient point on the original crossing angles. -/
def cornerAmbient (r : ℝ) : KinkyPlumbing.Ambient :=
  ((cornerStart r).1 • ((crossingAngles false).1 : ℂ), (cornerStart r).2 • ((crossingAngles false).2 : ℂ))

theorem norm_real_smul_circle (a : ℝ) (u : Circle) (ha : 0 ≤ a) : ‖a • (u : ℂ)‖ = a := by
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_nonneg ha]

theorem cornerAmbient_mem (r : ℝ) (h0 : 0 < r) (h1 : r < 1/4) :
    cornerAmbient r ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  rcases le_total r (1/8) with hr | hr
  · left
    have e1 : max (1/8 - r) 0 = 1/8 - r := max_eq_left (by linarith)
    have e2 : max (r - 1/8) 0 = 0 := max_eq_right (by linarith)
    refine ⟨?_, ?_⟩
    · change ‖(cornerStart r).1 • ((crossingAngles false).1 : ℂ)‖ ≤ portRadius
      rw [norm_real_smul_circle _ _ (by simp only [cornerStart, e1]; linarith)]
      simp only [cornerStart, e1]; norm_num [portRadius]; linarith
    · change ‖(cornerStart r).2 • ((crossingAngles false).2 : ℂ)‖ ≤ normalRadius
      rw [norm_real_smul_circle _ _ (by simp only [cornerStart, e2]; norm_num)]
      simp only [cornerStart, e2]; norm_num [normalRadius]
  · right
    have e1 : max (1/8 - r) 0 = 0 := max_eq_right (by linarith)
    have e2 : max (r - 1/8) 0 = r - 1/8 := max_eq_left (by linarith)
    refine ⟨?_, ?_⟩
    · change ‖(cornerStart r).1 • ((crossingAngles false).1 : ℂ)‖ ≤ normalRadius
      rw [norm_real_smul_circle _ _ (by simp only [cornerStart, e1]; norm_num)]
      simp only [cornerStart, e1]; norm_num [normalRadius]
    · change ‖(cornerStart r).2 • ((crossingAngles false).2 : ℂ)‖ ≤ portRadius
      rw [norm_real_smul_circle _ _ (by simp only [cornerStart, e2]; linarith)]
      simp only [cornerStart, e2]; norm_num [portRadius]; linarith

/-- The time-zero patch point, for any sign (the ambient formula uses the positive crossing angles). -/
def cornerPatch (negative : Bool) (r : ℝ) (h0 : 0 < r) (h1 : r < 1/4) : GlobalSelfPlumbing.LocalPatch negative :=
  (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).symm
    ⟨cornerAmbient r, cornerAmbient_mem r h0 h1⟩

theorem corner_realization (negative : Bool) (r : ℝ) (h0 : 0 < r) (h1 : r < 1/4) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (cornerPatch negative r h0 h1) = cornerAmbient r :=
  congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).apply_symm_apply _)

/-- Positive sign: the ORIGINAL local time is `4r`. -/
theorem radialLocalTime_pos (r : ℝ) : radialLocalTime false r = 4 * r := by
  simp only [radialLocalTime, radialLongitudinal, BoundaryPeriodicLocal.leftParameter,
    BoundaryPeriodicLocal.rightParameter, Bool.false_eq_true, ↓reduceIte, BoundaryPeriodicLocal.gap]
  norm_num [normalRadius, portRadius]
  ring

theorem radialLocalTime_mem_pos (r : ℝ) (h0 : 0 < r) (h1 : r < 1/4) : radialLocalTime false r ∈ Icc (0 : ℝ) 1 := by
  rw [radialLocalTime_pos]
  constructor <;> linarith

theorem longitudinal_radialTime_pos (r : ℝ) (hm : radialLocalTime false r ∈ Icc (0 : ℝ) 1) :
    BoundaryPeriodicLocal.longitudinal false ⟨radialLocalTime false r, hm⟩ = radialLongitudinal false r := by
  have hd := (sub_pos.mpr (BoundaryPeriodicLocal.left_lt_right false)).ne'
  simp only [BoundaryPeriodicLocal.longitudinal, AffineMap.lineMap_apply_ring', radialLocalTime]
  field_simp
  ring

/-- Positive sign: no graph branch, so this holds for EVERY `r`. -/
theorem localCoordinates_pos (r : ℝ) :
    BoundaryPeriodicLocal.localCoordinates false (radialLongitudinal false r, 0, 0) =
      (1/8-r, (facePuncture false).1, (facePuncture false).2) := by
  change BoundaryPeriodicLocal.angleMap false (-(0+r-1/8), Real.pi/2+0/2, 0) = _
  ext <;> simp [BoundaryPeriodicLocal.angleMap, BoundaryPeriodicLocal.epsilon,
    BoundaryPeriodicLocal.phaseConstant, facePuncture] <;> ring

/-- The ORIGINAL polar map through BOTH `max` branches. -/
theorem polarMap_corner (r : ℝ) :
    BoundaryPeriodicLocal.polarMap (1/8-r, (facePuncture false).1, (facePuncture false).2) = cornerAmbient r := by
  have hneg : -(1/8 - r) = r - 1/8 := by ring
  simp only [BoundaryPeriodicLocal.polarMap, LocalPlumbingBoundary.firstRadius,
    LocalPlumbingBoundary.secondRadius, hneg, cornerAmbient, cornerStart, crossingAngles]

/-- **The ORIGINAL periodic core circle at the original `radialSource` parameter**, positive sign, `0 < r < 1/4`. -/
theorem original_coreCircle_corner (negative : Bool) (h : negative = false) (r : ℝ) (h0 : 0 < r) (h1 : r < 1/4) :
    (BoundaryPeriodicFamily.coreCircle negative
      ((radialLocalTime negative r / 2 : ℝ) : loopCircle) : GlobalSelfPlumbing.Space negative) =
      GlobalSelfPlumbing.localInclusion negative (cornerPatch negative r h0 h1) := by
  subst h
  have hm := radialLocalTime_mem_pos r h0 h1
  have ht : radialLocalTime false r / 2 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hm.1, hm.2]
  rw [show ((radialLocalTime false r / 2 : ℝ) : loopCircle) =
      (((⟨radialLocalTime false r / 2, ht⟩ : I) : ℝ) : loopCircle) from rfl,
    BoundaryPeriodicFamily.coreCircle_apply, BoundaryPeriodicFamily.periodicFamily_interval]
  unfold ParametricCirclePasting.closedPath
  rw [Path.trans_apply, dite_eq_left (show ((⟨radialLocalTime false r / 2, ht⟩ : I) : ℝ) ≤ 1/2 by
    change radialLocalTime false r / 2 ≤ 1/2
    linarith [hm.2])]
  have heq : (⟨2 * ((⟨radialLocalTime false r / 2, ht⟩ : I) : ℝ), by
      constructor <;> linarith [hm.1, hm.2]⟩ : I) = ⟨radialLocalTime false r, hm⟩ :=
    Subtype.ext (by change 2*(radialLocalTime false r/2)=radialLocalTime false r; ring)
  rw [heq]
  apply congrArg (GlobalSelfPlumbing.localInclusion false)
  apply (KinkyPlumbing.closedPlumbingHomeomorph false
    (by norm_num : normalRadius ≤ portRadius)).injective
  dsimp only [GlobalPlumbingBoundaryLoop.localBoundaryPoint]
  rw [Homeomorph.apply_symm_apply]
  unfold cornerPatch
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  change BoundaryPeriodicLocal.polarMap (BoundaryPeriodicLocal.localCoordinates false
    (BoundaryPeriodicLocal.longitudinal false ⟨radialLocalTime false r, hm⟩,0,0)) = _
  rw [longitudinal_radialTime_pos r hm, localCoordinates_pos r]
  exact polarMap_corner r

/-- **The ORIGINAL attach map at the original `radialSource`**, positive sign, `0 < r < 1/4`. -/
theorem original_attach_corner {n : ℕ} (sign : Fin n → Bool) (m : ℕ) (k : Fin n) (hk : sign k = false)
    (r : ℝ) (h0 : 0 < r) (h1 : r < 1/4) :
    CoreFramedTubeBridge.explicitAttachMap sign (fun _ => m) k
      (radialSource m (sign k) r, GlobalPlumbingCore.normalZero) =
      FiniteKinkPlumbing.localInclusion sign k (cornerPatch (sign k) r h0 h1) := by
  rw [explicitAttach_core_eq_block]
  simp only [radialSource, Homeomorph.apply_symm_apply]
  rw [original_coreCircle_corner (sign k) hk r h0 h1]
  rfl

/-- **The actual clipped SDR on both sides of `r = 1/8`.** -/
theorem actual_corner_track (t : I) (r : ℝ) (h0 : 0 < r) (h1 : r < 1/4) :
    LocalPlumbingRetraction.homotopyAmbient GlobalPlumbingRetraction.C (t, cornerAmbient r) =
      ((cornerRadii ((t:ℝ),r)).1 • ((crossingAngles false).1 : ℂ),
       (cornerRadii ((t:ℝ),r)).2 • ((crossingAngles false).2 : ℂ)) := by
  rcases le_total r (1/8) with hr | hr
  · have e1 : max (1/8 - r) 0 = 1/8 - r := max_eq_left (by linarith)
    have e2 : max (r - 1/8) 0 = 0 := max_eq_right (by linarith)
    have hq : 0 < 1/4 - r := by linarith
    have n1 : ‖(cornerAmbient r).1‖ = 1/4 - r := by
      change ‖(cornerStart r).1 • ((crossingAngles false).1 : ℂ)‖ = _
      rw [norm_real_smul_circle _ _ (by simp only [cornerStart, e1]; linarith)]
      simp only [cornerStart, e1]; ring
    have n2 : ‖(cornerAmbient r).2‖ = 1/8 := by
      change ‖(cornerStart r).2 • ((crossingAngles false).2 : ℂ)‖ = _
      rw [norm_real_smul_circle _ _ (by simp only [cornerStart, e2]; norm_num)]
      simp only [cornerStart, e2]; ring
    have hc1 : LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C
        ‖(cornerAmbient r).1‖ ‖(cornerAmbient r).2‖ = 2*(1/8-r)/(1/4-r) := by
      rw [n1, n2]
      have hpos : 0 ≤ 2*(1/8-r)/(1/4-r) := div_nonneg (by linarith) hq.le
      have hle : 2*(1/8-r)/(1/4-r) ≤ 1 := (div_le_iff₀ hq).mpr (by linarith)
      have hform : GlobalPlumbingRetraction.C * (1/4 - r - 1/8) / (1/4 - r) = 2*(1/8-r)/(1/4-r) := by
        norm_num [GlobalPlumbingRetraction.C, normalRadius, portRadius]; ring
      simp only [LocalPlumbingRetraction.coefficient]
      rw [hform, max_eq_right hpos, min_eq_right hle]
    have hc2 : LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C
        ‖(cornerAmbient r).2‖ ‖(cornerAmbient r).1‖ = 0 := by
      rw [n2, n1]
      have hn : GlobalPlumbingRetraction.C * (1/8 - (1/4 - r)) / (1/8) ≤ 0 := by
        norm_num [GlobalPlumbingRetraction.C, normalRadius, portRadius]; linarith
      simp only [LocalPlumbingRetraction.coefficient]
      rw [max_eq_left hn]
      norm_num
    simp only [LocalPlumbingRetraction.homotopyAmbient, AffineMap.lineMap_apply_module,
      LocalPlumbingRetraction.retractionAmbient, LocalPlumbingRetraction.scaled,
      Prod.fst_swap, Prod.snd_swap, hc1, hc2]
    apply Prod.ext <;> simp only [cornerAmbient, cornerStart, cornerRadii, e1, e2, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_smul, ← add_smul, add_zero] <;> congr 1
    · have hq4 : (1:ℝ) - r * 4 ≠ 0 := by intro h; linarith
      field_simp
      ring
    · ring
  · have e1 : max (1/8 - r) 0 = 0 := max_eq_right (by linarith)
    have e2 : max (r - 1/8) 0 = r - 1/8 := max_eq_left (by linarith)
    have n1 : ‖(cornerAmbient r).1‖ = 1/8 := by
      change ‖(cornerStart r).1 • ((crossingAngles false).1 : ℂ)‖ = _
      rw [norm_real_smul_circle _ _ (by simp only [cornerStart, e1]; norm_num)]
      simp only [cornerStart, e1]; ring
    have n2 : ‖(cornerAmbient r).2‖ = r := by
      change ‖(cornerStart r).2 • ((crossingAngles false).2 : ℂ)‖ = _
      rw [norm_real_smul_circle _ _ (by simp only [cornerStart, e2]; linarith)]
      simp only [cornerStart, e2]; ring
    have hc1 : LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C
        ‖(cornerAmbient r).1‖ ‖(cornerAmbient r).2‖ = 0 := by
      rw [n1, n2]
      have hn : GlobalPlumbingRetraction.C * (1/8 - r) / (1/8) ≤ 0 := by
        norm_num [GlobalPlumbingRetraction.C, normalRadius, portRadius]; linarith
      simp only [LocalPlumbingRetraction.coefficient]
      rw [max_eq_left hn]
      norm_num
    have hc2 : LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C
        ‖(cornerAmbient r).2‖ ‖(cornerAmbient r).1‖ = 2*(r-1/8)/r := by
      rw [n2, n1]
      have hpos : 0 ≤ 2*(r-1/8)/r := div_nonneg (by linarith) h0.le
      have hle : 2*(r-1/8)/r ≤ 1 := (div_le_iff₀ h0).mpr (by linarith)
      have hform : GlobalPlumbingRetraction.C * (r - 1/8) / r = 2*(r-1/8)/r := by
        norm_num [GlobalPlumbingRetraction.C, normalRadius, portRadius]
      simp only [LocalPlumbingRetraction.coefficient]
      rw [hform, max_eq_right hpos, min_eq_right hle]
    simp only [LocalPlumbingRetraction.homotopyAmbient, AffineMap.lineMap_apply_module,
      LocalPlumbingRetraction.retractionAmbient, LocalPlumbingRetraction.scaled,
      Prod.fst_swap, Prod.snd_swap, hc1, hc2]
    apply Prod.ext <;> simp only [cornerAmbient, cornerStart, cornerRadii, e1, e2, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_smul, ← add_smul, add_zero] <;> congr 1
    · ring
    · field_simp; ring

/-- **Stage 1 holds.** -/
theorem cornerFormulaTarget_holds : cornerFormulaTarget := by
  intro T w hk t r h0 h1
  let negative := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
  refine ⟨GlobalPlumbingRetraction.localHomotopy negative (t, cornerPatch negative r h0 h1), ?_, ?_⟩
  · unfold thirdCoreTrack
    rw [original_attach_corner _ _ _ hk r h0 h1, FiniteKinkRetraction.homotopyFun_local]
  · change ((KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius)
      (GlobalPlumbingRetraction.localHomotopy negative (t, cornerPatch negative r h0 h1))) :
        KinkyPlumbing.Ambient) = _
    rw [GlobalPlumbingRetraction.localHomotopy, Homeomorph.apply_symm_apply]
    change LocalPlumbingRetraction.homotopyAmbient GlobalPlumbingRetraction.C
      (t, KinkyPlumbing.closedRealization negative _ (cornerPatch negative r h0 h1)) = _
    rw [corner_realization]
    exact actual_corner_track t r h0 h1

/-- The frozen literal raw consumer, applied to the real producer. -/
theorem cornerFormula_exact : cornerFormulaTarget := cornerFormulaExactRaw cornerFormulaTarget_holds

end Poincare4D.ActualC3CornerFormula
#print axioms Poincare4D.ActualC3CornerFormula.cornerFormulaTarget_holds
