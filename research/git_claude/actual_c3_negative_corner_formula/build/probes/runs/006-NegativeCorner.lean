import NegativeCornerTarget
import NegativeLocal

/-! # Main proof: the SAME `thirdCoreTrack`, sign `true`, actual piecewise ambient readout

This is root's radial chain (`2d055245d`), on root's own lemmas, for the NEGATIVE sign on the whole of `0 < r < 1/4`.
1. **Local time.** `radialLocalTime true r = (π + r)/(π + 1/4)`, which lies in `[0, 1]`.
2. **Core circle.** The ORIGINAL periodic core circle is `polarMap (localCoordinates true (radialLongitudinal true r, 0, 0))`.
   With the first-target formula `negative_local_formula`, this is `negStart r`:
   - `r ≤ 1/8`: `(e^{is}/8, e^{is}/8)`, with EQUAL radii and the angle `s = 3π/2 + r - 1/8` moving;
   - `r > 1/8`: `(e^{i3π/2}/8, r e^{i3π/2})`, with fixed angles and a moving radius.
3. **Attach map.** `explicitAttach_core_eq_block` gives the ORIGINAL attach map.
4. **SDR.** The actual SDR is `homotopyFun_local` / `localHomotopy` / `homotopyAmbient C`, with `C = 2`:
   - on the left both norms are `1/8`, so both coefficients are `0` and the homotopy is `(1-t)·z`;
   - on the right the coefficients are `(0, 2(r-1/8)/r)`, as for root's `trackRadii`.

There is no use of the positive radius homeomorphism: the left branch has equal radii and a moving angle. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualC3NegativeCornerFormula
open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ThreeStageMeridian
open ActualThirdCoreTrack (thirdCoreTrack radialSource radialLocalTime radialLongitudinal)

/-- The moving angle on the left branch. -/
def negAngle (r : ℝ) : ℝ := 3 * Real.pi / 2 + r - 1 / 8

/-- Left start point: equal radii, moving angle. -/
def leftStart (r : ℝ) : KinkyPlumbing.Ambient :=
  ((1/8 : ℝ) • (Circle.exp (negAngle r) : ℂ), (1/8 : ℝ) • (Circle.exp (negAngle r) : ℂ))

/-- Right start point: fixed angles, moving radius. -/
def rightStart (r : ℝ) : KinkyPlumbing.Ambient :=
  ((1/8 : ℝ) • (Circle.exp (3 * Real.pi / 2) : ℂ), r • (Circle.exp (3 * Real.pi / 2) : ℂ))

/-- The ORIGINAL time-zero point. -/
def negStart (r : ℝ) : KinkyPlumbing.Ambient := if r ≤ 1/8 then leftStart r else rightStart r

theorem norm_smul_exp (a θ : ℝ) (ha : 0 ≤ a) : ‖a • (Circle.exp θ : ℂ)‖ = a := by
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_nonneg ha]

theorem negStart_mem (r : ℝ) (h0 : 0 < r) (h1 : r < 1/4) :
    negStart r ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  unfold negStart
  split_ifs with hr
  · left
    refine ⟨?_, ?_⟩
    · change ‖(1/8 : ℝ) • (Circle.exp (negAngle r) : ℂ)‖ ≤ portRadius
      rw [norm_smul_exp _ _ (by norm_num)]; norm_num [portRadius]
    · change ‖(1/8 : ℝ) • (Circle.exp (negAngle r) : ℂ)‖ ≤ normalRadius
      rw [norm_smul_exp _ _ (by norm_num)]; norm_num [normalRadius]
  · right
    refine ⟨?_, ?_⟩
    · change ‖(1/8 : ℝ) • (Circle.exp (3 * Real.pi / 2) : ℂ)‖ ≤ normalRadius
      rw [norm_smul_exp _ _ (by norm_num)]; norm_num [normalRadius]
    · change ‖r • (Circle.exp (3 * Real.pi / 2) : ℂ)‖ ≤ portRadius
      rw [norm_smul_exp _ _ h0.le]; norm_num [portRadius]; linarith

/-- The ORIGINAL time-zero patch point. -/
def negPatch (negative : Bool) (r : ℝ) (h0 : 0 < r) (h1 : r < 1/4) : GlobalSelfPlumbing.LocalPatch negative :=
  (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).symm
    ⟨negStart r, negStart_mem r h0 h1⟩

theorem neg_realization (negative : Bool) (r : ℝ) (h0 : 0 < r) (h1 : r < 1/4) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (negPatch negative r h0 h1) = negStart r :=
  congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).apply_symm_apply _)

/-- Negative sign: the ORIGINAL local time lies in `[0, 1]` on the whole interval. -/
theorem radialLocalTime_mem_neg (r : ℝ) (h0 : 0 < r) (h1 : r < 1/4) : radialLocalTime true r ∈ Icc (0 : ℝ) 1 := by
  have hd := sub_pos.mpr (BoundaryPeriodicLocal.left_lt_right true)
  have hb : BoundaryPeriodicLocal.leftParameter true ≤ radialLongitudinal true r ∧
      radialLongitudinal true r ≤ BoundaryPeriodicLocal.rightParameter true := by
    simp only [BoundaryPeriodicLocal.leftParameter, BoundaryPeriodicLocal.rightParameter,
      radialLongitudinal, ↓reduceIte]
    norm_num [BoundaryPeriodicLocal.gap, normalRadius, portRadius]
    constructor <;> linarith [Real.pi_pos]
  exact ⟨div_nonneg (sub_nonneg.mpr hb.1) hd.le, (div_le_one hd).mpr (by linarith)⟩

theorem longitudinal_radialTime_any (negative : Bool) (r : ℝ) (hm : radialLocalTime negative r ∈ Icc (0 : ℝ) 1) :
    BoundaryPeriodicLocal.longitudinal negative ⟨radialLocalTime negative r, hm⟩ = radialLongitudinal negative r := by
  have hd := (sub_pos.mpr (BoundaryPeriodicLocal.left_lt_right negative)).ne'
  simp only [BoundaryPeriodicLocal.longitudinal, AffineMap.lineMap_apply_ring', radialLocalTime]
  field_simp
  ring

/-- The ORIGINAL polar map of the ORIGINAL negative local coordinates. -/
theorem polarMap_neg (r : ℝ) (h0 : 0 < r) (h1 : r < 1/4) :
    BoundaryPeriodicLocal.polarMap (BoundaryPeriodicLocal.localCoordinates true (radialLongitudinal true r, 0, 0)) =
      negStart r := by
  rw [negative_local_formula r h0 h1]
  unfold negStart
  split_ifs with hr
  · simp only [BoundaryPeriodicLocal.polarMap, LocalPlumbingBoundary.firstRadius,
      LocalPlumbingBoundary.secondRadius, leftStart, negAngle, neg_zero, max_self, add_zero]
  · have hneg : max (1/8 - r) 0 = 0 := max_eq_right (by linarith [not_le.mp hr])
    have hpos : max (-(1/8 - r)) 0 = r - 1/8 := max_eq_left (by linarith [not_le.mp hr])
    simp only [BoundaryPeriodicLocal.polarMap, LocalPlumbingBoundary.firstRadius,
      LocalPlumbingBoundary.secondRadius, rightStart, hneg, hpos, add_zero]
    congr 2
    ring

/-- **The ORIGINAL periodic core circle at the original `radialSource` parameter**, negative sign, `0 < r < 1/4`. -/
theorem original_coreCircle_neg (negative : Bool) (h : negative = true) (r : ℝ) (h0 : 0 < r) (h1 : r < 1/4) :
    (BoundaryPeriodicFamily.coreCircle negative
      ((radialLocalTime negative r / 2 : ℝ) : loopCircle) : GlobalSelfPlumbing.Space negative) =
      GlobalSelfPlumbing.localInclusion negative (negPatch negative r h0 h1) := by
  subst h
  have hm := radialLocalTime_mem_neg r h0 h1
  have ht : radialLocalTime true r / 2 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hm.1, hm.2]
  rw [show ((radialLocalTime true r / 2 : ℝ) : loopCircle) =
      (((⟨radialLocalTime true r / 2, ht⟩ : I) : ℝ) : loopCircle) from rfl,
    BoundaryPeriodicFamily.coreCircle_apply, BoundaryPeriodicFamily.periodicFamily_interval]
  unfold ParametricCirclePasting.closedPath
  rw [Path.trans_apply, dite_eq_left (show ((⟨radialLocalTime true r / 2, ht⟩ : I) : ℝ) ≤ 1/2 by
    change radialLocalTime true r / 2 ≤ 1/2
    linarith [hm.2])]
  have heq : (⟨2 * ((⟨radialLocalTime true r / 2, ht⟩ : I) : ℝ), by
      constructor <;> linarith [hm.1, hm.2]⟩ : I) = ⟨radialLocalTime true r, hm⟩ :=
    Subtype.ext (by change 2*(radialLocalTime true r/2)=radialLocalTime true r; ring)
  rw [heq]
  apply congrArg (GlobalSelfPlumbing.localInclusion true)
  apply (KinkyPlumbing.closedPlumbingHomeomorph true
    (by norm_num : normalRadius ≤ portRadius)).injective
  dsimp only [GlobalPlumbingBoundaryLoop.localBoundaryPoint]
  rw [Homeomorph.apply_symm_apply]
  unfold negPatch
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  change BoundaryPeriodicLocal.polarMap (BoundaryPeriodicLocal.localCoordinates true
    (BoundaryPeriodicLocal.longitudinal true ⟨radialLocalTime true r, hm⟩,0,0)) = _
  rw [longitudinal_radialTime_any true r hm]
  exact polarMap_neg r h0 h1

/-- **The ORIGINAL attach map at the original `radialSource`**, negative sign, `0 < r < 1/4`. -/
theorem original_attach_neg {n : ℕ} (sign : Fin n → Bool) (m : ℕ) (k : Fin n) (hk : sign k = true)
    (r : ℝ) (h0 : 0 < r) (h1 : r < 1/4) :
    CoreFramedTubeBridge.explicitAttachMap sign (fun _ => m) k
      (radialSource m (sign k) r, GlobalPlumbingCore.normalZero) =
      FiniteKinkPlumbing.localInclusion sign k (negPatch (sign k) r h0 h1) := by
  rw [explicitAttach_core_eq_block]
  simp only [radialSource, Homeomorph.apply_symm_apply]
  rw [original_coreCircle_neg (sign k) hk r h0 h1]
  rfl

/-- The actual SDR on the left branch: equal radii, both coefficients `0`, so `(1-t)·z`. -/
theorem left_track (t : I) (r : ℝ) :
    LocalPlumbingRetraction.homotopyAmbient GlobalPlumbingRetraction.C (t, leftStart r) =
      (((1 - (t : ℝ)) / 8) • (Circle.exp (negAngle r) : ℂ), ((1 - (t : ℝ)) / 8) • (Circle.exp (negAngle r) : ℂ)) := by
  have n : ‖(leftStart r).1‖ = 1/8 := norm_smul_exp _ _ (by norm_num)
  have n' : ‖(leftStart r).2‖ = 1/8 := norm_smul_exp _ _ (by norm_num)
  have hc : LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C (1/8) (1/8) = 0 := by
    simp [LocalPlumbingRetraction.coefficient]
  simp only [LocalPlumbingRetraction.homotopyAmbient, AffineMap.lineMap_apply_module,
    LocalPlumbingRetraction.retractionAmbient, LocalPlumbingRetraction.scaled,
    Prod.fst_swap, Prod.snd_swap, n, n', hc, zero_smul]
  apply Prod.ext <;> simp only [leftStart, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_smul, Prod.mk_zero_zero, smul_zero, add_zero, Prod.fst_zero, Prod.snd_zero] <;> congr 1 <;> ring

/-- The actual SDR on the right branch: coefficients `(0, 2(r-1/8)/r)`. -/
theorem right_track (t : I) (r : ℝ) (hr : 1/8 ≤ r) :
    LocalPlumbingRetraction.homotopyAmbient GlobalPlumbingRetraction.C (t, rightStart r) =
      (((1 - (t : ℝ)) / 8) • (Circle.exp (3 * Real.pi / 2) : ℂ),
        ((1 - (t : ℝ)) / 8 + (1 + (t : ℝ)) * (r - 1/8)) • (Circle.exp (3 * Real.pi / 2) : ℂ)) := by
  have h0 : 0 < r := by linarith
  have n1 : ‖(rightStart r).1‖ = 1/8 := norm_smul_exp _ _ (by norm_num)
  have n2 : ‖(rightStart r).2‖ = r := norm_smul_exp _ _ h0.le
  have hc1 : LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C (1/8) r = 0 := by
    have hn : GlobalPlumbingRetraction.C * (1/8 - r) / (1/8) ≤ 0 := by
      norm_num [GlobalPlumbingRetraction.C, normalRadius, portRadius]; linarith
    simp only [LocalPlumbingRetraction.coefficient]
    rw [max_eq_left hn]
    norm_num
  have hc2 : LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C r (1/8) = 2*(r-1/8)/r := by
    have hpos : 0 ≤ 2*(r-1/8)/r := div_nonneg (by linarith) h0.le
    have hle : 2*(r-1/8)/r ≤ 1 := (div_le_iff₀ h0).mpr (by linarith)
    have hform : GlobalPlumbingRetraction.C * (r - 1/8) / r = 2*(r-1/8)/r := by
      norm_num [GlobalPlumbingRetraction.C, normalRadius, portRadius]
    simp only [LocalPlumbingRetraction.coefficient]
    rw [hform, max_eq_right hpos, min_eq_right hle]
  simp only [LocalPlumbingRetraction.homotopyAmbient, AffineMap.lineMap_apply_module,
    LocalPlumbingRetraction.retractionAmbient, LocalPlumbingRetraction.scaled,
    Prod.fst_swap, Prod.snd_swap, n1, n2, hc1, hc2, zero_smul]
  apply Prod.ext <;> simp only [rightStart, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_smul, ← add_smul, add_zero] <;> congr 1
  · ring
  · field_simp; ring

/-- **The main target holds.** -/
theorem negativeCornerTarget_holds : negativeCornerTarget := by
  intro T w hk t r h0 h1
  let negative := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
  refine ⟨GlobalPlumbingRetraction.localHomotopy negative (t, negPatch negative r h0 h1), ?_, ?_⟩
  · unfold thirdCoreTrack
    rw [original_attach_neg _ _ _ hk r h0 h1, FiniteKinkRetraction.homotopyFun_local]
  · change ((KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius)
      (GlobalPlumbingRetraction.localHomotopy negative (t, negPatch negative r h0 h1))) :
        KinkyPlumbing.Ambient) = _
    rw [GlobalPlumbingRetraction.localHomotopy, Homeomorph.apply_symm_apply]
    change LocalPlumbingRetraction.homotopyAmbient GlobalPlumbingRetraction.C
      (t, KinkyPlumbing.closedRealization negative _ (negPatch negative r h0 h1)) = _
    rw [neg_realization]
    unfold negStart
    split_ifs with hr
    · exact left_track t r
    · exact right_track t r (not_le.mp hr).le

/-- The frozen literal raw consumer, applied to the real producer. -/
theorem negativeCorner_exact : negativeCornerTarget := negativeCornerExactRaw negativeCornerTarget_holds

end Poincare4D.ActualC3NegativeCornerFormula
#print axioms Poincare4D.ActualC3NegativeCornerFormula.negativeCornerTarget_holds
