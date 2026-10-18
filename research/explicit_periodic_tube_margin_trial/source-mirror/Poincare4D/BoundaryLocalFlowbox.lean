import Poincare4D.LocalPlumbingBoundary
import Poincare4D.GlobalPlumbingBoundaryLoop
import Poincare4D.BoundaryPhaseCoordinates
import Mathlib.Tactic.Ring

/-!
Explicit three-dimensional shear coordinates for the actual local boundary
arc. The nonsmooth graph is straightened by an actual homeomorphism with
an explicit inverse; no smoothness or tubular-neighborhood theorem is input.
-/

noncomputable section

namespace Poincare4D.BoundaryLocalFlowbox

open Set Metric Topology
open GlobalSelfPlumbing GlobalPlumbingBoundaryDefs

abbrev Coordinates := ℝ × ℝ × ℝ

def graph (t : ℝ) : ℝ :=
  Real.pi - t + 2 * max (t - Real.pi / 2) 0 - 2 * max (t - 3 * Real.pi / 2) 0

@[fun_prop] theorem continuous_graph : Continuous graph := by unfold graph; fun_prop

theorem graph_left {t : ℝ} (ht : t ≤ Real.pi / 2) : graph t = Real.pi - t := by
  have hπ := Real.pi_pos
  simp only [graph, max_eq_right (by linarith : t - Real.pi / 2 ≤ 0),
    max_eq_right (by linarith : t - 3 * Real.pi / 2 ≤ 0), mul_zero, add_zero, sub_zero]

theorem graph_middle {t : ℝ} (hl : Real.pi / 2 ≤ t) (hr : t ≤ 3 * Real.pi / 2) : graph t = t := by
  rw [graph, max_eq_left (by linarith : 0 ≤ t - Real.pi / 2),
    max_eq_right (by linarith : t - 3 * Real.pi / 2 ≤ 0)]
  ring

theorem graph_right {t : ℝ} (ht : 3 * Real.pi / 2 ≤ t) : graph t = 3 * Real.pi - t := by
  have hπ := Real.pi_pos
  rw [graph, max_eq_left (by linarith : 0 ≤ t - Real.pi / 2),
    max_eq_left (by linarith : 0 ≤ t - 3 * Real.pi / 2)]
  ring

/-- Full transverse formula: coordinates are `(sigma,theta1,theta2)`. -/
def shearMap (p : Coordinates) : Coordinates :=
  ((graph p.1 + p.2.1 - p.1) / 2,
    (graph p.1 + p.2.1 + p.1) / 2 + p.2.2,
    (graph p.1 + p.2.1 + p.1) / 2 - p.2.2)

def shearInverse (p : Coordinates) : Coordinates :=
  let mu := (p.2.1 + p.2.2) / 2
  (mu - p.1, mu + p.1 - graph (mu - p.1), (p.2.1 - p.2.2) / 2)

theorem shear_left_inv (p : Coordinates) : shearInverse (shearMap p) = p := by
  have ht : (((graph p.1 + p.2.1 + p.1) / 2 + p.2.2) +
      ((graph p.1 + p.2.1 + p.1) / 2 - p.2.2)) / 2 -
      (graph p.1 + p.2.1 - p.1) / 2 = p.1 := by ring
  apply Prod.ext
  · exact ht
  · apply Prod.ext
    · change _ - graph _ = p.2.1
      dsimp only [shearMap]
      rw [ht]
      ring
    · change (((graph p.1 + p.2.1 + p.1) / 2 + p.2.2) -
        ((graph p.1 + p.2.1 + p.1) / 2 - p.2.2)) / 2 = p.2.2
      ring

theorem shear_right_inv (p : Coordinates) : shearMap (shearInverse p) = p := by
  apply Prod.ext
  · change (graph ((p.2.1 + p.2.2) / 2 - p.1) +
      ((p.2.1 + p.2.2) / 2 + p.1 - graph ((p.2.1 + p.2.2) / 2 - p.1)) -
      ((p.2.1 + p.2.2) / 2 - p.1)) / 2 = p.1
    ring
  · apply Prod.ext <;> dsimp [shearMap, shearInverse] <;> ring

def shear : Coordinates ≃ₜ Coordinates where
  toFun := shearMap
  invFun := shearInverse
  left_inv := shear_left_inv
  right_inv := shear_right_inv
  continuous_toFun := by unfold shearMap; fun_prop
  continuous_invFun := by unfold shearInverse; fun_prop

theorem shear_zero_left {t : ℝ} (ht : t ≤ Real.pi / 2) :
    shear (t, 0, 0) = (Real.pi / 2 - t, Real.pi / 2, Real.pi / 2) := by
  change shearMap (t, 0, 0) = _
  simp only [shearMap, graph_left ht]
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

theorem shear_zero_middle {t : ℝ} (hl : Real.pi / 2 ≤ t) (hr : t ≤ 3 * Real.pi / 2) :
    shear (t, 0, 0) = (0, t, t) := by
  change shearMap (t, 0, 0) = _
  simp only [shearMap, graph_middle hl hr]
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

theorem shear_zero_right {t : ℝ} (ht : 3 * Real.pi / 2 ≤ t) :
    shear (t, 0, 0) = (3 * Real.pi / 2 - t, 3 * Real.pi / 2, 3 * Real.pi / 2) := by
  change shearMap (t, 0, 0) = _
  simp only [shearMap, graph_right ht]
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

abbrev SigmaInterval := Ioo (-(portRadius - normalRadius)) (portRadius - normalRadius)
abbrev AngleCoordinates := SigmaInterval × BoundaryPhaseCoordinates.AngleWindow ×
  BoundaryPhaseCoordinates.AngleWindow

def box : Set Coordinates := Ioo (-(portRadius - normalRadius)) (portRadius - normalRadius) ×ˢ
  (Ioo (-Real.pi) Real.pi ×ˢ Ioo (-Real.pi) Real.pi)

theorem isOpen_box : IsOpen box := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

def boxCoordinates : box ≃ₜ AngleCoordinates :=
  (Homeomorph.Set.prod _ _).trans ((Homeomorph.refl _).prodCongr (Homeomorph.Set.prod _ _))

def angleShift (c d : ℝ) : Coordinates ≃ₜ Coordinates :=
  (Homeomorph.refl ℝ).prodCongr ((Homeomorph.addRight (-c)).prodCongr (Homeomorph.addRight (-d)))

def shiftedShear (c d : ℝ) : Coordinates ≃ₜ Coordinates := shear.trans (angleShift c d)

def flowDomain (c d : ℝ) : Set Coordinates := shiftedShear c d ⁻¹' box

theorem isOpen_flowDomain (c d : ℝ) : IsOpen (flowDomain c d) :=
  isOpen_box.preimage (shiftedShear c d).continuous

def flowCoordinates (c d : ℝ) : flowDomain c d ≃ₜ AngleCoordinates :=
  (((shiftedShear c d).image (flowDomain c d)).trans
    (Homeomorph.setCongr ((shiftedShear c d).image_preimage box))).trans boxCoordinates

@[simp] theorem flowCoordinates_sigma (c d : ℝ) (p : flowDomain c d) :
    ((flowCoordinates c d p).1 : ℝ) = (shear (p : Coordinates)).1 := rfl

@[simp] theorem flowCoordinates_first_angle (c d : ℝ) (p : flowDomain c d) :
    ((flowCoordinates c d p).2.1 : ℝ) = (shear (p : Coordinates)).2.1 - c := rfl

@[simp] theorem flowCoordinates_second_angle (c d : ℝ) (p : flowDomain c d) :
    ((flowCoordinates c d p).2.2 : ℝ) = (shear (p : Coordinates)).2.2 - d := rfl

def angleChart (c d : ℝ) : AngleCoordinates → LocalPlumbingBoundary.Source normalRadius portRadius :=
  Prod.map id (BoundaryPhaseCoordinates.phaseWindowPair c d)

theorem isOpenEmbedding_angleChart (c d : ℝ) : IsOpenEmbedding (angleChart c d) :=
  IsOpenEmbedding.id.prodMap (BoundaryPhaseCoordinates.isOpenEmbedding_phaseWindowPair c d)

def flowbox (negative : Bool) (c d : ℝ) : flowDomain c d → BoundarySpace negative :=
  LocalPlumbingBoundary.boundaryChart negative ∘ angleChart c d ∘ flowCoordinates c d

/-- An actual open embedding on the full strict transverse domain. -/
theorem isOpenEmbedding_flowbox (negative : Bool) (c d : ℝ) :
    IsOpenEmbedding (flowbox negative c d) :=
  (LocalPlumbingBoundary.isOpenEmbedding_boundaryChart negative).comp
    ((isOpenEmbedding_angleChart c d).comp (flowCoordinates c d).isOpenEmbedding)

def positiveFlowbox : box → BoundarySpace false :=
  LocalPlumbingBoundary.boundaryChart false ∘
    angleChart (Real.pi / 2) (Real.pi / 2) ∘ boxCoordinates

theorem isOpenEmbedding_positiveFlowbox : IsOpenEmbedding positiveFlowbox :=
  (LocalPlumbingBoundary.isOpenEmbedding_boundaryChart false).comp
    ((isOpenEmbedding_angleChart _ _).comp boxCoordinates.isOpenEmbedding)

def physicalFlow (p : Coordinates) : Ambient :=
  (LocalPlumbingBoundary.firstRadius normalRadius (shear p).1 •
      (Circle.exp (shear p).2.1 : ℂ),
    LocalPlumbingBoundary.secondRadius normalRadius (shear p).1 •
      (Circle.exp (shear p).2.2 : ℂ))

theorem physicalFlow_formula (p : Coordinates) : physicalFlow p =
    (LocalPlumbingBoundary.firstRadius normalRadius ((graph p.1 + p.2.1 - p.1) / 2) •
        (Circle.exp ((graph p.1 + p.2.1 + p.1) / 2 + p.2.2) : ℂ),
      LocalPlumbingBoundary.secondRadius normalRadius ((graph p.1 + p.2.1 - p.1) / 2) •
        (Circle.exp ((graph p.1 + p.2.1 + p.1) / 2 - p.2.2) : ℂ)) := rfl

theorem flowbox_physical (negative : Bool) (c d : ℝ) (p : flowDomain c d) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (LocalPlumbingBoundary.lateralLocal negative
        (LocalPlumbingBoundary.lateralHomeomorph (by norm_num) (by norm_num)
          (angleChart c d (flowCoordinates c d p)))) = physicalFlow p := by
  rw [LocalPlumbingBoundary.realization_lateralLocal,
    LocalPlumbingBoundary.lateralHomeomorph_apply_coe]
  change (LocalPlumbingBoundary.firstRadius normalRadius ((flowCoordinates c d p).1 : ℝ) •
      (BoundaryPhaseCoordinates.phaseWindow c (flowCoordinates c d p).2.1 : ℂ),
    LocalPlumbingBoundary.secondRadius normalRadius ((flowCoordinates c d p).1 : ℝ) •
      (BoundaryPhaseCoordinates.phaseWindow d (flowCoordinates c d p).2.2 : ℂ)) = _
  rw [flowCoordinates_sigma, BoundaryPhaseCoordinates.phaseWindow_coe,
    BoundaryPhaseCoordinates.phaseWindow_coe, flowCoordinates_first_angle, flowCoordinates_second_angle]
  simp [physicalFlow]

theorem flowbox_eq_localBoundaryMap (negative : Bool) (c d : ℝ) (p : flowDomain c d)
    (q : GlobalPlumbingBoundaryLoop.PhysicalBoundary)
    (h : physicalFlow p = (q : Ambient)) :
    flowbox negative c d p = GlobalPlumbingBoundaryLoop.localBoundaryMap negative q := by
  apply Subtype.ext
  apply congrArg (localInclusion negative)
  apply (GlobalPlumbingCore.injective_closedRealization negative)
  change KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
    (LocalPlumbingBoundary.lateralLocal negative
      (LocalPlumbingBoundary.lateralHomeomorph (by norm_num) (by norm_num)
        (angleChart c d (flowCoordinates c d p)))) = _
  rw [flowbox_physical]
  change physicalFlow p =
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      ((KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num)).symm ⟨q, q.2.1⟩)
  exact h.trans (congrArg (fun p : KinkyPlumbing.closedCrossSet normalRadius portRadius => (p : Ambient))
    ((KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius)).apply_symm_apply ⟨q, q.2.1⟩)).symm

abbrev gap : ℝ := portRadius - normalRadius
def leftTime (s : unitInterval) : ℝ := Real.pi / 2 - gap * (1 - (s : ℝ))
def phaseTime (s : unitInterval) : ℝ := Real.pi / 2 + Real.pi * (s : ℝ)
def rightTime (s : unitInterval) : ℝ := 3 * Real.pi / 2 + gap * (s : ℝ)

theorem shear_leftTime (s : unitInterval) :
    shear (leftTime s, 0, 0) = (gap * (1 - (s : ℝ)), Real.pi / 2, Real.pi / 2) := by
  have h : leftTime s ≤ Real.pi / 2 := by
    have := s.2.2
    norm_num [leftTime, gap, portRadius, normalRadius] at *
    linarith
  rw [shear_zero_left h]
  apply Prod.ext
  · dsimp [leftTime]; ring
  · rfl

theorem shear_phaseTime (s : unitInterval) :
    shear (phaseTime s, 0, 0) = (0, phaseTime s, phaseTime s) := by
  apply shear_zero_middle
  · dsimp [phaseTime]; nlinarith [Real.pi_pos, s.2.1]
  · dsimp [phaseTime]; nlinarith [Real.pi_pos, s.2.2]

theorem shear_rightTime (s : unitInterval) :
    shear (rightTime s, 0, 0) = (-(gap * (s : ℝ)), 3 * Real.pi / 2, 3 * Real.pi / 2) := by
  have h : 3 * Real.pi / 2 ≤ rightTime s := by
    have := s.2.1
    norm_num [rightTime, gap, portRadius, normalRadius] at *
    linarith
  rw [shear_zero_right h]
  apply Prod.ext
  · dsimp [rightTime]; ring
  · rfl

theorem exp_half_pi : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by
  rw [Circle.coe_exp, Complex.exp_mul_I]
  simp

theorem exp_three_half_pi : (Circle.exp (3 * Real.pi / 2) : ℂ) = -Complex.I := by
  have h : 3 * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
  rw [h, Circle.exp_add, Circle.coe_mul, exp_half_pi, Circle.coe_exp, Complex.exp_pi_mul_I]
  ring

theorem smul_I (a : ℝ) : a • Complex.I = GlobalPlumbingBoundaryLoop.imaginary a := by
  simp [Complex.real_smul, GlobalPlumbingBoundaryLoop.imaginary, mul_comm]

theorem twist_true_imaginary (a : ℝ) :
    KinkyPlumbing.planeTwist true (GlobalPlumbingBoundaryLoop.imaginary a) =
      -GlobalPlumbingBoundaryLoop.imaginary a := by
  apply Complex.ext <;> simp [KinkyPlumbing.planeTwist, GlobalPlumbingBoundaryLoop.imaginary]

theorem physicalFlow_leftRadial (s : unitInterval) :
    physicalFlow (leftTime s, 0, 0) = (GlobalPlumbingBoundaryLoop.leftRadial s : Ambient) := by
  have hd : 0 ≤ gap * (1 - (s : ℝ)) := mul_nonneg (by norm_num) (sub_nonneg.mpr s.2.2)
  rw [physicalFlow, shear_leftTime]
  simp only [LocalPlumbingBoundary.firstRadius, LocalPlumbingBoundary.secondRadius,
    max_eq_left hd, max_eq_right (neg_nonpos.mpr hd), add_zero, exp_half_pi]
  rw [smul_I, smul_I]
  apply Prod.ext
  · change GlobalPlumbingBoundaryLoop.imaginary _ = GlobalPlumbingBoundaryLoop.imaginary _
    congr 1
    dsimp [GlobalPlumbingBoundaryLoop.radialScale, gap]
    ring
  · rfl

theorem physicalFlow_phasePath (s : unitInterval) :
    physicalFlow (phaseTime s, 0, 0) = (GlobalPlumbingBoundaryLoop.phasePath s : Ambient) := by
  rw [physicalFlow, shear_phaseTime]
  simp only [LocalPlumbingBoundary.firstRadius, LocalPlumbingBoundary.secondRadius,
    neg_zero, max_self, add_zero]
  rw [phaseTime, Circle.exp_add, Circle.coe_mul, exp_half_pi]
  change (normalRadius • (Complex.I * (Circle.exp (Real.pi * (s : ℝ)) : ℂ)),
      normalRadius • (Complex.I * (Circle.exp (Real.pi * (s : ℝ)) : ℂ))) =
    (GlobalPlumbingBoundaryLoop.phaseCoordinate s, GlobalPlumbingBoundaryLoop.phaseCoordinate s)
  simp [GlobalPlumbingBoundaryLoop.phaseCoordinate, GlobalPlumbingBoundaryLoop.imaginary,
    Complex.real_smul, mul_comm, mul_left_comm, mul_assoc]

theorem physicalFlow_rightRadial (s : unitInterval) :
    physicalFlow (rightTime s, 0, 0) = (GlobalPlumbingBoundaryLoop.rightRadial true s : Ambient) := by
  have hd : 0 ≤ gap * (s : ℝ) := mul_nonneg (by norm_num) s.2.1
  rw [physicalFlow, shear_rightTime]
  simp only [LocalPlumbingBoundary.firstRadius, LocalPlumbingBoundary.secondRadius,
    max_eq_right (neg_nonpos.mpr hd), neg_neg, max_eq_left hd, add_zero, exp_three_half_pi,
    smul_neg, smul_I]
  change (-GlobalPlumbingBoundaryLoop.imaginary normalRadius,
      -GlobalPlumbingBoundaryLoop.imaginary (normalRadius + gap * (s : ℝ))) =
    (KinkyPlumbing.planeTwist true (GlobalPlumbingBoundaryLoop.imaginary normalRadius),
      KinkyPlumbing.planeTwist true
        (GlobalPlumbingBoundaryLoop.imaginary (GlobalPlumbingBoundaryLoop.radialScale (unitInterval.symm s))))
  rw [twist_true_imaginary, twist_true_imaginary]
  congr 2
  congr 1
  dsimp [GlobalPlumbingBoundaryLoop.radialScale, gap]
  ring

theorem flowDomain_iff (c d : ℝ) (p : Coordinates) : p ∈ flowDomain c d ↔
    (shear p).1 ∈ Ioo (-gap) gap ∧
    (shear p).2.1 - c ∈ Ioo (-Real.pi) Real.pi ∧
    (shear p).2.2 - d ∈ Ioo (-Real.pi) Real.pi := Iff.rfl

theorem left_zero_mem (s : unitInterval) (hs : 0 < (s : ℝ)) :
    (leftTime s, 0, 0) ∈ flowDomain Real.pi Real.pi := by
  rw [flowDomain_iff, shear_leftTime]
  have h0 := s.2.1
  have h1 := s.2.2
  have hπ := Real.pi_pos
  have hg : 0 < gap := by norm_num
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem phase_zero_mem (s : unitInterval) :
    (phaseTime s, 0, 0) ∈ flowDomain Real.pi Real.pi := by
  rw [flowDomain_iff, shear_phaseTime]
  have h0 := s.2.1
  have h1 := s.2.2
  have hπ := Real.pi_pos
  dsimp [phaseTime]
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by nlinarith, by nlinarith⟩,
    ⟨by nlinarith, by nlinarith⟩⟩

theorem right_zero_mem (s : unitInterval) (hs : (s : ℝ) < 1) :
    (rightTime s, 0, 0) ∈ flowDomain Real.pi Real.pi := by
  rw [flowDomain_iff, shear_rightTime]
  have h0 := s.2.1
  have h1 := s.2.2
  have hπ := Real.pi_pos
  have hg : 0 < gap := by norm_num
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem zeroSection_leftRadial (s : unitInterval) (hs : 0 < (s : ℝ)) :
    flowbox true Real.pi Real.pi ⟨(leftTime s, 0, 0), left_zero_mem s hs⟩ =
      GlobalPlumbingBoundaryLoop.localBoundaryMap true (GlobalPlumbingBoundaryLoop.leftRadial s) :=
  flowbox_eq_localBoundaryMap _ _ _ _ _ (physicalFlow_leftRadial s)

theorem zeroSection_phasePath (s : unitInterval) :
    flowbox true Real.pi Real.pi ⟨(phaseTime s, 0, 0), phase_zero_mem s⟩ =
      GlobalPlumbingBoundaryLoop.localBoundaryMap true (GlobalPlumbingBoundaryLoop.phasePath s) :=
  flowbox_eq_localBoundaryMap _ _ _ _ _ (physicalFlow_phasePath s)

theorem zeroSection_rightRadial (s : unitInterval) (hs : (s : ℝ) < 1) :
    flowbox true Real.pi Real.pi ⟨(rightTime s, 0, 0), right_zero_mem s hs⟩ =
      GlobalPlumbingBoundaryLoop.localBoundaryMap true (GlobalPlumbingBoundaryLoop.rightRadial true s) :=
  flowbox_eq_localBoundaryMap _ _ _ _ _ (physicalFlow_rightRadial s)

def positivePhysical (p : box) : Ambient :=
  (LocalPlumbingBoundary.firstRadius normalRadius (p : Coordinates).1 •
      (Circle.exp (Real.pi / 2 + (p : Coordinates).2.1) : ℂ),
    LocalPlumbingBoundary.secondRadius normalRadius (p : Coordinates).1 •
      (Circle.exp (Real.pi / 2 + (p : Coordinates).2.2) : ℂ))

theorem positiveFlowbox_eq_localBoundaryMap (p : box)
    (q : GlobalPlumbingBoundaryLoop.PhysicalBoundary) (h : positivePhysical p = (q : Ambient)) :
    positiveFlowbox p = GlobalPlumbingBoundaryLoop.localBoundaryMap false q := by
  apply Subtype.ext
  apply congrArg (localInclusion false)
  apply (GlobalPlumbingCore.injective_closedRealization false)
  change KinkyPlumbing.closedRealization false (by norm_num : normalRadius ≤ portRadius)
      (LocalPlumbingBoundary.lateralLocal false
        (LocalPlumbingBoundary.lateralHomeomorph (by norm_num) (by norm_num)
          (angleChart (Real.pi / 2) (Real.pi / 2) (boxCoordinates p)))) = _
  rw [LocalPlumbingBoundary.realization_lateralLocal,
    LocalPlumbingBoundary.lateralHomeomorph_apply_coe]
  change (LocalPlumbingBoundary.firstRadius normalRadius (p : Coordinates).1 •
      (BoundaryPhaseCoordinates.phaseWindow (Real.pi / 2) (boxCoordinates p).2.1 : ℂ),
    LocalPlumbingBoundary.secondRadius normalRadius (p : Coordinates).1 •
      (BoundaryPhaseCoordinates.phaseWindow (Real.pi / 2) (boxCoordinates p).2.2 : ℂ)) = _
  rw [BoundaryPhaseCoordinates.phaseWindow_coe, BoundaryPhaseCoordinates.phaseWindow_coe]
  change positivePhysical p =
    KinkyPlumbing.closedRealization false (by norm_num : normalRadius ≤ portRadius)
      ((KinkyPlumbing.closedPlumbingHomeomorph false (by norm_num)).symm ⟨q, q.2.1⟩)
  exact h.trans (congrArg (fun p : KinkyPlumbing.closedCrossSet normalRadius portRadius => (p : Ambient))
    ((KinkyPlumbing.closedPlumbingHomeomorph false
      (by norm_num : normalRadius ≤ portRadius)).apply_symm_apply ⟨q, q.2.1⟩)).symm

def positiveZero (s : SigmaInterval) : box :=
  ⟨((s : ℝ), 0, 0), s.2, ⟨by linarith [Real.pi_pos], Real.pi_pos⟩,
    ⟨by linarith [Real.pi_pos], Real.pi_pos⟩⟩

def positiveLeftSigma (s : unitInterval) (hs : 0 < (s : ℝ)) : SigmaInterval :=
  ⟨gap * (1 - (s : ℝ)), by
    have h := (flowDomain_iff Real.pi Real.pi _).mp (left_zero_mem s hs)
    rw [shear_leftTime] at h
    exact h.1⟩

def positiveRightSigma (s : unitInterval) (hs : (s : ℝ) < 1) : SigmaInterval :=
  ⟨-(gap * (s : ℝ)), by
    have h := (flowDomain_iff Real.pi Real.pi _).mp (right_zero_mem s hs)
    rw [shear_rightTime] at h
    exact h.1⟩

theorem positive_zeroSection_leftRadial (s : unitInterval) (hs : 0 < (s : ℝ)) :
    positiveFlowbox (positiveZero (positiveLeftSigma s hs)) =
      GlobalPlumbingBoundaryLoop.localBoundaryMap false (GlobalPlumbingBoundaryLoop.leftRadial s) := by
  apply positiveFlowbox_eq_localBoundaryMap
  have h := physicalFlow_leftRadial s
  rw [physicalFlow, shear_leftTime] at h
  simpa only [positivePhysical, positiveZero, positiveLeftSigma, add_zero] using h

theorem positive_zeroSection_rightRadial (s : unitInterval) (hs : (s : ℝ) < 1) :
    positiveFlowbox (positiveZero (positiveRightSigma s hs)) =
      GlobalPlumbingBoundaryLoop.localBoundaryMap false (GlobalPlumbingBoundaryLoop.rightRadial false s) := by
  apply positiveFlowbox_eq_localBoundaryMap
  have hd : 0 ≤ gap * (s : ℝ) := mul_nonneg (by norm_num) s.2.1
  change (LocalPlumbingBoundary.firstRadius normalRadius (-(gap * (s : ℝ))) •
      (Circle.exp (Real.pi / 2 + 0) : ℂ),
    LocalPlumbingBoundary.secondRadius normalRadius (-(gap * (s : ℝ))) •
      (Circle.exp (Real.pi / 2 + 0) : ℂ)) = _
  simp only [add_zero, exp_half_pi, LocalPlumbingBoundary.firstRadius,
    LocalPlumbingBoundary.secondRadius, neg_neg, max_eq_right (neg_nonpos.mpr hd),
    max_eq_left hd, add_zero, smul_I]
  change (GlobalPlumbingBoundaryLoop.imaginary normalRadius,
    GlobalPlumbingBoundaryLoop.imaginary (normalRadius + gap * (s : ℝ))) =
    (GlobalPlumbingBoundaryLoop.imaginary normalRadius,
      GlobalPlumbingBoundaryLoop.imaginary (GlobalPlumbingBoundaryLoop.radialScale (unitInterval.symm s)))
  congr 2
  dsimp [GlobalPlumbingBoundaryLoop.radialScale, gap]
  ring

theorem left_parameter_pos (negative : Bool) (t s : unitInterval) (ht : 0 < (t : ℝ))
    (h : GlobalPlumbingBoundaryLoop.leftRadial s = GlobalPlumbingBoundaryLoop.localPhysicalPath negative t) :
    0 < (s : ℝ) := by
  by_contra hn
  have hs0 : s = 0 := Subtype.ext (le_antisymm (le_of_not_gt hn) s.2.1)
  have ht0 : t = 0 := GlobalPlumbingBoundaryLoop.injective_localPhysicalPath negative
    (h.symm.trans (by
      rw [hs0]
      exact GlobalPlumbingBoundaryLoop.leftRadial.source.trans
        (GlobalPlumbingBoundaryLoop.localPhysicalPath negative).source.symm))
  exact (ne_of_gt ht) (congrArg (fun u : unitInterval => (u : ℝ)) ht0)

theorem right_parameter_lt_one (negative : Bool) (t s : unitInterval) (ht : (t : ℝ) < 1)
    (h : GlobalPlumbingBoundaryLoop.rightRadial negative s = GlobalPlumbingBoundaryLoop.localPhysicalPath negative t) :
    (s : ℝ) < 1 := by
  by_contra hn
  have hs1 : s = 1 := Subtype.ext (le_antisymm s.2.2 (le_of_not_gt hn))
  have ht1 : t = 1 := GlobalPlumbingBoundaryLoop.injective_localPhysicalPath negative
    (h.symm.trans (by
      rw [hs1]
      exact (GlobalPlumbingBoundaryLoop.rightRadial negative).target.trans
        (GlobalPlumbingBoundaryLoop.localPhysicalPath negative).target.symm))
  exact (ne_of_lt ht) (congrArg (fun u : unitInterval => (u : ℝ)) ht1)

/-- The actual positive local path, with its original `Path.trans` speed,
is covered away from its two ports by the genuine straight flowbox. -/
theorem localBoundaryPath_false_mem_range (t : unitInterval)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    GlobalPlumbingBoundaryLoop.localBoundaryPath false t ∈ range positiveFlowbox := by
  change GlobalPlumbingBoundaryLoop.localBoundaryMap false
    (GlobalPlumbingBoundaryLoop.localPhysicalPath false t) ∈ range positiveFlowbox
  have hm : GlobalPlumbingBoundaryLoop.localPhysicalPath false t ∈
      range (GlobalPlumbingBoundaryLoop.localPhysicalPath false) := mem_range_self t
  change _ ∈ range (GlobalPlumbingBoundaryLoop.leftRadial.trans
    ((GlobalPlumbingBoundaryLoop.rightRadial false).cast
      GlobalPlumbingBoundaryLoop.swap_false_middle.symm rfl)) at hm
  rw [Path.trans_range] at hm
  rcases hm with ⟨s, hs⟩ | ⟨s, hs⟩
  · have hp := left_parameter_pos false t s ht0 hs
    exact ⟨positiveZero (positiveLeftSigma s hp),
      (positive_zeroSection_leftRadial s hp).trans
        (congrArg (GlobalPlumbingBoundaryLoop.localBoundaryMap false) hs)⟩
  · have hp := right_parameter_lt_one false t s ht1 hs
    exact ⟨positiveZero (positiveRightSigma s hp),
      (positive_zeroSection_rightRadial s hp).trans
        (congrArg (GlobalPlumbingBoundaryLoop.localBoundaryMap false) hs)⟩

/-- The entire actual negative local path, including both graph corners,
is covered away from its two ports by the genuine sheared flowbox. -/
theorem localBoundaryPath_true_mem_range (t : unitInterval)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    GlobalPlumbingBoundaryLoop.localBoundaryPath true t ∈ range (flowbox true Real.pi Real.pi) := by
  change GlobalPlumbingBoundaryLoop.localBoundaryMap true
    (GlobalPlumbingBoundaryLoop.localPhysicalPath true t) ∈ range (flowbox true Real.pi Real.pi)
  have hm : GlobalPlumbingBoundaryLoop.localPhysicalPath true t ∈
      range (GlobalPlumbingBoundaryLoop.localPhysicalPath true) := mem_range_self t
  change _ ∈ range ((GlobalPlumbingBoundaryLoop.leftRadial.trans
    GlobalPlumbingBoundaryLoop.phasePath).trans (GlobalPlumbingBoundaryLoop.rightRadial true)) at hm
  rw [Path.trans_range, Path.trans_range] at hm
  rcases hm with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
  · have hp := left_parameter_pos true t s ht0 hs
    exact ⟨⟨(leftTime s, 0, 0), left_zero_mem s hp⟩,
      (zeroSection_leftRadial s hp).trans
        (congrArg (GlobalPlumbingBoundaryLoop.localBoundaryMap true) hs)⟩
  · exact ⟨⟨(phaseTime s, 0, 0), phase_zero_mem s⟩,
      (zeroSection_phasePath s).trans
        (congrArg (GlobalPlumbingBoundaryLoop.localBoundaryMap true) hs)⟩
  · have hp := right_parameter_lt_one true t s ht1 hs
    exact ⟨⟨(rightTime s, 0, 0), right_zero_mem s hp⟩,
      (zeroSection_rightRadial s hp).trans
        (congrArg (GlobalPlumbingBoundaryLoop.localBoundaryMap true) hs)⟩

end Poincare4D.BoundaryLocalFlowbox
