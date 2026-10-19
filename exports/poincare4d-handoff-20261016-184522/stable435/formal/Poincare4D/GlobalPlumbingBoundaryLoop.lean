import Poincare4D.GlobalPlumbingBoundaryDefs
import Poincare4D.KinkyGeneratorFilling
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import DifferentialGeometry.Topology.LoopSpace.InjectiveLoop

/-!
An actual loop in the actual complement of the open plumbing interior.
The outside segment and local lateral-boundary path are constructed in
coordinates and joined by the genuine marked-port identifications.
No generator, nullhomotopy, framing, or boundary-manifold property is input.
-/

noncomputable section

namespace Poincare4D.GlobalPlumbingBoundaryLoop

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing GlobalPlumbingBoundaryDefs

def imaginary (a : ℝ) : Plane := Complex.I * (a : ℂ)

theorem norm_imaginary {a : ℝ} (ha : 0 ≤ a) : ‖imaginary a‖ = a := by
  simp [imaginary, abs_of_nonneg ha]

@[simp] theorem norm_iBase : ‖imaginary portRadius‖ = portRadius := norm_imaginary (by norm_num)
@[simp] theorem norm_iNormal : ‖imaginary normalRadius‖ = normalRadius := norm_imaginary (by norm_num)

def markedPort : Torus :=
  (⟨imaginary portRadius, mem_sphere_zero_iff_norm.mpr norm_iBase⟩,
    ⟨imaginary normalRadius, mem_closedBall_zero_iff.mpr norm_iNormal.le⟩)

def boundaryPort (negative b : Bool) : BoundarySpace negative :=
  ⟨localInclusion negative (localPorts negative (b, markedPort)), by
    rw [GlobalPlumbingBoundaryDefs.localInclusion_mem_iff]
    change ¬ localPorts negative (b, markedPort) ∈ GlobalPlumbingInterior.localGood negative
    rw [GlobalPlumbingInterior.localGood_port]
    change ¬ ‖imaginary normalRadius‖ < normalRadius
    rw [norm_iNormal]
    exact lt_irrefl _⟩

def PhysicalBoundary : Set KinkyPlumbing.Ambient :=
  {p | p ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius ∧
    normalRadius ≤ ‖p.1‖ ∧ normalRadius ≤ ‖p.2‖}

def radialScale (t : I) : ℝ := portRadius - (t : ℝ) * (portRadius - normalRadius)

theorem radialScale_bounds (t : I) : normalRadius ≤ radialScale t ∧ radialScale t ≤ portRadius := by
  have ht0 := t.2.1
  have ht1 := t.2.2
  norm_num [radialScale, normalRadius, portRadius] at *
  constructor <;> linarith

def leftPhysical (t : I) : PhysicalBoundary :=
  ⟨(imaginary (radialScale t), imaginary normalRadius), by
    have h := radialScale_bounds t
    have he : ‖imaginary (radialScale t)‖ = radialScale t :=
      norm_imaginary ((show 0 ≤ normalRadius by norm_num).trans h.1)
    exact ⟨Or.inl ⟨he.le.trans h.2, norm_iNormal.le⟩,
      h.1.trans he.ge, norm_iNormal.ge⟩⟩

theorem continuous_leftPhysical : Continuous leftPhysical := by
  apply Continuous.subtype_mk
  unfold imaginary radialScale
  fun_prop

def leftPoint : PhysicalBoundary := leftPhysical 0
def middlePoint : PhysicalBoundary := leftPhysical 1

def leftRadial : Path leftPoint middlePoint where
  toFun := leftPhysical
  continuous_toFun := continuous_leftPhysical
  source' := rfl
  target' := rfl

def physicalSwap (negative : Bool) (p : PhysicalBoundary) : PhysicalBoundary :=
  ⟨KinkyPlumbing.signedSwap negative (p : KinkyPlumbing.Ambient), by
    rcases p.2 with ⟨hp, hu, hv⟩
    change (((‖KinkyPlumbing.planeTwist negative (p : KinkyPlumbing.Ambient).2‖ ≤ portRadius ∧
      ‖KinkyPlumbing.planeTwist negative (p : KinkyPlumbing.Ambient).1‖ ≤ normalRadius) ∨
      (‖KinkyPlumbing.planeTwist negative (p : KinkyPlumbing.Ambient).2‖ ≤ normalRadius ∧
      ‖KinkyPlumbing.planeTwist negative (p : KinkyPlumbing.Ambient).1‖ ≤ portRadius)) ∧
      normalRadius ≤ ‖KinkyPlumbing.planeTwist negative (p : KinkyPlumbing.Ambient).2‖ ∧
      normalRadius ≤ ‖KinkyPlumbing.planeTwist negative (p : KinkyPlumbing.Ambient).1‖)
    simp only [KinkyPlumbing.norm_planeTwist]
    refine ⟨?_, hv, hu⟩
    rcases hp with h | h
    · exact Or.inr ⟨by simpa using h.2, by simpa using h.1⟩
    · exact Or.inl ⟨by simpa using h.2, by simpa using h.1⟩⟩

theorem continuous_physicalSwap (negative : Bool) : Continuous (physicalSwap negative) :=
  ((KinkyPlumbing.signedSwap negative).continuous.comp continuous_subtype_val).subtype_mk _

def rightRadial (negative : Bool) :
    Path (physicalSwap negative middlePoint) (physicalSwap negative leftPoint) :=
  leftRadial.symm.map (continuous_physicalSwap negative)

def phaseCoordinate (t : I) : Plane :=
  (Circle.exp (Real.pi * (t : ℝ)) : ℂ) * imaginary normalRadius

theorem norm_phaseCoordinate (t : I) : ‖phaseCoordinate t‖ = normalRadius := by
  rw [phaseCoordinate, norm_mul, Circle.norm_coe, one_mul, norm_iNormal]

def phasePhysical (t : I) : PhysicalBoundary :=
  ⟨(phaseCoordinate t, phaseCoordinate t), by
    exact ⟨Or.inl ⟨(norm_phaseCoordinate t).le.trans (by norm_num), (norm_phaseCoordinate t).le⟩,
      (norm_phaseCoordinate t).ge, (norm_phaseCoordinate t).ge⟩⟩

theorem continuous_phasePhysical : Continuous phasePhysical := by
  apply Continuous.subtype_mk
  unfold phaseCoordinate
  fun_prop

theorem phasePhysical_zero : phasePhysical 0 = middlePoint := by
  apply Subtype.ext
  simp [phasePhysical, phaseCoordinate, middlePoint, leftPhysical, radialScale]

theorem phasePhysical_one : phasePhysical 1 = physicalSwap true middlePoint := by
  apply Subtype.ext
  simp [phasePhysical, phaseCoordinate, physicalSwap, middlePoint, leftPhysical,
    radialScale, KinkyPlumbing.signedSwap_apply, KinkyPlumbing.planeTwist,
    imaginary, Circle.coe_exp, Complex.exp_pi_mul_I]
  simp only [map_ofNat]

def phasePath : Path middlePoint (physicalSwap true middlePoint) where
  toFun := phasePhysical
  continuous_toFun := continuous_phasePhysical
  source' := phasePhysical_zero
  target' := phasePhysical_one

theorem swap_false_middle : physicalSwap false middlePoint = middlePoint := by
  apply Subtype.ext
  simp [physicalSwap, middlePoint, leftPhysical, radialScale,
    KinkyPlumbing.signedSwap_apply, KinkyPlumbing.planeTwist]

/-- The positive case has precisely two nonconstant radial pieces; it has
no inserted constant middle interval. The negative case has a genuine phase arc. -/
def localPhysicalPath (negative : Bool) : Path leftPoint (physicalSwap negative leftPoint) := by
  cases negative
  · exact leftRadial.trans ((rightRadial false).cast swap_false_middle.symm rfl)
  · exact (leftRadial.trans phasePath).trans (rightRadial true)

def localBoundaryPoint (negative : Bool) (p : PhysicalBoundary) : localBoundary negative :=
  ⟨(KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).symm ⟨p, p.2.1⟩, by
    change ¬ (_ < normalRadius ∨ _ < normalRadius)
    have h : KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
        ((KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num)).symm ⟨p, p.2.1⟩) =
        (p : KinkyPlumbing.Ambient) :=
      congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph negative
        (by norm_num : normalRadius ≤ portRadius)).apply_symm_apply _)
    rw [h]
    exact not_or.mpr ⟨not_lt_of_ge p.2.2.1, not_lt_of_ge p.2.2.2⟩⟩

theorem continuous_localBoundaryPoint (negative : Bool) : Continuous (localBoundaryPoint negative) :=
  ((KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).symm.continuous.comp
      (continuous_subtype_val.subtype_mk _)).subtype_mk _

def localBoundaryMap (negative : Bool) : PhysicalBoundary → BoundarySpace negative :=
  localBoundaryInclusion negative ∘ localBoundaryPoint negative

theorem continuous_localBoundaryMap (negative : Bool) : Continuous (localBoundaryMap negative) :=
  (continuous_localBoundaryInclusion negative).comp (continuous_localBoundaryPoint negative)

theorem localBoundaryMap_left (negative : Bool) :
    localBoundaryMap negative leftPoint = boundaryPort negative false := by
  apply Subtype.ext
  apply congrArg (localInclusion negative)
  apply (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).injective
  apply Subtype.ext
  change KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      ((KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num)).symm ⟨leftPoint, leftPoint.2.1⟩) = _
  rw [show KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      ((KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num)).symm ⟨leftPoint, leftPoint.2.1⟩) =
      (leftPoint : KinkyPlumbing.Ambient) from congrArg Subtype.val
        ((KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).apply_symm_apply _)]
  change (leftPoint : KinkyPlumbing.Ambient) =
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (localPorts negative (false, markedPort))
  rw [GlobalPlumbingCore.localPorts_realization]
  simp [leftPoint, leftPhysical, radialScale, markedPort]

theorem localBoundaryMap_right (negative : Bool) :
    localBoundaryMap negative (physicalSwap negative leftPoint) = boundaryPort negative true := by
  apply Subtype.ext
  apply congrArg (localInclusion negative)
  apply (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).injective
  apply Subtype.ext
  change KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      ((KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num)).symm
        ⟨physicalSwap negative leftPoint, (physicalSwap negative leftPoint).2.1⟩) = _
  rw [show KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      ((KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num)).symm
        ⟨physicalSwap negative leftPoint, (physicalSwap negative leftPoint).2.1⟩) =
      (physicalSwap negative leftPoint : KinkyPlumbing.Ambient) from congrArg Subtype.val
        ((KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).apply_symm_apply _)]
  change (physicalSwap negative leftPoint : KinkyPlumbing.Ambient) =
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (localPorts negative (true, markedPort))
  rw [GlobalPlumbingCore.localPorts_realization]
  simp [physicalSwap, leftPoint, leftPhysical, radialScale, markedPort]

def localBoundaryPath (negative : Bool) : Path (boundaryPort negative false) (boundaryPort negative true) :=
  ((localPhysicalPath negative).map (continuous_localBoundaryMap negative)).cast
    (localBoundaryMap_left negative).symm (localBoundaryMap_right negative).symm

def outsideBasePath (t : I) : Plane := ((1 - 2 * (t : ℝ) : ℝ) : ℂ) + imaginary portRadius

theorem outsideBasePath_norm (t : I) : ‖outsideBasePath t‖ ≤ 1 + portRadius := by
  have ht : |1 - 2 * (t : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
  calc
    _ ≤ ‖((1 - 2 * (t : ℝ) : ℝ) : ℂ)‖ + ‖imaginary portRadius‖ := norm_add_le _ _
    _ ≤ 1 + portRadius := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add ht norm_iBase.le

theorem outsideBasePath_mem (t : I) : outsideBasePath t ∈ outsideBase := by
  refine ⟨mem_closedBall_zero_iff.mpr ((outsideBasePath_norm t).trans (by norm_num)), ?_⟩
  have hd (b : Bool) : portRadius ≤ dist (outsideBasePath t) (center b) := by
    have h := Complex.im_le_norm (outsideBasePath t - center b)
    cases b <;> simpa [outsideBasePath, GlobalSelfPlumbing.center, imaginary, dist_eq_norm] using h
  rintro (h | h)
  · exact (not_lt_of_ge (hd false)) (by simpa [GlobalSelfPlumbing.center] using h)
  · exact (not_lt_of_ge (hd true)) (by simpa [GlobalSelfPlumbing.center] using h)

def outsideBoundaryPoint (t : I) : outsideBoundary :=
  ⟨(⟨outsideBasePath t, outsideBasePath_mem t⟩, markedPort.2), by
    intro h
    exact not_lt_of_ge norm_iNormal.ge h.2⟩

theorem continuous_outsideBoundaryPoint : Continuous outsideBoundaryPoint := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk _ continuous_const
  apply Continuous.subtype_mk
  unfold outsideBasePath imaginary
  fun_prop

theorem outsideBoundaryPoint_zero :
    (outsideBoundaryPoint 0 : Outside) = outsidePort false markedPort := by
  apply Prod.ext
  · apply Subtype.ext
    simp [outsideBoundaryPoint, outsideBasePath, outsidePort, GlobalSelfPlumbing.center, markedPort]
  · rfl

theorem outsideBoundaryPoint_one :
    (outsideBoundaryPoint 1 : Outside) = outsidePort true markedPort := by
  apply Prod.ext
  · apply Subtype.ext
    norm_num [outsideBoundaryPoint, outsideBasePath, outsidePort, GlobalSelfPlumbing.center, markedPort]
  · rfl

def outsideBoundaryPath (negative : Bool) : Path (boundaryPort negative false) (boundaryPort negative true) where
  toFun t := outsideBoundaryInclusion negative (outsideBoundaryPoint t)
  continuous_toFun := (continuous_outsideBoundaryInclusion negative).comp continuous_outsideBoundaryPoint
  source' := by
    apply Subtype.ext
    change outsideInclusion negative (outsideBoundaryPoint 0) = _
    rw [outsideBoundaryPoint_zero]
    exact (innerPort_coherence negative (false, markedPort)).symm
  target' := by
    apply Subtype.ext
    change outsideInclusion negative (outsideBoundaryPoint 1) = _
    rw [outsideBoundaryPoint_one]
    exact (innerPort_coherence negative (true, markedPort)).symm

def boundaryLoop (negative : Bool) : Path (boundaryPort negative false) (boundaryPort negative false) :=
  (localBoundaryPath negative).trans (outsideBoundaryPath negative).symm

def circleLoop (negative : Bool) : C(loopCircle, BoundarySpace negative) := pathToCircle (boundaryLoop negative)

theorem circleLoop_interval (negative : Bool) (t : I) :
    circleLoop negative ((t : ℝ) : loopCircle) = boundaryLoop negative t :=
  pathToCircle_coe _ t

theorem imaginary_injective : Function.Injective imaginary := by
  intro a b h
  have he := congrArg Complex.im h
  simpa [imaginary] using he

theorem radialScale_eq_normal (t : I) : radialScale t = normalRadius ↔ t = 1 := by
  constructor
  · intro h
    apply Subtype.ext
    norm_num [radialScale, portRadius, normalRadius] at h
    change (t : ℝ) = 1
    linarith
  · rintro rfl
    norm_num [radialScale]

theorem radialScale_eq_base (t : I) : radialScale t = portRadius ↔ t = 0 := by
  constructor
  · intro h
    norm_num [radialScale, portRadius, normalRadius] at h
    exact h
  · rintro rfl
    norm_num [radialScale]

theorem injective_leftRadial : Function.Injective leftRadial := by
  intro s t h
  have he := congrArg (fun p : PhysicalBoundary => ((p : KinkyPlumbing.Ambient).1).im) h
  change (imaginary (radialScale s)).im = (imaginary (radialScale t)).im at he
  simp only [imaginary, Complex.mul_im, Complex.I_re, Complex.ofReal_im, zero_mul,
    Complex.I_im, Complex.ofReal_re, one_mul, zero_add] at he
  apply Subtype.ext
  norm_num [radialScale, portRadius, normalRadius] at he
  linarith

theorem injective_physicalSwap (negative : Bool) : Function.Injective (physicalSwap negative) := by
  intro p q h
  apply Subtype.ext
  exact (KinkyPlumbing.signedSwap negative).injective (congrArg Subtype.val h)

theorem injective_rightRadial (negative : Bool) : Function.Injective (rightRadial negative) := by
  intro s t h
  have he := injective_leftRadial (injective_physicalSwap negative h)
  have hc := congrArg (fun u : I => (u : ℝ)) he
  apply Subtype.ext
  change 1 - (s : ℝ) = 1 - (t : ℝ) at hc
  linarith

theorem injective_phasePath : Function.Injective phasePath := by
  intro s t h
  have he := congrArg (fun p : PhysicalBoundary => (p : KinkyPlumbing.Ambient).1) h
  have hi : imaginary normalRadius ≠ 0 := by
    intro hh
    have hn := norm_iNormal
    rw [hh, norm_zero] at hn
    norm_num at hn
  have hc : Circle.exp (Real.pi * (s : ℝ)) = Circle.exp (Real.pi * (t : ℝ)) :=
    Subtype.ext (mul_right_cancel₀ hi he)
  have ha := congrArg (fun z : Circle => Complex.arg (z : ℂ)) hc
  rw [Circle.arg_exp (by nlinarith [Real.pi_pos, s.2.1]) (by nlinarith [Real.pi_pos, s.2.2]),
    Circle.arg_exp (by nlinarith [Real.pi_pos, t.2.1]) (by nlinarith [Real.pi_pos, t.2.2])] at ha
  apply Subtype.ext
  nlinarith [Real.pi_pos]

theorem injective_outsideBoundaryPath (negative : Bool) :
    Function.Injective (outsideBoundaryPath negative) := by
  intro s t h
  have he := (isClosedEmbedding_outsideInclusion negative).injective (congrArg Subtype.val h)
  have hr := congrArg (fun p : Outside => (p.1 : Plane).re) he
  change (outsideBasePath s).re = (outsideBasePath t).re at hr
  simp only [outsideBasePath, Complex.add_re, Complex.ofReal_re, imaginary,
    Complex.mul_re, Complex.I_re, Complex.ofReal_im, mul_zero, zero_mul, sub_self, add_zero] at hr
  apply Subtype.ext
  linarith

theorem left_right_false_meet (s t : I) (h : leftRadial s = rightRadial false t) :
    leftRadial s = middlePoint := by
  have he := congrArg (fun p : PhysicalBoundary => (p : KinkyPlumbing.Ambient).1) h
  change imaginary (radialScale s) = imaginary normalRadius at he
  have hs := (radialScale_eq_normal s).mp (imaginary_injective he)
  subst s
  rfl

theorem left_phase_meet (s t : I) (h : leftRadial s = phasePath t) :
    leftRadial s = middlePoint := by
  have he := congrArg (fun p : PhysicalBoundary => ‖(p : KinkyPlumbing.Ambient).1‖) h
  change ‖imaginary (radialScale s)‖ = ‖phaseCoordinate t‖ at he
  rw [norm_imaginary ((show 0 ≤ normalRadius by norm_num).trans (radialScale_bounds s).1),
    norm_phaseCoordinate] at he
  have hs := (radialScale_eq_normal s).mp he
  subst s
  rfl

theorem phase_right_true_meet (s t : I) (h : phasePath s = rightRadial true t) :
    phasePath s = physicalSwap true middlePoint := by
  have he := congrArg (fun p : PhysicalBoundary => ‖(p : KinkyPlumbing.Ambient).2‖) h
  change ‖phaseCoordinate s‖ =
    ‖KinkyPlumbing.planeTwist true (imaginary (radialScale (unitInterval.symm t)))‖ at he
  rw [norm_phaseCoordinate, KinkyPlumbing.norm_planeTwist,
    norm_imaginary ((show 0 ≤ normalRadius by norm_num).trans (radialScale_bounds _).1)] at he
  have ht := (radialScale_eq_normal (unitInterval.symm t)).mp he.symm
  have hv := congrArg (fun u : I => (u : ℝ)) ht
  have ht0 : t = 0 := Subtype.ext (by change 1 - (t : ℝ) = 1 at hv; change (t : ℝ) = 0; linarith)
  subst t
  exact h.trans (rightRadial true).source

theorem left_ne_right_true (s t : I) : leftRadial s ≠ rightRadial true t := by
  intro h
  have he := congrArg (fun p : PhysicalBoundary => ((p : KinkyPlumbing.Ambient).1).im) h
  change (imaginary (radialScale s)).im = (KinkyPlumbing.planeTwist true (imaginary normalRadius)).im at he
  simp [KinkyPlumbing.planeTwist, imaginary] at he
  have hb := (radialScale_bounds s).1
  norm_num [normalRadius] at he hb
  linarith

theorem injective_localPhysicalPath (negative : Bool) : Function.Injective (localPhysicalPath negative) := by
  cases negative
  · apply injective_trans injective_leftRadial (injective_rightRadial false)
    rintro _ ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    exact left_right_false_meet s t ht.symm
  · have hp : Function.Injective (leftRadial.trans phasePath) := by
      apply injective_trans injective_leftRadial injective_phasePath
      rintro _ ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
      exact left_phase_meet s t ht.symm
    apply injective_trans hp (injective_rightRadial true)
    rintro x ⟨hx, ⟨t, ht⟩⟩
    rw [Path.trans_range] at hx
    rcases hx with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact (left_ne_right_true s t (hs.trans ht.symm)).elim
    · exact hs.symm.trans (phase_right_true_meet s t (hs.trans ht.symm))

theorem injective_localBoundaryMap (negative : Bool) : Function.Injective (localBoundaryMap negative) := by
  intro p q h
  have he := (isClosedEmbedding_localInclusion negative).injective (congrArg Subtype.val h)
  have hh := congrArg (KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)) he
  change (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius))
      ((KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num)).symm ⟨p, p.2.1⟩) =
    (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius))
      ((KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num)).symm ⟨q, q.2.1⟩) at hh
  rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at hh
  exact Subtype.ext (congrArg (fun p : KinkyPlumbing.closedCrossSet normalRadius portRadius =>
    (p : KinkyPlumbing.Ambient)) hh)

theorem injective_localBoundaryPath (negative : Bool) : Function.Injective (localBoundaryPath negative) :=
  (injective_localBoundaryMap negative).comp (injective_localPhysicalPath negative)

/-- The outside segment can touch any gluing port only at its two actual
endpoints. This checks all port angles and both port indices. -/
theorem outsideBoundaryPoint_eq_port (t : I) (a : Ports)
    (h : outsidePorts a = (outsideBoundaryPoint t : Outside)) : t = 0 ∨ t = 1 := by
  have he := congrArg (fun p : Outside => (p.1 : Plane)) h
  change center a.1 + (a.2.1 : Plane) = outsideBasePath t at he
  have hn : ‖outsideBasePath t - center a.1‖ = portRadius := by
    rw [← he]
    simp
  have hi : (outsideBasePath t - center a.1).im = portRadius := by
    cases a.1 <;> simp [outsideBasePath, GlobalSelfPlumbing.center, imaginary]
  have hsq := Complex.sq_norm_sub_sq_im (outsideBasePath t - center a.1)
  rw [hn, hi, sub_self] at hsq
  have hr : (outsideBasePath t - center a.1).re = 0 := sq_eq_zero_iff.mp hsq.symm
  cases hb : a.1
  · left
    simp [outsideBasePath, GlobalSelfPlumbing.center, hb, imaginary] at hr
    exact hr
  · right
    apply Subtype.ext
    simp [outsideBasePath, GlobalSelfPlumbing.center, hb, imaginary] at hr
    change (t : ℝ) = 1
    linarith

theorem local_outside_intersection (negative : Bool) :
    range (localBoundaryPath negative) ∩ range (outsideBoundaryPath negative).symm ⊆
      {boundaryPort negative false, boundaryPort negative true} := by
  rintro x ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
  have he : localBoundaryPath negative s = outsideBoundaryPath negative (unitInterval.symm t) :=
    hs.trans ht.symm
  have hglobal := congrArg (fun p : BoundarySpace negative => (p : Space negative)) he
  change localInclusion negative
      (localBoundaryPoint negative (localPhysicalPath negative s)) =
    outsideInclusion negative (outsideBoundaryPoint (unitInterval.symm t)) at hglobal
  obtain ⟨a, _, ha⟩ :=
    (adjunction_cell_eq_lower_iff (localPorts negative) outsidePorts injective_outsidePorts
      (localBoundaryPoint negative (localPhysicalPath negative s))
      (outsideBoundaryPoint (unitInterval.symm t))).mp hglobal
  rcases outsideBoundaryPoint_eq_port (unitInterval.symm t) a ha with h0 | h1
  · left
    have hout : outsideBoundaryPath negative (unitInterval.symm t) = boundaryPort negative false := by
      rw [h0]
      exact (outsideBoundaryPath negative).source
    exact hs.symm.trans (he.trans hout)
  · right
    have hout : outsideBoundaryPath negative (unitInterval.symm t) = boundaryPort negative true := by
      rw [h1]
      exact (outsideBoundaryPath negative).target
    exact hs.symm.trans (he.trans hout)

theorem injective_circleLoop (negative : Bool) : Function.Injective (circleLoop negative) := by
  apply pathToCircle_trans_injective (injective_localBoundaryPath negative) ?_
    (local_outside_intersection negative)
  intro s t h
  have he := injective_outsideBoundaryPath negative h
  have hv := congrArg (fun u : I => (u : ℝ)) he
  apply Subtype.ext
  change 1 - (s : ℝ) = 1 - (t : ℝ) at hv
  linarith

theorem isClosedEmbedding_circleLoop (negative : Bool) : IsClosedEmbedding (circleLoop negative) :=
  (circleLoop negative).continuous.isClosedEmbedding (injective_circleLoop negative)

/-- The interval parametrization has no extra fibers: only its two closing
endpoints are identified. -/
theorem boundaryLoop_eq_iff (negative : Bool) (s t : I) :
    boundaryLoop negative s = boundaryLoop negative t ↔
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  constructor
  · intro h
    have hc : ((s : ℝ) : loopCircle) = ((t : ℝ) : loopCircle) := by
      apply injective_circleLoop negative
      rwa [circleLoop_interval, circleLoop_interval]
    by_cases hs : s = 1 <;> by_cases ht : t = 1
    · exact Or.inl (hs.trans ht.symm)
    · have hti : (t : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨t.2.1,
        lt_of_le_of_ne t.2.2 (fun h => ht (Subtype.ext h))⟩
      have ht0 : t = 0 := by
        apply Subtype.ext
        apply (AddCircle.coe_eq_zero_iff_of_mem_Ico hti).mp
        rw [hs] at hc
        exact hc.symm.trans (AddCircle.coe_period (1 : ℝ))
      exact Or.inr (Or.inr ⟨hs, ht0⟩)
    · have hsi : (s : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨s.2.1,
        lt_of_le_of_ne s.2.2 (fun h => hs (Subtype.ext h))⟩
      have hs0 : s = 0 := by
        apply Subtype.ext
        apply (AddCircle.coe_eq_zero_iff_of_mem_Ico hsi).mp
        rw [ht] at hc
        exact hc.trans (AddCircle.coe_period (1 : ℝ))
      exact Or.inr (Or.inl ⟨hs0, ht⟩)
    · have hsi : (s : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := ⟨s.2.1,
        by simpa only [zero_add] using lt_of_le_of_ne s.2.2 (fun h => hs (Subtype.ext h))⟩
      have hti : (t : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := ⟨t.2.1,
        by simpa only [zero_add] using lt_of_le_of_ne t.2.2 (fun h => ht (Subtype.ext h))⟩
      exact Or.inl (Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico hsi hti).mp hc))
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact (boundaryLoop negative).source.trans (boundaryLoop negative).target.symm
    · exact (boundaryLoop negative).target.trans (boundaryLoop negative).source.symm

end Poincare4D.GlobalPlumbingBoundaryLoop
