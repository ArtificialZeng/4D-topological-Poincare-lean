import A9YSeamCoreHelpers
import A9XPositiveLeftFlow5
import A9XRightArmGerm5
import A9XPositiveCenterSupport6

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace Poincare4D.A9Y
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount)
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (leftParameter rightParameter gap longitudinal)
open DifferentialGeometry.Topology (loopCircle)
open SmoothStageLead (SeamIndex eArg)
open ThreeStageSmoothAtlas (collarReal collarRadius1 collarRadius2)
open A9X

/-- Exact positive-collar depth `d(u, ℓ) > 0` inverting `collarReal false` on the flat slice
`q.2 = 0` for the positive plumbing core at radial coordinate `u < 1` and longitude `ℓ`. -/
def positiveCollarDepth (u ℓ : ℝ) : ℝ :=
  let x₁ := (u - 1) * normalRadius + (2 - u) * max (-ℓ) 0
  let x₂ := (u - 1) * normalRadius + (2 - u) * max ℓ 0
  (2 / 3 : ℝ) * (-(x₁ + x₂) + Real.sqrt (x₁ ^ 2 - x₁ * x₂ + x₂ ^ 2))

theorem positiveCollarDepth_pos {u ℓ : ℝ} (hu : u < 1) :
    0 < positiveCollarDepth u ℓ := by
  unfold positiveCollarDepth
  set x₁ := (u - 1) * normalRadius + (2 - u) * max (-ℓ) 0
  set x₂ := (u - 1) * normalRadius + (2 - u) * max ℓ 0
  have hmin : min x₁ x₂ < 0 := by
    have hn : (u - 1) * normalRadius < 0 := by norm_num [normalRadius]; linarith
    rcases le_or_gt ℓ 0 with h | h
    · have hx2 : x₂ = (u - 1) * normalRadius := by
        dsimp [x₂]; rw [max_eq_right h, mul_zero, add_zero]
      exact (min_le_right x₁ x₂).trans_lt (hx2.symm ▸ hn)
    · have hx1 : x₁ = (u - 1) * normalRadius := by
        dsimp [x₁]; rw [max_eq_right (neg_nonpos.mpr h.le), mul_zero, add_zero]
      exact (min_le_left x₁ x₂).trans_lt (hx1.symm ▸ hn)
  have hrad_nn : 0 ≤ x₁ ^ 2 - x₁ * x₂ + x₂ ^ 2 := by
    have : x₁ ^ 2 - x₁ * x₂ + x₂ ^ 2 = (x₁ - x₂ / 2) ^ 2 + (3 / 4) * x₂ ^ 2 := by ring
    rw [this]; positivity
  set R := Real.sqrt (x₁ ^ 2 - x₁ * x₂ + x₂ ^ 2)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = x₁ ^ 2 - x₁ * x₂ + x₂ ^ 2 := Real.sq_sqrt hrad_nn
  have hlt : x₁ + x₂ < R := by
    by_cases hs : x₁ + x₂ < 0
    · linarith
    · push Not at hs
      have hprod : x₁ * x₂ < 0 := by
        rcases min_cases x₁ x₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hx1 : x₁ < 0 := h1 ▸ hmin
          have hx2 : 0 < x₂ := by linarith
          nlinarith
        · have hx2 : x₂ < 0 := h1 ▸ hmin
          have hx1 : 0 < x₁ := by linarith
          nlinarith
      have hsq : (x₁ + x₂) ^ 2 < R ^ 2 := by linarith
      nlinarith
  linarith

/-- Exact algebraic inversion of `collarReal false` on the flat slice `q.2 = 0`:
for every `u < 1` and `ℓ ∈ ℝ`, the positive core point lies on `q.2 = 0` at `d = positiveCollarDepth u ℓ`
and longitude `ℓ' = (2 - u) * ℓ`. -/
theorem positiveCollar_flat_eq (u ℓ : ℝ) (hu : u < 1) :
    let d := positiveCollarDepth u ℓ
    let ℓ' := (2 - u) * ℓ
    let τ' := (ℓ' - leftParameter false) / (rightParameter false - leftParameter false) / 2
    collarReal false ((τ', 0), d) =
      ((u * normalRadius + (2 - u) * max (-ℓ) 0) • (Circle.exp (Real.pi / 2) : ℂ),
       (u * normalRadius + (2 - u) * max ℓ 0) • (Circle.exp (Real.pi / 2) : ℂ)) := by
  intro d ℓ' τ'
  set x₁ := (u - 1) * normalRadius + (2 - u) * max (-ℓ) 0
  set x₂ := (u - 1) * normalRadius + (2 - u) * max ℓ 0
  have hd_pos : 0 < d := positiveCollarDepth_pos hu
  have hdiff : x₂ - x₁ = ℓ' := by
    dsimp [x₁, x₂, ℓ']
    rcases le_or_gt ℓ 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h.le, max_eq_right (neg_nonpos.mpr h.le)]; ring
  have hrad_nn : 0 ≤ x₁ ^ 2 - x₁ * x₂ + x₂ ^ 2 := by
    have : x₁ ^ 2 - x₁ * x₂ + x₂ ^ 2 = (x₁ - x₂ / 2) ^ 2 + (3 / 4) * x₂ ^ 2 := by ring
    rw [this]; positivity
  set R := Real.sqrt (x₁ ^ 2 - x₁ * x₂ + x₂ ^ 2)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = x₁ ^ 2 - x₁ * x₂ + x₂ ^ 2 := Real.sq_sqrt hrad_nn
  have hd_eq : d = (2 / 3 : ℝ) * (-(x₁ + x₂) + R) := rfl
  have hpos_rhs : 0 ≤ 2 * d + (x₁ + x₂) := by
    have h1 : 2 * d + (x₁ + x₂) = (4 * R - (x₁ + x₂)) / 3 := by rw [hd_eq]; ring
    rw [h1]
    have h2 : (x₁ + x₂) ^ 2 ≤ (4 * R) ^ 2 := by
      have : (4 * R) ^ 2 - (x₁ + x₂) ^ 2 = 6 * x₁ ^ 2 + 6 * x₂ ^ 2 + 9 * (x₁ - x₂) ^ 2 := by
        nlinarith [hR_sq]
      nlinarith [sq_nonneg x₁, sq_nonneg x₂, sq_nonneg (x₁ - x₂)]
    nlinarith
  have hsqrt_eq : Real.sqrt ((-ℓ') ^ 2 + d ^ 2) = 2 * d + (x₁ + x₂) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) hpos_rhs]
    have hquad : 3 * d ^ 2 + 4 * (x₁ + x₂) * d + 4 * x₁ * x₂ = 0 := by
      have h1 : 9 * (3 * d ^ 2 + 4 * (x₁ + x₂) * d + 4 * x₁ * x₂) =
          12 * (R ^ 2 - (x₁ ^ 2 - x₁ * x₂ + x₂ ^ 2)) := by rw [hd_eq]; ring
      nlinarith [hR_sq]
    rw [← hdiff]; nlinarith [hquad]
  have hrad1 : collarRadius1 d (-ℓ') = u * normalRadius + (2 - u) * max (-ℓ) 0 := by
    unfold collarRadius1; rw [hsqrt_eq, ← hdiff]; dsimp [x₁]; ring
  have hrad2 : collarRadius2 d (-ℓ') = u * normalRadius + (2 - u) * max ℓ 0 := by
    unfold collarRadius2; rw [hsqrt_eq, ← hdiff]; dsimp [x₂]; ring
  have hw : rightParameter false - leftParameter false ≠ 0 :=
    (sub_pos.mpr (generatorParameter_width false)).ne'
  have hline : AffineMap.lineMap (leftParameter false) (rightParameter false) (2 * τ') = ℓ' := by
    rw [AffineMap.lineMap_apply_ring']; dsimp [τ']; field_simp [hw]; ring
  have hpi : -BoundaryPeriodicLocal.epsilon false * (Real.pi / 2) +
      BoundaryPeriodicLocal.phaseConstant false = Real.pi / 2 := by
    unfold BoundaryPeriodicLocal.epsilon BoundaryPeriodicLocal.phaseConstant
    simp only [Bool.false_eq_true, ite_false]; ring
  unfold collarReal ThreeStageSmoothAtlas.collarBase ThreeStageSmoothAtlas.collarAngle
  simp only [Bool.false_eq_true, ite_false, Complex.zero_re, Complex.zero_im, zero_div, add_zero,
    mul_zero, hline, hpi, hrad1, hrad2]

/-- On any positive port (`Q.sign 1 a.1 a.2 = false`) and any stage `S` with `SeamRead S`,
at the attaching-circle end of the positive corner curve `z₀ = r • eArg (1/4)` (strictly off
`joinSupport`), `actualExtendedCore Q a` lies identically in the flat 2-plane `{q.2 = 0}` of the
crossing chart `φ` on BOTH sides of `‖z‖ = r`. -/
theorem positiveCenterAttaching_flat_read {Q : LevelTree} (S : SmoothStage Q 2) (hS : SeamRead S)
    (w : Vertex Q 2) (hpos : Q.sign 1 (Q.children 1 w).1 (Q.children 1 w).2 = false) :
    letI := S.charts
    let a := Q.children 1 w
    let z₀ : Plane := FiniteKinkPorts.outerRadius (childCount Q 1 a) • eArg (1 / 4)
    ∃ (φ : PartialDiffeomorph 𝓘(ℝ, FourSpace) (𝓡∂ 4) FourSpace (Stage Q 2) ∞)
      (q₀ : FourSpace),
      q₀ ∈ φ.source ∧ q₀.2 = 0 ∧ φ q₀ = (actualExtendedCore Q a z₀).val ∧
      ∀ᶠ z in 𝓝 z₀, ∃ q ∈ φ.source, q.2 = 0 ∧ φ q = (actualExtendedCore Q a z).val := by
  let _ := S.charts
  let a := Q.children 1 w
  let s : SeamIndex Q 2 := ⟨1, by decide, w⟩
  have hwa : (Q.children 1).symm a = w := (Q.children 1).symm_apply_apply w
  have hcount : childCount Q 1 a = s.count := by
    change Q.kinkCount 2 ((Q.children 1).symm a) = Q.kinkCount 2 w; rw [hwa]
  obtain ⟨ε, η₀, Γ, hε, hεδ, hη0, hη1, _, hφAll, hseam, hchild, _, hloc, _⟩ := hS s
  obtain ⟨φ, hφ_src, hφ_eq⟩ := hφAll (1 / 4)
  let r := FiniteKinkPorts.outerRadius s.count
  have hr : 0 < r := FiniteKinkPorts.outerRadius_pos _
  have hδ : 0 < s.delta := hε.trans hεδ
  let z₀ : Plane := FiniteKinkPorts.outerRadius (childCount Q 1 a) • eArg (1 / 4)
  have hz₀_eq : z₀ = r • eArg (1 / 4) := by dsimp [z₀, r]; rw [hcount]
  have hz₀_norm : ‖z₀‖ = r := by
    have he : ‖eArg (1 / 4)‖ = 1 := mem_sphere_zero_iff_norm.mp (Circle.exp (2 * Real.pi * (1 / 4))).property
    rw [hz₀_eq, norm_smul, Real.norm_of_nonneg hr.le, he, mul_one]
  let q₀ : FourSpace := ((1 / 4 : ℂ), (0 : ℂ))
  have hq₀_mem : q₀ ∈ φ.source := by
    rw [hφ_src]; refine ⟨by simpa [q₀] using hε, by simpa [q₀] using hδ, by simp [q₀]⟩
  have hq₀_val : φ q₀ = (actualExtendedCore Q a z₀).val := by
    rw [hφ_eq q₀ hq₀_mem]
    obtain ⟨m, hm1, hm2, hΓ⟩ := hseam q₀ (by simpa [q₀] using hε) (by simpa [q₀] using hδ) (by simp [q₀])
    rw [hΓ]
    exact actualCore_eq_childMark w (1 / 4) z₀ hz₀_eq m (by simpa [q₀] using hm1) (by simpa [q₀] using hm2)
  refine ⟨φ, q₀, hq₀_mem, rfl, hq₀_val, ?_⟩
  let lift := seamPhaseLift (1 / 4)
  let uFun : Plane → ℝ := fun z => r / ‖z‖
  let ℓFun : Plane → ℝ := fun z =>
    leftParameter false + 2 * lift z * (rightParameter false - leftParameter false)
  let dFun : Plane → ℝ := fun z => positiveCollarDepth (uFun z) (ℓFun z)
  let τ'Fun : Plane → ℝ := fun z =>
    ((2 - uFun z) * ℓFun z - leftParameter false) / (rightParameter false - leftParameter false) / 2
  have hLift0 : lift z₀ = 1 / 4 := by rw [hz₀_eq]; exact (seamPhaseLift_at_circle r (1 / 4) hr).2
  have hLiftC : ContinuousAt lift z₀ := by rw [hz₀_eq]; exact seamPhaseLift_continuousAt r (1 / 4) hr
  have huC : ContinuousAt uFun z₀ := continuousAt_const.div continuous_norm.continuousAt (by rw [hz₀_norm]; exact hr.ne')
  have hu0 : uFun z₀ = 1 := by dsimp [uFun]; rw [hz₀_norm, div_self hr.ne']
  have hℓC : ContinuousAt ℓFun z₀ := continuousAt_const.add ((continuousAt_const.mul hLiftC).mul continuousAt_const)
  have hℓ0 : ℓFun z₀ = 0 := by
    dsimp [ℓFun]; rw [hLift0]; simp only [leftParameter, rightParameter, Bool.false_eq_true, ite_false]; ring
  have hdC : ContinuousAt dFun z₀ := by
    unfold dFun positiveCollarDepth; fun_prop
  have hd0 : dFun z₀ = 0 := by
    dsimp [dFun, positiveCollarDepth]; rw [hu0, hℓ0]; simp
  have hτ'C : ContinuousAt τ'Fun z₀ := by
    unfold τ'Fun; fun_prop
  have hτ'0 : τ'Fun z₀ = 1 / 4 := by
    dsimp [τ'Fun]; rw [hu0, hℓ0]
    simp only [leftParameter, rightParameter, Bool.false_eq_true, ite_false]
    norm_num [gap, normalRadius, portRadius]
  have hN1 : ∀ᶠ z in 𝓝 z₀, |r - ‖z‖| < ε :=
    (continuousAt_const.sub continuous_norm.continuousAt).abs.preimage_mem_nhds
      (Iio_mem_nhds (by change |r - ‖z₀‖| < ε; rw [hz₀_norm, sub_self, abs_zero]; exact hε))
  have hN2 : ∀ᶠ z in 𝓝 z₀, |lift z - 1 / 4| < 1 / 4 :=
    (hLiftC.sub continuousAt_const).abs.preimage_mem_nhds
      (Iio_mem_nhds (by change |lift z₀ - 1 / 4| < 1 / 4; rw [hLift0, sub_self, abs_zero]; norm_num))
  have hN3 : ∀ᶠ z in 𝓝 z₀, |dFun z| < ε :=
    hdC.abs.preimage_mem_nhds (Iio_mem_nhds (by rw [hd0, abs_zero]; exact hε))
  have hN4 : ∀ᶠ z in 𝓝 z₀, |τ'Fun z - 1 / 4| < 1 / 4 :=
    (hτ'C.sub continuousAt_const).abs.preimage_mem_nhds
      (Iio_mem_nhds (by change |τ'Fun z₀ - 1 / 4| < 1 / 4; rw [hτ'0, sub_self, abs_zero]; norm_num))
  have hN5 : ∀ᶠ z in 𝓝 z₀, 1 / 32 < τ'Fun z ∧ τ'Fun z < 1 / 2 - 1 / 32 :=
    hτ'C.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨by rw [hτ'0]; norm_num, by rw [hτ'0]; norm_num⟩)
  have hN6 : ∀ᶠ z in 𝓝 z₀, 0 < lift z ∧ lift z < 1 / 2 :=
    hLiftC.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨by rw [hLift0]; norm_num, by rw [hLift0]; norm_num⟩)
  filter_upwards [hN1, hN2, hN3, hN4, hN5, hN6] with z h1 h2 h3 h4 h5 h6
  rcases lt_trichotomy ‖z‖ r with hlt | heq | hgt
  · let q : FourSpace := ((lift z : ℂ) + ((r - ‖z‖ : ℝ) : ℂ) * Complex.I, (0 : ℂ))
    have hq_im : q.1.im = r - ‖z‖ := by simp [q]
    have hq_re : q.1.re = lift z := by simp [q]
    have hq_mem : q ∈ φ.source := by
      rw [hφ_src]; refine ⟨by rwa [hq_im], by simpa [q] using hδ, by rwa [hq_re]⟩
    refine ⟨q, hq_mem, rfl, ?_⟩
    rw [hφ_eq q hq_mem]
    obtain ⟨o, ho, hΓ⟩ := hchild q (by rwa [hq_im]) (by simpa [q] using hδ) (by linarith [hq_im])
    rw [hΓ]
    apply actualCore_eq_childOutside w z hlt.le o
    rw [ho]; unfold SmoothStageLead.childCoord
    rw [hq_im, hq_re, show q.2 = 0 from rfl, smul_zero, mul_zero, sub_sub_cancel]
    exact Prod.ext (seamPhaseLift_reconstruct (1 / 4) z) rfl
  · let q : FourSpace := ((lift z : ℂ), (0 : ℂ))
    have hq_mem : q ∈ φ.source := by
      rw [hφ_src]; refine ⟨by simpa [q] using hε, by simpa [q] using hδ, by simpa [q] using h2⟩
    refine ⟨q, hq_mem, rfl, ?_⟩
    rw [hφ_eq q hq_mem]
    obtain ⟨m, hm1, hm2, hΓ⟩ := hseam q (by simpa [q] using hε) (by simpa [q] using hδ) (by simp [q])
    rw [hΓ]
    exact actualCore_eq_childMark w (lift z) z
      (by change z = r • eArg (lift z); rw [← heq]; exact (seamPhaseLift_reconstruct (1 / 4) z).symm) m
      (by simpa [q] using hm1) (by simpa [q] using hm2)
  · let d := dFun z; let u := uFun z; let ℓ := ℓFun z; let τ' := τ'Fun z
    have hu_pos : 0 < u := div_pos hr (hr.trans hgt)
    have hu_lt : u < 1 := (div_lt_one (hr.trans hgt)).mpr hgt
    have hd_pos : 0 < d := positiveCollarDepth_pos hu_lt
    let q : FourSpace := ((τ' : ℂ) + ((-d : ℝ) : ℂ) * Complex.I, (0 : ℂ))
    have hq_im : q.1.im = -d := by simp [q]
    have hq_re : q.1.re = τ' := by simp [q]
    have hq_mem : q ∈ φ.source := by
      rw [hφ_src]; refine ⟨by rw [hq_im, abs_neg]; exact h3, by simpa [q] using hδ, by rwa [hq_re]⟩
    refine ⟨q, hq_mem, rfl, ?_⟩
    rw [hφ_eq q hq_mem]
    obtain ⟨hcr, hΓ⟩ := hloc q (by rw [hq_im, abs_neg]; exact h3) (by simpa [q] using hδ)
      (by linarith [hq_im]) (by rw [hq_re]; linarith [h5.1, hη1]) (by rw [hq_re]; linarith [h5.2, hη1])
    rw [hΓ]
    let uI : unitInterval := ⟨u, hu_pos.le, hu_lt.le⟩
    let tI : unitInterval := ⟨2 * lift z, by linarith [h6.1], by linarith [h6.2]⟩
    have hℓ_eq : longitudinal false tI = ℓ := by
      rw [longitudinal, AffineMap.lineMap_apply_ring']; dsimp [ℓ, ℓFun, tI]; ring
    have hℓ_mem : ℓ ∈ Icc (leftParameter false) (rightParameter false) := by
      rw [← hℓ_eq]; exact BoundaryPeriodicLocal.longitudinal_mem false tI
    have ht_eq : generatorTimeAt false ℓ hℓ_mem = tI :=
      BoundaryPeriodicCore.injective_longitudinal false (by rw [generatorTimeAt_read, hℓ_eq])
    have hcol : collarReal false ((q.1.re, q.2), -q.1.im) = generatorLocalFlowCoords false tI uI := by
      rw [hq_re, hq_im, neg_neg, show q.2 = 0 from rfl, positiveCollar_flat_eq u ℓ hu_lt, ← ht_eq]
      rcases le_or_gt ℓ 0 with hle | hgt'
      · rw [positiveFirstArm_flow ℓ hle hℓ_mem uI]
        simp [max_eq_left (neg_nonneg.mpr hle), max_eq_right hle, uI]
      · rw [positiveSecondArm_flow ℓ hgt'.le hℓ_mem uI]
        simp [max_eq_left hgt'.le, max_eq_right (neg_nonpos.mpr hgt'.le), uI]
    have hz_ext : FiniteKinkPorts.outerRadius (childCount Q 1 a) ≤ ‖z‖ := hcount.symm ▸ hgt.le
    have hcore_cyl := corePlaneMapStage_cylinder (FiniteKinkPorts.outerRadius_pos (childCount Q 1 a))
      (extendedCoreDiskStage Q a) (extendedCoreCylinderStage Q a) (extendedCore_boundary_agrees Q a) ⟨z, hz_ext⟩
    change _ = (actualExtendedCore Q a z).val
    rw [show (actualExtendedCore Q a z).val = extendedCoreCylinderStage Q a
      (coreExteriorCoordinates (FiniteKinkPorts.outerRadius_pos (childCount Q 1 a)) ⟨z, hz_ext⟩) from hcore_cyl]
    have hcoord : coreExteriorCoordinates (FiniteKinkPorts.outerRadius_pos (childCount Q 1 a)) ⟨z, hz_ext⟩ =
        ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (generatorLocalPhase tI), uI) := by
      apply Prod.ext
      · apply Subtype.ext
        change (FiniteKinkPorts.outerRadius (childCount Q 1 a) / ‖z‖) • z = _
        rw [show generatorLocalPhase tI = (lift z : loopCircle) from by
          unfold generatorLocalPhase; congr 1; dsimp [tI]; ring, circleCoord_symm_eq]
        calc (FiniteKinkPorts.outerRadius (childCount Q 1 a) / ‖z‖) • z
            = (FiniteKinkPorts.outerRadius (childCount Q 1 a) / ‖z‖) • (‖z‖ • eArg (lift z)) := by
              rw [seamPhaseLift_reconstruct]
          _ = FiniteKinkPorts.outerRadius (childCount Q 1 a) • eArg (lift z) := by
              rw [smul_smul, div_mul_cancel₀ _ (hr.trans hgt).ne']
      · apply Subtype.ext; change FiniteKinkPorts.outerRadius (childCount Q 1 a) / ‖z‖ = r / ‖z‖; rw [hcount]
    rw [hcoord]
    change blockIn Q 2 1 one_le_two a.1 _ = blockIn Q 2 1 one_le_two a.1
      (connecting (SpinesR3Assembly.finiteSpines Q 2) (1 : Fin 2) a _)
    rw [connecting_localGenerator Q a tI uI]
    congr 1
    have hpt_eq : (KinkyPlumbing.closedPlumbingHomeomorph (Q.sign 1 a.1 a.2)
          (by norm_num : normalRadius ≤ portRadius)).symm ⟨_, hcr⟩ =
        GlobalPlumbingRetraction.localHomotopy (Q.sign 1 a.1 a.2) (unitInterval.symm uI, generatorLocalPatch _ tI) := by
      apply (KinkyPlumbing.closedPlumbingHomeomorph (Q.sign 1 a.1 a.2) (by norm_num)).injective
      rw [Homeomorph.apply_symm_apply]
      apply Subtype.ext
      change collarReal (Q.sign 1 a.1 a.2) ((q.1.re, q.2), -q.1.im) =
        KinkyPlumbing.closedRealization (Q.sign 1 a.1 a.2) _ _
      rw [generatorLocalFlowCoords_read, hpos]
      exact hcol
    exact congrArg (FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2) hpt_eq

end Poincare4D.A9Y
