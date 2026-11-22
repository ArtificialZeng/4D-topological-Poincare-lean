import A9YNegativeMiddleRead
import A9YSeamCoreHelpers
import A9XNegativeSeamRead4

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
open BoundaryPeriodicLocal (leftParameter rightParameter longitudinal)
open DifferentialGeometry.Topology (loopCircle)
open ThreeStageSmoothAtlas (smoothGraph collarReal)
open SmoothStageLead (SeamIndex eArg)
open A9X

/-- Two-sided seam read of `actualExtendedCore Q a` around `negativeMiddleAttachingSource a`
in a crossing chart of any stage `S` satisfying `SeamRead S`. -/
theorem negativeMiddle_attaching_read {Q : LevelTree} (S : SmoothStage Q 2) (hS : SeamRead S)
    (w : Vertex Q 2) (hneg : Q.sign 1 (Q.children 1 w).1 (Q.children 1 w).2 = true) :
    letI := S.charts
    let a := Q.children 1 w
    ∃ (φ : PartialDiffeomorph 𝓘(ℝ, FourSpace) (𝓡∂ 4) FourSpace (Stage Q 2) ∞)
      (q₀ : FourSpace),
      q₀ ∈ φ.source ∧ q₀.1.im = 0 ∧ φ q₀ = (actualExtendedCore Q a (negativeMiddleAttachingSource a)).val ∧
      ∀ᶠ z in 𝓝 (negativeMiddleAttachingSource a),
        ∃ q ∈ φ.source, φ q = (actualExtendedCore Q a z).val ∧
          q.2.im = 0 ∧ (0 ≤ q.1.im → q.2.re = 0) ∧
          (q.1.im < 0 → -(3 / 2 : ℝ) * q.1.im ^ 2 ≤ q.2.re ∧ q.2.re ≤ -(1 / 10 : ℝ) * q.1.im ^ 2) := by
  let _ := S.charts
  let a := Q.children 1 w
  let s : SeamIndex Q 2 := ⟨1, by decide, w⟩
  have hwa : (Q.children 1).symm a = w := (Q.children 1).symm_apply_apply w
  have hcount : childCount Q 1 a = s.count := by
    change Q.kinkCount 2 ((Q.children 1).symm a) = Q.kinkCount 2 w; rw [hwa]
  obtain ⟨ε, η₀, Γ, hε, hεδ, hη0, hη1, _, hφAll, hseam, hchild, _, hloc, _⟩ := hS s
  obtain ⟨φ, hφ_src, hφ_eq⟩ := hφAll negativeMiddlePhase
  let r := FiniteKinkPorts.outerRadius s.count
  have hr : 0 < r := FiniteKinkPorts.outerRadius_pos _
  have hδ : 0 < s.delta := hε.trans hεδ
  let z₀ := negativeMiddleAttachingSource a
  have hz₀_eq : z₀ = r • eArg negativeMiddlePhase := by
    change ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm
      (negativeMiddlePhase : loopCircle)).val = _
    rw [circleCoord_symm_eq, hcount]
  let q₀ : FourSpace := ((negativeMiddlePhase : ℂ), (0 : ℂ))
  have hq₀_mem : q₀ ∈ φ.source := by
    rw [hφ_src]; refine ⟨by simpa [q₀] using hε, by simpa [q₀] using hδ, by simp [q₀]⟩
  have hq₀_val : φ q₀ = (actualExtendedCore Q a z₀).val := by
    rw [hφ_eq q₀ hq₀_mem]
    obtain ⟨m, hm1, hm2, hΓ⟩ := hseam q₀ (by simpa [q₀] using hε) (by simpa [q₀] using hδ) (by simp [q₀])
    rw [hΓ]
    exact actualCore_eq_childMark w negativeMiddlePhase z₀ hz₀_eq m hm1 (by simpa [q₀] using hm2)
  refine ⟨φ, q₀, hq₀_mem, by simp [q₀], hq₀_val, ?_⟩
  let lift : Plane → ℝ := seamPhaseLift negativeMiddlePhase
  let uFun : Plane → ℝ := fun z => r / ‖z‖
  let DFun : Plane → ℝ := fun z => 2 * (1 - uFun z) * normalRadius
  let ℓFun : Plane → ℝ := fun z =>
    leftParameter true + 2 * lift z * (rightParameter true - leftParameter true)
  let uζFun : Plane → ℝ := fun z => ℓFun z - smoothGraph (DFun z) (ℓFun z)
  let τ'Fun : Plane → ℝ := fun z =>
    ((ℓFun z + smoothGraph (DFun z) (ℓFun z)) / 2 - leftParameter true) /
      (rightParameter true - leftParameter true) / 2
  have hz₀_norm : ‖z₀‖ = r := (negativeMiddleAttachingSource_norm a).trans (congrArg _ hcount)
  have hLift0 : lift z₀ = negativeMiddlePhase := by
    rw [hz₀_eq]; exact (seamPhaseLift_at_circle r negativeMiddlePhase hr).2
  have hLiftC : ContinuousAt lift z₀ := by
    rw [hz₀_eq]; exact seamPhaseLift_continuousAt r negativeMiddlePhase hr
  have huC : ContinuousAt uFun z₀ := continuousAt_const.div continuous_norm.continuousAt (by rw [hz₀_norm]; exact hr.ne')
  have hu0 : uFun z₀ = 1 := by dsimp [uFun]; rw [hz₀_norm, div_self hr.ne']
  have hDC : ContinuousAt DFun z₀ := (continuousAt_const.mul (continuousAt_const.sub huC)).mul continuousAt_const
  have hD0 : DFun z₀ = 0 := by dsimp [DFun]; rw [hu0]; ring
  have hℓC : ContinuousAt ℓFun z₀ := continuousAt_const.add ((continuousAt_const.mul hLiftC).mul continuousAt_const)
  have hℓ0 : ℓFun z₀ = 3 * Real.pi / 4 := by
    dsimp [ℓFun]; rw [hLift0]
    have h := generatorTimeAt_read true negativeMiddleLong negativeMiddleLong_mem
    rw [longitudinal, AffineMap.lineMap_apply_ring'] at h
    change leftParameter true + 2 * (negativeMiddleTime.val / 2) * (rightParameter true - leftParameter true) = _
    change negativeMiddleTime.val * (rightParameter true - leftParameter true) + leftParameter true =
      3 * Real.pi / 4 at h
    linarith
  have hsgC : ContinuousAt (fun z => smoothGraph (DFun z) (ℓFun z)) z₀ := by
    unfold smoothGraph ThreeStageSmoothAtlas.smoothMax; fun_prop
  have hsg0 : smoothGraph (DFun z₀) (ℓFun z₀) = 3 * Real.pi / 4 := by
    rw [hD0, hℓ0]; unfold smoothGraph ThreeStageSmoothAtlas.smoothMax
    have hπ := Real.pi_pos
    have h1 : 0 ≤ 3 * Real.pi / 4 - Real.pi / 2 := by linarith
    have h2 : 3 * Real.pi / 4 - 3 * Real.pi / 2 ≤ 0 := by linarith
    rw [zero_pow (by norm_num : 2 ≠ 0), add_zero, add_zero, Real.sqrt_sq h1, Real.sqrt_sq_eq_abs, abs_of_nonpos h2]
    ring
  have huζC : ContinuousAt uζFun z₀ := hℓC.sub hsgC
  have huζ0 : uζFun z₀ = 0 := by dsimp [uζFun]; rw [hsg0, hℓ0, sub_self]
  have hτ'C : ContinuousAt τ'Fun z₀ :=
    ((((hℓC.add hsgC).div_const 2).sub continuousAt_const).div_const _).div_const _
  have hτ'0 : τ'Fun z₀ = negativeMiddlePhase := by
    dsimp [τ'Fun]; rw [hsg0, hℓ0, show (3 * Real.pi / 4 + 3 * Real.pi / 4) / 2 = negativeMiddleLong by
      unfold negativeMiddleLong; ring]; rfl
  obtain ⟨hτ1, hτ2⟩ := negativeMiddlePhase_bounds
  have hN1 : ∀ᶠ z in 𝓝 z₀, |r - ‖z‖| < ε :=
    (continuousAt_const.sub continuous_norm.continuousAt).abs.preimage_mem_nhds
      (Iio_mem_nhds (by change |r - ‖z₀‖| < ε; rw [hz₀_norm, sub_self, abs_zero]; exact hε))
  have hN2 : ∀ᶠ z in 𝓝 z₀, |lift z - negativeMiddlePhase| < 1 / 4 :=
    (hLiftC.sub continuousAt_const).abs.preimage_mem_nhds
      (Iio_mem_nhds (by change |lift z₀ - negativeMiddlePhase| < 1 / 4; rw [hLift0, sub_self, abs_zero]; norm_num))
  have hN3 : ∀ᶠ z in 𝓝 z₀, |DFun z| < min ε (Real.pi / 6) :=
    hDC.abs.preimage_mem_nhds (Iio_mem_nhds (by rw [hD0, abs_zero]; exact lt_min hε (by positivity)))
  have hN4 : ∀ᶠ z in 𝓝 z₀, |uζFun z| < s.delta :=
    huζC.abs.preimage_mem_nhds (Iio_mem_nhds (by rw [huζ0, abs_zero]; exact hδ))
  have hN5 : ∀ᶠ z in 𝓝 z₀, |τ'Fun z - negativeMiddlePhase| < 1 / 4 :=
    (hτ'C.sub continuousAt_const).abs.preimage_mem_nhds
      (Iio_mem_nhds (by change |τ'Fun z₀ - negativeMiddlePhase| < 1 / 4; rw [hτ'0, sub_self, abs_zero]; norm_num))
  have hN6 : ∀ᶠ z in 𝓝 z₀, 1 / 32 < τ'Fun z ∧ τ'Fun z < 1 / 2 - 1 / 32 :=
    (hτ'C.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨by rw [hτ'0]; linarith, by rw [hτ'0]; linarith⟩))
  have hN7 : ∀ᶠ z in 𝓝 z₀, 2 * Real.pi / 3 < ℓFun z ∧ ℓFun z < 5 * Real.pi / 6 :=
    (hℓC.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨by rw [hℓ0]; linarith [Real.pi_pos],
      by rw [hℓ0]; linarith [Real.pi_pos]⟩))
  have hN8 : ∀ᶠ z in 𝓝 z₀, 0 < lift z ∧ lift z < 1 / 2 :=
    (hLiftC.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨by rw [hLift0]; linarith, by rw [hLift0]; linarith⟩))
  filter_upwards [hN1, hN2, hN3, hN4, hN5, hN6, hN7, hN8] with z h1 h2 h3 h4 h5 h6 h7 h8
  rcases lt_trichotomy ‖z‖ r with hlt | heq | hgt
  · let q : FourSpace := ((lift z : ℂ) + ((r - ‖z‖ : ℝ) : ℂ) * Complex.I, (0 : ℂ))
    have hq_im : q.1.im = r - ‖z‖ := by simp [q]
    have hq_re : q.1.re = lift z := by simp [q]
    have hq_mem : q ∈ φ.source := by
      rw [hφ_src]; refine ⟨by rwa [hq_im], by simpa [q] using hδ, by rwa [hq_re]⟩
    refine ⟨q, hq_mem, ?_, by simp [q], fun _ => by simp [q], fun h => (not_lt_of_ge (by linarith [hq_im]) h).elim⟩
    rw [hφ_eq q hq_mem]
    obtain ⟨o, ho, hΓ⟩ := hchild q (by rwa [hq_im]) (by simpa [q] using hδ) (by linarith [hq_im])
    rw [hΓ]
    apply actualCore_eq_childOutside w z hlt.le o
    rw [ho]; unfold SmoothStageLead.childCoord
    rw [hq_im, hq_re, show q.2 = 0 from rfl, smul_zero, mul_zero, sub_sub_cancel]
    exact Prod.ext (seamPhaseLift_reconstruct negativeMiddlePhase z) rfl
  · let q : FourSpace := ((lift z : ℂ), (0 : ℂ))
    have hq_mem : q ∈ φ.source := by
      rw [hφ_src]; refine ⟨by simpa [q] using hε, by simpa [q] using hδ, by simpa [q] using h2⟩
    refine ⟨q, hq_mem, ?_, by simp [q], fun _ => by simp [q], fun h => by simp [q] at h⟩
    rw [hφ_eq q hq_mem]
    obtain ⟨m, hm1, hm2, hΓ⟩ := hseam q (by simpa [q] using hε) (by simpa [q] using hδ) (by simp [q])
    rw [hΓ]
    exact actualCore_eq_childMark w (lift z) z
      (by change z = r • eArg (lift z); rw [← heq]; exact (seamPhaseLift_reconstruct negativeMiddlePhase z).symm) m
      (by simpa [q] using hm1) (by simpa [q] using hm2)
  · let D := DFun z; let u := uFun z; let ℓ := ℓFun z; let uζ := uζFun z; let τ' := τ'Fun z
    have hu_pos : 0 < u := div_pos hr (hr.trans hgt)
    have hu_lt : u < 1 := (div_lt_one (hr.trans hgt)).mpr hgt
    have hD_pos : 0 < D := by dsimp [D, DFun, normalRadius]; linarith
    have hD_eps : |(-D : ℝ)| < ε := by rw [abs_neg]; exact h3.trans_le (min_le_left _ _)
    have hD_pi : D ≤ Real.pi / 6 := by
      have := h3.trans_le (min_le_right _ _); rw [abs_of_pos hD_pos] at this; exact this.le
    let q : FourSpace := ((τ' : ℂ) + ((-D : ℝ) : ℂ) * Complex.I, ⟨uζ, 0⟩)
    have hq_im : q.1.im = -D := by simp [q]
    have hq_re : q.1.re = τ' := by simp [q]
    have hq_norm : ‖q.2‖ = |uζ| := by
      change ‖(⟨uζ, 0⟩ : ℂ)‖ = |uζ|
      rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [Real.sqrt_sq_eq_abs]
    have hq_mem : q ∈ φ.source := by
      rw [hφ_src]; refine ⟨by rwa [hq_im], by rwa [hq_norm], by rwa [hq_re]⟩
    have hbounds := smoothGraph_middle_diff_bounds ⟨h7.1.le, h7.2.le⟩ hD_pos hD_pi
    refine ⟨q, hq_mem, ?_, by simp [q], fun h => (not_le_of_gt (by linarith [hq_im]) h).elim,
      fun _ => by rw [hq_im, neg_sq]; exact hbounds⟩
    rw [hφ_eq q hq_mem]
    obtain ⟨hcr, hΓ⟩ := hloc q (by rwa [hq_im]) (by rwa [hq_norm]) (by linarith [hq_im])
      (by rw [hq_re]; linarith [h6.1, hη1]) (by rw [hq_re]; linarith [h6.2, hη1])
    rw [hΓ]
    let uI : unitInterval := ⟨u, hu_pos.le, hu_lt.le⟩
    let tI : unitInterval := ⟨2 * lift z, by linarith [h8.1], by linarith [h8.2]⟩
    have hℓ_eq : longitudinal true tI = ℓ := by
      rw [longitudinal, AffineMap.lineMap_apply_ring']; dsimp [ℓ, ℓFun, tI]; ring
    have hℓ_mem : ℓ ∈ Icc (leftParameter true) (rightParameter true) := by
      rw [← hℓ_eq]; exact BoundaryPeriodicLocal.longitudinal_mem true tI
    have ht_eq : generatorTimeAt true ℓ hℓ_mem = tI :=
      BoundaryPeriodicCore.injective_longitudinal true (by rw [generatorTimeAt_read, hℓ_eq])
    have hcol : collarReal true ((q.1.re, q.2), -q.1.im) = generatorLocalFlowCoords true tI uI := by
      rw [hq_re, hq_im, neg_neg, ← ht_eq, negativeMiddle_flow ℓ (by linarith [h7.1, Real.pi_pos])
        (by linarith [h7.2, Real.pi_pos]) hℓ_mem uI]
      exact negativeMiddle_collar_eq ℓ u hu_lt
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
        change (FiniteKinkPorts.outerRadius (childCount Q 1 a) / ‖z‖) • z =
          ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (generatorLocalPhase tI)).val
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
    have hneg' : Q.sign 1 a.1 a.2 = true := hneg
    have hpt_eq : (KinkyPlumbing.closedPlumbingHomeomorph (Q.sign 1 a.1 a.2)
          (by norm_num : normalRadius ≤ portRadius)).symm ⟨_, hcr⟩ =
        GlobalPlumbingRetraction.localHomotopy (Q.sign 1 a.1 a.2) (unitInterval.symm uI, generatorLocalPatch _ tI) := by
      apply (KinkyPlumbing.closedPlumbingHomeomorph (Q.sign 1 a.1 a.2) (by norm_num)).injective
      rw [Homeomorph.apply_symm_apply]
      apply Subtype.ext
      change collarReal (Q.sign 1 a.1 a.2) ((q.1.re, q.2), -q.1.im) =
        KinkyPlumbing.closedRealization (Q.sign 1 a.1 a.2) _ _
      rw [generatorLocalFlowCoords_read, hneg']
      exact hcol
    exact congrArg (FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2) hpt_eq

end Poincare4D.A9Y
