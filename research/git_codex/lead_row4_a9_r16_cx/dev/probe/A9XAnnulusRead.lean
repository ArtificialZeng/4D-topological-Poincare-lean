import A9XAnnulusProfile

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.A9X
open Thm51Rows34

private def scale (r : ℝ) := terminalRadius r * r⁻¹

private def phase (β : S1) (r : ℝ) : ℂ :=
  (β : ℂ) * (Circle.exp (terminalAngle r) : ℂ)

private theorem radius_smooth {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : ℂ => ‖x‖) z := ContDiffAt.norm ℂ contDiffAt_id hz

private theorem scale_smooth {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ ∞ scale r :=
  (terminalRadius_smooth r).mul (contDiffAt_id.inv hr)

private theorem phase_smooth (β : S1) : ContDiff ℝ ∞ (phase β) := by
  have hc : ContDiff ℝ ∞ (fun s : ℝ => (Circle.exp s : ℂ)) := by
    simp only [Circle.coe_exp]
    exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  exact contDiff_const.mul (hc.comp terminalAngle_smooth)

private theorem read_formula (β : S1) :
    foldCoordinates β 1 = fun z => (scale ‖z‖ • z, phase β ‖z‖) := by
  funext z
  simp only [foldCoordinates,scale,phase,terminalRadius,terminalAngle,smul_smul]
  rfl

theorem foldCoordinates_smooth (β : S1) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (foldCoordinates β 1) z := by
  rw [read_formula]
  exact (((scale_smooth (norm_ne_zero_iff.mpr hz)).comp z (radius_smooth hz)).smul contDiffAt_id).prodMk
    ((phase_smooth β).contDiffAt.comp z (radius_smooth hz))

private theorem phase_hasDerivAt (β : S1) (r : ℝ) :
    HasDerivAt (phase β)
      (deriv terminalAngle r • ((β : ℂ) * ((Circle.exp (terminalAngle r) : ℂ) * Complex.I))) r := by
  let θ := terminalAngle r
  have hc : HasDerivAt (fun s : ℝ => (Circle.exp s : ℂ)) ((Circle.exp θ : ℂ) * Complex.I) θ := by
    simpa only [Circle.coe_exp,id,Function.comp_def,one_mul] using
      (((Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).comp (θ : ℂ)
        ((hasDerivAt_id (θ : ℂ)).mul_const Complex.I)).comp_ofReal)
  have hd := (hc.scomp r ((terminalAngle_smooth.differentiable (by simp) r).hasDerivAt)).const_mul (β : ℂ)
  change HasDerivAt (fun x : ℝ => (β : ℂ) * (Circle.exp (terminalAngle x) : ℂ)) _ r
  simpa only [θ,Algebra.mul_smul_comm,Function.comp_def] using hd

private theorem terminalRadius_pos (r : ℝ) : 0 < terminalRadius r := by
  rw [terminalRadius_formula]
  linarith [mul_nonneg (sub_nonneg.mpr (foldBump_le_one r)) (abs_nonneg (r - 7 / 8))]

theorem foldCoordinates_firstNorm (β : S1) {z : ℂ} (hz : z ≠ 0) :
    ‖(foldCoordinates β 1 z).1‖ = terminalRadius ‖z‖ := by
  rw [read_formula]
  have hr := norm_pos_iff.mpr hz
  change ‖(terminalRadius ‖z‖ * ‖z‖⁻¹) • z‖ = _
  rw [norm_smul,Real.norm_of_nonneg
    (mul_nonneg (terminalRadius_pos _).le (inv_nonneg.mpr hr.le)),mul_assoc,inv_mul_cancel₀ hr.ne',mul_one]

/-- The repaired Cartesian read has full rank through both shoulders
of the bump as well as the former radial minimum. -/
theorem foldCoordinates_rank (β : S1) {z : ℂ} (hz : z ≠ 0) :
    Function.Injective (fderiv ℝ (foldCoordinates β 1) z) := by
  let ρ := ‖z‖
  let d := fderiv ℝ (fun x : ℂ => ‖x‖) z
  let S := fderiv ℝ scale ρ
  let w : ℂ := (β : ℂ) * ((Circle.exp (terminalAngle ρ) : ℂ) * Complex.I)
  let W := deriv terminalAngle ρ • w
  have hr : 0 < ρ := norm_pos_iff.mpr hz
  have hs0 : scale ρ ≠ 0 := mul_ne_zero (terminalRadius_pos _).ne' (inv_ne_zero hr.ne')
  have hn : HasFDerivAt (fun x : ℂ => ‖x‖) d z :=
    ((radius_smooth hz).differentiableAt (by simp)).hasFDerivAt
  have hs : HasFDerivAt scale S ρ := ((scale_smooth hr.ne').differentiableAt (by simp)).hasFDerivAt
  have hp : HasDerivAt (phase β) W ρ := phase_hasDerivAt β ρ
  have hfirst := (hs.comp z hn).smul (hasFDerivAt_id (𝕜 := ℝ) z)
  have hsecond := hp.hasFDerivAt.comp z hn
  have hfull : fderiv ℝ (foldCoordinates β 1) z =
      (scale ρ • ContinuousLinearMap.id ℝ ℂ + (S.comp d).smulRight z).prod
        (((ContinuousLinearMap.id ℝ ℝ).smulRight W).comp d) := by
    rw [read_formula]
    exact (hfirst.prodMk hsecond).fderiv
  apply (injective_iff_map_eq_zero _).mpr
  intro q hq
  have hq' := hfull ▸ hq
  have hd0 : d q = 0 := by
    rcases terminalProfile_regular ρ with hR | hA
    · let K : ℂ × ℂ → ℝ := fun p => ‖p.1‖
      have hk : DifferentiableAt ℝ K (foldCoordinates β 1 z) := by
        refine (ContDiffAt.norm ℂ (contDiffAt_fst (n := ∞)) ?_).differentiableAt (by simp)
        exact norm_pos_iff.mp (by rw [foldCoordinates_firstNorm β hz]; exact terminalRadius_pos _)
      have he : K ∘ foldCoordinates β 1 =ᶠ[𝓝 z] terminalRadius ∘ (fun x : ℂ => ‖x‖) := by
        refine Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hz) ?_
        intro x hx
        exact foldCoordinates_firstNorm β hx
      have hD := ((terminalRadius_smooth ρ).differentiableAt (by simp)).hasDerivAt.hasFDerivAt.comp z hn
      have heD : fderiv ℝ (K ∘ foldCoordinates β 1) z =
          (((ContinuousLinearMap.id ℝ ℝ).smulRight (deriv terminalRadius ρ)).comp d) :=
        he.fderiv_eq.trans hD.fderiv
      have hA' : (fderiv ℝ (K ∘ foldCoordinates β 1) z) q = 0 := by
        rw [fderiv_comp z hk ((foldCoordinates_smooth β hz).differentiableAt (by simp))]
        change fderiv ℝ K (foldCoordinates β 1 z) (fderiv ℝ (foldCoordinates β 1) z q) = 0
        rw [hq,map_zero]
      rw [heD] at hA'
      exact (smul_eq_zero.mp (show d q • deriv terminalRadius ρ = 0 from hA')).resolve_right hR
    · have hunit (x : S1) : (x : ℂ) ≠ 0 := by
        exact norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp x.property]; exact one_ne_zero)
      have hw : w ≠ 0 := mul_ne_zero (hunit β) (mul_ne_zero (hunit _) Complex.I_ne_zero)
      have hq₂ : d q • W = 0 := congrArg Prod.snd hq'
      exact (smul_eq_zero.mp hq₂).resolve_right (smul_ne_zero hA hw)
  have hq₁ : scale ρ • q + S (d q) • z = 0 := congrArg Prod.fst hq'
  rw [hd0,map_zero,zero_smul,add_zero] at hq₁
  exact (smul_eq_zero.mp hq₁).resolve_left hs0

end Poincare4D.A9X
