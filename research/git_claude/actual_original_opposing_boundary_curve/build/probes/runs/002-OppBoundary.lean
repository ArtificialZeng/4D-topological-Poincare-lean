import OppBoundaryTarget

/-! # CL-RESUME-ORIGINAL-OPPOSING-BOUNDARY-CURVE: the proof

1. **The circle on `[0, 2π]` (`circle_image`).**
   - `t ↦ R e^{it}` maps `Icc 0 (2π)` ONTO `sphere 0 R`.
   - `⊆`: `‖R e^{it}‖ = R`.
   - `⊇`: `z = ‖z‖ e^{i arg z}`, with `arg z ∈ (-π, π]`. Take `t = arg z` if `arg z ≥ 0`, else `t = arg z + 2π`; then
     `e^{2πi} = 1`. Both endpoints are in the interval.
2. **Smoothness.** `t ↦ R e^{it}` is `C^∞` into `ℂ`, so `γ = g ∘ (R e^{i·})` is `ContMDiff 𝓘(ℝ, ℝ) JFour ∞` on ALL of
   `ℝ`.
3. **Image, compact, closed.** `γ '' Icc 0 (2π) = g '' (circle) = g '' sphere 0 R` (`image_comp`). It is compact
   because `g` is continuous, and closed because `ieSet` is `T2`.
4. **The retained point is interior.** `originalHit` is the ORIGINAL track point at time `1/8` on the circle of radius
   `R₀ = outerRadius`. So `‖z0‖ = (1 + 1/8) R₀ < (1 + 1/4) R₀ = R`.
5. **Avoidance.** Suppose a boundary value `g z` (`‖z‖ = R`) were `c q` with `q` on the torus. Since `z ∈ K`, the
   ORIGINAL full incidence gives `z = z0`, contradicting `‖z0‖ < R`. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalOpposingBoundaryCurve
open Set Metric Function Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualTruncatedThirdCoreIncidence (t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualPhaseLiftCompression ActualThirdCoreTrack
open ManifoldRelativeImmersion (IPlane JFour)
open ActualOriginalC3TransverseAssembly (OriginalExpandedDisk originalDiskGluing originalHit)
open ActualOriginalTorusCompactIncidence (unitTorus)

/-- **`t ↦ R e^{it}` maps `[0, 2π]` onto the circle of radius `R`.** -/
theorem circle_image {R : ℝ} (hR : 0 < R) :
    (fun t : ℝ => (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) '' Icc 0 (2 * Real.pi) = sphere (0 : ℂ) R := by
  ext z
  constructor
  · rintro ⟨t, -, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
  · intro hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hπ := Real.pi_pos
    have h1 := Complex.neg_pi_lt_arg z
    have h2 := Complex.arg_le_pi z
    have hz' : (R : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
      rw [← hz]
      exact Complex.norm_mul_exp_arg_mul_I z
    by_cases ha : 0 ≤ Complex.arg z
    · exact ⟨Complex.arg z, ⟨ha, by linarith⟩, hz'⟩
    · refine ⟨Complex.arg z + 2 * Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
      change (R : ℂ) * Complex.exp (((Complex.arg z + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = z
      rw [show ((Complex.arg z + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
          (Complex.arg z : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      exact hz'

/-- The retained ORIGINAL point is at radius `(1 + 1/8) R₀`. -/
theorem hit_norm (T : LevelTree) (w : Vertex T 2) :
    ‖(originalDiskGluing T w (originalHit T w) : ℂ)‖ = (1 + 1/8) * FiniteKinkPorts.outerRadius (T.kinkCount 2 w) := by
  change ‖(1 + (1/8 : ℝ)) • ((crossingSource (T.kinkCount 2 w)
    (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) : _) : ℂ)‖ = _
  rw [norm_smul, Real.norm_of_nonneg (by norm_num),
    mem_sphere_zero_iff_norm.mp (crossingSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)).2]

/-- **The frozen target holds.** -/
theorem opposingBoundaryCurveTarget_holds : opposingBoundaryCurveTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  have hR0 := FiniteKinkPorts.outerRadius_pos (T.kinkCount 2 w)
  have hR : 0 < boundaryRadius T w := by
    unfold boundaryRadius
    have : (0 : ℝ) < 1 + t₁ := by norm_num [t₁]
    positivity
  have hhit : ‖(originalDiskGluing T w (originalHit T w) : ℂ)‖ < boundaryRadius T w := by
    rw [hit_norm]
    unfold boundaryRadius
    have ht : (1 + 1/8 : ℝ) < 1 + t₁ := by norm_num [t₁]
    exact mul_lt_mul_of_pos_right ht hR0
  refine ⟨rfl, hR, hhit, fun g hg => ?_⟩
  have he : ContDiff ℝ ∞ (fun t : ℝ => (boundaryRadius T w : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :=
    contDiff_const.mul (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const))
  have hcurve : boundaryCurve T w g =
      g ∘ (fun t : ℝ => (boundaryRadius T w : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := rfl
  have himg : boundaryCurve T w g '' Icc 0 (2 * Real.pi) = g '' sphere (0 : ℂ) (boundaryRadius T w) := by
    rw [hcurve, Set.image_comp, circle_image hR]
  have hcomp : IsCompact (g '' sphere (0 : ℂ) (boundaryRadius T w)) :=
    (isCompact_sphere 0 _).image hg.continuous
  refine ⟨hcurve ▸ hg.comp he.contMDiff, himg, hcomp, hcomp.isClosed, fun hinc => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨q, hq, hqz⟩
  have hzK : z ∈ (OriginalExpandedDisk T w : Set ℂ) := sphere_subset_closedBall hz
  have h := (hinc.2 q hq.1 hq.2 ⟨z, hzK⟩ hqz).2
  have hzz : z = (originalDiskGluing T w (originalHit T w) : ℂ) := congrArg Subtype.val h
  rw [mem_sphere_zero_iff_norm, hzz] at hz
  linarith

/-- The frozen literal raw consumer, applied to the real producer. -/
theorem opposingBoundaryCurve_exact : opposingBoundaryCurveTarget :=
  opposingBoundaryCurveExactRaw opposingBoundaryCurveTarget_holds

end Poincare4D.ActualOriginalOpposingBoundaryCurve
#print axioms Poincare4D.ActualOriginalOpposingBoundaryCurve.opposingBoundaryCurveTarget_holds
