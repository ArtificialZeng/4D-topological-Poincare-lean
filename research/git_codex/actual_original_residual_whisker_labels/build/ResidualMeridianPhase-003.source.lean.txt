import ResidualMeridianPhaseLiteral
import ResidualMeridianRadius

noncomputable section
set_option autoImplicit false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalResidualWhiskerLabels
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualPhaseLiftCompression ActualIncomingJointCollar ActualRoundedCompressionProfiles
open ActualTwoCapCompressionSphere
open DifferentialGeometry.Topology (CellBoundary)

/-- The actual scalar radius theorem supplies the chart domain and both
stationary endpoints; no phase or chart-factorization conclusion is assumed. -/
theorem residualMeridianPhase_of_radius (hRadius : residualMeridianRadiusTarget) :
    residualMeridianPhaseTarget := by
  intro κ δ a b hκ hκ4 hP α
  let ρ := fun h : ℝ => radialProfile a b h * Real.sqrt (1-h^2)
  let B := fun h : ℝ => phaseBump κ (ρ h • (α:ℂ))
  let H := Real.sqrt (1-((Real.sqrt 3/2)*(1-κ/2))^2)
  obtain ⟨hHlo,hHhi,hρcont,hρband,hρneg,hρpos,_hρmid,hρinner⟩ :=
    hRadius κ δ a b hκ hκ4 hP
  have hBcont : Continuous B :=
    (phaseBump_smooth hκ hκ4).continuous.comp (hρcont.smul continuous_const)
  have hB0 : B 0=1 := by
    apply phaseBump_one hκ
    have hr0 : ρ 0=1 := hρinner 0 (by simpa using hP.1.le)
    rw [hr0,one_smul,Circle.norm_coe,sub_self,abs_zero]
    positivity
  have hθ : Continuous (phaseClock δ b) := hP.2.2.2.1.continuous
  let f : ℝ → ℝ := fun h =>
    if h≤0 then phaseClock δ b h * B h
    else (phaseClock δ b h-2*Real.pi)*B h+2*Real.pi
  have hf : Continuous f := by
    apply (hθ.mul hBcont).if_le
      (((hθ.sub continuous_const).mul hBcont).add continuous_const)
      continuous_id continuous_const
    intro h hh
    change h=0 at hh
    subst h
    change phaseClock δ b 0 * B 0 = (phaseClock δ b 0-2*Real.pi)*B 0+2*Real.pi
    rw [hB0]
    ring
  let Φ : C(ℝ,ℝ) := ⟨f,hf⟩
  have hr : 0<1-κ/2 := by linarith
  have hcutB (h : ℝ) (hh : ρ h=1-κ/2) : B h=0 := by
    apply phaseBump_zero hκ
    rw [hh,norm_smul,Real.norm_of_nonneg hr.le,Circle.norm_coe,mul_one]
    rw [abs_of_nonpos (by linarith : 1-κ/2-1≤0)]
    linarith
  have hBn : B (-H)=0 := hcutB (-H) hρneg
  have hBp : B H=0 := hcutB H hρpos
  refine ⟨Φ,(fun h => rfl),?_,?_,?_⟩
  · change (if -H≤0 then phaseClock δ b (-H)*B (-H)
        else (phaseClock δ b (-H)-2*Real.pi)*B (-H)+2*Real.pi)=0
    rw [ite_eq_left (by linarith : -H≤0),hBn,mul_zero]
  · change (if H≤0 then phaseClock δ b H*B H
        else (phaseClock δ b H-2*Real.pi)*B H+2*Real.pi)=2*Real.pi
    rw [ite_eq_right (by linarith : ¬H≤0),hBp,mul_zero,zero_add]
  · intro T hT i
    let := lChartedSpace (ieFamily T i)
    let := lIsManifold (ieFamily T i)
    intro k β d p hp hcoord
    let c := ieMarkedChart T i hT k
    have hz : radialProfile a b (CompressionSphere.sh p) • CompressionSphere.sxy p =
        ρ (CompressionSphere.sh p) • (α:ℂ) := by
      rw [hcoord,smul_smul]
    have hn : ‖ρ (CompressionSphere.sh p) • (α:ℂ)‖=ρ (CompressionSphere.sh p) := by
      rw [norm_smul,Real.norm_of_nonneg (hρband _ hp).1.le,Circle.norm_coe,mul_one]
    have hm : |‖ρ (CompressionSphere.sh p) • (α:ℂ)‖-1|<κ := by
      rw [hn]
      exact (hρband _ hp).2
    by_cases h0 : CompressionSphere.sh p≤0
    · rw [twoLiftCompressionMap,ite_eq_left h0,roundedCompressionMap,hz,
        jointCap,ite_eq_left hm]
      change c (ρ (CompressionSphere.sh p) • (α:ℂ),
        (β:ℂ)*phase (phaseClock δ b (CompressionSphere.sh p)*B (CompressionSphere.sh p))) =
          c (ρ (CompressionSphere.sh p) • (α:ℂ),(β:ℂ)*phase (Φ (CompressionSphere.sh p)))
      simp only [Φ,f,ContinuousMap.coe_mk,ite_eq_left h0]
    · rw [twoLiftCompressionMap,ite_eq_right h0,roundedCompressionMap,hz,
        jointCap,ite_eq_left hm]
      change c (ρ (CompressionSphere.sh p) • (α:ℂ),
        (β:ℂ)*phase ((phaseClock δ b (CompressionSphere.sh p)-2*Real.pi)*B (CompressionSphere.sh p))) =
          c (ρ (CompressionSphere.sh p) • (α:ℂ),(β:ℂ)*phase (Φ (CompressionSphere.sh p)))
      have he : Φ (CompressionSphere.sh p)=
          (phaseClock δ b (CompressionSphere.sh p)-2*Real.pi)*B (CompressionSphere.sh p)+2*Real.pi := by
        simp only [Φ,f,ContinuousMap.coe_mk,ite_eq_right h0]
      rw [he]
      have hp' := phase_sub_two_pi
        ((phaseClock δ b (CompressionSphere.sh p)-2*Real.pi)*B (CompressionSphere.sh p)+2*Real.pi)
      rw [add_sub_cancel_right] at hp'
      rw [←hp']

/-- The original scalar profile inputs supply the actual radius theorem. -/
theorem actual_residual_meridian_phase : residualMeridianPhaseTarget :=
  residualMeridianPhase_of_radius actual_residual_meridian_radius

theorem actual_residual_meridian_phase_literal :
∀ (κ δ a b : ℝ), 0<κ → κ<1/4 → fixedProfileFacts κ δ a b →
    ∀ α : Circle,
      let ρ := fun h : ℝ => radialProfile a b h * Real.sqrt (1-h^2)
      let B := fun h : ℝ => phaseBump κ (ρ h • (α:ℂ))
      let hstar := Real.sqrt (1-((Real.sqrt 3/2)*(1-κ/2))^2)
      ∃ Φ : C(ℝ,ℝ),
        (∀ h, Φ h = if h≤0 then phaseClock δ b h * B h
          else (phaseClock δ b h-2*Real.pi)*B h+2*Real.pi) ∧
        Φ (-hstar)=0 ∧ Φ hstar=2*Real.pi ∧
        ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (i : Vertex T 1),
          letI := lChartedSpace (ieFamily T i)
          letI := lIsManifold (ieFamily T i)
          ∀ (k : Fin (T.kinkCount 1 i)) (β : Circle) (d : ℂ → ieSet T i)
            (p : CellBoundary 3),
            |CompressionSphere.sh p|≤hstar →
            CompressionSphere.sxy p=Real.sqrt (1-(CompressionSphere.sh p)^2) • (α:ℂ) →
            twoLiftCompressionMap (ieMarkedChart T i hT k) d κ β
                (phaseClock δ b) (radialProfile a b) p =
              (ieMarkedChart T i hT k)
                (ρ (CompressionSphere.sh p) • (α:ℂ),
                  (β:ℂ)*phase (Φ (CompressionSphere.sh p))) :=
  residualMeridianPhase_iff_literal.mp actual_residual_meridian_phase

end Poincare4D.ActualOriginalResidualWhiskerLabels
#print axioms Poincare4D.ActualOriginalResidualWhiskerLabels.residualMeridianPhase_of_radius

#print axioms Poincare4D.ActualOriginalResidualWhiskerLabels.actual_residual_meridian_phase

#print axioms Poincare4D.ActualOriginalResidualWhiskerLabels.actual_residual_meridian_phase_literal
