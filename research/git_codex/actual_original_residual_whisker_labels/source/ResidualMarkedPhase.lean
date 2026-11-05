import ResidualMarkedPhaseLiteral

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology unitInterval
open scoped Manifold ContDiff

namespace Poincare4D.ActualOriginalResidualWhiskerLabels
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ThreeStageMeridian (lineLoop lineLoop_real angleTor)
open DifferentialGeometry.Topology
open ActualIncomingJointCollar (phase phase_zero phase_norm)
open ActualPhaseLiftCompression (phase_sub_two_pi)
open ActualIncomingNativeCutNextSpec (incoming_marked_chart_annulus incoming_marked_chart_unit
  ieTor ieTor_val ieWLoop_null)

/-- The whole chart homotopy keeps its two vertical edges equal. Cancelling
that common edge transports based nullity to the actual original base. -/
theorem actual_residual_marked_phase : residualMarkedPhaseTarget := by
  intro T hT i
  let := lChartedSpace (ieFamily T i)
  let := lIsManifold (ieFamily T i)
  intro k α β ρ φ hρ hρend hφ0 hφ1
  let c := ieMarkedChart T i hT k
  let x := c (ρ 0 • (α:ℂ),(β:ℂ))
  let x1 := c ((α:ℂ),(β:ℂ))
  let ε := TorusNeighborhood.collarWidth/2
  have hε : 0 < ε := by norm_num [ε, TorusNeighborhood.collarWidth]
  have hε1 : ε < 1 := by norm_num [ε, TorusNeighborhood.collarWidth]
  have hphase2π : phase (2*Real.pi) = 1 := by
    simpa only [sub_self, phase_zero] using (phase_sub_two_pi (2*Real.pi)).symm
  let rad : I × I → ℝ := fun z => (1-(z.1:ℝ))*ρ z.2 + (z.1:ℝ)
  let ang : I × I → ℝ := fun z =>
    (1-(z.1:ℝ))*φ z.2 + (z.1:ℝ)*(2*Real.pi*(z.2:ℝ))
  let arg : I × I → ℂ × ℂ := fun z => (rad z • (α:ℂ),(β:ℂ)*phase (ang z))
  have hArg : Continuous arg := by
    dsimp [arg, rad, ang, phase]
    fun_prop
  have hArgSrc (z : I × I) : arg z ∈ c.source := by
    have hrad : |rad z - 1| < ε := by
      have hmul : rad z - 1 = (1-(z.1:ℝ))*(ρ z.2-1) := by dsimp [rad]; ring
      rw [hmul, abs_mul, abs_of_nonneg (sub_nonneg.mpr z.1.property.2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [z.1.property.1])).trans_lt (hρ z.2)
    have hpos : 0 < rad z := by linarith [neg_abs_le (rad z-1)]
    apply incoming_marked_chart_annulus T hT i k
    change |‖rad z • (α:ℂ)‖-1| < ε ∧ |‖(β:ℂ)*phase (ang z)‖-1| < ε
    constructor
    · simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, Circle.norm_coe, mul_one] using hrad
    · simpa only [norm_mul, Circle.norm_coe, phase_norm, mul_one, sub_self, abs_zero] using hε
  let H : C(I × I,ieSet T i) :=
    ⟨fun z => c (arg z), c.contMDiffOn_toFun.continuousOn.comp_continuous hArg hArgSrc⟩
  have hH0 (t : I) : H (0,t) = c (ρ t • (α:ℂ),(β:ℂ)*phase (φ t)) := by
    change c (arg (0,t)) = _
    simp [arg, rad, ang]
  have hH1 (t : I) : H (1,t) = c ((α:ℂ),(β:ℂ)*phase (2*Real.pi*(t:ℝ))) := by
    change c (arg (1,t)) = _
    simp [arg, rad, ang]
  have hEnds (s : I) : H (s,0) = H (s,1) := by
    have hr : rad (s,0) = rad (s,1) := by dsimp [rad]; rw [hρend]
    have h0 : ang (s,0) = 0 := by simp [ang, hφ0]
    have h1 : ang (s,1) = 2*Real.pi := by
      simp only [ang, hφ1, Set.Icc.coe_one, mul_one]
      ring
    change c (rad (s,0) • (α:ℂ),(β:ℂ)*phase (ang (s,0))) =
      c (rad (s,1) • (α:ℂ),(β:ℂ)*phase (ang (s,1)))
    rw [hr, h0, h1, phase_zero, hphase2π]
  have hx : H (0,0) = x := by rw [hH0, hφ0, phase_zero, mul_one]
  have hx1 : H (1,0) = x1 := by
    simp only [hH1, Set.Icc.coe_zero, mul_zero, phase_zero, mul_one, x1]
  let P : Path x x :=
    { toFun := fun t => H (0,t)
      continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
      source' := hx
      target' := (hEnds 0).symm.trans hx }
  let Q : Path x1 x1 :=
    { toFun := fun t => H (1,t)
      continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
      source' := hx1
      target' := (hEnds 1).symm.trans hx1 }
  let W : Path x x1 :=
    { toFun := fun s => H (s,0)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := hx
      target' := hx1 }
  have hQ : Q.Homotopic (Path.refl x1) := by
    apply (pathToCircle_nullhomotopic_iff Q).mp
    have hLoop : pathToCircle Q = lineLoop (ieTor T i k) α β 0 1 := by
      apply ContinuousMap.ext
      intro θ
      obtain ⟨t,rfl⟩ := unitInterval_to_loopCircle_surjective θ
      change pathToCircle Q ((t:ℝ):loopCircle) = lineLoop (ieTor T i k) α β 0 1 ((t:ℝ):loopCircle)
      rw [pathToCircle_coe, lineLoop_real]
      change H (1,t) = ieTor T i k
        (α * Circle.exp ((0:ℤ) * (2*Real.pi) * (t:ℝ)),
          β * Circle.exp ((1:ℤ) * (2*Real.pi) * (t:ℝ)))
      rw [hH1]
      simp only [Int.cast_zero, zero_mul, Circle.exp_zero, mul_one, Int.cast_one, one_mul]
      apply Subtype.ext
      apply Subtype.ext
      exact (incoming_marked_chart_unit T hT i k α (β * Circle.exp (2*Real.pi*(t:ℝ)))).trans
        (ieTor_val T i k (α,β * Circle.exp (2*Real.pi*(t:ℝ)))).symm
    rw [hLoop]
    exact ieWLoop_null T hT i k α β
  have hSquare := square_boundary_homotopic P Q W W H
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun t => (hEnds t).symm)
  refine ⟨P, hH0, ?_⟩
  apply Path.Homotopic.Quotient.eq.mp
  have h := Path.Homotopic.Quotient.eq.mpr hSquare
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.eq.mpr hQ, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.trans_refl] at h
  have hCancel := congrArg (fun p : Path.Homotopic.Quotient x x1 =>
    p.trans (Path.Homotopic.Quotient.mk W).symm) h
  simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.mk_refl] using hCancel

theorem actual_residual_marked_phase_literal :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (i : Vertex T 1),
    letI := lChartedSpace (ieFamily T i)
    letI := lIsManifold (ieFamily T i)
    ∀ (k : Fin (T.kinkCount 1 i)) (α β : Circle) (ρ φ : C(unitInterval,ℝ)),
      (∀ t, |ρ t - 1| < TorusNeighborhood.collarWidth/2) →
      ρ 0 = ρ 1 → φ 0 = 0 → φ 1 = 2*Real.pi →
      let c := ieMarkedChart T i hT k
      let x := c (ρ 0 • (α:ℂ),(β:ℂ))
      ∃ P : Path x x,
        (∀ t, P t = c (ρ t • (α:ℂ),(β:ℂ)*phase (φ t))) ∧
        P.Homotopic (Path.refl x) :=
  residualMarkedPhase_contract_iff.mp actual_residual_marked_phase

end Poincare4D.ActualOriginalResidualWhiskerLabels
#print axioms Poincare4D.ActualOriginalResidualWhiskerLabels.actual_residual_marked_phase
#print axioms Poincare4D.ActualOriginalResidualWhiskerLabels.actual_residual_marked_phase_literal
