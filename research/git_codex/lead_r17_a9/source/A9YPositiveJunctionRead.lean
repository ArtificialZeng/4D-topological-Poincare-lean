import A9YSeamCoreHelpers
import A9YPinsR2
import A9XCoreBlockSeparation6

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
open BoundaryPeriodicLocal (leftParameter rightParameter gap)
open DifferentialGeometry.Topology (loopCircle)
open SmoothStageLead (SeamIndex eArg)
open ThreeStageSmoothAtlas (parentCoord)
open A9X

theorem joinHingeUnit_zero_pos : 0 < joinHingeUnit 0 := by
  unfold joinHingeUnit
  apply intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 0)
    joinStep_smooth.continuous.continuousOn
    (fun x _ => (joinStep_bounds x).1)
  refine ⟨0, ⟨by norm_num, le_rfl⟩, ?_⟩
  unfold joinStep
  exact Real.smoothTransition.pos_of_pos (by norm_num)

private theorem arcsin_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.arcsin x ≤ 2 * x := by
  by_cases h0 : x = 0
  · subst h0; simp
  have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
  set y := Real.arcsin x
  have hy_pos : 0 < y := Real.arcsin_pos.mpr hxpos
  have hy_le : y ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two x
  have hsin_y : Real.sin y = x := Real.sin_arcsin (by linarith) (by linarith)
  have hcos_y : (1 / 2 : ℝ) ≤ Real.cos y := by
    rw [Real.cos_arcsin]
    have h1 : (1 / 4 : ℝ) ≤ 1 - x ^ 2 := by nlinarith
    have h2 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact h2 ▸ Real.sqrt_le_sqrt h1
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hy_pos
    Real.continuous_sin.continuousOn (fun t _ => Real.hasDerivAt_sin t)
  rw [hsin_y, Real.sin_zero, sub_zero, sub_zero, eq_div_iff hy_pos.ne'] at hslope
  have hcos_c : Real.cos y ≤ Real.cos c :=
    Real.cos_le_cos_of_nonneg_of_le_pi hc.1.le (hy_le.trans (by linarith [Real.pi_pos])) hc.2.le
  nlinarith

private theorem positive_joinBandWidth_eq : joinBandWidth false = 1 / 320 := by
  unfold joinBandWidth joinGeneratorWidth
  simp only [leftParameter, rightParameter, Bool.false_eq_true, ite_false]
  norm_num [gap, normalRadius, portRadius]

private theorem hump_one_sub (σ : ℝ) :
    BoundaryPeriodicOutside.hump (1 - σ) = σ * (1 - σ) := by
  unfold BoundaryPeriodicOutside.hump; ring

theorem positiveJunction_outside_solve {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 8) :
    let P := joinHinge (joinTaperWidth false (1 - δ)) 0
    ∃ σ u v : ℝ,
      P ≤ σ ∧ σ ≤ (3 / 2) * P ∧
      40 * P ^ 2 ≤ u ∧ u ≤ 800 * P ^ 2 ∧
      |v| ≤ u ∧
      parentCoord (unaryTower.sign 1 unaryPort.1) unaryPort.2
        ((1 / 2 + σ / 2 : ℝ) - (δ * normalRadius) • Complex.I, ⟨u, v⟩) =
        ordinaryJoinRaw (ordinaryPort unaryPort true) false 1 (1 - δ) 0 := by
  intro P
  have hw : joinTaperWidth false (1 - δ) = (1 - δ) * δ / 320 := by
    unfold joinTaperWidth; rw [positive_joinBandWidth_eq]; ring
  have hw_pos : 0 < joinTaperWidth false (1 - δ) := by rw [hw]; nlinarith
  have hP_eq : P = joinTaperWidth false (1 - δ) * joinHingeUnit 0 := by
    dsimp [P]; rw [joinHinge, ite_eq_left hw_pos, zero_div]
  have hc0_pos : 0 < joinHingeUnit 0 := joinHingeUnit_zero_pos
  have hc0_le : joinHingeUnit 0 ≤ 1 := (joinHingeUnit_middle (by norm_num : |(0 : ℝ)| ≤ 1)).2
  have hP0 : 0 < P := by rw [hP_eq]; positivity
  have hP_hi : P ≤ 1 / 2560 := by
    rw [hP_eq, hw]
    have h1 : (1 - δ) * δ ≤ 1 / 8 := by nlinarith
    nlinarith
  let A : ℝ → ℝ := fun σ => 1 - 2 * σ
  let C : ℝ → ℝ := fun σ => 1 / 4 + (5 / 4) * σ * (1 - σ)
  let S : ℝ → ℝ := fun σ => ((24 * P ^ 2 - 32 * P ^ 3) - (6 * σ ^ 2 - 4 * σ ^ 3)) / (A σ * C σ)
  let uζ : ℝ → ℝ := fun σ => 2 * Real.arcsin (S σ)
  let F : ℝ → ℝ := fun σ => BoundaryPeriodicOutside.gammaY (1 - σ) (uζ σ)
  have hS_bounds : ∀ σ ∈ Icc P ((3 / 2) * P),
      20 * P ^ 2 ≤ S σ ∧ S σ ≤ 192 * P ^ 2 ∧ 0 < A σ * C σ := by
    intro σ hσ
    have hσ0 : 0 ≤ σ := le_trans hP0.le hσ.1
    have hσ_hi : σ ≤ 3 / 5120 := by linarith [hσ.2, hP_hi]
    have hA_lo : 1 / 2 ≤ A σ := by dsimp [A]; linarith
    have hA_hi : A σ ≤ 1 := by dsimp [A]; linarith
    have hC_lo : 1 / 4 ≤ C σ := by dsimp [C]; nlinarith
    have hC_hi : C σ ≤ 1 / 2 := by dsimp [C]; nlinarith
    have hAC_lo : 1 / 8 ≤ A σ * C σ := by nlinarith
    have hAC_hi : A σ * C σ ≤ 1 / 2 := by nlinarith
    have hAC_pos : 0 < A σ * C σ := by linarith
    have hnum_lo : 10 * P ^ 2 ≤ (24 * P ^ 2 - 32 * P ^ 3) - (6 * σ ^ 2 - 4 * σ ^ 3) := by
      have h1 : σ ^ 2 ≤ (9 / 4) * P ^ 2 := by nlinarith [hσ.1, hσ.2]
      have h2 : 0 ≤ σ ^ 3 := by positivity
      have h3 : P ^ 3 ≤ (1 / 2560) * P ^ 2 := by nlinarith [sq_nonneg P]
      nlinarith
    have hnum_hi : (24 * P ^ 2 - 32 * P ^ 3) - (6 * σ ^ 2 - 4 * σ ^ 3) ≤ 24 * P ^ 2 := by
      have h1 : 4 * σ ^ 3 ≤ 6 * σ ^ 2 := by nlinarith [sq_nonneg σ]
      have h2 : 0 ≤ P ^ 3 := by positivity
      nlinarith
    refine ⟨?_, ?_, hAC_pos⟩
    · rw [le_div_iff₀ hAC_pos]; nlinarith
    · rw [div_le_iff₀ hAC_pos]; nlinarith
  have hF_cont : ContinuousOn F (Icc P ((3 / 2) * P)) := by
    have hAC_ne : ∀ σ ∈ Icc P ((3 / 2) * P), A σ * C σ ≠ 0 := fun σ hσ => (hS_bounds σ hσ).2.2.ne'
    have hS_cont : ContinuousOn S (Icc P ((3 / 2) * P)) := by
      unfold S A C
      exact ContinuousOn.div (by fun_prop) (by fun_prop) hAC_ne
    have hu_cont : ContinuousOn uζ (Icc P ((3 / 2) * P)) :=
      continuousOn_const.mul (Real.continuous_arcsin.comp_continuousOn hS_cont)
    unfold F BoundaryPeriodicOutside.gammaY BoundaryPeriodicOutside.hump
    refine ContinuousOn.sub ?_ ?_
    · exact ContinuousOn.mul (by fun_prop)
        (Real.continuous_cos.comp_continuousOn (hu_cont.div_const 2))
    · exact ContinuousOn.mul (continuousOn_const.mul hu_cont) (by fun_prop)
  set targetY : ℝ := 1 / 4 + (1 - δ / 2) * P - 3 * P ^ 2
  have hFP : F P ≤ targetY := by
    have hmem : P ∈ Icc P ((3 / 2) * P) := ⟨le_rfl, by linarith⟩
    obtain ⟨hSlo, hShi, _⟩ := hS_bounds P hmem
    have hu0 : 0 ≤ uζ P := mul_nonneg (by norm_num) (Real.arcsin_nonneg.mpr (by nlinarith))
    have hF1 : F P ≤ 1 / 4 + (3 / 4) * P * (1 - P) := by
      unfold F BoundaryPeriodicOutside.gammaY
      rw [hump_one_sub]
      have hcos : Real.cos (uζ P / 2) ≤ 1 := Real.cos_le_one _
      have hc1 : 0 ≤ portRadius + 3 * portRadius * (P * (1 - P)) := by
        norm_num [portRadius]; nlinarith
      have hterm2 : 0 ≤ 4 * uζ P * (P * (1 - P)) ^ 2 := by positivity
      have h1 : (portRadius + 3 * portRadius * (P * (1 - P))) * Real.cos (uζ P / 2) ≤
          portRadius + 3 * portRadius * (P * (1 - P)) := mul_le_of_le_one_right hc1 hcos
      norm_num [portRadius] at h1 ⊢
      linarith
    dsimp [targetY]; nlinarith
  have hF32 : targetY ≤ F ((3 / 2) * P) := by
    set σ := (3 / 2) * P
    have hmem : σ ∈ Icc P ((3 / 2) * P) := ⟨by dsimp [σ]; linarith, le_rfl⟩
    obtain ⟨hSlo, hShi, _⟩ := hS_bounds σ hmem
    have hS_le_half : S σ ≤ 1 / 2 := by nlinarith [sq_nonneg P]
    have hS0 : 0 ≤ S σ := by nlinarith [sq_nonneg P]
    have hu_hi : uζ σ ≤ 800 * P ^ 2 := by
      have h1 := arcsin_le_two_mul hS0 hS_le_half
      dsimp [uζ]; linarith
    have hcos_lo : 1 - P ^ 2 ≤ Real.cos (uζ σ / 2) := by
      have hdiv : uζ σ / 2 = Real.arcsin (S σ) := by dsimp [uζ]; ring
      rw [hdiv, Real.cos_arcsin]
      have hS_le_P : S σ ≤ P := by nlinarith
      have hS2 : (S σ) ^ 2 ≤ P ^ 2 := by nlinarith
      have h1 : (1 - P ^ 2) ^ 2 ≤ 1 - (S σ) ^ 2 := by nlinarith [sq_nonneg P]
      have h2 : 0 ≤ 1 - P ^ 2 := by nlinarith
      exact (Real.sqrt_sq h2).symm.trans_le (Real.sqrt_le_sqrt h1)
    unfold F BoundaryPeriodicOutside.gammaY
    rw [hump_one_sub]
    have hbase_lo : 1 / 4 + (9 / 8) * P - (27 / 16) * P ^ 2 =
        portRadius + 3 * portRadius * (σ * (1 - σ)) := by
      dsimp [σ]; norm_num [portRadius]; ring
    have hterm2_hi : 4 * uζ σ * (σ * (1 - σ)) ^ 2 ≤ 8000 * P ^ 4 := by
      have h1a : 0 ≤ σ * (1 - σ) := by dsimp [σ]; nlinarith
      have h1b : σ * (1 - σ) ≤ (3 / 2) * P := by dsimp [σ]; nlinarith
      have h1 : (σ * (1 - σ)) ^ 2 ≤ (9 / 4) * P ^ 2 := by nlinarith
      have h2 : 0 ≤ uζ σ := mul_nonneg (by norm_num) (Real.arcsin_nonneg.mpr hS0)
      nlinarith
    have hP2_hi : P ^ 2 ≤ (1 / 2560) ^ 2 := by nlinarith
    have hP4 : P ^ 4 ≤ (1 / 2560) ^ 2 * P ^ 2 := by nlinarith [sq_nonneg P]
    have hP3 : P ^ 3 ≤ (1 / 2560) * P ^ 2 := by nlinarith [sq_nonneg P]
    have hmul : (1 / 4 + (9 / 8) * P - (27 / 16) * P ^ 2) * (1 - P ^ 2) ≤
        (portRadius + 3 * portRadius * (σ * (1 - σ))) * Real.cos (uζ σ / 2) := by
      rw [← hbase_lo]
      exact mul_le_mul_of_nonneg_left hcos_lo (by nlinarith)
    dsimp [targetY]; nlinarith
  obtain ⟨σ, hσ, hFσ⟩ := intermediate_value_Icc (by linarith : P ≤ (3 / 2) * P) hF_cont ⟨hFP, hF32⟩
  obtain ⟨hSlo, hShi, hAC_pos⟩ := hS_bounds σ hσ
  have hS0 : 0 ≤ S σ := by nlinarith [sq_nonneg P]
  have hS_half : S σ ≤ 1 / 2 := by nlinarith [sq_nonneg P]
  set u := uζ σ
  have hu_lo : 40 * P ^ 2 ≤ u := by
    have hy : 0 ≤ Real.arcsin (S σ) := Real.arcsin_nonneg.mpr hS0
    have hsin : Real.sin (Real.arcsin (S σ)) = S σ := Real.sin_arcsin (by linarith) (by linarith)
    have hle : S σ ≤ Real.arcsin (S σ) := hsin.symm.trans_le (Real.sin_le hy)
    dsimp [u, uζ]; linarith
  have hu_hi : u ≤ 800 * P ^ 2 := by
    have h1 := arcsin_le_two_mul hS0 hS_half
    dsimp [u, uζ]; linarith
  set v : ℝ := (1 - 2 * BoundaryPeriodicOutside.smoothstep (1 - σ)) * u / 2
  have hv_bound : |v| ≤ u := by
    have hσ0 : 0 ≤ σ := le_trans hP0.le hσ.1
    have hσ1 : σ ≤ 1 := by linarith [hσ.2, hP_hi]
    have hss0 : 0 ≤ BoundaryPeriodicOutside.smoothstep (1 - σ) := by
      unfold BoundaryPeriodicOutside.smoothstep; nlinarith
    have hss1 : BoundaryPeriodicOutside.smoothstep (1 - σ) ≤ 1 := by
      unfold BoundaryPeriodicOutside.smoothstep; nlinarith [sq_nonneg σ]
    have habs : |1 - 2 * BoundaryPeriodicOutside.smoothstep (1 - σ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hu0 : 0 ≤ u := by nlinarith
    dsimp [v]
    rw [abs_div, abs_mul, abs_of_nonneg hu0, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  refine ⟨σ, u, v, hσ.1, hσ.2, hu_lo, hu_hi, hv_bound, ?_⟩
  have hsin_u : Real.sin (u / 2) = S σ := by
    have : u / 2 = Real.arcsin (S σ) := by dsimp [u, uζ]; ring
    rw [this]; exact Real.sin_arcsin (by linarith) (by linarith)
  have hgx : BoundaryPeriodicOutside.gammaX (1 - σ) u = -1 + (24 * P ^ 2 - 32 * P ^ 3) := by
    unfold BoundaryPeriodicOutside.gammaX
    rw [hump_one_sub, hsin_u]
    have hAC : A σ * C σ = (1 - 2 * σ) * (portRadius + 5 * portRadius * (σ * (1 - σ))) := by
      dsimp [A, C]; unfold portRadius; ring
    dsimp [S]
    rw [← hAC] at *
    have hmul : (1 - 2 * σ) * (1 + 2 * (σ * (1 - σ)) - (portRadius + 5 * portRadius * (σ * (1 - σ))) *
        (((24 * P ^ 2 - 32 * P ^ 3) - (6 * σ ^ 2 - 4 * σ ^ 3)) / (A σ * C σ))) =
        (1 - 2 * σ) * (1 + 2 * (σ * (1 - σ))) -
        (A σ * C σ) * (((24 * P ^ 2 - 32 * P ^ 3) - (6 * σ ^ 2 - 4 * σ ^ 3)) / (A σ * C σ)) := by
      rw [hAC]; ring
    have h12 : 1 - 2 * (1 - σ) = -(1 - 2 * σ) := by ring
    rw [h12, neg_mul, hmul, mul_div_cancel₀ _ hAC_pos.ne']
    ring
  have hgy : BoundaryPeriodicOutside.gammaY (1 - σ) u =
      joinLongitudinal (joinGeneratorWidth false) (1 - δ) 0 P := by
    rw [show BoundaryPeriodicOutside.gammaY (1 - σ) u = F σ from rfl, hFσ]
    unfold joinLongitudinal joinGeneratorWidth
    simp only [leftParameter, rightParameter, Bool.false_eq_true, ite_false]
    norm_num [targetY, gap, normalRadius, portRadius]; ring
  have hcent : FiniteKinkPorts.center (ordinaryPort unaryPort true) =
      FiniteKinkGeneratorTubes.blockCenter unaryPort.2 - 1 := by
    rw [← FiniteKinkGeneratorTubes.center_formula]
    simp [GlobalSelfPlumbing.center, sub_eq_add_neg]
  have hnorm_ang : BoundaryPeriodicFamily.normalAngle false (1 - σ) u v = Real.pi / 2 := by
    unfold BoundaryPeriodicFamily.normalAngle BoundaryPeriodicLocal.epsilon
    simp only [Bool.false_eq_true, ite_false, one_mul]
    dsimp [v]; ring
  have h2t : 2 - 2 * ((1 / 2 + σ / 2 : ℝ) - (δ * normalRadius) • Complex.I).re = 1 - σ := by
    simp; ring
  have hrad2 : normalRadius + ((1 / 2 + σ / 2 : ℝ) - (δ * normalRadius) • Complex.I).im =
      (1 - δ) * normalRadius := by
    simp; ring
  have hsign : unaryTower.sign 1 unaryPort.1 unaryPort.2 = false := rfl
  unfold parentCoord ordinaryJoinRaw
  rw [hsign, h2t, hrad2, hcent, joinHingeMove_one]
  apply Prod.ext
  · change FiniteKinkGeneratorTubes.blockCenter unaryPort.2 +
      BoundaryPeriodicOutside.gamma (1 - σ) u = _
    unfold BoundaryPeriodicOutside.gamma joinHorizontal
    rw [hgx, hgy]
    apply Complex.ext <;> simp <;> ring
  · rw [show (⟨u, v⟩ : ℂ).re = u from rfl, show (⟨u, v⟩ : ℂ).im = v from rfl, hnorm_ang,
      circleExp_halfPi]

end Poincare4D.A9Y
