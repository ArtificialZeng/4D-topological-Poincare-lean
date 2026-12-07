import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5BaseR3_02_UnifiedBaseAndM14D

/-!
# AGY #67 — Missing M1 Seam Field Witnesses & Surviving-Vector Sanity Audit

Standalone `< 200`-line companion to `SwarmV5FinalAttack_01_Obstructions4D.lean`.
All results depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Section 3: Missing M1 Seam Field & Boundary-Gap Witnesses -/

section MissingFieldWitnesses

/-- Exposes missing `M_par_avoid_foreign_ribBox` in `SwarmV5FinalM1Pre`:
`(-19/10, 0, -1/10, 0) ∈ symRibBoxB ∩ ball 0 2 ∩ swarmW09CSymRibUnivBox \ swarmW09CSymCoreUnivBox`. -/
theorem swarmV5Final_symRibBoxB_not_subset_coreUnivBox :
    ∃ z : Euc4, z ∈ symRibBoxB ∧ z ∈ Metric.ball (0 : Euc4) 2 ∧
      z ∈ swarmW09CSymRibUnivBox ∧ z ∉ swarmW09CSymCoreUnivBox := by
  let z : Euc4 := WithLp.toLp 2 ![-(19 / 10 : ℝ), 0, -(1 / 10 : ℝ), 0]
  have hnsq : ‖z‖ ^ 2 = 362 / 100 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [z]; norm_num
  refine ⟨z,
    ⟨by nlinarith [norm_nonneg z], by norm_num [z], by norm_num [z], by norm_num [z]⟩,
    mem_ball_zero_iff.mpr (by nlinarith [norm_nonneg z]),
    ⟨mem_closedBall_zero_iff.mpr (by nlinarith [norm_nonneg z]), Or.inl ⟨by norm_num [z], by norm_num [z]⟩⟩,
    fun hz => by have := mem_closedBall_zero_iff.mp hz.1; nlinarith [norm_nonneg z]⟩

/-- Symmetric Cap-A witness: `(-1/10, 0, -19/10, 0) ∈ symRibBoxA ∩ ball 0 2 ∩ swarmW09CSymRibUnivBox \ swarmW09CSymCoreUnivBox`. -/
theorem swarmV5Final_symRibBoxA_not_subset_coreUnivBox :
    ∃ z : Euc4, z ∈ symRibBoxA ∧ z ∈ Metric.ball (0 : Euc4) 2 ∧
      z ∈ swarmW09CSymRibUnivBox ∧ z ∉ swarmW09CSymCoreUnivBox := by
  let z : Euc4 := WithLp.toLp 2 ![-(1 / 10 : ℝ), 0, -(19 / 10 : ℝ), 0]
  have hnsq : ‖z‖ ^ 2 = 362 / 100 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [z]; norm_num
  refine ⟨z,
    ⟨by nlinarith [norm_nonneg z], by norm_num [z], by norm_num [z], by norm_num [z]⟩,
    mem_ball_zero_iff.mpr (by nlinarith [norm_nonneg z]),
    ⟨mem_closedBall_zero_iff.mpr (by nlinarith [norm_nonneg z]), Or.inr ⟨by norm_num [z], by norm_num [z]⟩⟩,
    fun hz => by have := mem_closedBall_zero_iff.mp hz.1; nlinarith [norm_nonneg z]⟩

/-- Exposes `closedBall 0 2` vs `ball 0 2` boundary gap in `SwarmV5FinalM1Pre.ribBox_avoid_*` (`02A:479-490`). -/
theorem swarmV5Final_symRibBoxB_not_subset_ball2 :
    ∃ z : Euc4, z ∈ symRibBoxB ∧ z ∈ swarmW09CSymRibUnivBox ∧ z ∉ Metric.ball (0 : Euc4) 2 := by
  let z : Euc4 := WithLp.toLp 2 ![-(8 / 5 : ℝ), 0, -(6 / 5 : ℝ), 0]
  have hnsq : ‖z‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [z]; norm_num
  refine ⟨z,
    ⟨by nlinarith [norm_nonneg z], by norm_num [z], by norm_num [z], by norm_num [z]⟩,
    ⟨mem_closedBall_zero_iff.mpr (by nlinarith [norm_nonneg z]), Or.inl ⟨by norm_num [z], by norm_num [z]⟩⟩,
    fun hz => by have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]⟩

end MissingFieldWitnesses

/-! ## Section 4: Surviving-Vector Sanity & Habitability Checks -/

section SurvivingVectorChecks

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **SURVIVED — `hW'_env_small_fine` 3-hop star-union budget**. -/
theorem swarmV5Final_m2_scale_headroom_ok
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (l : fb.B.S3.S.κ) {S : Set M}
    (hS : S ⊆ Set.range (fb.B.S3.S.whitney l).framing ∪
      ⋃ m ∈ {m | (Set.range (fb.B.S3.S.whitney l).framing ∩ pre.closedEnvelope m).Nonempty},
        pre.closedEnvelope m) :
    HasControlDiameter r (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
      (S ∪ pre.closedEnvelope l) := by
  have hl_meets : (Set.range (fb.B.S3.S.whitney l).framing ∩ pre.closedEnvelope l).Nonempty := by
    refine ⟨pre.sym_q l, (fb.B.S3.S.whitney l).range_core_subset ⟨pre.x_sym l, pre.x_sym_hit l⟩,
      Or.inr ⟨DiffTop.cliffordParam 1 (0, 0), ?_, rfl⟩⟩
    rw [mem_closedBall_zero_iff]
    have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
    nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
  refine swarmV5Seal_m2_starUnion_small_fine (fb.W_small_doubleFine l) pre.env_small_doubleFine ?_
  rintro y (hyS | hyE)
  · exact hS hyS
  · exact Or.inr (Set.mem_iUnion₂.mpr ⟨l, hl_meets, hyE⟩)

/-- **SURVIVED — `swarmV5SealBodyModelDisc ⊆ closedBall 0 4`**. -/
theorem swarmV5Final_bodyDisc_sub_closedBall4 :
    swarmV5SealBodyModelDisc ⊆ Metric.closedBall (0 : Euc4) 4 := by
  rintro z ⟨⟨_, h1, _, h3⟩, hrad⟩
  rw [mem_closedBall_zero_iff]
  have hsq : ‖z‖ ^ 2 = z 0 ^ 2 + z 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [h1, h3]
  have h0 : z 0 ^ 2 ≤ 2 * (z 0 - 1) ^ 2 + 2 := by nlinarith [sq_nonneg (z 0 - 2)]
  have h2 : z 2 ^ 2 ≤ 2 * (z 2 - 1) ^ 2 + 2 := by nlinarith [sq_nonneg (z 2 - 2)]
  nlinarith [norm_nonneg z]

/-- **SURVIVED — `sym_hit_unique` lies strictly inside `{‖x‖ < bandStart k}`**. -/
theorem swarmV5Final_sym_hit_unique_lt_band
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (k : fb.B.S3.S.κ) (x : ClosedD2)
    (hx : (m2.W' k).core x = pre.sym_q k) :
    ‖(x : Euc 2)‖ < fb.B.S3.bandStart k := by
  by_contra hge; push Not at hge
  let p0 : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hW0 : (fb.B.S3.S.whitney k).core x = pre.sym_q k :=
    (m2.hW'_band_eq k p0 hge).symm.trans hx
  have heq : x = pre.x_sym k := by
    by_contra hne
    exact pre.x_sym_not_dp k k x (fun h => hne (congrArg Prod.snd h)) (hW0.trans (pre.x_sym_hit k).symm)
  exact (not_le_of_gt (pre.x_sym_lt_band k)) (heq ▸ hge)

/-- Non-vacuity reference witnessing unconditional habitability of `(fb, pre)`. -/
theorem swarmV5Final_base_and_m1_inhabited
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    ∃ fb : SwarmV5FinalBase η_fill P A, Nonempty (SwarmV5FinalM1Pre fb) :=
  swarmV5Final_exists_base_and_m1 η_fill P A

end SurvivingVectorChecks

#print axioms swarmV5Final_symRibBoxB_not_subset_coreUnivBox
#print axioms swarmV5Final_symRibBoxA_not_subset_coreUnivBox
#print axioms swarmV5Final_symRibBoxB_not_subset_ball2
#print axioms swarmV5Final_m2_scale_headroom_ok
#print axioms swarmV5Final_bodyDisc_sub_closedBall4
#print axioms swarmV5Final_sym_hit_unique_lt_band
#print axioms swarmV5Final_base_and_m1_inhabited

end Poincare4DModern.Core
