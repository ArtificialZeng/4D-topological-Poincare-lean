import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part1E_DomainLocalizedPushoff4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #2 Final Seal — Part 1F: Stage 2 Ribbon Push-Off Finish & Multi-Hit Gluing

Completes the domain-localized push-off engine removing ALL transverse intersections of a regular
framed Whitney disc `W` with any finite family of manifold symmetric contraction spheres `S_sym k`
(built in Part 1B):

1. **Compact Model Enclosures & `ε`-Threshold**:
   - `symRibBoxB`, `symRibBoxA`, `symNeckSet ε`, and `swarmW13_exists_eps_avoid_neck`.
2. **Stage 2 Ribbon Completion (`swarmW13_singleHit_finishB`, `swarmW13_singleHit_finishA`)**:
   - Given an `ε`-independent `SwarmW13SingleHitStage01` from Part 1E and ANY `S_sym` built at
     `0 < ε` with `4 * ε ≤ min (η_M * D.ρ_cap) (1/4)`, lifts Part 1C's `swarmW13_exists_ribPushoffB_euc4`
     / `swarmW13_exists_ribPushoffA_euc4` into `C.scaledEmbed '' ball 0 4`, composes
     `Φ_h := Φ_rib ∘ D.Φ01`, and proves `∀ x ∈ ball x_h D.r_h, Φ_h (W.core x) ∉ Set.range S.sphere.core`!
3. **Multi-Hit Domain-Localized Push-Off (`swarmW13_pushDisc_off_symSpheres`)**:
   - Combines `swarmW13_thin_disc_in_balls` and `swarmW13_piecewise_diffeo_disc` across finitely
     many pairwise-disjoint hit balls to produce a globally `C^∞`, regular `W'` disjoint from ALL
     `S_sym k` (outside any protected hit point `x_keep`), preserving `{R_cut ≤ ‖p.1‖}` and `{0, x_keep}`
     verbatim!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

section ModelEnclosures

/-- Compact 4D model box enclosing EVERY B-side ribbon push-off support `K_rib` (`y₀ = 0, δ_y ≤ 1/128`). -/
def symRibBoxB : Set Euc4 :=
  {z : Euc4 | ‖z‖ ≤ 2 ∧ z 0 ≤ -(1 / 4 : ℝ) ∧ z 2 ≤ -(5 / 64 : ℝ) ∧ |z 3| ≤ 1 / 64}

/-- Compact 4D model box enclosing EVERY A-side ribbon push-off support `K_rib` (`z₀ = 0, δ_z ≤ 1/128`). -/
def symRibBoxA : Set Euc4 :=
  {z : Euc4 | ‖z‖ ≤ 2 ∧ z 2 ≤ -(1 / 4 : ℝ) ∧ z 0 ≤ -(5 / 64 : ℝ) ∧ |z 1| ≤ 1 / 64}

/-- Compact neck region of `symCore ε` strictly outside both `{symRadSqB < 1/64}` and `{symRadSqA < 1/64}`. -/
def symNeckSet (ε : ℝ) : Set Euc4 :=
  (fun q : SphereS2 => symCore ε q.1) '' {q : SphereS2 | 1 / 64 ≤ symRadSqB q.1 ∧ 1 / 64 ≤ symRadSqA q.1}

lemma isCompact_symRibBoxB : IsCompact symRibBoxB := by
  refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset ?_ (fun z hz => mem_closedBall_zero_iff.mpr hz.1)
  exact (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous continuous_const).inter
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const).inter
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const)))

lemma isCompact_symRibBoxA : IsCompact symRibBoxA := by
  refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset ?_ (fun z hz => mem_closedBall_zero_iff.mpr hz.1)
  exact (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const).inter
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous continuous_const).inter
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const)))

lemma symRibBoxB_subset_ball4 : symRibBoxB ⊆ Metric.ball (0 : Euc4) 4 := fun z hz =>
  mem_ball_zero_iff.mpr (lt_of_le_of_lt hz.1 (by norm_num))

lemma symRibBoxA_subset_ball4 : symRibBoxA ⊆ Metric.ball (0 : Euc4) 4 := fun z hz =>
  mem_ball_zero_iff.mpr (lt_of_le_of_lt hz.1 (by norm_num))

lemma isCompact_symNeckSet (ε : ℝ) : IsCompact (symNeckSet ε) := by
  have hS_cpt : IsCompact (Set.univ : Set SphereS2) :=
    isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : Euc 3) 1)
  have hdom_cl : IsClosed {q : SphereS2 | 1 / 64 ≤ symRadSqB q.1 ∧ 1 / 64 ≤ symRadSqA q.1} :=
    (isClosed_le continuous_const (contDiff_symRadSqB.continuous.comp continuous_subtype_val)).inter
      (isClosed_le continuous_const (contDiff_symRadSqA.continuous.comp continuous_subtype_val))
  exact (hS_cpt.of_isClosed_subset hdom_cl (Set.subset_univ _)).image
    ((contDiff_symCore ε).continuous.comp continuous_subtype_val)

lemma symCore_mem_ball3 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (q : SphereS2) :
    symCore ε q.1 ∈ Metric.ball (0 : Euc4) 3 := by
  rw [mem_ball_zero_iff]
  have hsq := sphereS2_coord_sq_sum q
  have hq0 : |q.1 0| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2)])
  have hq1 : |q.1 1| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 2)])
  have hq2 : |q.1 2| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)])
  have hb1z := symB1_bounds (q.1 2)
  have hb1y := symB1_bounds (q.1 1)
  have hb2z := symB2_bounds (q.1 2)
  have hb2y := symB2_bounds (q.1 1)
  have hc0 : |symCore ε q.1 0| ≤ 1 := by
    change |(1 - symB1 (q.1 2)) * q.1 0 - symB1 (q.1 2)| ≤ 1
    calc _ ≤ |(1 - symB1 (q.1 2)) * q.1 0| + |symB1 (q.1 2)| := abs_sub _ _
      _ = (1 - symB1 (q.1 2)) * |q.1 0| + symB1 (q.1 2) := by
          rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hb1z.1]
      _ ≤ (1 - symB1 (q.1 2)) * 1 + symB1 (q.1 2) := by nlinarith
      _ = 1 := by ring
  have hc1 : |symCore ε q.1 1| ≤ 1 := by
    change |(1 - symB2 (q.1 2)) * q.1 2 + ε * (symB2 (q.1 2) * symSign (q.1 2))| ≤ 1
    calc _ ≤ |(1 - symB2 (q.1 2)) * q.1 2| + |ε * (symB2 (q.1 2) * symSign (q.1 2))| := abs_add_le _ _
      _ = (1 - symB2 (q.1 2)) * |q.1 2| + ε * symB2 (q.1 2) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hε0,
            abs_of_nonneg hb2z.1, abs_symSign, mul_one]
      _ ≤ (1 - symB2 (q.1 2)) * 1 + 1 * symB2 (q.1 2) := by nlinarith
      _ = 1 := by ring
  have hc2 : |symCore ε q.1 2| ≤ 1 := by
    change |(1 - symB1 (q.1 1)) * q.1 0 - symB1 (q.1 1)| ≤ 1
    calc _ ≤ |(1 - symB1 (q.1 1)) * q.1 0| + |symB1 (q.1 1)| := abs_sub _ _
      _ = (1 - symB1 (q.1 1)) * |q.1 0| + symB1 (q.1 1) := by
          rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hb1y.1]
      _ ≤ (1 - symB1 (q.1 1)) * 1 + symB1 (q.1 1) := by nlinarith
      _ = 1 := by ring
  have hc3 : |symCore ε q.1 3| ≤ 1 := by
    change |(1 - symB2 (q.1 1)) * q.1 1 + ε * (symB2 (q.1 1) * symSign (q.1 1))| ≤ 1
    calc _ ≤ |(1 - symB2 (q.1 1)) * q.1 1| + |ε * (symB2 (q.1 1) * symSign (q.1 1))| := abs_add_le _ _
      _ = (1 - symB2 (q.1 1)) * |q.1 1| + ε * symB2 (q.1 1) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hε0,
            abs_of_nonneg hb2y.1, abs_symSign, mul_one]
      _ ≤ (1 - symB2 (q.1 1)) * 1 + 1 * symB2 (q.1 1) := by nlinarith
      _ = 1 := by ring
  have hnsq : ‖symCore ε q.1‖ ^ 2 ≤ 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    have s0 := sq_le_sq_of_abs_le hc0
    have s1 := sq_le_sq_of_abs_le hc1
    have s2 := sq_le_sq_of_abs_le hc2
    have s3 := sq_le_sq_of_abs_le hc3
    linarith
  nlinarith [norm_nonneg (symCore ε q.1)]

lemma symCore_sub_zero_norm_le {ε : ℝ} (hε : 0 ≤ ε) (q : Euc 3) :
    ‖symCore ε q - symCore 0 q‖ ≤ 2 * ε := by
  have hb2z := symB2_bounds (q 2)
  have hb2y := symB2_bounds (q 1)
  have h1 : |symCore ε q 1 - symCore 0 q 1| ≤ ε := by
    have hsub : symCore ε q 1 - symCore 0 q 1 = ε * (symB2 (q 2) * symSign (q 2)) := by
      simp [symCore]
    rw [hsub, abs_mul, abs_mul, abs_of_nonneg hε, abs_of_nonneg hb2z.1, abs_symSign, mul_one]
    nlinarith
  have h3 : |symCore ε q 3 - symCore 0 q 3| ≤ ε := by
    have hsub : symCore ε q 3 - symCore 0 q 3 = ε * (symB2 (q 1) * symSign (q 1)) := by
      simp [symCore]
    rw [hsub, abs_mul, abs_mul, abs_of_nonneg hε, abs_of_nonneg hb2y.1, abs_symSign, mul_one]
    nlinarith
  have hsq : ‖symCore ε q - symCore 0 q‖ ^ 2 ≤ (2 * ε) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    have h0 : (symCore ε q - symCore 0 q) 0 = 0 := by simp [symCore]
    have h2 : (symCore ε q - symCore 0 q) 2 = 0 := by simp [symCore]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have h0' : symCore ε q 0 - symCore 0 q 0 = 0 := h0
    have h2' : symCore ε q 2 - symCore 0 q 2 = 0 := h2
    rw [h0', h2']
    have s1 := sq_le_sq_of_abs_le h1
    have s3 := sq_le_sq_of_abs_le h3
    nlinarith
  nlinarith [norm_nonneg (symCore ε q - symCore 0 q)]

/-- Uniform `ε`-threshold lemma: any closed set `A` avoiding `C.scaledEmbed '' symNeckSet 0`
automatically avoids `C.scaledEmbed '' symNeckSet ε` for all sufficiently small `ε > 0`! -/
theorem swarmW13_exists_eps_avoid_neck
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {A : Set M} (hA_cl : IsClosed A)
    (hA_disj : Disjoint A (C.scaledEmbed '' symNeckSet 0)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      Disjoint A (C.scaledEmbed '' symNeckSet ε) := by
  let U : Set Euc4 := Metric.ball (0 : Euc4) 4 ∩ (C.scaledEmbed ⁻¹' Aᶜ)
  have hC_cont : ContinuousOn C.scaledEmbed (Metric.ball (0 : Euc4) 4) :=
    (OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.continuousOn
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    intro z ⟨hz4, hzA⟩
    have hcont : ContinuousAt C.scaledEmbed z :=
      hC_cont.continuousAt (Metric.isOpen_ball.mem_nhds hz4)
    have hmem : Metric.ball (0 : Euc4) 4 ∩ C.scaledEmbed ⁻¹' Aᶜ ∈ 𝓝 z :=
      Filter.inter_mem (Metric.isOpen_ball.mem_nhds hz4)
        (hcont.preimage_mem_nhds (hA_cl.isOpen_compl.mem_nhds hzA))
    exact Metric.mem_nhds_iff.mp hmem
  have hN0_sub : symNeckSet 0 ⊆ U := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (symCore_mem_ball3 le_rfl (by norm_num) q), ?_⟩
    exact fun hA => Set.disjoint_left.mp hA_disj hA ⟨symCore 0 q.1, ⟨q, hq, rfl⟩, rfl⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := (isCompact_symNeckSet 0).exists_thickening_subset_open hU_open hN0_sub
  refine ⟨min (δ / 4) (1 / 4), lt_min (by positivity) (by norm_num), fun ε hε0 hεle => ?_⟩
  rw [Set.disjoint_right]
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ hA
  have hmem : symCore ε q.1 ∈ Metric.thickening δ (symNeckSet 0) := by
    refine Metric.mem_thickening_iff.mpr ⟨symCore 0 q.1, ⟨q, hq, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have h1 := symCore_sub_zero_norm_le hε0.le q.1
    have h2 : ε ≤ δ / 4 := hεle.trans (min_le_left _ _)
    linarith
  exact (hδ_sub hmem).2 hA

end ModelEnclosures

section SingleHitFinish

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma swarmW13_neg34_norm :
    ‖(WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2)‖ = 3 / 4 := by
  have hsq : ‖(WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2)‖ ^ 2 = (3 / 4 : ℝ) ^ 2 := by
    rw [norm_sq_toLp2]; norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2)]

private lemma swarmW13_symSphere_core_capB
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hηM : 0 < η_M) (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    {q : SphereS2} (hB : symRadSqB q.1 ≤ 1 / 64) :
    ∃ (u_q v_q : ClosedD2),
      ‖(u_q : Euc 2)‖ ^ 2 = 64 * symRadSqB q.1 ∧
      ‖(v_q : Euc 2)‖ = ε / η_M ∧
      S.sphere.core q = M_B.framing (u_q, v_q) := by
  obtain ⟨hz, hax0, hrad⟩ := sphereS2_of_symRadSqB_le (hB.trans (by norm_num))
  have hss : symSignSmooth (q.1 2) = symSign (q.1 2) := symSignSmooth_eq_symSign (by linarith)
  let u : Euc 2 := WithLp.toLp 2 ![8 * q.1 0, 8 * q.1 1]
  let v : Euc 2 := WithLp.toLp 2 ![0, symSign (q.1 2) * (ε / η_M)]
  have hu_sq : ‖u‖ ^ 2 = 64 * symRadSqB q.1 := by rw [norm_sq_toLp2, hrad]; ring
  have hu_le : ‖u‖ ≤ 1 := by nlinarith [norm_nonneg u]
  have hv_norm : ‖v‖ = ε / η_M := by
    have hsq : ‖v‖ ^ 2 = (ε / η_M) ^ 2 := by
      rw [norm_sq_toLp2]
      have hs : symSign (q.1 2) ^ 2 = 1 := by
        rw [← sq_abs (symSign (q.1 2)), abs_symSign, one_pow]
      nlinarith
    have hdiv : 0 ≤ ε / η_M := div_nonneg hε0.le hηM.le
    nlinarith [norm_nonneg v]
  have hv_le : ‖v‖ ≤ 1 := by
    rw [hv_norm, div_le_one hηM]; linarith [S.ε_bound, S.η_pos]
  let u_q : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu_le⟩
  let v_q : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩
  refine ⟨u_q, v_q, hu_sq, hv_norm, ?_⟩
  change S.sphere.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = M_B.framing (u_q, v_q)
  rw [S.capB_agree q ⟨0, mem_closedBall_self zero_le_one⟩ hB, ← M_B.extMap_eq (u_q, v_q)]
  congr 1
  have hcl0 : swarmClamp2D (0 : Euc 2) = 0 := swarmClamp2D_eq_self (by simp)
  ext i; fin_cases i <;> simp [symCapArgB, handleToEuc4, euc2ProdToEuc4, mkEuc4, u_q, v_q, u, v, hcl0, hax0, hss]

private lemma swarmW13_symSphere_core_capA
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hηM : 0 < η_M) (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    {q : SphereS2} (hA : symRadSqA q.1 ≤ 1 / 64) :
    ∃ (u_q v_q : ClosedD2),
      ‖(u_q : Euc 2)‖ ^ 2 = 64 * symRadSqA q.1 ∧
      ‖(v_q : Euc 2)‖ = ε / η_M ∧
      S.sphere.core q = M_A.framing (u_q, v_q) := by
  obtain ⟨hy, hax0, hrad⟩ := sphereS2_of_symRadSqA_le (hA.trans (by norm_num))
  have hss : symSignSmooth (q.1 1) = symSign (q.1 1) := symSignSmooth_eq_symSign (by linarith)
  let u : Euc 2 := WithLp.toLp 2 ![8 * q.1 0, 8 * q.1 2]
  let v : Euc 2 := WithLp.toLp 2 ![0, symSign (q.1 1) * (ε / η_M)]
  have hu_sq : ‖u‖ ^ 2 = 64 * symRadSqA q.1 := by rw [norm_sq_toLp2, hrad]; ring
  have hu_le : ‖u‖ ≤ 1 := by nlinarith [norm_nonneg u]
  have hv_norm : ‖v‖ = ε / η_M := by
    have hsq : ‖v‖ ^ 2 = (ε / η_M) ^ 2 := by
      rw [norm_sq_toLp2]
      have hs : symSign (q.1 1) ^ 2 = 1 := by
        rw [← sq_abs (symSign (q.1 1)), abs_symSign, one_pow]
      nlinarith
    have hdiv : 0 ≤ ε / η_M := div_nonneg hε0.le hηM.le
    nlinarith [norm_nonneg v]
  have hv_le : ‖v‖ ≤ 1 := by
    rw [hv_norm, div_le_one hηM]; linarith [S.ε_bound, S.η_pos]
  let u_q : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu_le⟩
  let v_q : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩
  refine ⟨u_q, v_q, hu_sq, hv_norm, ?_⟩
  change S.sphere.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = M_A.framing (u_q, v_q)
  rw [S.capA_agree q ⟨0, mem_closedBall_self zero_le_one⟩ hA, ← M_A.extMap_eq (u_q, v_q)]
  congr 1
  have hcl0 : swarmClamp2D (0 : Euc 2) = 0 := swarmClamp2D_eq_self (by simp)
  ext i; fin_cases i <;> simp [symCapArgA, handleToEuc4, euc2ProdToEuc4, mkEuc4, u_q, v_q, u, v, hcl0, hax0, hss]

private lemma swarmW13_symSphere_core_model_of_ge
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hηM : 0 < η_M)
    (hMA_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_A.framing p = C.scaledEmbed (symFlatMeridianA η_M p))
    (hMB_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.framing p = C.scaledEmbed (symFlatMeridianB η_M p))
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    {q : SphereS2} (hB : 1 / 256 ≤ symRadSqB q.1) (hA : 1 / 256 ≤ symRadSqA q.1) :
    S.sphere.core q = C.scaledEmbed (symCore ε q.1) := by
  by_cases hB1 : symRadSqB q.1 ≤ 1 / 64
  · obtain ⟨u_q, v_q, hu_sq, hv_norm, hEq⟩ := swarmW13_symSphere_core_capB hε0 hηM S hB1
    have hu_ge : 1 / 2 ≤ ‖(u_q : Euc 2)‖ := by nlinarith [norm_nonneg (u_q : Euc 2)]
    obtain ⟨hz, hax0, _⟩ := sphereS2_of_symRadSqB_le (hB1.trans (by norm_num))
    have hss : symSignSmooth (q.1 2) = symSign (q.1 2) := symSignSmooth_eq_symSign (by linarith)
    rw [hEq, hMB_col (u_q, v_q) hu_ge]
    -- Wait: recover exact coordinates of `u_q, v_q` via `S.capB_agree`!
    -- Even simpler: compute directly from `S.capB_agree`!
    have hcl0 : swarmClamp2D (0 : Euc 2) = 0 := swarmClamp2D_eq_self (by simp)
    let u : Euc 2 := WithLp.toLp 2 ![8 * q.1 0, 8 * q.1 1]
    let v : Euc 2 := WithLp.toLp 2 ![0, symSign (q.1 2) * (ε / η_M)]
    have hu_le : ‖u‖ ≤ 1 := by
      have : ‖u‖ ^ 2 = 64 * symRadSqB q.1 := by rw [norm_sq_toLp2, (sphereS2_of_symRadSqB_le (hB1.trans (by norm_num))).2.2]; ring
      nlinarith [norm_nonneg u]
    have hv_le : ‖v‖ ≤ 1 := by
      have hs : symSign (q.1 2) ^ 2 = 1 := by rw [← sq_abs (symSign (q.1 2)), abs_symSign, one_pow]
      have hsq : ‖v‖ ^ 2 = (ε / η_M) ^ 2 := by rw [norm_sq_toLp2]; nlinarith
      have hdiv : ε / η_M ≤ 1 := (div_le_one hηM).mpr (by linarith [S.ε_bound, S.η_pos])
      nlinarith [norm_nonneg v, div_nonneg hε0.le hηM.le]
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩)
    have hp_ge : 1 / 2 ≤ ‖(p.1 : Euc 2)‖ := by
      have : ‖u‖ ^ 2 = 64 * symRadSqB q.1 := by rw [norm_sq_toLp2, (sphereS2_of_symRadSqB_le (hB1.trans (by norm_num))).2.2]; ring
      nlinarith [norm_nonneg u]
    have hsc : S.sphere.core q = M_B.framing p := by
      change S.sphere.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = M_B.framing p
      rw [S.capB_agree q ⟨0, mem_closedBall_self zero_le_one⟩ hB1, ← M_B.extMap_eq p]
      congr 1; ext i; fin_cases i <;> simp [symCapArgB, handleToEuc4, euc2ProdToEuc4, mkEuc4, p, u, v, hcl0, hax0, hss]
    rw [← hMB_col (u_q, v_q) hu_ge, ← hEq, hsc, hMB_col p hp_ge]
    congr 1
    rw [show symCore ε q.1 = symModel ε S.η (q.1, 0) from (symModel_zero ε S.η q.1).symm,
      symModel_eq_capB q 0 hz.le]
    ext i; fin_cases i <;> simp [symFlatMeridianB, p, u, v]; field_simp [hηM.ne']
  · push Not at hB1
    by_cases hA1 : symRadSqA q.1 ≤ 1 / 64
    · obtain ⟨hy, hax0, hrad⟩ := sphereS2_of_symRadSqA_le (hA1.trans (by norm_num))
      have hss : symSignSmooth (q.1 1) = symSign (q.1 1) := symSignSmooth_eq_symSign (by linarith)
      have hcl0 : swarmClamp2D (0 : Euc 2) = 0 := swarmClamp2D_eq_self (by simp)
      let u : Euc 2 := WithLp.toLp 2 ![8 * q.1 0, 8 * q.1 2]
      let v : Euc 2 := WithLp.toLp 2 ![0, symSign (q.1 1) * (ε / η_M)]
      have hu_sq : ‖u‖ ^ 2 = 64 * symRadSqA q.1 := by rw [norm_sq_toLp2, hrad]; ring
      have hu_le : ‖u‖ ≤ 1 := by nlinarith [norm_nonneg u]
      have hv_le : ‖v‖ ≤ 1 := by
        have hs : symSign (q.1 1) ^ 2 = 1 := by rw [← sq_abs (symSign (q.1 1)), abs_symSign, one_pow]
        have hsq : ‖v‖ ^ 2 = (ε / η_M) ^ 2 := by rw [norm_sq_toLp2]; nlinarith
        have hdiv : ε / η_M ≤ 1 := (div_le_one hηM).mpr (by linarith [S.ε_bound, S.η_pos])
        nlinarith [norm_nonneg v, div_nonneg hε0.le hηM.le]
      let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩)
      have hp_ge : 1 / 2 ≤ ‖(p.1 : Euc 2)‖ := by nlinarith [norm_nonneg u]
      have hsc : S.sphere.core q = M_A.framing p := by
        change S.sphere.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = M_A.framing p
        rw [S.capA_agree q ⟨0, mem_closedBall_self zero_le_one⟩ hA1, ← M_A.extMap_eq p]
        congr 1; ext i; fin_cases i <;> simp [symCapArgA, handleToEuc4, euc2ProdToEuc4, mkEuc4, p, u, v, hcl0, hax0, hss]
      rw [hsc, hMA_col p hp_ge]
      congr 1
      rw [show symCore ε q.1 = symModel ε S.η (q.1, 0) from (symModel_zero ε S.η q.1).symm,
        symModel_eq_capA q 0 hy.le]
      ext i; fin_cases i <;> simp [symFlatMeridianA, p, u, v]; field_simp [hηM.ne']
    · push Not at hA1
      change S.sphere.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _
      rw [S.model_agree q ⟨0, mem_closedBall_self zero_le_one⟩ (by linarith) (by linarith), symModel_zero]

private lemma symCore_B_collar_forced_eps {ε : ℝ} (hε0 : 0 < ε) {q : SphereS2}
    {z : Euc4} (hEq : z = symCore ε q.1)
    (hz2_lo : -(5 / 64 : ℝ) < z 2) (hz2_hi : z 2 < 5 / 64) (hz3 : |z 3| < 5 / 64) :
    z 0 = -1 ∧ |z 1| = ε := by
  have hqy_le : |q.1 1| ≤ 3 / 4 := by
    by_contra hgt; push Not at hgt
    by_cases h13 : |q.1 1| ≤ 13 / 16
    · have h3 : symCore ε q.1 3 = q.1 1 := by simp [symCore, symB2_eq_zero h13]
      have hze : z 3 = q.1 1 := by rw [hEq, h3]
      rw [hze] at hz3; linarith
    · push Not at h13
      have h2 : symCore ε q.1 2 = -1 := by simp [symCore, symB1_eq_one h13.le]
      have hze : z 2 = -1 := by rw [hEq, h2]
      linarith
  have hq0_eq : q.1 0 = z 2 := by
    have h2 : symCore ε q.1 2 = q.1 0 := by simp [symCore, symB1_eq_zero hqy_le]
    rw [hEq, h2]
  have hq1_eq : q.1 1 = z 3 := by
    have h3 : symCore ε q.1 3 = q.1 1 := by
      simp [symCore, symB2_eq_zero (show |q.1 1| ≤ 13 / 16 by linarith)]
    rw [hEq, h3]
  have hq0_abs : |q.1 0| < 5 / 64 := by rw [hq0_eq, abs_lt]; exact ⟨hz2_lo, hz2_hi⟩
  have hq1_abs : |q.1 1| < 5 / 64 := by rwa [hq1_eq]
  have hq2_gt : 7 / 8 < |q.1 2| := by
    have hsq := sphereS2_coord_sq_sum q
    have s0 := sq_le_sq_of_abs_le hq0_abs.le
    have s1 := sq_le_sq_of_abs_le hq1_abs.le
    have h2sq : (7 / 8 : ℝ) ^ 2 < q.1 2 ^ 2 := by linarith
    rw [← sq_abs (q.1 2)] at h2sq; nlinarith [abs_nonneg (q.1 2)]
  have hb1 := symB1_eq_one (by linarith : (13 / 16 : ℝ) ≤ |q.1 2|)
  have hb2 := symB2_eq_one hq2_gt.le
  constructor
  · rw [hEq]; simp [symCore, hb1]
  · rw [hEq]; change |(1 - symB2 (q.1 2)) * q.1 2 + ε * (symB2 (q.1 2) * symSign (q.1 2))| = ε
    rw [hb2, sub_self, zero_mul, zero_add, one_mul, abs_mul, abs_of_pos hε0, abs_symSign, mul_one]

private lemma symCore_A_collar_forced_eps {ε : ℝ} (hε0 : 0 < ε) {q : SphereS2}
    {z : Euc4} (hEq : z = symCore ε q.1)
    (hz0_lo : -(5 / 64 : ℝ) < z 0) (hz0_hi : z 0 < 5 / 64) (hz1 : |z 1| < 5 / 64) :
    z 2 = -1 ∧ |z 3| = ε := by
  let q' : SphereS2 := ⟨WithLp.toLp 2 ![q.1 0, q.1 2, q.1 1], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![q.1 0, q.1 2, q.1 1] : Euc 3)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
      have := sphereS2_coord_sq_sum q; linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![q.1 0, q.1 2, q.1 1] : Euc 3)]⟩
  have hsw : symSwap4D z = symCore ε q'.1 := by
    rw [hEq, symSwap4D_symCore]
  exact symCore_B_collar_forced_eps hε0 hsw hz0_lo hz0_hi hz1

set_option maxHeartbeats 1200000 in
/-- **Stage 2 B-Side Single-Hit Ribbon Finish (`swarmW13_singleHit_finishB`)**:
Composes `D.Φ01` with the chart-lifted B-ribbon push-off `Φ_rib` from Part 1C, proving that
`Φ_h (W.core x)` avoids the ENTIRE sphere `Set.range S.sphere.core` for every `x ∈ ball x_h D.r_h`! -/
theorem swarmW13_singleHit_finishB
    {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {b_W b_A b_B : FramedDiskBoundary M K}
    (W : CInfFramedDisc b_W) (M_A : CInfFramedDisc b_A) (M_B : CInfFramedDisc b_B)
    {x_h u_h : Euc 2} {R_cut ε η_M : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hηM : 0 < η_M) (hηM_le1 : η_M ≤ 1)
    (hMA_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_A.framing p = C.scaledEmbed (symFlatMeridianA η_M p))
    (hMB_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.framing p = C.scaledEmbed (symFlatMeridianB η_M p))
    (D : SwarmW13SingleHitStage01 W M_B x_h u_h R_cut)
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (hε_cap : 4 * ε ≤ min (η_M * D.ρ_cap) (1 / 4))
    (hW_disj_ribB : Disjoint (W.core '' {x : ClosedD2 | ‖(x : Euc 2) - x_h‖ ≤ D.r_h})
      (C.scaledEmbed '' symRibBoxB))
    (hW_disj_neck : Disjoint (W.core '' {x : ClosedD2 | ‖(x : Euc 2) - x_h‖ ≤ D.r_h})
      (C.scaledEmbed '' symNeckSet ε))
    (hW_disj_MAcap : Disjoint (W.core '' {x : ClosedD2 | ‖(x : Euc 2) - x_h‖ ≤ D.r_h})
      (M_A.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / η_M}))
    (hMB_int_disj_ribB : Disjoint
      (M_B.framing '' {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
      (C.scaledEmbed '' symRibBoxB))
    (hMB_int_disj_neck : Disjoint
      (M_B.framing '' {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
      (C.scaledEmbed '' symNeckSet ε))
    (hMB_core_disj_MAcap : Disjoint
      (M_B.framing '' {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
      (M_A.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / η_M}))
    (hMB_core_disj_out : Disjoint
      (M_B.framing '' {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
      (M_B.framing '' {p : StandardHandle | p.1.1 ∉ D.K_u_big ∧ ‖(p.2 : Euc 2)‖ ≤ ε / η_M}))
    (hMB_capInt_disj_ribB : Disjoint
      (M_B.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ ε / η_M})
      (C.scaledEmbed '' symRibBoxB))
    (hMA_cap_disj_ribB : Disjoint
      (M_A.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / η_M})
      (C.scaledEmbed '' symRibBoxB))
    (hAnn_disj_ribB : ∀ u v : Euc 2, D.r_h / 2 < ‖u - x_h‖ → ‖u - x_h‖ < D.r_h → ‖v‖ < 3 / 2 →
      W.extMap (euc2ProdToEuc4 (u, D.s_thin • v)) ∉ C.scaledEmbed '' symRibBoxB) :
    ∃ (Φ_h : SmoothDiffeo4D M) (Supp_h : Set M),
      IsCompact Supp_h ∧
      Supp_h ⊆ D.Supp01 ∪ C.scaledEmbed '' symRibBoxB ∧
      (∀ y : M, y ∉ Supp_h → Φ_h y = y ∧ Φ_h.toHomeomorph.symm y = y) ∧
      (∀ u v : Euc 2, D.r_h / 2 < ‖u - x_h‖ → ‖u - x_h‖ < D.r_h → ‖v‖ < 3 / 2 →
        W.extMap (euc2ProdToEuc4 (u, D.s_thin • v)) ∉ Supp_h) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2) - x_h‖ < D.r_h → Φ_h (W.core x) ∉ Set.range S.sphere.core) := by
  let r₁ : ℝ := min (η_M * D.ρ_cap) (1 / 4)
  have hr₁_lo : 4 * ε ≤ r₁ := hε_cap
  have hr₁_hi : r₁ ≤ 1 / 4 := min_le_right _ _
  have hr₁_pos : 0 < r₁ := by linarith
  let δ₀ : ℝ := min (1 / 32) (r₁ / 8)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀_le : δ₀ ≤ 1 / 32 := min_le_left _ _
  have hδ₀_r₁ : δ₀ ≤ r₁ / 8 := min_le_right _ _
  obtain ⟨δ_y0, hδy0_pos, hδy0_le, hmargin0⟩ := exists_symZ0Curve_y_margin hδ₀_pos
  let δ_y : ℝ := min δ_y0 (1 / 128)
  have hδy_pos : 0 < δ_y := lt_min hδy0_pos (by norm_num)
  have hδy_le : δ_y ≤ 1 / 128 := min_le_right _ _
  obtain ⟨K_rib, Φ_euc, hKrib_cpt, hKrib_b2, hKrib_p, hΦeuc_cd, hΦeuc_scd, hΦeuc_out, hΦeuc_cap, hΦeuc_wall⟩ :=
    swarmW13_exists_ribPushoffB_euc4 hε0 hε1 hr₁_lo hr₁_hi hδ₀_pos hδ₀_le hδ₀_r₁
      (by simp : |(0 : ℝ)| ≤ 1 / 128) hδy_pos hδy_le
      (fun q hq => hmargin0 ε q (by simpa using hq.trans (min_le_left _ _)))
  have hKrib_sub_box : K_rib ⊆ symRibBoxB := fun z hz => by
    have hb2 := mem_ball_zero_iff.mp (hKrib_b2 hz)
    have hp := hKrib_p z hz
    refine ⟨hb2.le, by linarith [hp.1], by linarith [hp.2.1], ?_⟩
    have h3 : |z 3| ≤ δ_y := by simpa using hp.2.2.1
    linarith
  have hKrib_sub_b4 : K_rib ⊆ Metric.ball (0 : Euc4) 4 :=
    hKrib_b2.trans (Metric.ball_subset_ball (by norm_num))
  let oc := OpenChart4D_A4.ofSmoothChart4D C hR
  obtain ⟨Φ_rib, hΦrib_on, hΦrib_out⟩ := swarmW09B_lift_euc4_diffeo_to_manifold
    Metric.isOpen_ball hKrib_cpt hKrib_sub_b4 oc.smooth_on oc.regular oc.injective
    Φ_euc hΦeuc_cd hΦeuc_scd hΦeuc_out
  let Supp_rib : Set M := C.scaledEmbed '' K_rib
  have hSupprib_cpt : IsCompact Supp_rib :=
    hKrib_cpt.image_of_continuousOn (oc.smooth_on.continuousOn.mono hKrib_sub_b4)
  have hSupprib_sub_box : Supp_rib ⊆ C.scaledEmbed '' symRibBoxB := Set.image_mono hKrib_sub_box
  let Φ_h : SmoothDiffeo4D M := D.Φ01.trans Φ_rib
  let Supp_h : Set M := D.Supp01 ∪ Supp_rib
  have hε_div_lt : ε / η_M < D.ρ_cap := by
    rw [div_lt_iff₀ hηM]
    have h1 : 4 * ε ≤ η_M * D.ρ_cap := hε_cap.trans (min_le_left _ _)
    linarith
  have hε_div_le_tube : ε / η_M ≤ D.ρ_tube := le_trans hε_div_lt.le (by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos])
  refine ⟨Φ_h, Supp_h, D.Supp01_cpt.union hSupprib_cpt,
    Set.union_subset_union_right _ hSupprib_sub_box,
    fun y hy => ⟨by
      change Φ_rib (D.Φ01 y) = y
      rw [(D.Φ01_out y (fun h => hy (Or.inl h))).1, (hΦrib_out y (fun h => hy (Or.inr h))).1],
      by
      change D.Φ01.toHomeomorph.symm (Φ_rib.toHomeomorph.symm y) = y
      rw [(hΦrib_out y (fun h => hy (Or.inr h))).2, (D.Φ01_out y (fun h => hy (Or.inl h))).2]⟩,
    fun u v hlo hhi hv hmem => hmem.elim (D.ann_outside u v hlo hhi hv)
      (fun h => hAnn_disj_ribB u v hlo hhi hv (hSupprib_sub_box h)),
    fun x hx hHit => ?_⟩
  obtain ⟨q, hEq_q⟩ := hHit
  change S.sphere.core q = Φ_rib (D.Φ01 (W.core x)) at hEq_q
  have hEq : Φ_rib (D.Φ01 (W.core x)) = S.sphere.core q := hEq_q.symm
  set y : M := D.Φ01 (W.core x)
  have htri := D.core_trichotomy x hx
  -- Helper: in Branches 1, 2, 3, `y ∈ M_B.framing '' (K_u_core × closedBall 0 D.ρ_tube)`!
  have hy_in_core : (∃ v : ClosedD2, ‖(v : Euc 2)‖ ≤ D.ρ_cap ∧
      y = M_B.framing (⟨WithLp.toLp 2 ![-(3 / 4 : ℝ), 0],
        mem_closedBall_zero_iff.mpr (by rw [swarmW13_neg34_norm]; norm_num)⟩, v) ∧
      (WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2) ∈ D.K_u_core) ∨
      (∃ (u₀ : ℝ) (v : ClosedD2) (hu0l : -(3 / 4 : ℝ) ≤ u₀) (hu0h : u₀ ≤ -(9 / 16 : ℝ)),
        D.ρ_cap ≤ ‖(v : Euc 2)‖ ∧ ‖(v : Euc 2)‖ ≤ 2 * D.ρ_cap ∧
        y = M_B.framing (⟨WithLp.toLp 2 ![u₀, 0],
          mem_closedBall_zero_iff.mpr (by
            have hsq : ‖(WithLp.toLp 2 ![u₀, 0] : Euc 2)‖ ^ 2 ≤ 1 := by rw [norm_sq_toLp2]; nlinarith [hu0l, hu0h]
            nlinarith [norm_nonneg (WithLp.toLp 2 ![u₀, 0] : Euc 2)])⟩, v) ∧
        (WithLp.toLp 2 ![u₀, 0] : Euc 2) ∈ D.K_u_core) ∨
      (∃ (u : ClosedD2) (v : ClosedD2), u.1 ∈ D.K_u_core ∧ ‖(u : Euc 2)‖ < 19 / 32 ∧
        D.ρ_cap ≤ ‖(v : Euc 2)‖ ∧ ‖(v : Euc 2)‖ ≤ D.ρ_tube ∧
        y = M_B.framing (u, v)) →
      y ∈ M_B.framing '' {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube} := by
    rintro (⟨v, hv, hy, huc⟩ | ⟨u₀, v, h1, h2, h3, h4, hy, huc⟩ | ⟨u, v, huc, _, _, hv, hy⟩)
    · exact ⟨(_, v), ⟨huc, by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos]⟩, hy.symm⟩
    · exact ⟨(_, v), ⟨huc, by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos]⟩, hy.symm⟩
    · exact ⟨(u, v), ⟨huc, hv⟩, hy.symm⟩
  -- Helper: if `y = M_B.framing (u_q, v_q)` with `‖v_q‖ = ε / η_M` and `‖u_q‖ < 1/2` (or `y` in Branch 3), contradiction!
  have hno_MB_cap : ∀ (u_q v_q : ClosedD2), ‖(v_q : Euc 2)‖ = ε / η_M → y = M_B.framing (u_q, v_q) →
      (‖(u_q : Euc 2)‖ ≤ 1 / 2 ∨
        (∃ (u : ClosedD2) (v : ClosedD2), u.1 ∈ D.K_u_core ∧ D.ρ_cap ≤ ‖(v : Euc 2)‖ ∧
          ‖(v : Euc 2)‖ ≤ D.ρ_tube ∧ y = M_B.framing (u, v)) ∨
        (y = W.core x ∧ ∀ (u v : ClosedD2), ‖(v : Euc 2)‖ ≤ D.ρ_cap → W.core x ≠ M_B.framing (u, v))) →
      False := by
    intro u_q v_q hvq hyEq hcase
    rcases hcase with huq_half | ⟨u, v, huc, hvlo, hvhi, hyuv⟩ | ⟨hyW, hnoW⟩
    · rcases htri with ⟨v, hv, hy, huc⟩ | ⟨u₀, v, hu0l, hu0h, hvlo, hvhi, hy, huc⟩ |
          ⟨u, v, huc, _, hvlo, hvhi, hy⟩ | ⟨hyW, _, hnoW⟩
      · by_cases huq_big : u_q.1 ∈ D.K_u_big
        · have hpEq := D.M_inj (_, v) (u_q, v_q) (D.K_u_open_sub_big (D.K_u_core_sub_open huc)) huq_big
            (by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos]) (by linarith) (hy.symm.trans hyEq)
          have h1 : (WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2) = u_q.1 := congrArg (fun p : StandardHandle => p.1.1) hpEq
          have hnorm : ‖(WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2)‖ = 3 / 4 :=
            swarmW13_neg34_norm
          rw [h1] at hnorm; linarith
        · exact Set.disjoint_left.mp hMB_core_disj_out
            ⟨(_, v), ⟨huc, by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos]⟩, hy.symm⟩
            ⟨(u_q, v_q), ⟨huq_big, hvq.le⟩, hyEq.symm⟩
      · by_cases huq_big : u_q.1 ∈ D.K_u_big
        · have hpEq := D.M_inj (_, v) (u_q, v_q) (D.K_u_open_sub_big (D.K_u_core_sub_open huc)) huq_big
            (by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos]) (by linarith) (hy.symm.trans hyEq)
          have h1 : (WithLp.toLp 2 ![u₀, 0] : Euc 2) = u_q.1 := congrArg (fun p : StandardHandle => p.1.1) hpEq
          have hsq : ‖(WithLp.toLp 2 ![u₀, 0] : Euc 2)‖ ^ 2 = u₀ ^ 2 := by rw [norm_sq_toLp2]; ring
          rw [h1] at hsq; nlinarith [norm_nonneg (u_q : Euc 2)]
        · exact Set.disjoint_left.mp hMB_core_disj_out
            ⟨(_, v), ⟨huc, by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos]⟩, hy.symm⟩
            ⟨(u_q, v_q), ⟨huq_big, hvq.le⟩, hyEq.symm⟩
      · by_cases huq_big : u_q.1 ∈ D.K_u_big
        · have hpEq := D.M_inj (u, v) (u_q, v_q) (D.K_u_open_sub_big (D.K_u_core_sub_open huc)) huq_big
            hvhi (by linarith) (hy.symm.trans hyEq)
          have h2 : v.1 = v_q.1 := congrArg (fun p : StandardHandle => p.2.1) hpEq
          rw [h2, hvq] at hvlo; linarith
        · exact Set.disjoint_left.mp hMB_core_disj_out ⟨(u, v), ⟨huc, hvhi⟩, hy.symm⟩
            ⟨(u_q, v_q), ⟨huq_big, hvq.le⟩, hyEq.symm⟩
      · exact hnoW u_q v_q (by rw [hvq]; exact hε_div_lt.le) (hyW.symm.trans hyEq)
    · by_cases huq_big : u_q.1 ∈ D.K_u_big
      · have hpEq := D.M_inj (u, v) (u_q, v_q) (D.K_u_open_sub_big (D.K_u_core_sub_open huc)) huq_big
          hvhi (by linarith) (hyuv.symm.trans hyEq)
        have h2 : v.1 = v_q.1 := congrArg (fun p : StandardHandle => p.2.1) hpEq
        rw [h2, hvq] at hvlo; linarith
      · exact Set.disjoint_left.mp hMB_core_disj_out ⟨(u, v), ⟨huc, hvhi⟩, hyuv.symm⟩
          ⟨(u_q, v_q), ⟨huq_big, hvq.le⟩, hyEq.symm⟩
    · exact hnoW u_q v_q (by rw [hvq]; exact hε_div_lt.le) (hyW.symm.trans hyEq)
  -- Partition `q : SphereS2` into the 3 exhaustive regimes!
  by_cases hB_int : symRadSqB q.1 < 1 / 256
  · -- Case I: Strict interior of Cap B (`‖u_q‖ < 1/2`)!
    obtain ⟨u_q, v_q, hu_sq, hv_norm, hSq⟩ := swarmW13_symSphere_core_capB hε0 hηM S (hB_int.le.trans (by norm_num))
    have hu_le_half : ‖(u_q : Euc 2)‖ ≤ 1 / 2 := by nlinarith [norm_nonneg (u_q : Euc 2)]
    have hnot_rib : S.sphere.core q ∉ Supp_rib := fun h =>
      Set.disjoint_left.mp hMB_capInt_disj_ribB ⟨(u_q, v_q), ⟨hu_le_half, hv_norm.le⟩, hSq.symm⟩ (hSupprib_sub_box h)
    have hy_eq : y = M_B.framing (u_q, v_q) := by
      have h1 := congrArg Φ_rib.toHomeomorph.symm hEq
      rw [Φ_rib.toHomeomorph.symm_apply_apply, (hΦrib_out _ hnot_rib).2, hSq] at h1
      exact h1
    exact hno_MB_cap u_q v_q hv_norm hy_eq (Or.inl hu_le_half)
  · push Not at hB_int
    by_cases hA_cap : symRadSqA q.1 ≤ 1 / 64
    · -- Case II: All of Cap A!
      obtain ⟨u_q, v_q, _, hv_norm, hSq⟩ := swarmW13_symSphere_core_capA hε0 hηM S hA_cap
      have hnot_rib : S.sphere.core q ∉ Supp_rib := fun h =>
        Set.disjoint_left.mp hMA_cap_disj_ribB ⟨(u_q, v_q), hv_norm.le, hSq.symm⟩ (hSupprib_sub_box h)
      have hy_eq : y = M_A.framing (u_q, v_q) := by
        have h1 := congrArg Φ_rib.toHomeomorph.symm hEq
        rw [Φ_rib.toHomeomorph.symm_apply_apply, (hΦrib_out _ hnot_rib).2, hSq] at h1
        exact h1
      rcases htri with h1 | h2 | h3 | ⟨hyW, _, _⟩
      · exact Set.disjoint_left.mp hMB_core_disj_MAcap (hy_in_core (Or.inl h1)) ⟨(u_q, v_q), hv_norm.le, hy_eq.symm⟩
      · exact Set.disjoint_left.mp hMB_core_disj_MAcap (hy_in_core (Or.inr (Or.inl h2))) ⟨(u_q, v_q), hv_norm.le, hy_eq.symm⟩
      · exact Set.disjoint_left.mp hMB_core_disj_MAcap (hy_in_core (Or.inr (Or.inr h3))) ⟨(u_q, v_q), hv_norm.le, hy_eq.symm⟩
      · exact Set.disjoint_left.mp hW_disj_MAcap ⟨x, hx.le, rfl⟩ ⟨(u_q, v_q), hv_norm.le, (hyW.symm.trans hy_eq).symm⟩
    · push Not at hA_cap
      -- Case III: `1/256 ≤ symRadSqB q.1 ∧ 1/64 < symRadSqA q.1` ⇒ `S.sphere.core q = C.scaledEmbed (symCore ε q.1)`!
      have hSq : S.sphere.core q = C.scaledEmbed (symCore ε q.1) :=
        swarmW13_symSphere_core_model_of_ge hε0 hηM hMA_col hMB_col S hB_int (by linarith)
      have hsc_b4 : symCore ε q.1 ∈ Metric.ball (0 : Euc4) 4 :=
        Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (symCore_mem_ball3 hε0.le hε1 q)
      rcases htri with ⟨v, hv, hy, _⟩ | ⟨u₀, v, hu0l, hu0h, hvlo, hvhi, hy, _⟩ |
          ⟨u, v, huc, hult19, hvlo, hvhi, hy⟩ | ⟨hyW, _, hnoW⟩
      · -- Branch 1: flat cap at `(-3/4, 0)`!
        let u_cap : ClosedD2 := ⟨WithLp.toLp 2 ![-(3 / 4 : ℝ), 0],
          mem_closedBall_zero_iff.mpr (by rw [swarmW13_neg34_norm]; norm_num)⟩
        have hu_ge : 1 / 2 ≤ ‖(u_cap : Euc 2)‖ := by
          change 1 / 2 ≤ ‖(WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2)‖
          rw [swarmW13_neg34_norm]; norm_num
        let z : Euc4 := symFlatMeridianB η_M (u_cap, v)
        have hz_b4 : z ∈ Metric.ball (0 : Euc4) 4 := by
          rw [mem_ball_zero_iff]
          have hv0 : |v.1 0| ≤ 1 := (PiLp.norm_apply_le v.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 v)
          have hv1 : |v.1 1| ≤ 1 := (PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (norm_le_one_of_closedD2 v)
          have h0 : (-1 + η_M * v.1 0) ^ 2 ≤ 4 := by
            have ha : |-1 + η_M * v.1 0| ≤ 2 := by
              calc |-1 + η_M * v.1 0| ≤ |-1| + |η_M * v.1 0| := abs_add_le _ _
                _ = 1 + η_M * |v.1 0| := by rw [abs_neg, abs_one, abs_mul, abs_of_pos hηM]
                _ ≤ 2 := by nlinarith
            exact (sq_le_sq_of_abs_le ha).trans (by norm_num)
          have h1 : (η_M * v.1 1) ^ 2 ≤ 1 := by
            have ha : |η_M * v.1 1| ≤ 1 := by rw [abs_mul, abs_of_pos hηM]; nlinarith
            simpa using sq_le_sq_of_abs_le ha
          have hnsq : ‖z‖ ^ 2 < 16 := by
            simp only [z, symFlatMeridianB, u_cap, norm_sq_toLp4,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            nlinarith
          nlinarith [norm_nonneg z]
        have hΦz_b4 : Φ_euc z ∈ Metric.ball (0 : Euc4) 4 := by
          by_cases hK : Φ_euc z ∈ K_rib
          · exact hKrib_sub_b4 hK
          · have := (hΦeuc_out (Φ_euc z) hK).2; rw [Φ_euc.symm_apply_apply] at this; rwa [← this]
        have hΦz_eq : Φ_euc z = symCore ε q.1 := by
          apply oc.injective hΦz_b4 hsc_b4
          rw [← (hΦrib_on z hz_b4).1]
          change Φ_rib (C.scaledEmbed z) = C.scaledEmbed (symCore ε q.1)
          rw [← hMB_col (u_cap, v) hu_ge, ← hy, hEq, hSq]
        have hz2 : z 2 = -3 / 32 := by simp [z, symFlatMeridianB, u_cap]; norm_num
        have hz3 : |z 3 - 0| ≤ δ_y / 2 := by simp [z, symFlatMeridianB, u_cap]; positivity
        by_cases hz0 : |z 0 + 1| ≤ 3 * δ₀
        · exact hΦeuc_cap z hz0 hz2 hz3 q hΦz_eq
        · push Not at hz0
          have hz_notK : z ∉ K_rib := fun hK => by
            have h3 := (hKrib_p z hK).2.2.2
            rw [hz2, symZ0Curve_eq_neg_one (by norm_num)] at h3
            have : z 0 - (-1) = z 0 + 1 := by ring
            rw [this] at h3; linarith
          have hEqz : z = symCore ε q.1 := by rw [← (hΦeuc_out z hz_notK).1, hΦz_eq]
          have hqy_le : |q.1 1| ≤ 3 / 4 := by
            by_contra hgt; push Not at hgt
            by_cases h13 : |q.1 1| ≤ 13 / 16
            · have h3 : symCore ε q.1 3 = q.1 1 := by simp [symCore, symB2_eq_zero h13]
              have hz3' : z 3 = 0 := by simp [z, symFlatMeridianB, u_cap]
              have := congrArg (fun w : Euc4 => w 3) hEqz; rw [hz3', h3] at this
              rw [← this, abs_zero] at hgt; linarith
            · push Not at h13
              have h2 : symCore ε q.1 2 = -1 := by simp [symCore, symB1_eq_one h13.le]
              have := congrArg (fun w : Euc4 => w 2) hEqz; rw [hz2, h2] at this; linarith
          have hq0_eq : q.1 0 = -3 / 32 := by
            have h2 : symCore ε q.1 2 = q.1 0 := by simp [symCore, symB1_eq_zero hqy_le]
            have := congrArg (fun w : Euc4 => w 2) hEqz; rw [hz2, h2] at this; exact this.symm
          have hq1_eq : q.1 1 = 0 := by
            have h3 : symCore ε q.1 3 = q.1 1 := by
              simp [symCore, symB2_eq_zero (show |q.1 1| ≤ 13 / 16 by linarith)]
            have hz3' : z 3 = 0 := by simp [z, symFlatMeridianB, u_cap]
            have := congrArg (fun w : Euc4 => w 3) hEqz; rw [hz3', h3] at this; exact this.symm
          have hm := hmargin0 ε q (by rw [hq1_eq, abs_zero]; exact hδy0_pos.le)
          rw [hq0_eq, symZ0Curve_eq_neg_one (by norm_num)] at hm
          have hz0_eq : symCore ε q.1 0 = z 0 := (congrArg (fun w : Euc4 => w 0) hEqz).symm
          rw [hz0_eq] at hm
          have : z 0 - (-1) = z 0 + 1 := by ring
          rw [this] at hm; linarith
      · -- Branch 2: straight collar wall `(u₀, 0)` with `u₀ ∈ [-3/4, -9/16]` and `‖v‖ ≥ D.ρ_cap`!
        let u_w : ClosedD2 := ⟨WithLp.toLp 2 ![u₀, 0],
          mem_closedBall_zero_iff.mpr (by
            have hsq : ‖(WithLp.toLp 2 ![u₀, 0] : Euc 2)‖ ^ 2 ≤ 1 := by rw [norm_sq_toLp2]; nlinarith
            nlinarith [norm_nonneg (WithLp.toLp 2 ![u₀, 0] : Euc 2)])⟩
        have hu_ge : 1 / 2 ≤ ‖(u_w : Euc 2)‖ := by
          have hsq : ‖(u_w : Euc 2)‖ ^ 2 = u₀ ^ 2 := by change ‖(WithLp.toLp 2 ![u₀, 0] : Euc 2)‖ ^ 2 = _; rw [norm_sq_toLp2]; ring
          nlinarith [norm_nonneg (u_w : Euc 2)]
        let z : Euc4 := symFlatMeridianB η_M (u_w, v)
        have hz_b4 : z ∈ Metric.ball (0 : Euc4) 4 := by
          rw [mem_ball_zero_iff]
          have hv0 : |v.1 0| ≤ 1 := (PiLp.norm_apply_le v.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 v)
          have hv1 : |v.1 1| ≤ 1 := (PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (norm_le_one_of_closedD2 v)
          have h0 : (-1 + η_M * v.1 0) ^ 2 ≤ 4 := by
            have ha : |-1 + η_M * v.1 0| ≤ 2 := by
              calc |-1 + η_M * v.1 0| ≤ |-1| + |η_M * v.1 0| := abs_add_le _ _
                _ = 1 + η_M * |v.1 0| := by rw [abs_neg, abs_one, abs_mul, abs_of_pos hηM]
                _ ≤ 2 := by nlinarith
            exact (sq_le_sq_of_abs_le ha).trans (by norm_num)
          have h1 : (η_M * v.1 1) ^ 2 ≤ 1 := by
            have ha : |η_M * v.1 1| ≤ 1 := by rw [abs_mul, abs_of_pos hηM]; nlinarith
            simpa using sq_le_sq_of_abs_le ha
          have hnsq : ‖z‖ ^ 2 < 16 := by
            simp only [z, symFlatMeridianB, u_w, norm_sq_toLp4,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            nlinarith
          nlinarith [norm_nonneg z]
        have hΦz_b4 : Φ_euc z ∈ Metric.ball (0 : Euc4) 4 := by
          by_cases hK : Φ_euc z ∈ K_rib
          · exact hKrib_sub_b4 hK
          · have := (hΦeuc_out (Φ_euc z) hK).2; rw [Φ_euc.symm_apply_apply] at this; rwa [← this]
        have hΦz_eq : Φ_euc z = symCore ε q.1 := by
          apply oc.injective hΦz_b4 hsc_b4
          rw [← (hΦrib_on z hz_b4).1]
          change Φ_rib (C.scaledEmbed z) = C.scaledEmbed (symCore ε q.1)
          rw [← hMB_col (u_w, v) hu_ge, ← hy, hEq, hSq]
        have hwall : r₁ ^ 2 ≤ (z 0 + 1) ^ 2 + z 1 ^ 2 := by
          have hv_sq : ‖(v : Euc 2)‖ ^ 2 = v.1 0 ^ 2 + v.1 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          have hsum : (z 0 + 1) ^ 2 + z 1 ^ 2 = (η_M * ‖(v : Euc 2)‖) ^ 2 := by
            have h0 : z 0 + 1 = η_M * v.1 0 := by simp [z, symFlatMeridianB]
            have h1 : z 1 = η_M * v.1 1 := by simp [z, symFlatMeridianB]
            rw [h0, h1, mul_pow, mul_pow, mul_pow, hv_sq]; ring
          rw [hsum]
          have hle : r₁ ≤ η_M * ‖(v : Euc 2)‖ :=
            (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hvlo hηM.le)
          nlinarith
        by_cases hu_cut : u₀ ≤ -(5 / 8 : ℝ)
        · exact hΦeuc_wall z (by simp [z, symFlatMeridianB, u_w]; linarith)
            (by simp [z, symFlatMeridianB, u_w]; linarith)
            (by simp [z, symFlatMeridianB, u_w]; positivity) hwall q hΦz_eq
        · push Not at hu_cut
          have hz_notK : z ∉ K_rib := fun hK => by
            have h2 := (hKrib_p z hK).2.1
            have hz2 : z 2 = (1 / 8 : ℝ) * u₀ := by simp [z, symFlatMeridianB, u_w]
            linarith
          have hEqz : z = symCore ε q.1 := by rw [← (hΦeuc_out z hz_notK).1, hΦz_eq]
          have hfc := symCore_B_collar_forced_eps hε0 hEqz
            (by simp [z, symFlatMeridianB, u_w]; linarith)
            (by simp [z, symFlatMeridianB, u_w]; linarith)
            (by simp [z, symFlatMeridianB, u_w])
          have hsq_eps : (z 0 + 1) ^ 2 + z 1 ^ 2 = ε ^ 2 := by
            rw [hfc.1, ← sq_abs (z 1), hfc.2]; ring
          nlinarith [hr₁_lo, hε0]
      · -- Branch 3: `y = M_B.framing (u, v)`, `u ∈ D.K_u_core`, `‖u‖ < 19/32`, `D.ρ_cap ≤ ‖v‖ ≤ D.ρ_tube`!
        by_cases hu_half : ‖(u : Euc 2)‖ ≤ 1 / 2
        · have hy_not_rib : y ∉ Supp_rib := fun h =>
            Set.disjoint_left.mp hMB_int_disj_ribB ⟨(u, v), ⟨huc, hu_half, hvhi⟩, hy.symm⟩ (hSupprib_sub_box h)
          have hy_eq : y = S.sphere.core q := by
            rw [← hEq, (hΦrib_out y hy_not_rib).1]
          by_cases hBq : symRadSqB q.1 ≤ 1 / 64
          · obtain ⟨u_q, v_q, _, hv_norm, hSqB⟩ := swarmW13_symSphere_core_capB hε0 hηM S hBq
            exact hno_MB_cap u_q v_q hv_norm (hy_eq.trans hSqB) (Or.inr (Or.inl ⟨u, v, huc, hvlo, hvhi, hy⟩))
          · push Not at hBq
            exact Set.disjoint_left.mp hMB_int_disj_neck ⟨(u, v), ⟨huc, hu_half, hvhi⟩, hy.symm⟩
              ⟨symCore ε q.1, ⟨q, ⟨hBq.le, hA_cap.le⟩, rfl⟩, (hy_eq.trans hSq).symm⟩
        · push Not at hu_half
          let z : Euc4 := symFlatMeridianB η_M (u, v)
          have hy_z : y = C.scaledEmbed z := by
            change D.Φ01 (W.core x) = _; rw [hy, hMB_col (u, v) hu_half.le]
          have hz_b4 : z ∈ Metric.ball (0 : Euc4) 4 := by
            rw [mem_ball_zero_iff]
            have hv0 : |v.1 0| ≤ 1 := (PiLp.norm_apply_le v.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 v)
            have hv1 : |v.1 1| ≤ 1 := (PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (norm_le_one_of_closedD2 v)
            have hu0 : |u.1 0| ≤ 1 := (PiLp.norm_apply_le u.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 u)
            have hu1 : |u.1 1| ≤ 1 := (PiLp.norm_apply_le u.1 (1 : Fin 2)).trans (norm_le_one_of_closedD2 u)
            have h0 : (-1 + η_M * v.1 0) ^ 2 ≤ 4 := by
              have ha : |-1 + η_M * v.1 0| ≤ 2 := by
                calc |-1 + η_M * v.1 0| ≤ |-1| + |η_M * v.1 0| := abs_add_le _ _
                  _ = 1 + η_M * |v.1 0| := by rw [abs_neg, abs_one, abs_mul, abs_of_pos hηM]
                  _ ≤ 2 := by nlinarith
              exact (sq_le_sq_of_abs_le ha).trans (by norm_num)
            have h1 : (η_M * v.1 1) ^ 2 ≤ 1 := by
              have ha : |η_M * v.1 1| ≤ 1 := by rw [abs_mul, abs_of_pos hηM]; nlinarith
              simpa using sq_le_sq_of_abs_le ha
            have h2 : ((1 / 8 : ℝ) * u.1 0) ^ 2 ≤ 1 := by
              have ha : |(1 / 8 : ℝ) * u.1 0| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
              simpa using sq_le_sq_of_abs_le ha
            have h3 : ((1 / 8 : ℝ) * u.1 1) ^ 2 ≤ 1 := by
              have ha : |(1 / 8 : ℝ) * u.1 1| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
              simpa using sq_le_sq_of_abs_le ha
            have hnsq : ‖z‖ ^ 2 < 16 := by dsimp only [z, symFlatMeridianB]; rw [norm_sq_toLp4]; linarith
            nlinarith [norm_nonneg z]
          have hu0_lt : |u.1 0| < 19 / 32 := lt_of_le_of_lt (PiLp.norm_apply_le u.1 (0 : Fin 2)) hult19
          have hu1_lt : |u.1 1| < 19 / 32 := lt_of_le_of_lt (PiLp.norm_apply_le u.1 (1 : Fin 2)) hult19
          have hz_notK : z ∉ K_rib := fun hK => by
            have h2 := (hKrib_p z hK).2.1
            have hz2 : z 2 = (1 / 8 : ℝ) * u.1 0 := by simp [z, symFlatMeridianB]
            have hab := abs_lt.mp hu0_lt
            linarith
          have hEqz : z = symCore ε q.1 := by
            apply oc.injective hz_b4 hsc_b4
            rw [← (hΦeuc_out z hz_notK).1, ← (hΦrib_on z hz_b4).1]
            change Φ_rib (C.scaledEmbed z) = C.scaledEmbed (symCore ε q.1)
            rw [← hy_z, hEq, hSq]
          have hfc := symCore_B_collar_forced_eps hε0 hEqz
            (by simp [z, symFlatMeridianB]; linarith [(abs_lt.mp hu0_lt).1])
            (by simp [z, symFlatMeridianB]; linarith [(abs_lt.mp hu0_lt).2])
            (by simp [z, symFlatMeridianB, abs_mul]; linarith)
          have hv_sq : ‖(v : Euc 2)‖ ^ 2 = v.1 0 ^ 2 + v.1 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          have hsum : (η_M * ‖(v : Euc 2)‖) ^ 2 = ε ^ 2 := by
            have h0 : z 0 + 1 = η_M * v.1 0 := by simp [z, symFlatMeridianB]
            have h1 : z 1 = η_M * v.1 1 := by simp [z, symFlatMeridianB]
            have he : (z 0 + 1) ^ 2 + z 1 ^ 2 = ε ^ 2 := by rw [hfc.1, ← sq_abs (z 1), hfc.2]; ring
            rw [h0, h1] at he; rw [mul_pow, hv_sq]; linarith
          have hle : r₁ ≤ η_M * ‖(v : Euc 2)‖ :=
            (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hvlo hηM.le)
          nlinarith [hr₁_lo, hε0]
      · -- Branch 4: `y = W.core x` outside `Supp01`!
        have hy_not_rib : y ∉ Supp_rib := fun h =>
          Set.disjoint_left.mp hW_disj_ribB ⟨x, hx.le, hyW.symm⟩ (hSupprib_sub_box h)
        have hy_eq : y = S.sphere.core q := by rw [← hEq, (hΦrib_out y hy_not_rib).1]
        by_cases hBq : symRadSqB q.1 ≤ 1 / 64
        · obtain ⟨u_q, v_q, _, hv_norm, hSqB⟩ := swarmW13_symSphere_core_capB hε0 hηM S hBq
          exact hno_MB_cap u_q v_q hv_norm (hy_eq.trans hSqB) (Or.inr (Or.inr ⟨hyW, hnoW⟩))
        · push Not at hBq
          exact Set.disjoint_left.mp hW_disj_neck ⟨x, hx.le, hyW.symm⟩
            ⟨symCore ε q.1, ⟨q, ⟨hBq.le, hA_cap.le⟩, rfl⟩, (hy_eq.trans hSq).symm⟩

set_option maxHeartbeats 1200000 in
/-- **Stage 2 A-Side Single-Hit Ribbon Finish (`swarmW13_singleHit_finishA`)**:
Exact symmetric twin of `swarmW13_singleHit_finishB` for a transverse intersection of `W` with `M_A`! -/
theorem swarmW13_singleHit_finishA
    {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {b_W b_A b_B : FramedDiskBoundary M K}
    (W : CInfFramedDisc b_W) (M_A : CInfFramedDisc b_A) (M_B : CInfFramedDisc b_B)
    {x_h u_h : Euc 2} {R_cut ε η_M : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hηM : 0 < η_M) (hηM_le1 : η_M ≤ 1)
    (hMA_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_A.framing p = C.scaledEmbed (symFlatMeridianA η_M p))
    (hMB_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.framing p = C.scaledEmbed (symFlatMeridianB η_M p))
    (D : SwarmW13SingleHitStage01 W M_A x_h u_h R_cut)
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (hε_cap : 4 * ε ≤ min (η_M * D.ρ_cap) (1 / 4))
    (hW_disj_ribA : Disjoint (W.core '' {x : ClosedD2 | ‖(x : Euc 2) - x_h‖ ≤ D.r_h})
      (C.scaledEmbed '' symRibBoxA))
    (hW_disj_neck : Disjoint (W.core '' {x : ClosedD2 | ‖(x : Euc 2) - x_h‖ ≤ D.r_h})
      (C.scaledEmbed '' symNeckSet ε))
    (hW_disj_MBcap : Disjoint (W.core '' {x : ClosedD2 | ‖(x : Euc 2) - x_h‖ ≤ D.r_h})
      (M_B.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / η_M}))
    (hMA_int_disj_ribA : Disjoint
      (M_A.framing '' {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
      (C.scaledEmbed '' symRibBoxA))
    (hMA_int_disj_neck : Disjoint
      (M_A.framing '' {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
      (C.scaledEmbed '' symNeckSet ε))
    (hMA_core_disj_MBcap : Disjoint
      (M_A.framing '' {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
      (M_B.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / η_M}))
    (hMA_core_disj_out : Disjoint
      (M_A.framing '' {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
      (M_A.framing '' {p : StandardHandle | p.1.1 ∉ D.K_u_big ∧ ‖(p.2 : Euc 2)‖ ≤ ε / η_M}))
    (hMA_capInt_disj_ribA : Disjoint
      (M_A.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ ε / η_M})
      (C.scaledEmbed '' symRibBoxA))
    (hMB_cap_disj_ribA : Disjoint
      (M_B.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / η_M})
      (C.scaledEmbed '' symRibBoxA))
    (hAnn_disj_ribA : ∀ u v : Euc 2, D.r_h / 2 < ‖u - x_h‖ → ‖u - x_h‖ < D.r_h → ‖v‖ < 3 / 2 →
      W.extMap (euc2ProdToEuc4 (u, D.s_thin • v)) ∉ C.scaledEmbed '' symRibBoxA) :
    ∃ (Φ_h : SmoothDiffeo4D M) (Supp_h : Set M),
      IsCompact Supp_h ∧
      Supp_h ⊆ D.Supp01 ∪ C.scaledEmbed '' symRibBoxA ∧
      (∀ y : M, y ∉ Supp_h → Φ_h y = y ∧ Φ_h.toHomeomorph.symm y = y) ∧
      (∀ u v : Euc 2, D.r_h / 2 < ‖u - x_h‖ → ‖u - x_h‖ < D.r_h → ‖v‖ < 3 / 2 →
        W.extMap (euc2ProdToEuc4 (u, D.s_thin • v)) ∉ Supp_h) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2) - x_h‖ < D.r_h → Φ_h (W.core x) ∉ Set.range S.sphere.core) := by
  let r₁ : ℝ := min (η_M * D.ρ_cap) (1 / 4)
  have hr₁_lo : 4 * ε ≤ r₁ := hε_cap
  have hr₁_hi : r₁ ≤ 1 / 4 := min_le_right _ _
  have hr₁_pos : 0 < r₁ := by linarith
  let δ₀ : ℝ := min (1 / 32) (r₁ / 8)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀_le : δ₀ ≤ 1 / 32 := min_le_left _ _
  have hδ₀_r₁ : δ₀ ≤ r₁ / 8 := min_le_right _ _
  obtain ⟨δ_z0, hδz0_pos, hδz0_le, hmargin0⟩ := exists_symZ0Curve_y_margin hδ₀_pos
  have hmarginA : ∀ q : SphereS2, |q.1 2| ≤ δ_z0 → |symCore ε q.1 2 - symZ0Curve (q.1 0)| < δ₀ / 2 := by
    intro q hq
    let q' : SphereS2 := ⟨WithLp.toLp 2 ![q.1 0, q.1 2, q.1 1], by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖(WithLp.toLp 2 ![q.1 0, q.1 2, q.1 1] : Euc 3)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs]
        have := sphereS2_coord_sq_sum q; linarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ![q.1 0, q.1 2, q.1 1] : Euc 3)]⟩
    have hm := hmargin0 ε q' (by simpa [q'] using hq)
    have hEq0 : symCore ε q'.1 0 = symCore ε q.1 2 := by simp [symCore, q']
    simpa [q', hEq0] using hm
  let δ_z : ℝ := min δ_z0 (1 / 128)
  have hδz_pos : 0 < δ_z := lt_min hδz0_pos (by norm_num)
  have hδz_le : δ_z ≤ 1 / 128 := min_le_right _ _
  obtain ⟨K_rib, Φ_euc, hKrib_cpt, hKrib_b2, hKrib_p, hΦeuc_cd, hΦeuc_scd, hΦeuc_out, hΦeuc_cap, hΦeuc_wall⟩ :=
    swarmW13_exists_ribPushoffA_euc4 hε0 hε1 hr₁_lo hr₁_hi hδ₀_pos hδ₀_le hδ₀_r₁
      (by simp : |(0 : ℝ)| ≤ 1 / 128) hδz_pos hδz_le
      (fun q hq => hmarginA q (by simpa using hq.trans (min_le_left _ _)))
  have hKrib_sub_box : K_rib ⊆ symRibBoxA := fun z hz => by
    have hb2 := mem_ball_zero_iff.mp (hKrib_b2 hz)
    have hp := hKrib_p z hz
    refine ⟨hb2.le, by linarith [hp.1], by linarith [hp.2.1], ?_⟩
    have h1 : |z 1| ≤ δ_z := by simpa using hp.2.2.1
    linarith
  have hKrib_sub_b4 : K_rib ⊆ Metric.ball (0 : Euc4) 4 :=
    hKrib_b2.trans (Metric.ball_subset_ball (by norm_num))
  let oc := OpenChart4D_A4.ofSmoothChart4D C hR
  obtain ⟨Φ_rib, hΦrib_on, hΦrib_out⟩ := swarmW09B_lift_euc4_diffeo_to_manifold
    Metric.isOpen_ball hKrib_cpt hKrib_sub_b4 oc.smooth_on oc.regular oc.injective
    Φ_euc hΦeuc_cd hΦeuc_scd hΦeuc_out
  let Supp_rib : Set M := C.scaledEmbed '' K_rib
  have hSupprib_cpt : IsCompact Supp_rib :=
    hKrib_cpt.image_of_continuousOn (oc.smooth_on.continuousOn.mono hKrib_sub_b4)
  have hSupprib_sub_box : Supp_rib ⊆ C.scaledEmbed '' symRibBoxA := Set.image_mono hKrib_sub_box
  let Φ_h : SmoothDiffeo4D M := D.Φ01.trans Φ_rib
  let Supp_h : Set M := D.Supp01 ∪ Supp_rib
  have hε_div_lt : ε / η_M < D.ρ_cap := by
    rw [div_lt_iff₀ hηM]
    have h1 : 4 * ε ≤ η_M * D.ρ_cap := hε_cap.trans (min_le_left _ _)
    linarith
  have hε_div_le_tube : ε / η_M ≤ D.ρ_tube := le_trans hε_div_lt.le (by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos])
  refine ⟨Φ_h, Supp_h, D.Supp01_cpt.union hSupprib_cpt,
    Set.union_subset_union_right _ hSupprib_sub_box,
    fun y hy => ⟨by
      change Φ_rib (D.Φ01 y) = y
      rw [(D.Φ01_out y (fun h => hy (Or.inl h))).1, (hΦrib_out y (fun h => hy (Or.inr h))).1],
      by
      change D.Φ01.toHomeomorph.symm (Φ_rib.toHomeomorph.symm y) = y
      rw [(hΦrib_out y (fun h => hy (Or.inr h))).2, (D.Φ01_out y (fun h => hy (Or.inl h))).2]⟩,
    fun u v hlo hhi hv hmem => hmem.elim (D.ann_outside u v hlo hhi hv)
      (fun h => hAnn_disj_ribA u v hlo hhi hv (hSupprib_sub_box h)),
    fun x hx hHit => ?_⟩
  obtain ⟨q, hEq_q⟩ := hHit
  change S.sphere.core q = Φ_rib (D.Φ01 (W.core x)) at hEq_q
  have hEq : Φ_rib (D.Φ01 (W.core x)) = S.sphere.core q := hEq_q.symm
  set y : M := D.Φ01 (W.core x)
  have htri := D.core_trichotomy x hx
  have hy_in_core : (∃ v : ClosedD2, ‖(v : Euc 2)‖ ≤ D.ρ_cap ∧
      y = M_A.framing (⟨WithLp.toLp 2 ![-(3 / 4 : ℝ), 0],
        mem_closedBall_zero_iff.mpr (by rw [swarmW13_neg34_norm]; norm_num)⟩, v) ∧
      (WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2) ∈ D.K_u_core) ∨
      (∃ (u₀ : ℝ) (v : ClosedD2) (hu0l : -(3 / 4 : ℝ) ≤ u₀) (hu0h : u₀ ≤ -(9 / 16 : ℝ)),
        D.ρ_cap ≤ ‖(v : Euc 2)‖ ∧ ‖(v : Euc 2)‖ ≤ 2 * D.ρ_cap ∧
        y = M_A.framing (⟨WithLp.toLp 2 ![u₀, 0],
          mem_closedBall_zero_iff.mpr (by
            have hsq : ‖(WithLp.toLp 2 ![u₀, 0] : Euc 2)‖ ^ 2 ≤ 1 := by rw [norm_sq_toLp2]; nlinarith [hu0l, hu0h]
            nlinarith [norm_nonneg (WithLp.toLp 2 ![u₀, 0] : Euc 2)])⟩, v) ∧
        (WithLp.toLp 2 ![u₀, 0] : Euc 2) ∈ D.K_u_core) ∨
      (∃ (u : ClosedD2) (v : ClosedD2), u.1 ∈ D.K_u_core ∧ ‖(u : Euc 2)‖ < 19 / 32 ∧
        D.ρ_cap ≤ ‖(v : Euc 2)‖ ∧ ‖(v : Euc 2)‖ ≤ D.ρ_tube ∧
        y = M_A.framing (u, v)) →
      y ∈ M_A.framing '' {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube} := by
    rintro (⟨v, hv, hy, huc⟩ | ⟨u₀, v, h1, h2, h3, h4, hy, huc⟩ | ⟨u, v, huc, _, _, hv, hy⟩)
    · exact ⟨(_, v), ⟨huc, by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos]⟩, hy.symm⟩
    · exact ⟨(_, v), ⟨huc, by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos]⟩, hy.symm⟩
    · exact ⟨(u, v), ⟨huc, hv⟩, hy.symm⟩
  have hno_MA_cap : ∀ (u_q v_q : ClosedD2), ‖(v_q : Euc 2)‖ = ε / η_M → y = M_A.framing (u_q, v_q) →
      (‖(u_q : Euc 2)‖ ≤ 1 / 2 ∨
        (∃ (u : ClosedD2) (v : ClosedD2), u.1 ∈ D.K_u_core ∧ D.ρ_cap ≤ ‖(v : Euc 2)‖ ∧
          ‖(v : Euc 2)‖ ≤ D.ρ_tube ∧ y = M_A.framing (u, v)) ∨
        (y = W.core x ∧ ∀ (u v : ClosedD2), ‖(v : Euc 2)‖ ≤ D.ρ_cap → W.core x ≠ M_A.framing (u, v))) →
      False := by
    intro u_q v_q hvq hyEq hcase
    rcases hcase with huq_half | ⟨u, v, huc, hvlo, hvhi, hyuv⟩ | ⟨hyW, hnoW⟩
    · rcases htri with ⟨v, hv, hy, huc⟩ | ⟨u₀, v, hu0l, hu0h, hvlo, hvhi, hy, huc⟩ |
          ⟨u, v, huc, _, hvlo, hvhi, hy⟩ | ⟨hyW, _, hnoW⟩
      · by_cases huq_big : u_q.1 ∈ D.K_u_big
        · have hpEq := D.M_inj (_, v) (u_q, v_q) (D.K_u_open_sub_big (D.K_u_core_sub_open huc)) huq_big
            (by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos]) (by linarith) (hy.symm.trans hyEq)
          have h1 : (WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2) = u_q.1 := congrArg (fun p : StandardHandle => p.1.1) hpEq
          have hnorm : ‖(WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2)‖ = 3 / 4 :=
            swarmW13_neg34_norm
          rw [h1] at hnorm; linarith
        · exact Set.disjoint_left.mp hMA_core_disj_out
            ⟨(_, v), ⟨huc, by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos]⟩, hy.symm⟩
            ⟨(u_q, v_q), ⟨huq_big, hvq.le⟩, hyEq.symm⟩
      · by_cases huq_big : u_q.1 ∈ D.K_u_big
        · have hpEq := D.M_inj (_, v) (u_q, v_q) (D.K_u_open_sub_big (D.K_u_core_sub_open huc)) huq_big
            (by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos]) (by linarith) (hy.symm.trans hyEq)
          have h1 : (WithLp.toLp 2 ![u₀, 0] : Euc 2) = u_q.1 := congrArg (fun p : StandardHandle => p.1.1) hpEq
          have hsq : ‖(WithLp.toLp 2 ![u₀, 0] : Euc 2)‖ ^ 2 = u₀ ^ 2 := by rw [norm_sq_toLp2]; ring
          rw [h1] at hsq; nlinarith [norm_nonneg (u_q : Euc 2)]
        · exact Set.disjoint_left.mp hMA_core_disj_out
            ⟨(_, v), ⟨huc, by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos]⟩, hy.symm⟩
            ⟨(u_q, v_q), ⟨huq_big, hvq.le⟩, hyEq.symm⟩
      · by_cases huq_big : u_q.1 ∈ D.K_u_big
        · have hpEq := D.M_inj (u, v) (u_q, v_q) (D.K_u_open_sub_big (D.K_u_core_sub_open huc)) huq_big
            hvhi (by linarith) (hy.symm.trans hyEq)
          have h2 : v.1 = v_q.1 := congrArg (fun p : StandardHandle => p.2.1) hpEq
          rw [h2, hvq] at hvlo; linarith
        · exact Set.disjoint_left.mp hMA_core_disj_out ⟨(u, v), ⟨huc, hvhi⟩, hy.symm⟩
            ⟨(u_q, v_q), ⟨huq_big, hvq.le⟩, hyEq.symm⟩
      · exact hnoW u_q v_q (by rw [hvq]; exact hε_div_lt.le) (hyW.symm.trans hyEq)
    · by_cases huq_big : u_q.1 ∈ D.K_u_big
      · have hpEq := D.M_inj (u, v) (u_q, v_q) (D.K_u_open_sub_big (D.K_u_core_sub_open huc)) huq_big
          hvhi (by linarith) (hyuv.symm.trans hyEq)
        have h2 : v.1 = v_q.1 := congrArg (fun p : StandardHandle => p.2.1) hpEq
        rw [h2, hvq] at hvlo; linarith
      · exact Set.disjoint_left.mp hMA_core_disj_out ⟨(u, v), ⟨huc, hvhi⟩, hyuv.symm⟩
          ⟨(u_q, v_q), ⟨huq_big, hvq.le⟩, hyEq.symm⟩
    · exact hnoW u_q v_q (by rw [hvq]; exact hε_div_lt.le) (hyW.symm.trans hyEq)
  by_cases hA_int : symRadSqA q.1 < 1 / 256
  · obtain ⟨u_q, v_q, hu_sq, hv_norm, hSq⟩ := swarmW13_symSphere_core_capA hε0 hηM S (hA_int.le.trans (by norm_num))
    have hu_le_half : ‖(u_q : Euc 2)‖ ≤ 1 / 2 := by nlinarith [norm_nonneg (u_q : Euc 2)]
    have hnot_rib : S.sphere.core q ∉ Supp_rib := fun h =>
      Set.disjoint_left.mp hMA_capInt_disj_ribA ⟨(u_q, v_q), ⟨hu_le_half, hv_norm.le⟩, hSq.symm⟩ (hSupprib_sub_box h)
    have hy_eq : y = M_A.framing (u_q, v_q) := by
      have h1 := congrArg Φ_rib.toHomeomorph.symm hEq
      rw [Φ_rib.toHomeomorph.symm_apply_apply, (hΦrib_out _ hnot_rib).2, hSq] at h1
      exact h1
    exact hno_MA_cap u_q v_q hv_norm hy_eq (Or.inl hu_le_half)
  · push Not at hA_int
    by_cases hB_cap : symRadSqB q.1 ≤ 1 / 64
    · obtain ⟨u_q, v_q, _, hv_norm, hSq⟩ := swarmW13_symSphere_core_capB hε0 hηM S hB_cap
      have hnot_rib : S.sphere.core q ∉ Supp_rib := fun h =>
        Set.disjoint_left.mp hMB_cap_disj_ribA ⟨(u_q, v_q), hv_norm.le, hSq.symm⟩ (hSupprib_sub_box h)
      have hy_eq : y = M_B.framing (u_q, v_q) := by
        have h1 := congrArg Φ_rib.toHomeomorph.symm hEq
        rw [Φ_rib.toHomeomorph.symm_apply_apply, (hΦrib_out _ hnot_rib).2, hSq] at h1
        exact h1
      rcases htri with h1 | h2 | h3 | ⟨hyW, _, _⟩
      · exact Set.disjoint_left.mp hMA_core_disj_MBcap (hy_in_core (Or.inl h1)) ⟨(u_q, v_q), hv_norm.le, hy_eq.symm⟩
      · exact Set.disjoint_left.mp hMA_core_disj_MBcap (hy_in_core (Or.inr (Or.inl h2))) ⟨(u_q, v_q), hv_norm.le, hy_eq.symm⟩
      · exact Set.disjoint_left.mp hMA_core_disj_MBcap (hy_in_core (Or.inr (Or.inr h3))) ⟨(u_q, v_q), hv_norm.le, hy_eq.symm⟩
      · exact Set.disjoint_left.mp hW_disj_MBcap ⟨x, hx.le, rfl⟩ ⟨(u_q, v_q), hv_norm.le, (hyW.symm.trans hy_eq).symm⟩
    · push Not at hB_cap
      have hSq : S.sphere.core q = C.scaledEmbed (symCore ε q.1) :=
        swarmW13_symSphere_core_model_of_ge hε0 hηM hMA_col hMB_col S (by linarith) hA_int
      have hsc_b4 : symCore ε q.1 ∈ Metric.ball (0 : Euc4) 4 :=
        Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (symCore_mem_ball3 hε0.le hε1 q)
      rcases htri with ⟨v, hv, hy, _⟩ | ⟨u₀, v, hu0l, hu0h, hvlo, hvhi, hy, _⟩ |
          ⟨u, v, huc, hult19, hvlo, hvhi, hy⟩ | ⟨hyW, _, hnoW⟩
      · let u_cap : ClosedD2 := ⟨WithLp.toLp 2 ![-(3 / 4 : ℝ), 0],
          mem_closedBall_zero_iff.mpr (by rw [swarmW13_neg34_norm]; norm_num)⟩
        have hu_ge : 1 / 2 ≤ ‖(u_cap : Euc 2)‖ := by
          change 1 / 2 ≤ ‖(WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2)‖
          rw [swarmW13_neg34_norm]; norm_num
        let z : Euc4 := symFlatMeridianA η_M (u_cap, v)
        have hz_b4 : z ∈ Metric.ball (0 : Euc4) 4 := by
          rw [mem_ball_zero_iff]
          have hv0 : |v.1 0| ≤ 1 := (PiLp.norm_apply_le v.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 v)
          have hv1 : |v.1 1| ≤ 1 := (PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (norm_le_one_of_closedD2 v)
          have h2 : (-1 + η_M * v.1 0) ^ 2 ≤ 4 := by
            have ha : |-1 + η_M * v.1 0| ≤ 2 := by
              calc |-1 + η_M * v.1 0| ≤ |-1| + |η_M * v.1 0| := abs_add_le _ _
                _ = 1 + η_M * |v.1 0| := by rw [abs_neg, abs_one, abs_mul, abs_of_pos hηM]
                _ ≤ 2 := by nlinarith
            exact (sq_le_sq_of_abs_le ha).trans (by norm_num)
          have h3 : (η_M * v.1 1) ^ 2 ≤ 1 := by
            have ha : |η_M * v.1 1| ≤ 1 := by rw [abs_mul, abs_of_pos hηM]; nlinarith
            simpa using sq_le_sq_of_abs_le ha
          have hnsq : ‖z‖ ^ 2 < 16 := by
            simp only [z, symFlatMeridianA, u_cap, norm_sq_toLp4,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            nlinarith
          nlinarith [norm_nonneg z]
        have hΦz_b4 : Φ_euc z ∈ Metric.ball (0 : Euc4) 4 := by
          by_cases hK : Φ_euc z ∈ K_rib
          · exact hKrib_sub_b4 hK
          · have := (hΦeuc_out (Φ_euc z) hK).2; rw [Φ_euc.symm_apply_apply] at this; rwa [← this]
        have hΦz_eq : Φ_euc z = symCore ε q.1 := by
          apply oc.injective hΦz_b4 hsc_b4
          rw [← (hΦrib_on z hz_b4).1]
          change Φ_rib (C.scaledEmbed z) = C.scaledEmbed (symCore ε q.1)
          rw [← hMA_col (u_cap, v) hu_ge, ← hy, hEq, hSq]
        have hz0 : z 0 = -3 / 32 := by simp [z, symFlatMeridianA, u_cap]; norm_num
        have hz1 : |z 1 - 0| ≤ δ_z / 2 := by simp [z, symFlatMeridianA, u_cap]; positivity
        by_cases hz2 : |z 2 + 1| ≤ 3 * δ₀
        · exact hΦeuc_cap z hz2 hz0 hz1 q hΦz_eq
        · push Not at hz2
          have hz_notK : z ∉ K_rib := fun hK => by
            have h3 := (hKrib_p z hK).2.2.2
            rw [hz0, symZ0Curve_eq_neg_one (by norm_num)] at h3
            have : z 2 - (-1) = z 2 + 1 := by ring
            rw [this] at h3; linarith
          have hEqz : z = symCore ε q.1 := by rw [← (hΦeuc_out z hz_notK).1, hΦz_eq]
          have hqz_le : |q.1 2| ≤ 3 / 4 := by
            by_contra hgt; push Not at hgt
            by_cases h13 : |q.1 2| ≤ 13 / 16
            · have h1 : symCore ε q.1 1 = q.1 2 := by simp [symCore, symB2_eq_zero h13]
              have hz1' : z 1 = 0 := by simp [z, symFlatMeridianA, u_cap]
              have := congrArg (fun w : Euc4 => w 1) hEqz; rw [hz1', h1] at this
              rw [← this, abs_zero] at hgt; linarith
            · push Not at h13
              have h0 : symCore ε q.1 0 = -1 := by simp [symCore, symB1_eq_one h13.le]
              have := congrArg (fun w : Euc4 => w 0) hEqz; rw [hz0, h0] at this; linarith
          have hq0_eq : q.1 0 = -3 / 32 := by
            have h0 : symCore ε q.1 0 = q.1 0 := by simp [symCore, symB1_eq_zero hqz_le]
            have := congrArg (fun w : Euc4 => w 0) hEqz; rw [hz0, h0] at this; exact this.symm
          have hq2_eq : q.1 2 = 0 := by
            have h1 : symCore ε q.1 1 = q.1 2 := by
              simp [symCore, symB2_eq_zero (show |q.1 2| ≤ 13 / 16 by linarith)]
            have hz1' : z 1 = 0 := by simp [z, symFlatMeridianA, u_cap]
            have := congrArg (fun w : Euc4 => w 1) hEqz; rw [hz1', h1] at this; exact this.symm
          have hm := hmarginA q (by rw [hq2_eq, abs_zero]; exact hδz0_pos.le)
          rw [hq0_eq, symZ0Curve_eq_neg_one (by norm_num)] at hm
          have hz2_eq : symCore ε q.1 2 = z 2 := (congrArg (fun w : Euc4 => w 2) hEqz).symm
          rw [hz2_eq] at hm
          have : z 2 - (-1) = z 2 + 1 := by ring
          rw [this] at hm; linarith
      · let u_w : ClosedD2 := ⟨WithLp.toLp 2 ![u₀, 0],
          mem_closedBall_zero_iff.mpr (by
            have hsq : ‖(WithLp.toLp 2 ![u₀, 0] : Euc 2)‖ ^ 2 ≤ 1 := by rw [norm_sq_toLp2]; nlinarith
            nlinarith [norm_nonneg (WithLp.toLp 2 ![u₀, 0] : Euc 2)])⟩
        have hu_ge : 1 / 2 ≤ ‖(u_w : Euc 2)‖ := by
          have hsq : ‖(u_w : Euc 2)‖ ^ 2 = u₀ ^ 2 := by change ‖(WithLp.toLp 2 ![u₀, 0] : Euc 2)‖ ^ 2 = _; rw [norm_sq_toLp2]; ring
          nlinarith [norm_nonneg (u_w : Euc 2)]
        let z : Euc4 := symFlatMeridianA η_M (u_w, v)
        have hz_b4 : z ∈ Metric.ball (0 : Euc4) 4 := by
          rw [mem_ball_zero_iff]
          have hv0 : |v.1 0| ≤ 1 := (PiLp.norm_apply_le v.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 v)
          have hv1 : |v.1 1| ≤ 1 := (PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (norm_le_one_of_closedD2 v)
          have h2 : (-1 + η_M * v.1 0) ^ 2 ≤ 4 := by
            have ha : |-1 + η_M * v.1 0| ≤ 2 := by
              calc |-1 + η_M * v.1 0| ≤ |-1| + |η_M * v.1 0| := abs_add_le _ _
                _ = 1 + η_M * |v.1 0| := by rw [abs_neg, abs_one, abs_mul, abs_of_pos hηM]
                _ ≤ 2 := by nlinarith
            exact (sq_le_sq_of_abs_le ha).trans (by norm_num)
          have h3 : (η_M * v.1 1) ^ 2 ≤ 1 := by
            have ha : |η_M * v.1 1| ≤ 1 := by rw [abs_mul, abs_of_pos hηM]; nlinarith
            simpa using sq_le_sq_of_abs_le ha
          have hnsq : ‖z‖ ^ 2 < 16 := by
            simp only [z, symFlatMeridianA, u_w, norm_sq_toLp4,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            nlinarith
          nlinarith [norm_nonneg z]
        have hΦz_b4 : Φ_euc z ∈ Metric.ball (0 : Euc4) 4 := by
          by_cases hK : Φ_euc z ∈ K_rib
          · exact hKrib_sub_b4 hK
          · have := (hΦeuc_out (Φ_euc z) hK).2; rw [Φ_euc.symm_apply_apply] at this; rwa [← this]
        have hΦz_eq : Φ_euc z = symCore ε q.1 := by
          apply oc.injective hΦz_b4 hsc_b4
          rw [← (hΦrib_on z hz_b4).1]
          change Φ_rib (C.scaledEmbed z) = C.scaledEmbed (symCore ε q.1)
          rw [← hMA_col (u_w, v) hu_ge, ← hy, hEq, hSq]
        have hwall : r₁ ^ 2 ≤ (z 2 + 1) ^ 2 + z 3 ^ 2 := by
          have hv_sq : ‖(v : Euc 2)‖ ^ 2 = v.1 0 ^ 2 + v.1 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          have hsum : (z 2 + 1) ^ 2 + z 3 ^ 2 = (η_M * ‖(v : Euc 2)‖) ^ 2 := by
            have h2 : z 2 + 1 = η_M * v.1 0 := by simp [z, symFlatMeridianA]
            have h3 : z 3 = η_M * v.1 1 := by simp [z, symFlatMeridianA]
            rw [h2, h3, mul_pow, mul_pow, mul_pow, hv_sq]; ring
          rw [hsum]
          have hle : r₁ ≤ η_M * ‖(v : Euc 2)‖ :=
            (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hvlo hηM.le)
          nlinarith
        by_cases hu_cut : u₀ ≤ -(5 / 8 : ℝ)
        · exact hΦeuc_wall z (by simp [z, symFlatMeridianA, u_w]; linarith)
            (by simp [z, symFlatMeridianA, u_w]; linarith)
            (by simp [z, symFlatMeridianA, u_w]; positivity) hwall q hΦz_eq
        · push Not at hu_cut
          have hz_notK : z ∉ K_rib := fun hK => by
            have h0 := (hKrib_p z hK).2.1
            have hz0 : z 0 = (1 / 8 : ℝ) * u₀ := by simp [z, symFlatMeridianA, u_w]
            linarith
          have hEqz : z = symCore ε q.1 := by rw [← (hΦeuc_out z hz_notK).1, hΦz_eq]
          have hfc := symCore_A_collar_forced_eps hε0 hEqz
            (by simp [z, symFlatMeridianA, u_w]; linarith)
            (by simp [z, symFlatMeridianA, u_w]; linarith)
            (by simp [z, symFlatMeridianA, u_w])
          have hsq_eps : (z 2 + 1) ^ 2 + z 3 ^ 2 = ε ^ 2 := by
            rw [hfc.1, ← sq_abs (z 3), hfc.2]; ring
          nlinarith [hr₁_lo, hε0]
      · by_cases hu_half : ‖(u : Euc 2)‖ ≤ 1 / 2
        · have hy_not_rib : y ∉ Supp_rib := fun h =>
            Set.disjoint_left.mp hMA_int_disj_ribA ⟨(u, v), ⟨huc, hu_half, hvhi⟩, hy.symm⟩ (hSupprib_sub_box h)
          have hy_eq : y = S.sphere.core q := by rw [← hEq, (hΦrib_out y hy_not_rib).1]
          by_cases hAq : symRadSqA q.1 ≤ 1 / 64
          · obtain ⟨u_q, v_q, _, hv_norm, hSqA⟩ := swarmW13_symSphere_core_capA hε0 hηM S hAq
            exact hno_MA_cap u_q v_q hv_norm (hy_eq.trans hSqA) (Or.inr (Or.inl ⟨u, v, huc, hvlo, hvhi, hy⟩))
          · push Not at hAq
            exact Set.disjoint_left.mp hMA_int_disj_neck ⟨(u, v), ⟨huc, hu_half, hvhi⟩, hy.symm⟩
              ⟨symCore ε q.1, ⟨q, ⟨hB_cap.le, hAq.le⟩, rfl⟩, (hy_eq.trans hSq).symm⟩
        · push Not at hu_half
          let z : Euc4 := symFlatMeridianA η_M (u, v)
          have hy_z : y = C.scaledEmbed z := by
            change D.Φ01 (W.core x) = _; rw [hy, hMA_col (u, v) hu_half.le]
          have hz_b4 : z ∈ Metric.ball (0 : Euc4) 4 := by
            rw [mem_ball_zero_iff]
            have hv0 : |v.1 0| ≤ 1 := (PiLp.norm_apply_le v.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 v)
            have hv1 : |v.1 1| ≤ 1 := (PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (norm_le_one_of_closedD2 v)
            have hu0 : |u.1 0| ≤ 1 := (PiLp.norm_apply_le u.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 u)
            have hu1 : |u.1 1| ≤ 1 := (PiLp.norm_apply_le u.1 (1 : Fin 2)).trans (norm_le_one_of_closedD2 u)
            have h2 : (-1 + η_M * v.1 0) ^ 2 ≤ 4 := by
              have ha : |-1 + η_M * v.1 0| ≤ 2 := by
                calc |-1 + η_M * v.1 0| ≤ |-1| + |η_M * v.1 0| := abs_add_le _ _
                  _ = 1 + η_M * |v.1 0| := by rw [abs_neg, abs_one, abs_mul, abs_of_pos hηM]
                  _ ≤ 2 := by nlinarith
              exact (sq_le_sq_of_abs_le ha).trans (by norm_num)
            have h3 : (η_M * v.1 1) ^ 2 ≤ 1 := by
              have ha : |η_M * v.1 1| ≤ 1 := by rw [abs_mul, abs_of_pos hηM]; nlinarith
              simpa using sq_le_sq_of_abs_le ha
            have h0 : ((1 / 8 : ℝ) * u.1 0) ^ 2 ≤ 1 := by
              have ha : |(1 / 8 : ℝ) * u.1 0| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
              simpa using sq_le_sq_of_abs_le ha
            have h1 : ((1 / 8 : ℝ) * u.1 1) ^ 2 ≤ 1 := by
              have ha : |(1 / 8 : ℝ) * u.1 1| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
              simpa using sq_le_sq_of_abs_le ha
            have hnsq : ‖z‖ ^ 2 < 16 := by dsimp only [z, symFlatMeridianA]; rw [norm_sq_toLp4]; linarith
            nlinarith [norm_nonneg z]
          have hu0_lt : |u.1 0| < 19 / 32 := lt_of_le_of_lt (PiLp.norm_apply_le u.1 (0 : Fin 2)) hult19
          have hu1_lt : |u.1 1| < 19 / 32 := lt_of_le_of_lt (PiLp.norm_apply_le u.1 (1 : Fin 2)) hult19
          have hz_notK : z ∉ K_rib := fun hK => by
            have h0 := (hKrib_p z hK).2.1
            have hz0 : z 0 = (1 / 8 : ℝ) * u.1 0 := by simp [z, symFlatMeridianA]
            have hab := abs_lt.mp hu0_lt
            linarith
          have hEqz : z = symCore ε q.1 := by
            apply oc.injective hz_b4 hsc_b4
            rw [← (hΦeuc_out z hz_notK).1, ← (hΦrib_on z hz_b4).1]
            change Φ_rib (C.scaledEmbed z) = C.scaledEmbed (symCore ε q.1)
            rw [← hy_z, hEq, hSq]
          have hfc := symCore_A_collar_forced_eps hε0 hEqz
            (by simp [z, symFlatMeridianA]; linarith [(abs_lt.mp hu0_lt).1])
            (by simp [z, symFlatMeridianA]; linarith [(abs_lt.mp hu0_lt).2])
            (by simp [z, symFlatMeridianA, abs_mul]; linarith)
          have hv_sq : ‖(v : Euc 2)‖ ^ 2 = v.1 0 ^ 2 + v.1 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          have hsum : (η_M * ‖(v : Euc 2)‖) ^ 2 = ε ^ 2 := by
            have h2 : z 2 + 1 = η_M * v.1 0 := by simp [z, symFlatMeridianA]
            have h3 : z 3 = η_M * v.1 1 := by simp [z, symFlatMeridianA]
            have he : (z 2 + 1) ^ 2 + z 3 ^ 2 = ε ^ 2 := by rw [hfc.1, ← sq_abs (z 3), hfc.2]; ring
            rw [h2, h3] at he; rw [mul_pow, hv_sq]; linarith
          have hle : r₁ ≤ η_M * ‖(v : Euc 2)‖ :=
            (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hvlo hηM.le)
          nlinarith [hr₁_lo, hε0]
      · have hy_not_rib : y ∉ Supp_rib := fun h =>
          Set.disjoint_left.mp hW_disj_ribA ⟨x, hx.le, hyW.symm⟩ (hSupprib_sub_box h)
        have hy_eq : y = S.sphere.core q := by rw [← hEq, (hΦrib_out y hy_not_rib).1]
        by_cases hAq : symRadSqA q.1 ≤ 1 / 64
        · obtain ⟨u_q, v_q, _, hv_norm, hSqA⟩ := swarmW13_symSphere_core_capA hε0 hηM S hAq
          exact hno_MA_cap u_q v_q hv_norm (hy_eq.trans hSqA) (Or.inr (Or.inr ⟨hyW, hnoW⟩))
        · push Not at hAq
          exact Set.disjoint_left.mp hW_disj_neck ⟨x, hx.le, hyW.symm⟩
            ⟨symCore ε q.1, ⟨q, ⟨hB_cap.le, hAq.le⟩, rfl⟩, (hy_eq.trans hSq).symm⟩

/-- **Master Multi-Hit Domain-Localized Push-Off (`swarmW13_pushDisc_off_symSpheres`)**:
Given a regular `W : CInfFramedDisc b`, finitely many pairwise-disjoint open balls
`Metric.ball (c j) (rad j) ⊂ OpenD2` with per-hit thinning scales `s j ∈ (0, 1]` and per-hit
ambient diffeomorphisms `Φ j` supported in closed sets `Supp j` (disjoint from `K`), thins `W` on
each ball and glues `{Φ j}` independently on the domain `ClosedD2` to produce a globally `C^∞`,
regular `W' : CInfFramedDisc b` avoiding `Target` everywhere on `ClosedD2` (or off any protected
set `Protect` outside all balls) while keeping `W'.framing p = W.framing p` outside all balls! -/
theorem swarmW13_pushDisc_off_symSpheres
    {K : Set M} {b : FramedDiskBoundary M K}
    (W : CInfFramedDisc b)
    (hW_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (W.extMap (handleToEuc4 p)) ∘ W.extMap) (handleToEuc4 p)))
    {N : ℕ} (c : Fin N → Euc 2) (rad s : Fin N → ℝ)
    (hrad_pos : ∀ j, 0 < rad j)
    (h2rad_sub : ∀ j, Metric.ball (c j) (2 * rad j) ⊆ OpenD2)
    (hpw2 : Pairwise fun i j : Fin N =>
      Disjoint (Metric.ball (c i) (2 * rad i)) (Metric.ball (c j) (2 * rad j)))
    (hs_pos : ∀ j, 0 < s j) (hs_le : ∀ j, s j ≤ 1)
    (Supp : Fin N → Set M) (Φ : Fin N → SmoothDiffeo4D M)
    (hSupp_cl : ∀ j, IsClosed (Supp j))
    (hSupp_K : ∀ j, Disjoint (Supp j) K)
    (hΦ_out : ∀ j (y : M), y ∉ Supp j → Φ j y = y ∧ (Φ j).toHomeomorph.symm y = y)
    (hAnn_out : ∀ j (u v : Euc 2), rad j / 2 < ‖u - c j‖ → ‖u - c j‖ < rad j → ‖v‖ < 3 / 2 →
      W.extMap (euc2ProdToEuc4 (u, s j • v)) ∉ Supp j)
    {Target : Set M} {Protect : Set ClosedD2}
    (hOut_clear : ∀ x : ClosedD2, x ∉ Protect → (∀ j, rad j ≤ ‖(x : Euc 2) - c j‖) → W.core x ∉ Target)
    (hIn_clear : ∀ j (x : ClosedD2), ‖(x : Euc 2) - c j‖ < rad j → Φ j (W.core x) ∉ Target) :
    ∃ W' : CInfFramedDisc b,
      (∀ p : StandardHandle, (∀ j, 2 * rad j ≤ ‖(p.1 : Euc 2) - c j‖) → W'.framing p = W.framing p) ∧
      Set.range W'.framing ⊆ Set.range W.framing ∪ ⋃ j, Supp j ∧
      (∀ x : ClosedD2, x ∉ Protect → W'.core x ∉ Target) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (W'.extMap (handleToEuc4 p)) ∘ W'.extMap) (handleToEuc4 p))) := by
  obtain ⟨W_thin, lam, _, _, _, hlam_core, hWthin_ext, hWthin_core, hWthin_rng, hWthin_out, hWthin_bij⟩ :=
    swarmW13_thin_disc_in_balls W hW_bij c (fun j => 2 * rad j) s
      (fun j => by linarith [hrad_pos j]) h2rad_sub hpw2 hs_pos hs_le
  have hrad_sub : ∀ j, Metric.ball (c j) (rad j) ⊆ OpenD2 := fun j =>
    (Metric.ball_subset_ball (by linarith [hrad_pos j])).trans (h2rad_sub j)
  have hpw : Pairwise fun i j : Fin N => Disjoint (Metric.ball (c i) (rad i)) (Metric.ball (c j) (rad j)) :=
    fun i j hij => (hpw2 hij).mono (Metric.ball_subset_ball (by linarith [hrad_pos i]))
      (Metric.ball_subset_ball (by linarith [hrad_pos j]))
  have hAnn_thin : ∀ j (u v : Euc 2), rad j / 2 < ‖u - c j‖ → ‖u - c j‖ < rad j → ‖v‖ < 3 / 2 →
      W_thin.extMap (euc2ProdToEuc4 (u, v)) ∉ Supp j := by
    intro j u v hlo hhi hv
    rw [hWthin_ext]
    have h1 : euc4FstCLM (euc2ProdToEuc4 (u, v)) = u := by ext i; fin_cases i <;> rfl
    have h2 : euc4SndCLM (euc2ProdToEuc4 (u, v)) = v := by ext i; fin_cases i <;> rfl
    rw [h1, h2, hlam_core j u (by linarith)]
    exact hAnn_out j u v hlo hhi hv
  obtain ⟨W', _, hW'_fr_out, hW'_core_in, hW'_core_out, hW'_rng, hW'_bij⟩ :=
    swarmW13_piecewise_diffeo_disc W_thin hWthin_bij c rad hrad_pos hrad_sub hpw
      Supp Φ hSupp_cl hSupp_K hΦ_out hAnn_thin
  refine ⟨W', fun p hp => ?_,
    hW'_rng.trans (Set.union_subset_union_left _ hWthin_rng),
    fun x hx => ?_, hW'_bij⟩
  · rw [hW'_fr_out p (fun j => by linarith [hp j, hrad_pos j]), hWthin_out p hp]
  · by_cases hex : ∃ j : Fin N, ‖(x : Euc 2) - c j‖ < rad j
    · obtain ⟨j, hj⟩ := hex
      rw [hW'_core_in j x hj, hWthin_core]
      exact hIn_clear j x hj
    · push Not at hex
      rw [hW'_core_out x hex, hWthin_core]
      exact hOut_clear x hx hex

end SingleHitFinish

end Poincare4DModern.Core
