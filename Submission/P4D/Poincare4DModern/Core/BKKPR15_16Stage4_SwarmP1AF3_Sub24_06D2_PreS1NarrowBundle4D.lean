import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06D1_NarrowDiscAndShrink4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` — Module 06D2: Pre-Stage-1 Narrow-Shell Box, Disc & Cap Bundle
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_06D2_PreS1NarrowBundle4D`)

Constructs `Sub24PreS1NarrowBundle` unconditionally **BEFORE** Stage-1 handoff `S1` exists,
supplying every per-corner Pass-0 box `boxSpec l`, explicit `C^∞` narrow slab-disc `D_nar l`,
two-slope radial-sector boundary boxes `S_out l j`, per-label closed obstacles `Z_for l`,
and thinning/puncture caps `(ρ_cap l, δ_cap l j)` ready to plug directly into
`Sub24Prot_02C2.sub24Prot_exists_monotone_stage1_handoff_V3` and `Sub24_06D3`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

/-! ## Section 1: Quarter-Chart, `v0Scale1`, NeckSlab & Continuity Helpers -/

section PreBundleHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Model Whitney-quarter point at `D_q` coordinates `u ∈ ball 0 2`. -/
private def sub24QPt (u : Euc 2) : Euc4 :=
  WithLp.toLp 2 ![1 + (1 / 20 : ℝ) * u 0, 0, 1 + (1 / 20 : ℝ) * u 1, 0]

private lemma sub24_qPt_props {u : Euc 2} (hu : u ∈ Metric.ball (0 : Euc 2) 2) :
    ‖euc4FstCLM (sub24QPt u)‖ = 1 + (1 / 20 : ℝ) * u 0 ∧
    ‖euc4SndCLM (sub24QPt u)‖ = 1 + (1 / 20 : ℝ) * u 1 ∧
    cliffRhoSq (sub24QPt u) = (1 / 400 : ℝ) * ‖u‖ ^ 2 ∧
    ‖euc4FstCLM (sub24QPt u)‖ - ‖euc4SndCLM (sub24QPt u)‖ = (u 0 - u 1) / 20 ∧
    cliffDirPair (sub24QPt u) = DiffTop.cliffordParam 1 (0, 0) ∧
    sub24QPt u ∈ Metric.ball (0 : Euc4) 4 := by
  have hu2 : ‖u‖ < 2 := mem_ball_zero_iff.mp hu
  have hu0 : |u 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans_lt hu2
  have hu1 : |u 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans_lt hu2
  have hp0 : 0 < 1 + (1 / 20 : ℝ) * u 0 := by linarith [(abs_lt.mp hu0).1]
  have hp1 : 0 < 1 + (1 / 20 : ℝ) * u 1 := by linarith [(abs_lt.mp hu1).1]
  have hn1 : ‖euc4FstCLM (sub24QPt u)‖ = 1 + (1 / 20 : ℝ) * u 0 := by
    have hsq : ‖euc4FstCLM (sub24QPt u)‖ ^ 2 = (1 + (1 / 20 : ℝ) * u 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [sub24QPt, euc4FstCLM, euc4ToEuc2Prod]
    nlinarith [norm_nonneg (euc4FstCLM (sub24QPt u))]
  have hn2 : ‖euc4SndCLM (sub24QPt u)‖ = 1 + (1 / 20 : ℝ) * u 1 := by
    have hsq : ‖euc4SndCLM (sub24QPt u)‖ ^ 2 = (1 + (1 / 20 : ℝ) * u 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [sub24QPt, euc4SndCLM, euc4ToEuc2Prod]
    nlinarith [norm_nonneg (euc4SndCLM (sub24QPt u))]
  have hrho : cliffRhoSq (sub24QPt u) = (1 / 400 : ℝ) * ‖u‖ ^ 2 := by
    unfold cliffRhoSq
    rw [hn1, hn2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; ring
  have hdiff : ‖euc4FstCLM (sub24QPt u)‖ - ‖euc4SndCLM (sub24QPt u)‖ = (u 0 - u 1) / 20 := by
    rw [hn1, hn2]; ring
  have hdir : cliffDirPair (sub24QPt u) = DiffTop.cliffordParam 1 (0, 0) := by
    unfold cliffDirPair
    rw [hn1, hn2]
    ext i; fin_cases i <;>
      simp [sub24QPt, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, mkEuc2,
        DiffTop.cliffordParam]
    · exact inv_mul_cancel₀ (by linarith)
    · exact inv_mul_cancel₀ (by linarith)
  have hb4 : sub24QPt u ∈ Metric.ball (0 : Euc4) 4 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖sub24QPt u‖ ^ 2 < 16 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [sub24QPt]
      nlinarith only [(abs_lt.mp hu0).1, (abs_lt.mp hu0).2, (abs_lt.mp hu1).1, (abs_lt.mp hu1).2]
    nlinarith only [hsq, norm_nonneg (sub24QPt u)]
  exact ⟨hn1, hn2, hrho, hdiff, hdir, hb4⟩

private lemma sub24_quarter_model_mem_whitney_core
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hEx : Sub24ProtStage3Extra η P Qv hLift) (l : Qv.Q.S.κ)
    {z : Euc4} (hz_rho : cliffRhoSq z ≤ cliffR0 ^ 2)
    (hz_dir : cliffDirPair z = DiffTop.cliffordParam 1 (0, 0)) :
    ∃ x : ClosedD2, ‖(x : Euc 2)‖ < 7 / 16 ∧
      (Qv.Q.S.whitney l).core x = (Qv.Q.cornerChart l).chart.scaledEmbed z := by
  obtain ⟨D_q, hDq_sub, _, _, hDq_eq⟩ := hEx.body_quarter_chart l
  obtain ⟨h1, h2⟩ := sub24_cliffRhoSq_coord_bounds cliffR0_pos.le hz_rho
  have hc16 : cliffR0 < 1 / 16 := cliffR0_lt_16
  have hn1 : 0 < ‖euc4FstCLM z‖ := by linarith [(abs_le.mp h1).1]
  have hn2 : 0 < ‖euc4SndCLM z‖ := by linarith [(abs_le.mp h2).1]
  let w : Euc 2 := WithLp.toLp 2 ![20 * (‖euc4FstCLM z‖ - 1), 20 * (‖euc4SndCLM z‖ - 1)]
  have hw2 : w ∈ Metric.ball (0 : Euc 2) 2 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖w‖ ^ 2 = 400 * cliffRhoSq z := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      unfold cliffRhoSq; simp only [w, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
    rw [cliffR0_sq] at hz_rho
    have hlt : ‖w‖ ^ 2 < 4 := by linarith
    nlinarith [norm_nonneg w]
  have hz_eq : sub24QPt w = z := by
    have h0 := congrArg (fun u : Euc4 => u 0) hz_dir
    have h1' := congrArg (fun u : Euc4 => u 1) hz_dir
    have h2' := congrArg (fun u : Euc4 => u 2) hz_dir
    have h3 := congrArg (fun u : Euc4 => u 3) hz_dir
    simp only [cliffDirPair, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, mkEuc2,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, smul_eq_mul,
      DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1' h2' h3
    ext i; fin_cases i
    · change 1 + (1 / 20 : ℝ) * (20 * (‖euc4FstCLM z‖ - 1)) = z 0
      have := ((inv_mul_eq_one₀ hn1.ne').mp h0).symm; linarith
    · change (0 : ℝ) = z 1
      exact ((mul_eq_zero.mp h1').resolve_left (inv_ne_zero hn1.ne')).symm
    · change 1 + (1 / 20 : ℝ) * (20 * (‖euc4SndCLM z‖ - 1)) = z 2
      have := ((inv_mul_eq_one₀ hn2.ne').mp h2').symm; linarith
    · change (0 : ℝ) = z 3
      exact ((mul_eq_zero.mp h3).resolve_left (inv_ne_zero hn2.ne')).symm
  have hmem_open : D_q.φ w ∈ D_q.openImg := D_q.maps_to ▸ ⟨w, hw2, rfl⟩
  have hnorm_lt : ‖D_q.φ w‖ < 7 / 16 := mem_ball_zero_iff.mp (hDq_sub hmem_open)
  let x : ClosedD2 := ⟨D_q.φ w, mem_closedBall_zero_iff.mpr (by linarith)⟩
  refine ⟨x, hnorm_lt, ?_⟩
  have hcore := discCoreMap4D_eq_core (Qv.Q.S.whitney l) x
  rw [← hcore]
  exact (hDq_eq w hw2).trans (congrArg (Qv.Q.cornerChart l).chart.scaledEmbed hz_eq)

private lemma sub24_v0Scale1_cliff0_diff {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ‖euc4FstCLM (v0Scale1 δ (DiffTop.cliffordParam 1 (0, 0)))‖ -
      ‖euc4SndCLM (v0Scale1 δ (DiffTop.cliffordParam 1 (0, 0)))‖ = -δ := by
  have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [DiffTop.cliffordParam]; norm_num
  have hbump : v0BumpSq (‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2) = 1 :=
    v0BumpSq_eq_one (by linarith)
  have hn1 : ‖euc4FstCLM (v0Scale1 δ (DiffTop.cliffordParam 1 (0, 0)))‖ = 1 - δ := by
    have h1 : ‖euc4FstCLM (v0Scale1 δ (DiffTop.cliffordParam 1 (0, 0)))‖ ^ 2 = (1 - δ) ^ 2 := by
      unfold v0Scale1 v0Pert
      rw [hbump, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [euc4FstCLM, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, DiffTop.cliffordParam]; ring
    nlinarith only [h1, hδ1, norm_nonneg (euc4FstCLM (v0Scale1 δ (DiffTop.cliffordParam 1 (0, 0))))]
  have hn2 : ‖euc4SndCLM (v0Scale1 δ (DiffTop.cliffordParam 1 (0, 0)))‖ = 1 := by
    have h2 : ‖euc4SndCLM (v0Scale1 δ (DiffTop.cliffordParam 1 (0, 0)))‖ ^ 2 = 1 := by
      unfold v0Scale1 v0Pert
      rw [hbump, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [euc4SndCLM, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, DiffTop.cliffordParam]
    nlinarith only [h2, norm_nonneg (euc4SndCLM (v0Scale1 δ (DiffTop.cliffordParam 1 (0, 0))))]
  rw [hn1, hn2]; ring

private lemma sub24_exactNeckAndSlab_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (m : Qv.Q.S.κ) :
    IsClosed (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  unfold SwarmV5.swarmRound2ModelExactNeckAndSlab
  have hNeck_cpt : IsCompact ((fun u : SphereS2 => (Qv.Q.cornerChart m).chart.scaledEmbed
      (swarmBlendNeckShifted (1 / 16) (u.1, 0))) '' swarmContractionNeck) := by
    have hCN_cpt : IsCompact swarmContractionNeck :=
      (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        continuous_subtype_val).abs continuous_const).isCompact
    refine hCN_cpt.image_of_continuousOn ?_
    refine ((Qv.Q.cornerChart m).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le).comp
      ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp
        (continuous_subtype_val.prodMk continuous_const)).continuousOn fun u hu => ?_
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (v0ModelExactNeck_fst_snd hu).2.2.2.2.2)
  have hSlab_cpt : IsCompact ((Qv.Q.cornerChart m).chart.scaledEmbed ''
      (swarmModelMeridianB.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})) := by
    have hP_cpt : IsCompact {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} :=
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
        (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)) continuous_const)).isCompact
    refine (hP_cpt.image swarmModelMeridianB.framing.continuous).image_of_continuousOn
      (((Qv.Q.cornerChart m).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le).mono ?_)
    rintro _ ⟨p, _, rfl⟩
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩))
  exact hNeck_cpt.isClosed.union hSlab_cpt.isClosed

private lemma sub24_exactNeckAndSlab_disj_collar
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (m k : Qv.Q.S.κ) :
    Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
  rw [Set.disjoint_left]
  rintro y hyCol (hNeck | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
  · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear m k)
      (sub24_exactNeck_subset_carrier Qv hLift m hNeck) hyCol
  · let M_B := Qv.capSmooth m (extra05_capBIdx Qv m)
    have hcol : ∀ q : StandardHandle, (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖ →
        M_B.disc.framing q = (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing q) :=
      fun q hq => by dsimp only [M_B]; rw [Qv.capSmooth_eq]; exact Qv.capB_matches_model_collar m q hq
    have hdisj := SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv m M_B hcol
    exact Set.disjoint_left.mp hdisj ⟨p, hp.1, hcol p hp.1⟩ (Or.inl (Set.mem_iUnion.mpr ⟨k, hyCol⟩))

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold 𝓘(ℝ, Euc4) ∞ M] in
private lemma sub24_exists_rad_in_open_at_pt {g : Euc 2 × Euc 2 → M} (hg : Continuous g)
    {U : Set M} (hU : IsOpen U) {u₀ : Euc 2} (h0 : g (u₀, 0) ∈ U) :
    ∃ δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧
      ∀ u w : Euc 2, ‖u - u₀‖ ≤ δ → ‖w‖ ≤ ρ → g (u, w) ∈ U := by
  obtain ⟨r₀, hr0, hrsub⟩ := Metric.isOpen_iff.mp (hU.preimage hg) (u₀, 0) h0
  refine ⟨r₀ / 2, r₀ / 2, half_pos hr0, half_pos hr0, fun u w hu hw => hrsub ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm, sub_zero]
  exact ⟨by linarith, by linarith⟩

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold 𝓘(ℝ, Euc4) ∞ M] in
private lemma sub24_exists_rho_compact_avoid_closed {g : Euc 2 × Euc 2 → M} (hg : Continuous g)
    {A : Set (Euc 2)} (hA : IsCompact A) {K_cl : Set M} (hK : IsClosed K_cl)
    (h0 : ∀ u ∈ A, g (u, 0) ∉ K_cl) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ u ∈ A, ∀ w : Euc 2, ‖w‖ ≤ ρ → g (u, w) ∉ K_cl := by
  obtain ⟨ε, hε0, hεsub⟩ := (hA.prod (isCompact_singleton (x := (0 : Euc 2)))).exists_thickening_subset_open
    (hK.isOpen_compl.preimage hg) (by rintro ⟨u, w⟩ ⟨hu, rfl⟩; exact h0 u hu)
  refine ⟨ε / 2, half_pos hε0, fun u hu w hw => hεsub ?_⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨(u, 0), ⟨hu, rfl⟩, ?_⟩
  rw [Prod.dist_eq, dist_self, max_lt_iff, dist_eq_norm, sub_zero]
  exact ⟨hε0, by linarith⟩

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold 𝓘(ℝ, Euc4) ∞ M] in
private lemma sub24_exists_rad_compact_in_open {g : Euc 2 × Euc 2 → M} (hg : Continuous g)
    {A : Set (Euc 2)} (hA : IsCompact A) (hAne : A.Nonempty) {U : Set M} (hU : IsOpen U)
    (h0 : ∀ u ∈ A, g (u, 0) ∈ U) :
    ∃ r_u ρ_w : ℝ, 0 < r_u ∧ 0 < ρ_w ∧
      ∀ u w : Euc 2, Metric.infDist u A ≤ 2 * r_u → ‖w‖ ≤ ρ_w → g (u, w) ∈ U := by
  obtain ⟨ε, hε0, hεsub⟩ := (hA.prod (isCompact_singleton (x := (0 : Euc 2)))).exists_thickening_subset_open
    (hU.preimage hg) (by rintro ⟨u, w⟩ ⟨hu, rfl⟩; exact h0 u hu)
  refine ⟨ε / 4, ε / 2, by linarith, half_pos hε0, fun u w hu hw => hεsub ?_⟩
  obtain ⟨a, ha, hda⟩ := hA.exists_infDist_eq_dist hAne u
  rw [Metric.mem_thickening_iff]
  refine ⟨(a, 0), ⟨ha, rfl⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff]
  dsimp only
  rw [dist_eq_norm w 0, sub_zero]
  exact ⟨by linarith only [hu, hda, hε0], by linarith only [hw, hε0]⟩

end PreBundleHelpers

/-! ## Section 2: Per-Corner Pre-`S1` Narrow Data Construction -/

section CornerPreData

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Per-corner pre-`S1` data assembled independently at each corner `l : Qv.Q.S.κ`. -/
private structure Sub24CornerPreData
    {η η_sph : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {starSet : Qv.Q.S.κ → Set M}
    (Z_bdry : Set M)
    (sph₀ : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOneGen η_sph (starSet m) Qv hLift m)
    (l : Qv.Q.S.κ) : Type where
  boxSpec : Sub24Pass0BoxSpec Qv Z_bdry l
  hBout_disj_sph : ∀ m : Qv.Q.S.κ, Disjoint boxSpec.B_out (Set.range (sph₀ m).sphere.core)
  hBout_disj_forWhit : ∀ m : Qv.Q.S.κ, m ≠ l →
    Disjoint boxSpec.B_out (Set.range (Qv.Q.S.whitney m).core)
  hBout_disj_col : ∀ m : Qv.Q.S.κ,
    Disjoint boxSpec.B_out (Set.range (Qv.Q.S.outerCollar m).collarMap)
  hBox_core_lt716 : ∀ x : ClosedD2, (Qv.Q.S.whitney l).core x ∈ boxSpec.B_box → ‖(x : Euc 2)‖ < 7 / 16
  D_nar : EmbeddedDisc2D
  hNar_sub : D_nar.disc ⊆ Metric.ball (0 : Euc 2) (7 / 16)
  r_nar : ℝ
  ε_box : ℝ
  hrnar0 : 0 < r_nar
  hεbox0 : 0 < ε_box
  hx_not_Bnar : (sph₀ l).x_hit.1 ∉ D_nar.disc
  S_out_union : Set M
  hSout_sub_img : S_out_union ⊆ (Qv.Q.cornerChart l).chart.imgBall
  hSout_cl : IsClosed S_out_union
  hSout_disj_forWhit : ∀ m : Qv.Q.S.κ, m ≠ l →
    Disjoint S_out_union (Set.range (Qv.Q.S.whitney m).core)
  hSout_disj_col : ∀ m : Qv.Q.S.κ,
    Disjoint S_out_union (Set.range (Qv.Q.S.outerCollar m).collarMap)
  hSout_core_lt716 : ∀ x : ClosedD2, (Qv.Q.S.whitney l).core x ∈ S_out_union → ‖(x : Euc 2)‖ < 7 / 16
  ρ_cap : ℝ
  hρ_cap : 0 < ρ_cap
  δ_cap : Fin (SwarmV5.swarmS1Choice Qv l).g → ℝ
  hδ_cap : ∀ j, 0 < δ_cap j
  hNar_in_box_ext : ∀ u : Euc 2, Metric.infDist u D_nar.disc ≤ 2 * r_nar →
    ‖u‖ < 7 / 16 ∧
    ∀ w : Euc 2, ‖w‖ ≤ ρ_cap * (1 + 2 * ε_box) →
      (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, w)) ∈ boxSpec.B_box
  hOutside_nar_ext : ∀ u : Euc 2, ‖u‖ ≤ 7 / 16 → u ∉ D_nar.disc →
    ∀ w : Euc 2, ‖w‖ ≤ ρ_cap →
      (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, w)) ∉
        ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24ModelNarrowClosedShellC (1 / 256)) ∪
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l
  hNar_punc_dichot : ∀ j : Fin (SwarmV5.swarmS1Choice Qv l).g,
    Metric.closedBall ((SwarmV5.swarmS1Choice Qv l).u j) (δ_cap j) ⊆ D_nar.disc ∨
    Disjoint D_nar.disc (Metric.closedBall ((SwarmV5.swarmS1Choice Qv l).u j) (δ_cap j))
  hNar_disj_notCar : ∀ j : Fin (SwarmV5.swarmS1Choice Qv l).g,
    (Qv.Q.S.whitney l).core ⟨(SwarmV5.swarmS1Choice Qv l).u j,
      mem_closedBall_zero_iff.mpr (by
        linarith [(SwarmV5.swarmS1Choice Qv l).half j,
          (SwarmV5.swarmS1Choice Qv l).radiusMax_pos j])⟩ ∉ Qv.swarmClosedTorusCarrier l →
    Disjoint D_nar.disc (Metric.closedBall ((SwarmV5.swarmS1Choice Qv l).u j) (δ_cap j))
  puncClass : ∀ j : Fin (SwarmV5.swarmS1Choice Qv l).g,
    (∀ u : Euc 2, ‖u - (SwarmV5.swarmS1Choice Qv l).u j‖ ≤ δ_cap j →
      ‖u‖ < 7 / 16 ∧
      ∀ w : Euc 2, ‖w‖ ≤ ρ_cap →
        (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, w)) ∈
          Qv.swarmClosedTorusCarrier l ∪ boxSpec.B_box)
    ∨
    (∀ u : Euc 2, ‖u - (SwarmV5.swarmS1Choice Qv l).u j‖ ≤ δ_cap j →
      ∀ w : Euc 2, ‖w‖ ≤ ρ_cap →
        (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, w)) ∉
          Qv.swarmClosedTorusCarrier l ∪ boxSpec.B_box)
    ∨
    (∃ (ε_s a b c d : ℝ) (D_dir : Set Euc4),
      0 < ε_s ∧ cliffR0 + 2 * ε_s ≤ 1 / 16 ∧ IsClosed D_dir ∧
      ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordSectorBoxOut ε_s a b c d D_dir ⊆ S_out_union) ∧
      (∀ u : Euc 2, ‖u - (SwarmV5.swarmS1Choice Qv l).u j‖ ≤ δ_cap j →
        ‖u‖ < 7 / 16 ∧
        ∀ w : Euc 2, ‖w‖ ≤ ρ_cap →
          (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, w)) ∈
            (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordSectorBox (cliffR0 + ε_s) a b c d D_dir) ∧
      Disjoint
        ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordSectorBoxOut ε_s a b c d D_dir)
        (sub24BodyNeckObsWithoutCarrier Qv l ∪ boxSpec.B_box_ann ∪ Z_bdry) ∧
      (∀ j' : Fin (SwarmV5.swarmS1Choice Qv l).g, j' ≠ j →
        (¬ ∀ u : Euc 2, ‖u - (SwarmV5.swarmS1Choice Qv l).u j'‖ ≤ δ_cap j' →
            ‖u‖ < 7 / 16 ∧
            ∀ w : Euc 2, ‖w‖ ≤ ρ_cap →
              (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, w)) ∈
                Qv.swarmClosedTorusCarrier l ∪ boxSpec.B_box) →
        ∀ u : Euc 2, ‖u - (SwarmV5.swarmS1Choice Qv l).u j'‖ ≤ δ_cap j' →
          ∀ w : Euc 2, ‖w‖ ≤ ρ_cap →
            (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, w)) ∉
              (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordSectorBoxOut ε_s a b c d D_dir))

set_option maxHeartbeats 1800000 in
private theorem sub24_exists_cornerPreData
    {η η_sph : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra η P Qv hLift)
    {starSet : Qv.Q.S.κ → Set M}
    {Z_bdry : Set M} (hZbdry_cl : IsClosed Z_bdry)
    (hZbdry_whit : ∀ k : Qv.Q.S.κ, Disjoint Z_bdry (Set.range (Qv.Q.S.whitney k).core))
    (sph₀ : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOneGen η_sph (starSet m) Qv hLift m)
    (hSphUnion_cl : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (sph₀ m).sphere.core))
    (l : Qv.Q.S.κ) :
    Nonempty (Sub24CornerPreData Qv hLift Z_bdry sph₀ l) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let C := (Qv.Q.cornerChart l).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart l).scale_four
  let W := Qv.Q.S.whitney l
  let Cp := SwarmV5.swarmS1Choice Qv l
  let gW : Euc 2 × Euc 2 → M := fun p => W.extMap (euc2ProdToEuc4 p)
  have hgW_cont : Continuous gW := W.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous
  have hgW_core : ∀ x : ClosedD2, gW (x.1, 0) = W.core x := fun x =>
    W.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  obtain ⟨D_q, hDq_sub, _, hDq_cov, hDq_eq⟩ := hEx.body_quarter_chart l
  let uPt : Fin Cp.g → ClosedD2 := fun j =>
    ⟨Cp.u j, mem_closedBall_zero_iff.mpr (by linarith [Cp.half j, Cp.radiusMax_pos j])⟩
  have huPt_inj : Function.Injective uPt := fun j₁ j₂ hEq =>
    SwarmV5.swarmS1_u_injective Qv l (congrArg Subtype.val hEq)
  have huPt_model : ∀ j : Fin Cp.g, W.core (uPt j) ∈ Qv.swarmClosedTorusCarrier l →
      D_q.φ_inv (Cp.u j) ∈ Metric.ball (0 : Euc 2) 2 ∧
      W.core (uPt j) = C.scaledEmbed (sub24QPt (D_q.φ_inv (Cp.u j))) ∧
      cliffRhoSq (sub24QPt (D_q.φ_inv (Cp.u j))) ≤ cliffR0 ^ 2 := fun j hCar => by
    obtain ⟨hmem, hnsq⟩ := hDq_cov (uPt j) hCar
    have hw2 : D_q.φ_inv (Cp.u j) ∈ Metric.ball (0 : Euc 2) 2 := by
      rw [mem_ball_zero_iff]
      have hlt : ‖D_q.φ_inv (Cp.u j)‖ ^ 2 < 4 := by linarith
      nlinarith only [hlt, norm_nonneg (D_q.φ_inv (Cp.u j))]
    have hcore_eq : W.core (uPt j) = C.scaledEmbed (sub24QPt (D_q.φ_inv (Cp.u j))) := by
      rw [← discCoreMap4D_eq_core W (uPt j)]
      have hr : D_q.φ (D_q.φ_inv (Cp.u j)) = Cp.u j := D_q.right_inv (Cp.u j) hmem
      change discCoreMap4D W (Cp.u j) = C.scaledEmbed (sub24QPt (D_q.φ_inv (Cp.u j)))
      exact (congrArg (discCoreMap4D W) hr.symm).trans (hDq_eq (D_q.φ_inv (Cp.u j)) hw2)
    have hrho : cliffRhoSq (sub24QPt (D_q.φ_inv (Cp.u j))) ≤ cliffR0 ^ 2 := by
      rw [(sub24_qPt_props hw2).2.2.1, cliffR0_sq]; linarith
    exact ⟨hw2, hcore_eq, hrho⟩
  -- 1. Choose `y_hi ∈ (1/160, 1/128)` dodging all finite `{diff(u j)}`:
  let diffJ : Fin Cp.g → ℝ := fun j => (D_q.φ_inv (Cp.u j) 0 - D_q.φ_inv (Cp.u j) 1) / 20
  obtain ⟨y_hi, hyhi_mem, hyhi_good⟩ :=
    ((Set.Ioo_infinite (by norm_num : (1 / 160 : ℝ) < 1 / 128)).sdiff
      (Finset.finite_toSet (Finset.univ.image diffJ))).nonempty
  have hyhi_pos : 0 < y_hi := by linarith [hyhi_mem.1]
  -- 2. Closed obstacle `K_box_avoid` disjoint from `C.scaledEmbed '' sub24ModelKHi y_hi`:
  let K_forWhit : Set M := ⋃ m : {m : Qv.Q.S.κ // m ≠ l}, Set.range (Qv.Q.S.whitney m.1).core
  have hKforW_cl : IsClosed K_forWhit :=
    ((Qv.Q.S.whitney_lf.subset fun m => (Qv.Q.S.whitney m).range_core_subset).comp_injective
      Subtype.val_injective).isClosed_iUnion fun m =>
        (isCompact_range (Qv.Q.S.whitney m.1).core.continuous).isClosed
  let K_col : Set M := ⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap
  have hKcol_cl : IsClosed K_col := SwarmV5.swarm_twoRound_isClosed_allOuterCollars Qv
  let K_outDq : Set M := W.core '' {x : ClosedD2 | x.1 ∉ D_q.openImg}
  have hKoutDq_cl : IsClosed K_outDq :=
    (((D_q.isOpen_img.isClosed_compl.preimage continuous_subtype_val).isCompact).image
      W.core.continuous).isClosed
  let K_badPts : Set M :=
    {y : M | ∃ j : Fin Cp.g, y = W.core (uPt j) ∧
      (W.core (uPt j) ∉ Qv.swarmClosedTorusCarrier l ∨ diffJ j < 0 ∨ y_hi < diffJ j)}
  have hKbad_cl : IsClosed K_badPts :=
    Set.Finite.isClosed <| (Set.finite_range (fun j : Fin Cp.g => W.core (uPt j))).subset
      fun y hy => by rcases hy with ⟨j, rfl, _⟩; exact ⟨j, rfl⟩
  let K_box_avoid : Set M :=
    sub24BodyNeckObsWithoutCarrier Qv l ∪ Z_bdry ∪
      (⋃ m : Qv.Q.S.κ, Set.range (sph₀ m).sphere.core) ∪
      K_forWhit ∪ K_col ∪ K_outDq ∪ K_badPts
  have hKbox_cl : IsClosed K_box_avoid :=
    ((((((sub24_bodyNeckObsWithoutCarrier_isClosed Qv hLift hEx.toFull.cornerChart_lf l).union
      hZbdry_cl).union hSphUnion_cl).union hKforW_cl).union hKcol_cl).union hKoutDq_cl).union hKbad_cl
  let W_box_euc : Set Euc4 := Metric.ball (0 : Euc4) 4 ∩ C.scaledEmbed ⁻¹' K_box_avoidᶜ
  have hWbox_open : IsOpen W_box_euc :=
    ((C.scaledEmbed_continuousOn hR4.le).mono Metric.ball_subset_closedBall).isOpen_inter_preimage
      Metric.isOpen_ball hKbox_cl.isOpen_compl
  have hKHi_sub_W : sub24ModelKHi y_hi ⊆ W_box_euc := fun z hz => by
    have hz_b4 : z ∈ Metric.ball (0 : Euc4) 4 :=
      Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hz.1).2.2.2.2
    refine ⟨hz_b4, ?_⟩
    obtain ⟨x, hx716, hxEq⟩ := sub24_quarter_model_mem_whitney_core hEx l hz.1 hz.2.2.2
    have hCar_z : C.scaledEmbed z ∈ Qv.swarmClosedTorusCarrier l := by
      rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift l]; exact ⟨z, hz.1, rfl⟩
    rintro ((((((hObs | hZ) | hSph) | hFW) | hCol) | hOut) | hBad)
    · exact Set.disjoint_left.mp (sub24_bodyNeckObsWithoutCarrier_disj_whitney_open Qv hLift l)
        ⟨x, hx716.trans (by norm_num), hxEq⟩ hObs
    · exact Set.disjoint_left.mp (hZbdry_whit l) hZ ⟨x, hxEq⟩
    · rcases Set.mem_iUnion.mp hSph with ⟨m, y, hyEq⟩
      by_cases hml : m = l
      · subst hml
        have hyPole : y = swarmContractionHitPole :=
          (sph₀ m).hit_unique y ⟨x, hxEq.trans hyEq.symm⟩
        subst hyPole
        have hEq_emb : C.scaledEmbed z =
            C.scaledEmbed (v0Scale1 (sph₀ m).δ_hit (DiffTop.cliffordParam 1 (0, 0))) :=
          hyEq.symm.trans ((sph₀ m).hit_eq.trans (sph₀ m).hit_model_eq)
        have hv_cl4 : v0Scale1 (sph₀ m).δ_hit (DiffTop.cliffordParam 1 (0, 0)) ∈ Metric.closedBall (0 : Euc4) 4 := by
          have hcl2 : ‖DiffTop.cliffordParam 1 (0, 0)‖ ≤ 2 := by
            have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [DiffTop.cliffordParam]; norm_num
            nlinarith only [hsq, norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
          rw [mem_closedBall_zero_iff]
          exact (v0Scale1_norm_le (sph₀ m).hδ_pos.le (by linarith [(sph₀ m).hδ_lt_256]) _).trans
            (hcl2.trans (by norm_num))
        have hz_eq := C.scaledEmbed_injOn hR4.le (Metric.ball_subset_closedBall hz_b4) hv_cl4 hEq_emb
        have hdiff := sub24_v0Scale1_cliff0_diff (sph₀ m).hδ_pos (by linarith [(sph₀ m).hδ_lt_256])
        rw [← hz_eq] at hdiff
        linarith [hz.2.1, (sph₀ m).hδ_pos]
      · exact Set.disjoint_left.mp ((sph₀ m).clear_foreignWhit l hml) ⟨y, hyEq⟩ ⟨x, hxEq⟩
    · rcases Set.mem_iUnion.mp hFW with ⟨⟨m, hml⟩, hm⟩
      exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear l m hml.symm)
        hCar_z hm
    · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
      exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear l m) hCar_z hm
    · rcases hOut with ⟨x', hx'Out, hx'Eq⟩
      exact hx'Out (hDq_cov x' (hx'Eq.symm ▸ hCar_z)).1
    · rcases hBad with ⟨j, hjEq, hNotCar | hDiffBad⟩
      · exact hNotCar (hjEq ▸ hCar_z)
      · obtain ⟨hw2, hcore_j, _⟩ := huPt_model j (hjEq ▸ hCar_z)
        have hEq_emb : C.scaledEmbed z = C.scaledEmbed (sub24QPt (D_q.φ_inv (Cp.u j))) :=
          hjEq.trans hcore_j
        have hz_eq := C.scaledEmbed_injOn hR4.le (Metric.ball_subset_closedBall hz_b4)
          (Metric.ball_subset_closedBall (sub24_qPt_props hw2).2.2.2.2.2) hEq_emb
        have hdj : ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ = diffJ j := by
          rw [hz_eq]; exact (sub24_qPt_props hw2).2.2.2.1
        rcases hDiffBad with hlt | hgt <;> linarith [hz.2.1, hz.2.2.1]
  obtain ⟨t_box, htbox_pos, htbox_le, htbox_16, htbox_sub⟩ :=
    sub24_exists_t_radBoxOut_subset_open hyhi_pos.le hWbox_open hKHi_sub_W
  let D_dir_box : Set Euc4 := Metric.closedBall (DiffTop.cliffordParam 1 (0, 0)) t_box
  let boxSpec : Sub24Pass0BoxSpec Qv Z_bdry l := {
    ε_r := t_box
    y_lo := -t_box
    y_hi := y_hi
    D_dir := D_dir_box
    hε0 := htbox_pos
    hε16 := htbox_16
    hylo := by linarith
    hyhi := hyhi_pos.le
    hD_cl := Metric.isClosed_closedBall
    hBout_disj_static := by
      rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ (hObs | hZ)
      · exact (htbox_sub hz).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hObs))))))
      · exact (htbox_sub hz).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hZ)))))) }
  have hBout_disj_Kbox : Disjoint boxSpec.B_out K_box_avoid := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hK; exact (htbox_sub hz).2 hK
  have hBout_disj_sph : ∀ m : Qv.Q.S.κ, Disjoint boxSpec.B_out (Set.range (sph₀ m).sphere.core) :=
    fun m => hBout_disj_Kbox.mono_right fun _ h =>
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, h⟩)))))
  have hBout_disj_forWhit : ∀ m : Qv.Q.S.κ, m ≠ l →
      Disjoint boxSpec.B_out (Set.range (Qv.Q.S.whitney m).core) := fun m hml =>
    hBout_disj_Kbox.mono_right fun _ h =>
      Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hml⟩, h⟩))))
  have hBout_disj_col : ∀ m : Qv.Q.S.κ,
      Disjoint boxSpec.B_out (Set.range (Qv.Q.S.outerCollar m).collarMap) := fun m =>
    hBout_disj_Kbox.mono_right fun _ h =>
      Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, h⟩)))
  have hBox_core_lt716 : ∀ x : ClosedD2, W.core x ∈ boxSpec.B_box → ‖(x : Euc 2)‖ < 7 / 16 := by
    intro x hx
    have hxDq : x.1 ∈ D_q.openImg := by
      by_contra hnot
      exact Set.disjoint_left.mp hBout_disj_Kbox (boxSpec.B_box_sub_B_out hx)
        (Or.inl (Or.inr ⟨x, hnot, rfl⟩))
    exact mem_ball_zero_iff.mp (hDq_sub hxDq)
  -- 3. Explicit `C^∞` narrow slab-disc `D_nar`:
  let R_1 : ℝ := min (5 / 16 + 10 * t_box) (1 / 2)
  have hR1_gt : (5 / 16 : ℝ) < R_1 := lt_min (by linarith) (by norm_num)
  have hR1_le : R_1 ≤ 1 / 2 := min_le_right _ _
  let δ_slab : ℝ := min (min (10 * t_box) (10 * y_hi - 5 / 128)) (1 / 32)
  have hδs_pos : 0 < δ_slab :=
    lt_min (lt_min (by linarith) (by linarith [hyhi_mem.1])) (by norm_num)
  have hhδ_le : (5 / 128 : ℝ) + δ_slab ≤ (5 / 16 + R_1) / 4 := by
    have : δ_slab ≤ 1 / 32 := min_le_right _ _
    linarith
  obtain ⟨D_nar, hNar_in_Dq, hNar_slab, hNar_cov, hNar_dodge⟩ :=
    sub24_exists_narrowSlab_embeddedDisc D_q (by norm_num : (0 : ℝ) < 5 / 16) hR1_gt hR1_le
      (by norm_num : (0 : ℝ) < 5 / 128) hδs_pos hhδ_le Cp.u
  have hNar_disc_in_open : D_nar.disc ⊆ D_nar.openImg := fun u hu => by
    rcases hu with ⟨v, hv, rfl⟩
    exact D_nar.maps_to ▸ ⟨v, Metric.closedBall_subset_ball (by norm_num) hv, rfl⟩
  have hNar_sub : D_nar.disc ⊆ Metric.ball (0 : Euc 2) (7 / 16) :=
    (hNar_disc_in_open.trans hNar_in_Dq).trans hDq_sub
  -- Open interior of `boxSpec.B_box` in `M`:
  let U_box_euc : Set Euc4 :=
    {z : Euc4 | cliffRhoSq z < (cliffR0 + t_box) ^ 2 ∧
      -t_box < ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ∧
      ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ < y_hi ∧
      cliffDirPair z ∈ Metric.ball (DiffTop.cliffordParam 1 (0, 0)) t_box}
  have hUbox_sub_b2 : U_box_euc ⊆ Metric.ball (0 : Euc4) 2 := fun z hz =>
    (cliffRhoSq_lt_bounds (by linarith [cliffR0_pos]) (by linarith) hz.1.le).2.2.2.2
  have hUbox_open : IsOpen U_box_euc := by
    have hV_open : IsOpen {z : Euc4 | cliffRhoSq z < (cliffR0 + t_box) ^ 2} :=
      isOpen_lt continuous_cliffRhoSq continuous_const
    have hV_nz : {z : Euc4 | cliffRhoSq z < (cliffR0 + t_box) ^ 2} ⊆
        {z : Euc4 | euc4FstCLM z ≠ 0 ∧ euc4SndCLM z ≠ 0} := fun z hz => by
      obtain ⟨h1, h2⟩ := sub24_cliffRhoSq_coord_bounds (by linarith [cliffR0_pos]) hz.le
      exact ⟨norm_pos_iff.mp (by linarith [(abs_le.mp h1).1]),
        norm_pos_iff.mp (by linarith [(abs_le.mp h2).1])⟩
    have hDir_open : IsOpen ({z : Euc4 | cliffRhoSq z < (cliffR0 + t_box) ^ 2} ∩
        cliffDirPair ⁻¹' Metric.ball (DiffTop.cliffordParam 1 (0, 0)) t_box) :=
      (continuousOn_cliffDirPair.mono hV_nz).isOpen_inter_preimage hV_open Metric.isOpen_ball
    have hEq : U_box_euc = ({z : Euc4 | cliffRhoSq z < (cliffR0 + t_box) ^ 2} ∩
        cliffDirPair ⁻¹' Metric.ball (DiffTop.cliffordParam 1 (0, 0)) t_box) ∩
        ({z : Euc4 | -t_box < ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖} ∩
         {z : Euc4 | ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ < y_hi}) := by
      ext z; exact ⟨fun h => ⟨⟨h.1, h.2.2.2⟩, h.2.1, h.2.2.1⟩, fun h => ⟨h.1.1, h.2.1, h.2.2, h.1.2⟩⟩
    rw [hEq]
    exact hDir_open.inter
      ((isOpen_lt continuous_const (euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm)).inter
       (isOpen_lt (euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm) continuous_const))
  have hUbox_sub_box : C.scaledEmbed '' U_box_euc ⊆ boxSpec.B_box := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, Metric.ball_subset_closedBall hz.2.2.2⟩, rfl⟩
  have hUboxM_open : IsOpen (C.scaledEmbed '' U_box_euc) :=
    sub24_scaledEmbed_image_isOpen C hR4 hUbox_open
      (hUbox_sub_b2.trans (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)))
  have hNar_in_Ubox : ∀ u ∈ D_nar.disc, gW (u, 0) ∈ C.scaledEmbed '' U_box_euc := fun u hu => by
    have hu_open : u ∈ D_nar.openImg := hNar_disc_in_open hu
    have hu_Dq : u ∈ D_q.openImg := hNar_in_Dq hu_open
    obtain ⟨hA_lt, hy_lo, hy_hi_lt⟩ := hNar_slab u hu_open
    set w := D_q.φ_inv u
    have hw_sq : ‖w‖ ^ 2 = 2 * (((w 0 + w 1) / 2) ^ 2 + ((w 0 - w 1) / 2) ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]; ring
    have hw2 : w ∈ Metric.ball (0 : Euc 2) 2 := by
      rw [mem_ball_zero_iff]
      have hA5 : (5 / 16 + R_1) / 2 ≤ 1 / 2 := by linarith only [hR1_le]
      have hlt : ‖w‖ ^ 2 < 4 := by nlinarith only [hw_sq, hA_lt, hA5, hR1_gt]
      nlinarith only [hlt, norm_nonneg w]
    have hprops := sub24_qPt_props hw2
    have hgw_eq : gW (u, 0) = C.scaledEmbed (sub24QPt w) := by
      have hu1 : ‖u‖ ≤ 1 := by linarith [mem_ball_zero_iff.mp (hNar_sub hu)]
      have h1 := hgW_core ⟨u, mem_closedBall_zero_iff.mpr hu1⟩
      rw [h1, ← discCoreMap4D_eq_core W ⟨u, mem_closedBall_zero_iff.mpr hu1⟩]
      have hr : D_q.φ w = u := D_q.right_inv u hu_Dq
      change discCoreMap4D W u = C.scaledEmbed (sub24QPt w)
      rw [← hr]; exact hDq_eq w hw2
    rw [hgw_eq]
    refine ⟨sub24QPt w, ?_, rfl⟩
    have hR1_le1 : R_1 ≤ 5 / 16 + 10 * t_box := min_le_left _ _
    have hA_le : (5 / 16 + R_1) / 2 ≤ 5 / 16 + 10 * t_box := by linarith only [hR1_le1, htbox_pos]
    have hrho_lt : cliffRhoSq (sub24QPt w) < (cliffR0 + t_box) ^ 2 := by
      rw [hprops.2.2.1, hw_sq]
      have h200 : (5 / 16 + 10 * t_box) ^ 2 < 200 * (cliffR0 + t_box) ^ 2 := by
        have hcr : 200 * cliffR0 ^ 2 = (5 / 16 : ℝ) ^ 2 := by rw [cliffR0_sq]; norm_num
        have h200c : (5 / 16 : ℝ) * 10 < 200 * cliffR0 := by
          have hsq : ((5 / 16 : ℝ) * 10) ^ 2 < (200 * cliffR0) ^ 2 := by
            rw [mul_pow, mul_pow, cliffR0_sq]; norm_num
          nlinarith only [hsq, cliffR0_pos]
        nlinarith only [hcr, h200c, htbox_pos, sq_nonneg t_box]
      have hA_sq : ((5 / 16 + R_1) / 2) ^ 2 ≤ (5 / 16 + 10 * t_box) ^ 2 :=
        sq_le_sq' (by linarith only [hR1_gt, htbox_pos]) hA_le
      nlinarith only [hA_lt, hA_sq, h200]
    have hδ_le1 : δ_slab ≤ 10 * t_box := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_le2 : δ_slab ≤ 10 * y_hi - 5 / 128 := (min_le_left _ _).trans (min_le_right _ _)
    refine ⟨hrho_lt, ?_, ?_, ?_⟩
    · rw [hprops.2.2.2.1]; linarith only [hy_lo, hδ_le1]
    · rw [hprops.2.2.2.1]; linarith only [hy_hi_lt, hδ_le2]
    · rw [hprops.2.2.2.2.1]; exact Metric.mem_ball_self htbox_pos
  have hx_not_Bnar : (sph₀ l).x_hit.1 ∉ D_nar.disc := fun hmem => by
    have hbox : W.core (sph₀ l).x_hit ∈ boxSpec.B_box := by
      rw [← hgW_core (sph₀ l).x_hit]; exact hUbox_sub_box (hNar_in_Ubox _ hmem)
    exact Set.disjoint_left.mp (hBout_disj_sph l) (boxSpec.B_box_sub_B_out hbox)
      ⟨swarmContractionHitPole, (sph₀ l).hit_eq⟩
  -- Margin `(r_nar, ρ_box)` keeping `infDist u D_nar.disc ≤ 2 * r_nar` inside `ball 0 (7/16)` and `U_box`:
  have hNar_cpt : IsCompact D_nar.disc :=
    (isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
      (D_nar.cd_φ.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))
  have hNar_ne : D_nar.disc.Nonempty := ⟨D_nar.φ 0, 0, mem_closedBall_self zero_le_one, rfl⟩
  obtain ⟨r_nar1, hrnar1_pos, hrnar1_sub⟩ :=
    hNar_cpt.exists_thickening_subset_open Metric.isOpen_ball hNar_sub
  obtain ⟨r_nar2, ρ_box, hrnar2_pos, hρbox_pos, hNar_box_ok⟩ :=
    sub24_exists_rad_compact_in_open hgW_cont hNar_cpt hNar_ne hUboxM_open hNar_in_Ubox
  let r_nar : ℝ := min (r_nar1 / 3) r_nar2
  have hrnar0 : 0 < r_nar := lt_min (by linarith) hrnar2_pos
  have hNar_in_box_ext_raw : ∀ u : Euc 2, Metric.infDist u D_nar.disc ≤ 2 * r_nar →
      ‖u‖ < 7 / 16 ∧ ∀ w : Euc 2, ‖w‖ ≤ ρ_box → gW (u, w) ∈ boxSpec.B_box := fun u hu => by
    have hu1 : Metric.infDist u D_nar.disc < r_nar1 := by
      have : r_nar ≤ r_nar1 / 3 := min_le_left _ _; linarith
    have hu2 : Metric.infDist u D_nar.disc ≤ 2 * r_nar2 := by
      have : r_nar ≤ r_nar2 := min_le_right _ _; linarith
    refine ⟨mem_ball_zero_iff.mp (hrnar1_sub ((Metric.infDist_lt_iff hNar_ne).mp hu1 |> fun ⟨a, ha, hda⟩ =>
      Metric.mem_thickening_iff.mpr ⟨a, ha, hda⟩)),
      fun w hw => hUbox_sub_box (hNar_box_ok u w hu2 hw)⟩
  -- 4. Margin `ρ_nar_clear` keeping `‖u‖ ≤ 7/16, u ∉ D_nar.disc` off `narrowClosedShellC (1/256) ∪ exactNeckAndSlab`:
  have hNar_open_ball1 : IsOpen (D_nar.φ '' Metric.ball (0 : Euc 2) 1) := by
    have hEq : D_nar.φ '' Metric.ball (0 : Euc 2) 1 =
        D_nar.openImg ∩ D_nar.φ_inv ⁻¹' Metric.ball (0 : Euc 2) 1 := by
      ext u; constructor
      · rintro ⟨v, hv, rfl⟩
        have hv2 : v ∈ Metric.ball (0 : Euc 2) 2 := Metric.ball_subset_ball (by norm_num) hv
        exact ⟨D_nar.maps_to ▸ ⟨v, hv2, rfl⟩, by rw [Set.mem_preimage, D_nar.left_inv v hv2]; exact hv⟩
      · rintro ⟨hu, hv⟩
        exact ⟨D_nar.φ_inv u, hv, D_nar.right_inv u hu⟩
    rw [hEq]
    exact D_nar.cd_inv.continuousOn.isOpen_inter_preimage D_nar.isOpen_img Metric.isOpen_ball
  let A_out : Set (Euc 2) := Metric.closedBall (0 : Euc 2) (7 / 16) ∩ (D_nar.φ '' Metric.ball (0 : Euc 2) 1)ᶜ
  have hAout_cpt : IsCompact A_out :=
    (isCompact_closedBall (0 : Euc 2) (7 / 16)).inter_right hNar_open_ball1.isClosed_compl
  let K_sh256 : Set M := C.scaledEmbed '' sub24ModelNarrowClosedShellC (1 / 256)
  have hKsh256_cl : IsClosed K_sh256 :=
    ((isCompact_sub24ModelNarrowClosedShellC (1 / 256)).image_of_continuousOn
      ((C.scaledEmbed_continuousOn hR4.le).mono fun _ hz =>
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (s24cModelParTorusShell_subset_ball2 hz.1)))).isClosed
  have hAout_avoid_sh : ∀ u ∈ A_out, gW (u, 0) ∉ K_sh256 := by
    rintro u ⟨hu716, huNotB⟩ ⟨z, hz, hze⟩
    have hu1 : ‖u‖ ≤ 1 := by linarith [mem_closedBall_zero_iff.mp hu716]
    let x : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu1⟩
    have hcore_eq : W.core x = C.scaledEmbed z := (hgW_core x).symm.trans hze.symm
    have hCar_x : W.core x ∈ Qv.swarmClosedTorusCarrier l := by
      rw [hcore_eq, sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift l]
      exact ⟨z, hz.1.1, rfl⟩
    obtain ⟨hxDq, hnsq⟩ := hDq_cov x hCar_x
    set w := D_q.φ_inv u
    have hw2 : w ∈ Metric.ball (0 : Euc 2) 2 := by
      rw [mem_ball_zero_iff]
      have hlt : ‖w‖ ^ 2 < 4 := by linarith only [hnsq]
      nlinarith only [hlt, norm_nonneg w]
    have hq_eq : W.core x = C.scaledEmbed (sub24QPt w) := by
      rw [← discCoreMap4D_eq_core W x]
      have hr : D_q.φ w = u := D_q.right_inv u hxDq
      change discCoreMap4D W u = C.scaledEmbed (sub24QPt w)
      rw [← hr]; exact hDq_eq w hw2
    have hprops := sub24_qPt_props hw2
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (s24cModelParTorusShell_subset_ball2 hz.1))
    have hzq : z = sub24QPt w :=
      C.scaledEmbed_injOn hR4.le hz4 (Metric.ball_subset_closedBall hprops.2.2.2.2.2) (hcore_eq.symm.trans hq_eq)
    have hws : ((w 0 + w 1) / 2) ^ 2 + ((w 0 - w 1) / 2) ^ 2 ≤ (5 / 16 : ℝ) ^ 2 := by
      have hsq : ‖w‖ ^ 2 = 2 * (((w 0 + w 1) / 2) ^ 2 + ((w 0 - w 1) / 2) ^ 2) := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]; ring
      linarith only [hsq, hnsq]
    have hdiff_eq : (w 0 - w 1) / 20 = ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ := by
      rw [hzq]; exact hprops.2.2.2.1.symm
    have hz121 := hz.1.2.1
    have hz2 := hz.2
    have hy0 : 0 ≤ (w 0 - w 1) / 2 := by linarith only [hdiff_eq, hz121]
    have hyh : (w 0 - w 1) / 2 ≤ 5 / 128 := by linarith only [hdiff_eq, hz2]
    have hmem_B1 := hNar_cov w hws hy0 hyh
    rw [D_q.right_inv u hxDq] at hmem_B1
    exact huNotB hmem_B1
  obtain ⟨ρ_sh, hρsh_pos, hρsh_ok⟩ :=
    sub24_exists_rho_compact_avoid_closed hgW_cont hAout_cpt hKsh256_cl hAout_avoid_sh
  -- Neck-and-slab clearance via `s2b_exactNeck_local_graph_in_whitney`:
  obtain ⟨x₀, _, ρ_graph, a_k, hx₀_eq, _, _, _, hρg_pos, _, _, _, hak_cd, hak_0, _, hGraph⟩ :=
    s2b_exactNeck_local_graph_in_whitney Qv hLift l
  have hx₀_in_B1 : x₀.1 ∈ D_nar.φ '' Metric.ball (0 : Euc 2) 1 := by
    obtain ⟨_, _, hqk_eq, _⟩ := Qv.Q.body_transverse l
    have hCar_x0 : W.core x₀ ∈ Qv.swarmClosedTorusCarrier l := by
      rw [hx₀_eq, hqk_eq, sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift l]
      refine ⟨DiffTop.cliffordParam 1 (0, 0), ?_, rfl⟩
      have h0 : sub24QPt 0 = DiffTop.cliffordParam 1 (0, 0) := by
        ext i; fin_cases i <;> simp [sub24QPt, DiffTop.cliffordParam]
      change cliffRhoSq (DiffTop.cliffordParam 1 (0, 0)) ≤ cliffR0 ^ 2
      rw [← h0, (sub24_qPt_props (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 2))).2.2.1]
      simp [cliffR0_sq]; norm_num
    obtain ⟨hx0_Dq, _⟩ := hDq_cov x₀ hCar_x0
    have hq0 : W.core x₀ = C.scaledEmbed (sub24QPt 0) := by
      rw [hx₀_eq, hqk_eq]
      congr 1; ext i; fin_cases i <;> simp [sub24QPt, DiffTop.cliffordParam]
    have hq0' : discCoreMap4D W (D_q.φ 0) = C.scaledEmbed (sub24QPt 0) :=
      hDq_eq 0 (Metric.mem_ball_self (by norm_num))
    have hD0_lt : ‖D_q.φ 0‖ < 7 / 16 :=
      mem_ball_zero_iff.mp (hDq_sub (D_q.maps_to ▸ ⟨0, Metric.mem_ball_self (by norm_num), rfl⟩))
    have hx0_eq_phi0 : x₀.1 = D_q.φ 0 := by
      let y0 : ClosedD2 := ⟨D_q.φ 0, mem_closedBall_zero_iff.mpr (by linarith)⟩
      have hcy : W.core y0 = W.core x₀ := by
        rw [← discCoreMap4D_eq_core W y0, hq0', hq0]
      exact congrArg Subtype.val (hEx.body_own_core_inj l x₀ y0 hCar_x0 hcy.symm)
    rw [hx0_eq_phi0]
    exact hNar_cov 0 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨ρ_ak0, hρak0_pos, hρak0_sub⟩ :=
    Metric.isOpen_iff.mp (hNar_open_ball1.preimage hak_cd.continuous) 0 (by simpa [hak_0] using hx₀_in_B1)
  let ρ_neck : ℝ := min ρ_graph (ρ_ak0 / 2)
  have hρneck_pos : 0 < ρ_neck := lt_min hρg_pos (half_pos hρak0_pos)
  have hρneck_ok : ∀ u : Euc 2, ‖u‖ ≤ 7 / 16 → u ∉ D_nar.disc →
      ∀ w : Euc 2, ‖w‖ ≤ ρ_neck → gW (u, w) ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l := by
    intro u hu716 huNot w hw hmem
    have hwg : ‖w‖ ≤ ρ_graph := hw.trans (min_le_left _ _)
    have hwa : ‖w‖ < ρ_ak0 := lt_of_le_of_lt (hw.trans (min_le_right _ _)) (by linarith)
    have hu_eq : u = a_k w := (hGraph u w (by linarith) hwg).mp hmem
    have hmem_B1 : a_k w ∈ D_nar.φ '' Metric.ball (0 : Euc 2) 1 :=
      hρak0_sub (mem_ball_zero_iff.mpr hwa)
    rcases hmem_B1 with ⟨v, hv, hve⟩
    exact huNot (hu_eq ▸ hve ▸ ⟨v, Metric.ball_subset_closedBall hv, rfl⟩)
  -- 5. Per-puncture classification & two-slope sector boxes for boundary punctures:
  let isCase2 : Fin Cp.g → Prop := fun j =>
    W.core (uPt j) ∈ Qv.swarmClosedTorusCarrier l ∧
      (cliffRhoSq (sub24QPt (D_q.φ_inv (Cp.u j))) < cliffR0 ^ 2 ∨
        (0 ≤ diffJ j ∧ diffJ j < y_hi))
  let isCase3 : Fin Cp.g → Prop := fun j =>
    W.core (uPt j) ∈ Qv.swarmClosedTorusCarrier l ∧
      cliffRhoSq (sub24QPt (D_q.φ_inv (Cp.u j))) = cliffR0 ^ 2 ∧
      (diffJ j < 0 ∨ y_hi < diffJ j)
  have hTrich : ∀ j : Fin Cp.g,
      W.core (uPt j) ∉ Qv.swarmClosedTorusCarrier l ∨ isCase2 j ∨ isCase3 j := fun j => by
    by_cases hCar : W.core (uPt j) ∈ Qv.swarmClosedTorusCarrier l
    · right
      obtain ⟨_, _, hrho_le⟩ := huPt_model j hCar
      rcases lt_or_eq_of_le hrho_le with hlt | heq
      · exact Or.inl ⟨hCar, Or.inl hlt⟩
      · have hne_y : diffJ j ≠ y_hi := fun h => hyhi_good
          (h ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem diffJ (Finset.mem_univ j)))
        rcases lt_or_ge (diffJ j) 0 with hneg | hnn
        · exact Or.inr ⟨hCar, heq, Or.inl hneg⟩
        · rcases lt_or_gt_of_ne hne_y with hlt_y | hgt_y
          · exact Or.inl ⟨hCar, Or.inr ⟨hnn, hlt_y⟩⟩
          · exact Or.inr ⟨hCar, heq, Or.inr hgt_y⟩
    · exact Or.inl hCar
  -- Build single-ray two-slope sector box for every `j` with `isCase3 j`:
  have hSec_ex : ∀ j : Fin Cp.g, isCase3 j →
      ∃ (t_s a b c d : ℝ) (D_dir : Set Euc4),
        0 < t_s ∧ cliffR0 + 2 * t_s ≤ 1 / 16 ∧ IsClosed D_dir ∧
        (let S_out := C.scaledEmbed '' sub24CliffordSectorBoxOut t_s a b c d D_dir
         S_out ⊆ C.imgBall ∧ IsClosed S_out ∧
         Disjoint S_out (sub24BodyNeckObsWithoutCarrier Qv l ∪ boxSpec.B_box_ann ∪ Z_bdry) ∧
         Disjoint S_out K_forWhit ∧ Disjoint S_out K_col ∧ Disjoint S_out K_outDq ∧
         (∀ j' : Fin Cp.g, j' ≠ j → ¬ isCase2 j' → W.core (uPt j') ∉ S_out) ∧
         ∃ (δ_s ρ_s : ℝ), 0 < δ_s ∧ 0 < ρ_s ∧
           ∀ u w : Euc 2, ‖u - Cp.u j‖ ≤ δ_s → ‖w‖ ≤ ρ_s →
             ‖u‖ < 7 / 16 ∧
             gW (u, w) ∈ C.scaledEmbed '' sub24CliffordSectorBox (cliffR0 + t_s) a b c d D_dir) := by
    intro j hj3
    obtain ⟨hw2, hcore_j, _⟩ := huPt_model j hj3.1
    set z₀ := sub24QPt (D_q.φ_inv (Cp.u j))
    have hz₀_rho : cliffRhoSq z₀ = cliffR0 ^ 2 := hj3.2.1
    have hz₀_props := sub24_qPt_props hw2
    let K_otherPts : Set M :=
      {y : M | ∃ j' : Fin Cp.g, j' ≠ j ∧ ¬ isCase2 j' ∧ y = W.core (uPt j')}
    have hKoth_cl : IsClosed K_otherPts :=
      Set.Finite.isClosed <| (Set.finite_range (fun j' : Fin Cp.g => W.core (uPt j'))).subset
        fun y hy => by rcases hy with ⟨j', _, _, rfl⟩; exact ⟨j', rfl⟩
    let K_sec_avoid : Set M :=
      sub24BodyNeckObsWithoutCarrier Qv l ∪ boxSpec.B_box_ann ∪ Z_bdry ∪
        K_forWhit ∪ K_col ∪ K_outDq ∪ K_otherPts
    have hKsec_cl : IsClosed K_sec_avoid :=
      ((((((sub24_bodyNeckObsWithoutCarrier_isClosed Qv hLift hEx.toFull.cornerChart_lf l).union
        boxSpec.B_box_ann_isClosed).union hZbdry_cl).union hKforW_cl).union hKcol_cl).union
          hKoutDq_cl).union hKoth_cl
    let W_sec_euc : Set Euc4 := Metric.ball (0 : Euc4) 4 ∩ C.scaledEmbed ⁻¹' K_sec_avoidᶜ
    have hWsec_open : IsOpen W_sec_euc :=
      ((C.scaledEmbed_continuousOn hR4.le).mono Metric.ball_subset_closedBall).isOpen_inter_preimage
        Metric.isOpen_ball hKsec_cl.isOpen_compl
    have hRay_sub_W : sub24ModelRaySeg z₀ ⊆ W_sec_euc := by
      rintro w ⟨s, hs, rfl⟩
      set r1 := 1 + s * (‖euc4FstCLM z₀‖ - 1)
      set r2 := 1 + s * (‖euc4SndCLM z₀‖ - 1)
      have hr1_def : r1 = 1 + s * (‖euc4FstCLM z₀‖ - 1) := rfl
      have hr2_def : r2 = 1 + s * (‖euc4SndCLM z₀‖ - 1) := rfl
      obtain ⟨h1z, h2z⟩ := sub24_cliffRhoSq_coord_bounds cliffR0_pos.le hz₀_rho.le
      have hc16 : cliffR0 < 1 / 16 := cliffR0_lt_16
      have hr1_pos : 0 < r1 := by nlinarith only [hr1_def, (abs_le.mp h1z).1, (abs_le.mp h1z).2, hs.1, hs.2, hc16]
      have hr2_pos : 0 < r2 := by nlinarith only [hr2_def, (abs_le.mp h2z).1, (abs_le.mp h2z).2, hs.1, hs.2, hc16]
      let rw_vec : Euc4 := WithLp.toLp 2 ![r1, 0, r2, 0]
      have hfn1 : ‖euc4FstCLM rw_vec‖ = r1 := by
        have hsq : ‖euc4FstCLM rw_vec‖ ^ 2 = r1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [rw_vec, euc4FstCLM, euc4ToEuc2Prod]
        nlinarith only [hsq, hr1_pos, norm_nonneg (euc4FstCLM rw_vec)]
      have hfn2 : ‖euc4SndCLM rw_vec‖ = r2 := by
        have hsq : ‖euc4SndCLM rw_vec‖ ^ 2 = r2 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [rw_vec, euc4SndCLM, euc4ToEuc2Prod]
        nlinarith only [hsq, hr2_pos, norm_nonneg (euc4SndCLM rw_vec)]
      have hrho_rw : cliffRhoSq rw_vec = s ^ 2 * cliffR0 ^ 2 := by
        unfold cliffRhoSq at hz₀_rho ⊢
        rw [hfn1, hfn2]; dsimp only [r1, r2]; rw [← hz₀_rho]; ring
      have hrho_le : cliffRhoSq rw_vec ≤ cliffR0 ^ 2 := by
        rw [hrho_rw]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (by nlinarith only [hs.1, hs.2] : s ^ 2 ≤ 1) (sq_nonneg cliffR0)
      have hdir_rw : cliffDirPair rw_vec = DiffTop.cliffordParam 1 (0, 0) := by
        unfold cliffDirPair
        rw [hfn1, hfn2]
        ext i; fin_cases i <;>
          simp [rw_vec, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, mkEuc2,
            DiffTop.cliffordParam]
        · exact inv_mul_cancel₀ hr1_pos.ne'
        · exact inv_mul_cancel₀ hr2_pos.ne'
      have hrw_b4 : rw_vec ∈ Metric.ball (0 : Euc4) 4 :=
        Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith) hrho_le).2.2.2.2
      refine ⟨hrw_b4, ?_⟩
      obtain ⟨x, hx716, hxEq⟩ := sub24_quarter_model_mem_whitney_core hEx l hrho_le hdir_rw
      have hCar_rw : C.scaledEmbed rw_vec ∈ Qv.swarmClosedTorusCarrier l := by
        rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift l]; exact ⟨rw_vec, hrho_le, rfl⟩
      rintro ((((((hObs | hAnn) | hZ) | hFW) | hCol) | hOut) | hOth)
      · exact Set.disjoint_left.mp (sub24_bodyNeckObsWithoutCarrier_disj_whitney_open Qv hLift l)
          ⟨x, hx716.trans (by norm_num), hxEq⟩ hObs
      · rcases hAnn with ⟨z', hz', hz'Eq⟩
        have hz'4 : z' ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (sub24_cliffordRadBox_subset_ball2 (by linarith [cliffR0_pos]) (by linarith) hz'.1))
        have heq_z : z' = rw_vec :=
          C.scaledEmbed_injOn hR4.le hz'4 (Metric.ball_subset_closedBall hrw_b4) hz'Eq
        rw [heq_z] at hz'
        have hs1 : s = 1 := by
          have hge : cliffR0 ^ 2 ≤ s ^ 2 * cliffR0 ^ 2 := by rw [← hrho_rw]; exact hz'.2
          have hsq1 : 1 ≤ s ^ 2 := by nlinarith only [hge, sq_pos_of_pos cliffR0_pos]
          nlinarith only [hsq1, hs.1, hs.2]
        have hrw_eq_z0 : rw_vec = z₀ := by
          ext i; fin_cases i
          · change 1 + s * (‖euc4FstCLM z₀‖ - 1) = z₀ 0
            rw [hs1, one_mul, hz₀_props.1]; simp only [z₀, sub24QPt, Matrix.cons_val_zero]; ring
          · change (0 : ℝ) = z₀ 1; simp [z₀, sub24QPt]
          · change 1 + s * (‖euc4SndCLM z₀‖ - 1) = z₀ 2
            rw [hs1, one_mul, hz₀_props.2.1]; simp only [z₀, sub24QPt, Matrix.cons_val]; ring
          · change (0 : ℝ) = z₀ 3; simp [z₀, sub24QPt]
        have hz0_in_box : W.core (uPt j) ∈ boxSpec.B_box := by
          rw [hcore_j, ← hrw_eq_z0]; exact ⟨rw_vec, hz'.1, rfl⟩
        exact Set.disjoint_left.mp hBout_disj_Kbox (boxSpec.B_box_sub_B_out hz0_in_box)
          (Or.inr ⟨j, rfl, Or.inr hj3.2.2⟩)
      · exact Set.disjoint_left.mp (hZbdry_whit l) hZ ⟨x, hxEq⟩
      · rcases Set.mem_iUnion.mp hFW with ⟨⟨m, hml⟩, hm⟩
        exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear l m hml.symm)
          hCar_rw hm
      · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
        exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear l m) hCar_rw hm
      · rcases hOut with ⟨x', hx'Out, hx'Eq⟩
        exact hx'Out (hDq_cov x' (hx'Eq.symm ▸ hCar_rw)).1
      · rcases hOth with ⟨j', hne, hNot2, hj'Eq⟩
        have hCar_j' : W.core (uPt j') ∈ Qv.swarmClosedTorusCarrier l := hj'Eq ▸ hCar_rw
        obtain ⟨hw2', hcore_j', hrho_j'⟩ := huPt_model j' hCar_j'
        have hrho_eq_j' : cliffRhoSq (sub24QPt (D_q.φ_inv (Cp.u j'))) = cliffR0 ^ 2 :=
          le_antisymm hrho_j' (not_lt.mp fun hlt => hNot2 ⟨hCar_j', Or.inl hlt⟩)
        have heq_rw : rw_vec = sub24QPt (D_q.φ_inv (Cp.u j')) :=
          C.scaledEmbed_injOn hR4.le (Metric.ball_subset_closedBall hrw_b4)
            (Metric.ball_subset_closedBall (sub24_qPt_props hw2').2.2.2.2.2)
            (hj'Eq.trans hcore_j')
        have hs1 : s = 1 := by
          have hsqeq : s ^ 2 * cliffR0 ^ 2 = cliffR0 ^ 2 := by rw [← hrho_rw, heq_rw, hrho_eq_j']
          have hsq1 : s ^ 2 = 1 := by nlinarith only [hsqeq, sq_pos_of_pos cliffR0_pos]
          nlinarith only [hsq1, hs.1, hs.2]
        have hrw_eq_z0 : rw_vec = z₀ := by
          ext i; fin_cases i
          · change 1 + s * (‖euc4FstCLM z₀‖ - 1) = z₀ 0
            rw [hs1, one_mul, hz₀_props.1]; simp only [z₀, sub24QPt, Matrix.cons_val_zero]; ring
          · change (0 : ℝ) = z₀ 1; simp [z₀, sub24QPt]
          · change 1 + s * (‖euc4SndCLM z₀‖ - 1) = z₀ 2
            rw [hs1, one_mul, hz₀_props.2.1]; simp only [z₀, sub24QPt, Matrix.cons_val]; ring
          · change (0 : ℝ) = z₀ 3; simp [z₀, sub24QPt]
        have hcore_eq : W.core (uPt j') = W.core (uPt j) := by
          rw [hcore_j', hcore_j, ← heq_rw, hrw_eq_z0]
        exact hne (huPt_inj (hEx.body_own_core_inj l (uPt j') (uPt j) hCar_j' hcore_eq))
    let α₀ := (‖euc4FstCLM z₀‖ - ‖euc4SndCLM z₀‖) / cliffR0
    let γ₀ := ((‖euc4FstCLM z₀‖ - 1) + (‖euc4SndCLM z₀‖ - 1)) / cliffR0
    obtain ⟨t_s, hts_pos, hts_le, hts_16, hts_sub⟩ :=
      sub24_exists_t_sectorBoxOut_subset_open hz₀_rho hWsec_open hRay_sub_W
    let D_s : Set Euc4 := Metric.closedBall (DiffTop.cliffordParam 1 (0, 0)) t_s
    let S_out := C.scaledEmbed '' sub24CliffordSectorBoxOut t_s (α₀ - t_s) (α₀ + t_s) (γ₀ - t_s) (γ₀ + t_s) D_s
    have hlam_r : ((cliffR0 + 2 * t_s) / cliffR0) * (cliffR0 + t_s) ≤ 1 / 4 := by
      have hlam_le3 : (cliffR0 + 2 * t_s) / cliffR0 ≤ 3 := by
        rw [div_le_iff₀ cliffR0_pos]
        have hsq : (1 / 16 : ℝ) ^ 2 < (3 * cliffR0) ^ 2 := by rw [mul_pow, cliffR0_sq]; norm_num
        have h3 : (1 / 16 : ℝ) < 3 * cliffR0 := by nlinarith only [hsq, cliffR0_pos]
        linarith only [h3, hts_16]
      have hct : cliffR0 + t_s ≤ 1 / 16 := by linarith only [hts_pos, hts_16]
      nlinarith only [hlam_le3, hct, cliffR0_pos, hts_pos]
    have hlam_nn : 0 ≤ ((cliffR0 + 2 * t_s) / cliffR0) * (cliffR0 + t_s) :=
      mul_nonneg (div_nonneg (by linarith only [cliffR0_pos, hts_pos]) cliffR0_pos.le)
        (by linarith only [cliffR0_pos, hts_pos])
    have hSout_img : S_out ⊆ C.imgBall := by
      rintro _ ⟨z, hz, rfl⟩
      exact C.scaledEmbed_subset_imgBall hR4.le
        ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (sub24_cliffordSectorBox_subset_ball2 hlam_nn hlam_r hz)), rfl⟩
    have hSout_cl : IsClosed S_out :=
      ((isCompact_sub24CliffordSectorBox hlam_nn hlam_r
        Metric.isClosed_closedBall).image_of_continuousOn
          ((C.scaledEmbed_continuousOn hR4.le).mono fun _ hz =>
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (sub24_cliffordSectorBox_subset_ball2 hlam_nn hlam_r hz)))).isClosed
    have hSout_disj_K : Disjoint S_out K_sec_avoid := by
      rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hK; exact (hts_sub hz).2 hK
    -- Open interior of `sub24CliffordSectorBox` around `z₀`:
    let U_sec_euc : Set Euc4 :=
      {z : Euc4 | cliffRhoSq z < (cliffR0 + t_s) ^ 2 ∧
        (α₀ - t_s) * Real.sqrt (cliffRhoSq z) < ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ∧
        ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ < (α₀ + t_s) * Real.sqrt (cliffRhoSq z) ∧
        (γ₀ - t_s) * Real.sqrt (cliffRhoSq z) < (‖euc4FstCLM z‖ - 1) + (‖euc4SndCLM z‖ - 1) ∧
        (‖euc4FstCLM z‖ - 1) + (‖euc4SndCLM z‖ - 1) < (γ₀ + t_s) * Real.sqrt (cliffRhoSq z) ∧
        cliffDirPair z ∈ Metric.ball (DiffTop.cliffordParam 1 (0, 0)) t_s}
    have hUsec_open : IsOpen U_sec_euc := by
      have hV_open : IsOpen {z : Euc4 | cliffRhoSq z < (cliffR0 + t_s) ^ 2} :=
        isOpen_lt continuous_cliffRhoSq continuous_const
      have hV_nz : {z : Euc4 | cliffRhoSq z < (cliffR0 + t_s) ^ 2} ⊆
          {z : Euc4 | euc4FstCLM z ≠ 0 ∧ euc4SndCLM z ≠ 0} := fun z hz => by
        obtain ⟨h1, h2⟩ := sub24_cliffRhoSq_coord_bounds (by linarith [cliffR0_pos]) hz.le
        exact ⟨norm_pos_iff.mp (by linarith [(abs_le.mp h1).1]),
          norm_pos_iff.mp (by linarith [(abs_le.mp h2).1])⟩
      have hDir_open : IsOpen ({z : Euc4 | cliffRhoSq z < (cliffR0 + t_s) ^ 2} ∩
          cliffDirPair ⁻¹' Metric.ball (DiffTop.cliffordParam 1 (0, 0)) t_s) :=
        (continuousOn_cliffDirPair.mono hV_nz).isOpen_inter_preimage hV_open Metric.isOpen_ball
      have hsq_c : Continuous (fun z : Euc4 => Real.sqrt (cliffRhoSq z)) :=
        Real.continuous_sqrt.comp continuous_cliffRhoSq
      have hdiff_c : Continuous (fun z : Euc4 => ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖) :=
        euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm
      have hsum_c : Continuous (fun z : Euc4 => (‖euc4FstCLM z‖ - 1) + (‖euc4SndCLM z‖ - 1)) :=
        (euc4FstCLM.continuous.norm.sub continuous_const).add
          (euc4SndCLM.continuous.norm.sub continuous_const)
      have hEq : U_sec_euc = ({z : Euc4 | cliffRhoSq z < (cliffR0 + t_s) ^ 2} ∩
          cliffDirPair ⁻¹' Metric.ball (DiffTop.cliffordParam 1 (0, 0)) t_s) ∩
          (({z : Euc4 | (α₀ - t_s) * Real.sqrt (cliffRhoSq z) < ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖} ∩
            {z : Euc4 | ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ < (α₀ + t_s) * Real.sqrt (cliffRhoSq z)}) ∩
           ({z : Euc4 | (γ₀ - t_s) * Real.sqrt (cliffRhoSq z) < (‖euc4FstCLM z‖ - 1) + (‖euc4SndCLM z‖ - 1)} ∩
            {z : Euc4 | (‖euc4FstCLM z‖ - 1) + (‖euc4SndCLM z‖ - 1) < (γ₀ + t_s) * Real.sqrt (cliffRhoSq z)})) := by
        ext z
        exact ⟨fun h => ⟨⟨h.1, h.2.2.2.2.2⟩, ⟨h.2.1, h.2.2.1⟩, ⟨h.2.2.2.1, h.2.2.2.2.1⟩⟩,
          fun h => ⟨h.1.1, h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2, h.1.2⟩⟩
      rw [hEq]
      exact hDir_open.inter
        (((isOpen_lt (continuous_const.mul hsq_c) hdiff_c).inter
          (isOpen_lt hdiff_c (continuous_const.mul hsq_c))).inter
         ((isOpen_lt (continuous_const.mul hsq_c) hsum_c).inter
          (isOpen_lt hsum_c (continuous_const.mul hsq_c))))
    have hUsec_sub_b4 : U_sec_euc ⊆ Metric.ball (0 : Euc4) 4 := fun z hz =>
      Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (cliffRhoSq_lt_bounds (by linarith [cliffR0_pos]) (by linarith) hz.1.le).2.2.2.2
    have hUsecM_open : IsOpen (C.scaledEmbed '' U_sec_euc) :=
      sub24_scaledEmbed_image_isOpen C hR4 hUsec_open hUsec_sub_b4
    have hz₀_in_Usec : gW (Cp.u j, 0) ∈ C.scaledEmbed '' U_sec_euc := by
      rw [show gW (Cp.u j, 0) = W.core (uPt j) from hgW_core (uPt j), hcore_j]
      refine ⟨z₀, ?_, rfl⟩
      have hsqz : Real.sqrt (cliffRhoSq z₀) = cliffR0 := by rw [hz₀_rho, Real.sqrt_sq cliffR0_pos.le]
      refine ⟨by rw [hz₀_rho]; nlinarith only [cliffR0_pos, hts_pos], ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsqz]; dsimp only [α₀]; rw [sub_mul, div_mul_cancel₀ _ cliffR0_pos.ne']; linarith [mul_pos hts_pos cliffR0_pos]
      · rw [hsqz]; dsimp only [α₀]; rw [add_mul, div_mul_cancel₀ _ cliffR0_pos.ne']; linarith [mul_pos hts_pos cliffR0_pos]
      · rw [hsqz]; dsimp only [γ₀]; rw [sub_mul, div_mul_cancel₀ _ cliffR0_pos.ne']; linarith [mul_pos hts_pos cliffR0_pos]
      · rw [hsqz]; dsimp only [γ₀]; rw [add_mul, div_mul_cancel₀ _ cliffR0_pos.ne']; linarith [mul_pos hts_pos cliffR0_pos]
      · rw [hz₀_props.2.2.2.2.1]; exact Metric.mem_ball_self hts_pos
    obtain ⟨δ_s0, ρ_s, hδs0_pos, hρs_pos, hSec_ok⟩ :=
      sub24_exists_rad_in_open_at_pt hgW_cont hUsecM_open hz₀_in_Usec
    have huj_lt716 : ‖Cp.u j‖ < 7 / 16 := mem_ball_zero_iff.mp (hDq_sub (hDq_cov (uPt j) hj3.1).1)
    let δ_s : ℝ := min δ_s0 ((7 / 16 - ‖Cp.u j‖) / 2)
    have hδs_pos' : 0 < δ_s := lt_min hδs0_pos (by linarith)
    refine ⟨t_s, α₀ - t_s, α₀ + t_s, γ₀ - t_s, γ₀ + t_s, D_s, hts_pos, hts_16,
      Metric.isClosed_closedBall, hSout_img, hSout_cl, ?_, ?_, ?_, ?_, ?_, δ_s, ρ_s, hδs_pos', hρs_pos, ?_⟩
    · exact hSout_disj_K.mono_right fun _ h => by
        rcases h with (h1 | h2) | h3
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3))))
    · exact hSout_disj_K.mono_right fun _ h => Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact hSout_disj_K.mono_right fun _ h => Or.inl (Or.inl (Or.inr h))
    · exact hSout_disj_K.mono_right fun _ h => Or.inl (Or.inr h)
    · intro j' hne hNot2 hmem
      exact Set.disjoint_left.mp hSout_disj_K hmem (Or.inr ⟨j', hne, hNot2, rfl⟩)
    · intro u w hu hw
      have hu_lt716 : ‖u‖ < 7 / 16 := by
        have htri : ‖u‖ ≤ ‖Cp.u j‖ + ‖u - Cp.u j‖ := by
          calc ‖u‖ = ‖Cp.u j + (u - Cp.u j)‖ := by abel_nf
            _ ≤ _ := norm_add_le _ _
        have : δ_s ≤ (7 / 16 - ‖Cp.u j‖) / 2 := min_le_right _ _
        linarith
      refine ⟨hu_lt716, ?_⟩
      rcases hSec_ok u w (hu.trans (min_le_left _ _)) hw with ⟨z, hz, hzEq⟩
      exact ⟨z, ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.1.le, hz.2.2.2.2.1.le,
        Metric.ball_subset_closedBall hz.2.2.2.2.2⟩, hzEq⟩
  -- Package `S_out_union` over all Case-3 punctures `j`:
  let J3 := {j : Fin Cp.g // isCase3 j}
  choose t_s a_s b_s c_s d_s D_s hts0 hts16 hDs_cl hSout_img hSout_cl hSout_stat
    hSout_fw hSout_col hSout_outDq hSout_oth δ_s ρ_s hδs0 hρs0 hSec_in
    using fun x : J3 => hSec_ex x.1 x.2
  let S_out_of : J3 → Set M := fun x =>
    C.scaledEmbed '' sub24CliffordSectorBoxOut (t_s x) (a_s x) (b_s x) (c_s x) (d_s x) (D_s x)
  let S_out_union : Set M := ⋃ x : J3, S_out_of x
  have hSoutU_img : S_out_union ⊆ C.imgBall := Set.iUnion_subset hSout_img
  have hSoutU_cl : IsClosed S_out_union := isClosed_iUnion_of_finite hSout_cl
  have hSoutU_fw : ∀ m : Qv.Q.S.κ, m ≠ l → Disjoint S_out_union (Set.range (Qv.Q.S.whitney m).core) :=
    fun m hml => Set.disjoint_iUnion_left.mpr fun x =>
      (hSout_fw x).mono_right (Set.subset_iUnion (fun k : {k : Qv.Q.S.κ // k ≠ l} =>
        Set.range (Qv.Q.S.whitney k.1).core) ⟨m, hml⟩)
  have hSoutU_col : ∀ m : Qv.Q.S.κ, Disjoint S_out_union (Set.range (Qv.Q.S.outerCollar m).collarMap) :=
    fun m => Set.disjoint_iUnion_left.mpr fun x =>
      (hSout_col x).mono_right (Set.subset_iUnion (fun k => Set.range (Qv.Q.S.outerCollar k).collarMap) m)
  have hSoutU_lt716 : ∀ x : ClosedD2, W.core x ∈ S_out_union → ‖(x : Euc 2)‖ < 7 / 16 := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨j3, hj3⟩
    have hxDq : x.1 ∈ D_q.openImg := by
      by_contra hnot
      exact Set.disjoint_left.mp (hSout_outDq j3) hj3 ⟨x, hnot, rfl⟩
    exact mem_ball_zero_iff.mp (hDq_sub hxDq)
  -- 6. Per-puncture radii `(δ_punc j, ρ_punc j)` for `hNar_punc_dichot`, Cases 1/2/3, and sector avoidance:
  have hUcar_open : IsOpen (C.scaledEmbed '' {z : Euc4 | cliffRhoSq z < cliffR0 ^ 2}) :=
    sub24_scaledEmbed_image_isOpen C hR4 (isOpen_lt continuous_cliffRhoSq continuous_const)
      fun z hz => Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hz.le).2.2.2.2
  have hUcar_sub : C.scaledEmbed '' {z : Euc4 | cliffRhoSq z < cliffR0 ^ 2} ⊆ Qv.swarmClosedTorusCarrier l := by
    rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift l]
    rintro _ ⟨z, hz, rfl⟩; exact ⟨z, show cliffRhoSq z ≤ cliffR0 ^ 2 from le_of_lt hz, rfl⟩
  have hCarBox_cl : IsClosed (Qv.swarmClosedTorusCarrier l ∪ boxSpec.B_box) :=
    (Qv.swarm_closed_torus_carrier_compact l).isClosed.union boxSpec.B_box_isClosed
  have hPunc_rads : ∀ j : Fin Cp.g,
      ∃ (δ_j ρ_j : ℝ), 0 < δ_j ∧ 0 < ρ_j ∧
        (Metric.closedBall (Cp.u j) δ_j ⊆ D_nar.disc ∨ Disjoint D_nar.disc (Metric.closedBall (Cp.u j) δ_j)) ∧
        (W.core (uPt j) ∉ Qv.swarmClosedTorusCarrier l → Disjoint D_nar.disc (Metric.closedBall (Cp.u j) δ_j)) ∧
        (isCase2 j → ∀ u w : Euc 2, ‖u - Cp.u j‖ ≤ δ_j → ‖w‖ ≤ ρ_j →
          ‖u‖ < 7 / 16 ∧ gW (u, w) ∈ Qv.swarmClosedTorusCarrier l ∪ boxSpec.B_box) ∧
        (W.core (uPt j) ∉ Qv.swarmClosedTorusCarrier l → ∀ u w : Euc 2, ‖u - Cp.u j‖ ≤ δ_j → ‖w‖ ≤ ρ_j →
          gW (u, w) ∉ Qv.swarmClosedTorusCarrier l ∪ boxSpec.B_box) ∧
        (∀ x : J3, x.1 = j → δ_j ≤ δ_s x ∧ ρ_j ≤ ρ_s x) ∧
        (¬ isCase2 j → ∀ x : J3, x.1 ≠ j →
          ∀ u w : Euc 2, ‖u - Cp.u j‖ ≤ δ_j → ‖w‖ ≤ ρ_j → gW (u, w) ∉ S_out_of x) := by
    intro j
    -- (a) `D_nar` dichotomy radius `δ_nar`:
    have hNar_d : ∃ δ_n : ℝ, 0 < δ_n ∧
        (Metric.closedBall (Cp.u j) δ_n ⊆ D_nar.disc ∨ Disjoint D_nar.disc (Metric.closedBall (Cp.u j) δ_n)) ∧
        (W.core (uPt j) ∉ Qv.swarmClosedTorusCarrier l → Disjoint D_nar.disc (Metric.closedBall (Cp.u j) δ_n)) := by
      rcases hNar_dodge j with hIn | hOut
      · obtain ⟨r₀, hr0, hrsub⟩ := Metric.isOpen_iff.mp hNar_open_ball1 (Cp.u j) hIn
        refine ⟨r₀ / 2, half_pos hr0, Or.inl fun u hu => ?_, fun hNotCar => False.elim ?_⟩
        · rcases hrsub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hu) (by linarith))) with
            ⟨v, hv, rfl⟩
          exact ⟨v, Metric.ball_subset_closedBall hv, rfl⟩
        · have hmemD : Cp.u j ∈ D_nar.disc := by
            rcases hIn with ⟨v, hv, hve⟩; exact ⟨v, Metric.ball_subset_closedBall hv, hve⟩
          have hbox : W.core (uPt j) ∈ boxSpec.B_box := by
            rw [← hgW_core (uPt j)]; exact hUbox_sub_box (hNar_in_Ubox _ hmemD)
          exact Set.disjoint_left.mp hBout_disj_Kbox (boxSpec.B_box_sub_B_out hbox)
            (Or.inr ⟨j, rfl, Or.inl hNotCar⟩)
      · obtain ⟨r₀, hr0, hrsub⟩ := Metric.isOpen_iff.mp hNar_cpt.isClosed.isOpen_compl (Cp.u j) hOut
        have hdisj : Disjoint D_nar.disc (Metric.closedBall (Cp.u j) (r₀ / 2)) := by
          rw [Set.disjoint_right]; intro u hu
          exact hrsub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hu) (by linarith)))
        exact ⟨r₀ / 2, half_pos hr0, Or.inr hdisj, fun _ => hdisj⟩
    obtain ⟨δ_n, hδn0, hδn_dich, hδn_nc⟩ := hNar_d
    -- (b) Case 1 / Case 2 / Case 3 radius `(δ_c, ρ_c)`:
    have hCase_r : ∃ δ_c ρ_c : ℝ, 0 < δ_c ∧ 0 < ρ_c ∧
        (isCase2 j → ∀ u w : Euc 2, ‖u - Cp.u j‖ ≤ δ_c → ‖w‖ ≤ ρ_c →
          ‖u‖ < 7 / 16 ∧ gW (u, w) ∈ Qv.swarmClosedTorusCarrier l ∪ boxSpec.B_box) ∧
        (W.core (uPt j) ∉ Qv.swarmClosedTorusCarrier l → ∀ u w : Euc 2, ‖u - Cp.u j‖ ≤ δ_c → ‖w‖ ≤ ρ_c →
          gW (u, w) ∉ Qv.swarmClosedTorusCarrier l ∪ boxSpec.B_box) ∧
        (∀ x : J3, x.1 = j → δ_c ≤ δ_s x ∧ ρ_c ≤ ρ_s x) := by
      rcases hTrich j with hNotCar | hC2 | hC3
      · have hnotCB : gW (Cp.u j, 0) ∉ Qv.swarmClosedTorusCarrier l ∪ boxSpec.B_box := by
          rw [show gW (Cp.u j, 0) = W.core (uPt j) from hgW_core (uPt j)]
          rintro (hCar | hBox)
          · exact hNotCar hCar
          · exact Set.disjoint_left.mp hBout_disj_Kbox (boxSpec.B_box_sub_B_out hBox)
              (Or.inr ⟨j, rfl, Or.inl hNotCar⟩)
        obtain ⟨δ_e, ρ_e, hδe0, hρe0, hExt⟩ :=
          sub24_exists_rad_in_open_at_pt hgW_cont hCarBox_cl.isOpen_compl hnotCB
        exact ⟨δ_e, ρ_e, hδe0, hρe0, fun hc2 => False.elim (hNotCar hc2.1),
          fun _ u w hu hw => hExt u w hu hw, fun x hx => False.elim (hNotCar (hx ▸ x.2.1))⟩
      · obtain ⟨hw2, hcore_j, _⟩ := huPt_model j hC2.1
        have huj_lt716 : ‖Cp.u j‖ < 7 / 16 := mem_ball_zero_iff.mp (hDq_sub (hDq_cov (uPt j) hC2.1).1)
        have hIn_open : gW (Cp.u j, 0) ∈
            (C.scaledEmbed '' {z : Euc4 | cliffRhoSq z < cliffR0 ^ 2}) ∪ (C.scaledEmbed '' U_box_euc) := by
          rw [show gW (Cp.u j, 0) = W.core (uPt j) from hgW_core (uPt j), hcore_j]
          rcases hC2.2 with hlt | ⟨hnn, hlt_y⟩
          · exact Or.inl ⟨sub24QPt (D_q.φ_inv (Cp.u j)), hlt, rfl⟩
          · right
            have hprops := sub24_qPt_props hw2
            refine ⟨sub24QPt (D_q.φ_inv (Cp.u j)), ?_, rfl⟩
            have hrho_le := (huPt_model j hC2.1).2.2
            refine ⟨lt_of_le_of_lt hrho_le (by nlinarith only [cliffR0_pos, htbox_pos]), ?_, ?_, ?_⟩
            · rw [hprops.2.2.2.1]; change -t_box < diffJ j; linarith only [hnn, htbox_pos]
            · rw [hprops.2.2.2.1]; exact hlt_y
            · rw [hprops.2.2.2.2.1]; exact Metric.mem_ball_self htbox_pos
        obtain ⟨δ_i0, ρ_i, hδi0, hρi0, hInt⟩ :=
          sub24_exists_rad_in_open_at_pt hgW_cont (hUcar_open.union hUboxM_open) hIn_open
        let δ_i : ℝ := min δ_i0 ((7 / 16 - ‖Cp.u j‖) / 2)
        refine ⟨δ_i, ρ_i, lt_min hδi0 (by linarith), hρi0, fun _ u w hu hw => ?_,
          fun hnc => False.elim (hnc hC2.1), fun x hx => False.elim ?_⟩
        · have hu_lt : ‖u‖ < 7 / 16 := by
            have htri : ‖u‖ ≤ ‖Cp.u j‖ + ‖u - Cp.u j‖ := by
              calc ‖u‖ = ‖Cp.u j + (u - Cp.u j)‖ := by abel_nf
                _ ≤ _ := norm_add_le _ _
            have : δ_i ≤ (7 / 16 - ‖Cp.u j‖) / 2 := min_le_right _ _
            linarith
          refine ⟨hu_lt, ?_⟩
          rcases hInt u w (hu.trans (min_le_left _ _)) hw with h1 | h2
          · exact Or.inl (hUcar_sub h1)
          · exact Or.inr (hUbox_sub_box h2)
        · have hx3 : isCase3 j := hx ▸ x.2
          rcases hC2.2 with hlt | ⟨hnn, hlt_y⟩
          · exact ne_of_lt hlt hx3.2.1
          · rcases hx3.2.2 with hneg | hgt <;> linarith
      · let xj : J3 := ⟨j, hC3⟩
        refine ⟨δ_s xj, ρ_s xj, hδs0 xj, hρs0 xj, fun hc2 => False.elim ?_,
          fun hnc => False.elim (hnc hC3.1), fun x hx => ?_⟩
        · rcases hc2.2 with hlt | ⟨hnn, hlt_y⟩
          · exact ne_of_lt hlt hC3.2.1
          · rcases hC3.2.2 with hneg | hgt <;> linarith
        · have hxeq : x = xj := Subtype.ext hx
          rw [hxeq]; exact ⟨le_rfl, le_rfl⟩
    obtain ⟨δ_c, ρ_c, hδc0, hρc0, hC2_ok, hC1_ok, hC3_ok⟩ := hCase_r
    -- (c) Avoidance of all other `S_out_of x` (`x.1 ≠ j`) when `¬ isCase2 j`:
    have hAvoid_other : ∃ δ_a ρ_a : ℝ, 0 < δ_a ∧ 0 < ρ_a ∧
        (¬ isCase2 j → ∀ x : J3, x.1 ≠ j →
          ∀ u w : Euc 2, ‖u - Cp.u j‖ ≤ δ_a → ‖w‖ ≤ ρ_a → gW (u, w) ∉ S_out_of x) := by
      by_cases hC2 : isCase2 j
      · exact ⟨1, 1, one_pos, one_pos, fun hnot => False.elim (hnot hC2)⟩
      · let K_othS : Set M := ⋃ x : {x : J3 // x.1 ≠ j}, S_out_of x.1
        have hKothS_cl : IsClosed K_othS := isClosed_iUnion_of_finite fun x => hSout_cl x.1
        have hnot_in : gW (Cp.u j, 0) ∉ K_othS := by
          rw [show gW (Cp.u j, 0) = W.core (uPt j) from hgW_core (uPt j)]
          intro hmem
          rcases Set.mem_iUnion.mp hmem with ⟨⟨x, hne⟩, hx⟩
          exact hSout_oth x j hne.symm hC2 hx
        obtain ⟨δ_a, ρ_a, hδa0, hρa0, hA_ok⟩ :=
          sub24_exists_rad_in_open_at_pt hgW_cont hKothS_cl.isOpen_compl hnot_in
        exact ⟨δ_a, ρ_a, hδa0, hρa0, fun _ x hne u w hu hw hmem =>
          hA_ok u w hu hw (Set.mem_iUnion.mpr ⟨⟨x, hne⟩, hmem⟩)⟩
    obtain ⟨δ_a, ρ_a, hδa0, hρa0, hA_ok⟩ := hAvoid_other
    let δ_j := min (min δ_n δ_c) δ_a
    let ρ_j := min ρ_c ρ_a
    have hδj_le_n : δ_j ≤ δ_n := (min_le_left _ _).trans (min_le_left _ _)
    have hδj_le_c : δ_j ≤ δ_c := (min_le_left _ _).trans (min_le_right _ _)
    have hδj_le_a : δ_j ≤ δ_a := min_le_right _ _
    refine ⟨δ_j, ρ_j, lt_min (lt_min hδn0 hδc0) hδa0, lt_min hρc0 hρa0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hδn_dich with hSub | hDisj
      · exact Or.inl ((Metric.closedBall_subset_closedBall hδj_le_n).trans hSub)
      · exact Or.inr (hDisj.mono_right (Metric.closedBall_subset_closedBall hδj_le_n))
    · intro hnc
      exact (hδn_nc hnc).mono_right (Metric.closedBall_subset_closedBall hδj_le_n)
    · intro hc2 u w hu hw
      exact hC2_ok hc2 u w (hu.trans hδj_le_c) (hw.trans (min_le_left _ _))
    · intro hnc u w hu hw
      exact hC1_ok hnc u w (hu.trans hδj_le_c) (hw.trans (min_le_left _ _))
    · intro x hx
      exact ⟨hδj_le_c.trans (hC3_ok x hx).1, (min_le_left _ _).trans (hC3_ok x hx).2⟩
    · intro hnot2 x hne u w hu hw
      exact hA_ok hnot2 x hne u w (hu.trans hδj_le_a) (hw.trans (min_le_right _ _))
  choose δ_cap ρ_punc hδcap_pos hρpunc_pos hNar_dich hNar_nc hC2_all hC1_all hC3_all hAvoid_all
    using hPunc_rads
  -- Uniform corner thinning cap `ρ_cap > 0`:
  let ρ_fin : ℝ :=
    if h : (Finset.univ : Finset (Fin Cp.g)).Nonempty then
      (Finset.univ.image ρ_punc).min' (h.image _)
    else 1
  have hρfin_pos : 0 < ρ_fin := by
    dsimp only [ρ_fin]; split_ifs with h
    · rw [Finset.lt_min'_iff]; rintro _ hm
      rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩; exact hρpunc_pos j
    · exact one_pos
  have hρfin_le : ∀ j : Fin Cp.g, ρ_fin ≤ ρ_punc j := fun j => by
    have hne : (Finset.univ : Finset (Fin Cp.g)).Nonempty := ⟨j, Finset.mem_univ j⟩
    dsimp only [ρ_fin]; simp only [hne, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let ρ_cap : ℝ := min (min ((2 / 3 : ℝ) * ρ_box) (min ρ_sh ρ_neck)) ρ_fin
  have hρcap_pos : 0 < ρ_cap :=
    lt_min (lt_min (by positivity) (lt_min hρsh_pos hρneck_pos)) hρfin_pos
  have hρcap_box : ρ_cap * (1 + 2 * (1 / 4 : ℝ)) ≤ ρ_box := by
    have h1 : ρ_cap ≤ (2 / 3 : ℝ) * ρ_box := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hρcap_sh : ρ_cap ≤ ρ_sh := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρcap_neck : ρ_cap ≤ ρ_neck := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hρcap_punc : ∀ j : Fin Cp.g, ρ_cap ≤ ρ_punc j := fun j =>
    (min_le_right _ _).trans (hρfin_le j)
  exact ⟨{
    boxSpec := boxSpec
    hBout_disj_sph := hBout_disj_sph
    hBout_disj_forWhit := hBout_disj_forWhit
    hBout_disj_col := hBout_disj_col
    hBox_core_lt716 := hBox_core_lt716
    D_nar := D_nar
    hNar_sub := hNar_sub
    r_nar := r_nar
    ε_box := 1 / 4
    hrnar0 := hrnar0
    hεbox0 := by norm_num
    hx_not_Bnar := hx_not_Bnar
    S_out_union := S_out_union
    hSout_sub_img := hSoutU_img
    hSout_cl := hSoutU_cl
    hSout_disj_forWhit := hSoutU_fw
    hSout_disj_col := hSoutU_col
    hSout_core_lt716 := hSoutU_lt716
    ρ_cap := ρ_cap
    hρ_cap := hρcap_pos
    δ_cap := δ_cap
    hδ_cap := hδcap_pos
    hNar_in_box_ext := fun u hu =>
      ⟨(hNar_in_box_ext_raw u hu).1, fun w hw =>
        (hNar_in_box_ext_raw u hu).2 w (hw.trans hρcap_box)⟩
    hOutside_nar_ext := fun u hu716 huNot w hw => by
      rintro (hSh | hNk)
      · have huNotB1 : u ∉ D_nar.φ '' Metric.ball (0 : Euc 2) 1 := fun ⟨v, hv, hve⟩ =>
          huNot ⟨v, Metric.ball_subset_closedBall hv, hve⟩
        exact hρsh_ok u ⟨mem_closedBall_zero_iff.mpr hu716, huNotB1⟩ w (hw.trans hρcap_sh) hSh
      · exact hρneck_ok u hu716 huNot w (hw.trans hρcap_neck) hNk
    hNar_punc_dichot := hNar_dich
    hNar_disj_notCar := hNar_nc
    puncClass := fun j => by
      rcases hTrich j with hNotCar | hC2 | hC3
      · exact Or.inr (Or.inl fun u hu w hw => hC1_all j hNotCar u w hu (hw.trans (hρcap_punc j)))
      · exact Or.inl fun u hu =>
          ⟨(hC2_all j hC2 u 0 hu (by rw [norm_zero]; exact (hρpunc_pos j).le)).1,
           fun w hw => (hC2_all j hC2 u w hu (hw.trans (hρcap_punc j))).2⟩
      · right; right
        let xj : J3 := ⟨j, hC3⟩
        refine ⟨t_s xj, a_s xj, b_s xj, c_s xj, d_s xj, D_s xj,
          hts0 xj, hts16 xj, hDs_cl xj, Set.subset_iUnion S_out_of xj, ?_, hSout_stat xj, ?_⟩
        · intro u hu
          refine ⟨(hSec_in xj u 0 (hu.trans (hC3_all j xj rfl).1)
              (by rw [norm_zero]; exact (hρs0 xj).le)).1,
            fun w hw => (hSec_in xj u w (hu.trans (hC3_all j xj rfl).1)
              ((hw.trans (hρcap_punc j)).trans (hC3_all j xj rfl).2)).2⟩
        · intro j' hne hNotA u hu w hw
          have hNot2 : ¬ isCase2 j' := fun hc2 =>
            hNotA fun u' hu' =>
              ⟨(hC2_all j' hc2 u' 0 hu' (by rw [norm_zero]; exact (hρpunc_pos j').le)).1,
               fun w' hw' => (hC2_all j' hc2 u' w' hu' (hw'.trans (hρcap_punc j'))).2⟩
          exact hAvoid_all j' hNot2 xj hne.symm u w hu (hw.trans (hρcap_punc j'))
  }⟩

end CornerPreData

/-! ## Section 3: Global Pre-Stage-1 Narrow-Shell Bundle -/

section GlobalPreBundle

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Global pre-Stage-1 narrow-shell bundle constructed before `S1` exists, supplying
Pass-0 boxes, explicit `C^∞` narrow slab-discs, per-label closed obstacles `Z_for`,
and thinning/puncture caps `(ρ_cap, δ_cap)` for `Sub24Prot_02C2` and `Sub24_06D3`. -/
structure Sub24PreS1NarrowBundle
    {η η_sph : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {starSet : Qv.Q.S.κ → Set M}
    (Z_bdry : Set M)
    (sph₀ : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOneGen η_sph (starSet m) Qv hLift m) : Type where
  boxSpec : ∀ l : Qv.Q.S.κ, Sub24Pass0BoxSpec Qv Z_bdry l
  hBout_disj_sph : ∀ l m : Qv.Q.S.κ, Disjoint (boxSpec l).B_out (Set.range (sph₀ m).sphere.core)
  D_nar : Qv.Q.S.κ → EmbeddedDisc2D
  hNar_sub : ∀ l, (D_nar l).disc ⊆ Metric.ball (0 : Euc 2) (7 / 16)
  r_nar : Qv.Q.S.κ → ℝ
  ε_box : Qv.Q.S.κ → ℝ
  hrnar0 : ∀ l, 0 < r_nar l
  hεbox0 : ∀ l, 0 < ε_box l
  hx_not_Bnar : ∀ l, (sph₀ l).x_hit.1 ∉ (D_nar l).disc
  Z_for : Qv.Q.S.κ → Set M
  hZfor_cl : ∀ k, IsClosed (Z_for k)
  hZfor_whit : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) (Z_for k)
  hZfor_col : ∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) (Z_for k)
  ρ_cap : Qv.Q.S.κ → ℝ
  hρ_cap : ∀ k, 0 < ρ_cap k
  δ_cap : ∀ k : Qv.Q.S.κ, Fin (SwarmV5.swarmS1Choice Qv k).g → ℝ
  hδ_cap : ∀ k j, 0 < δ_cap k j
  hForBox_sub_Zfor : ∀ l m : Qv.Q.S.κ, m ≠ l → (boxSpec m).B_box ⊆ Z_for l
  hForCar_sub_Zfor : ∀ l m : Qv.Q.S.κ, m ≠ l → Qv.swarmClosedTorusCarrier m ⊆ Z_for l
  hBandCar_sub_Zfor : ∀ l,
    ((Qv.Q.S.whitney l).framing '' {p : StandardHandle | (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∩
      (Qv.swarmClosedTorusCarrier l ∪ (boxSpec l).B_box ∪
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l) ⊆ Z_for l
  hNar_in_box_ext : ∀ l (u : Euc 2), Metric.infDist u (D_nar l).disc ≤ 2 * r_nar l →
    ‖u‖ < 7 / 16 ∧
    ∀ w : Euc 2, ‖w‖ ≤ ρ_cap l * (1 + 2 * ε_box l) →
      (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, w)) ∈ (boxSpec l).B_box
  hOutside_nar_ext : ∀ l (u : Euc 2), ‖u‖ ≤ 7 / 16 → u ∉ (D_nar l).disc →
    ∀ w : Euc 2, ‖w‖ ≤ ρ_cap l →
      (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, w)) ∉
        ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24ModelNarrowClosedShellC (1 / 256)) ∪
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l
  hNar_punc_dichot : ∀ l (j : Fin (SwarmV5.swarmS1Choice Qv l).g),
    Metric.closedBall ((SwarmV5.swarmS1Choice Qv l).u j) (δ_cap l j) ⊆ (D_nar l).disc ∨
    Disjoint (D_nar l).disc (Metric.closedBall ((SwarmV5.swarmS1Choice Qv l).u j) (δ_cap l j))
  hNar_disj_notCar : ∀ l (j : Fin (SwarmV5.swarmS1Choice Qv l).g),
    (Qv.Q.S.whitney l).core ⟨(SwarmV5.swarmS1Choice Qv l).u j,
      mem_closedBall_zero_iff.mpr (by
        linarith [(SwarmV5.swarmS1Choice Qv l).half j,
          (SwarmV5.swarmS1Choice Qv l).radiusMax_pos j])⟩ ∉ Qv.swarmClosedTorusCarrier l →
    Disjoint (D_nar l).disc (Metric.closedBall ((SwarmV5.swarmS1Choice Qv l).u j) (δ_cap l j))
  puncClass : ∀ l (j : Fin (SwarmV5.swarmS1Choice Qv l).g),
    (∀ u : Euc 2, ‖u - (SwarmV5.swarmS1Choice Qv l).u j‖ ≤ δ_cap l j →
      ‖u‖ < 7 / 16 ∧
      ∀ w : Euc 2, ‖w‖ ≤ ρ_cap l →
        (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, w)) ∈
          Qv.swarmClosedTorusCarrier l ∪ (boxSpec l).B_box)
    ∨
    (∀ u : Euc 2, ‖u - (SwarmV5.swarmS1Choice Qv l).u j‖ ≤ δ_cap l j →
      ∀ w : Euc 2, ‖w‖ ≤ ρ_cap l →
        (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, w)) ∉
          Qv.swarmClosedTorusCarrier l ∪ (boxSpec l).B_box)
    ∨
    (∃ (ε_s a b c d : ℝ) (D_dir : Set Euc4),
      0 < ε_s ∧ cliffR0 + 2 * ε_s ≤ 1 / 16 ∧ IsClosed D_dir ∧
      (∀ u : Euc 2, ‖u - (SwarmV5.swarmS1Choice Qv l).u j‖ ≤ δ_cap l j →
        ‖u‖ < 7 / 16 ∧
        ∀ w : Euc 2, ‖w‖ ≤ ρ_cap l →
          (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, w)) ∈
            (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordSectorBox (cliffR0 + ε_s) a b c d D_dir) ∧
      Disjoint
        ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordSectorBoxOut ε_s a b c d D_dir)
        (sub24BodyNeckObsWithoutCarrier Qv l ∪ (boxSpec l).B_box_ann ∪ Z_bdry) ∧
      (∀ l' : Qv.Q.S.κ, l' ≠ l →
        (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordSectorBoxOut ε_s a b c d D_dir ⊆ Z_for l') ∧
      (((Qv.Q.S.whitney l).framing '' {p : StandardHandle | (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∩
        ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordSectorBoxOut ε_s a b c d D_dir) ⊆ Z_for l) ∧
      (∀ j' : Fin (SwarmV5.swarmS1Choice Qv l).g, j' ≠ j →
        (¬ ∀ u : Euc 2, ‖u - (SwarmV5.swarmS1Choice Qv l).u j'‖ ≤ δ_cap l j' →
            ‖u‖ < 7 / 16 ∧
            ∀ w : Euc 2, ‖w‖ ≤ ρ_cap l →
              (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, w)) ∈
                Qv.swarmClosedTorusCarrier l ∪ (boxSpec l).B_box) →
        ∀ u : Euc 2, ‖u - (SwarmV5.swarmS1Choice Qv l).u j'‖ ≤ δ_cap l j' →
          ∀ w : Euc 2, ‖w‖ ≤ ρ_cap l →
            (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, w)) ∉
              (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordSectorBoxOut ε_s a b c d D_dir))

/-- **Unconditional Pre-Stage-1 Narrow-Shell Bundle Factory (`sub24_exists_preS1_narrowBundle`)**. -/
theorem sub24_exists_preS1_narrowBundle
    {η η_sph : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra η P Qv hLift)
    {starSet : Qv.Q.S.κ → Set M}
    {Z_bdry : Set M} (hZbdry_cl : IsClosed Z_bdry)
    (hZbdry_whit : ∀ k : Qv.Q.S.κ, Disjoint Z_bdry (Set.range (Qv.Q.S.whitney k).core))
    (sph₀ : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOneGen η_sph (starSet m) Qv hLift m)
    (hSphUnion_cl : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (sph₀ m).sphere.core)) :
    Nonempty (Sub24PreS1NarrowBundle Qv hLift Z_bdry sph₀) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let D : ∀ l : Qv.Q.S.κ, Sub24CornerPreData Qv hLift Z_bdry sph₀ l :=
    fun l => Classical.choice (sub24_exists_cornerPreData Qv hLift hEx hZbdry_cl hZbdry_whit sph₀ hSphUnion_cl l)
  let Z_band (l : Qv.Q.S.κ) : Set M :=
    ((Qv.Q.S.whitney l).framing '' {p : StandardHandle | (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∩
      (Qv.swarmClosedTorusCarrier l ∪ (D l).boxSpec.B_box ∪
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l ∪ (D l).S_out_union)
  let Z_for_piece (m : Qv.Q.S.κ) : Set M :=
    Qv.swarmClosedTorusCarrier m ∪ (D m).boxSpec.B_box ∪ (D m).S_out_union
  let Z_for (l : Qv.Q.S.κ) : Set M :=
    Z_band l ∪ ⋃ m : {m : Qv.Q.S.κ // m ≠ l}, Z_for_piece m.1
  have hCar_sub_img (m : Qv.Q.S.κ) : Qv.swarmClosedTorusCarrier m ⊆ (Qv.Q.cornerChart m).chart.imgBall := by
    rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift m]
    rintro _ ⟨z, hz, rfl⟩
    exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hz).2.2.2.2), rfl⟩
  have hZpiece_sub_img (m : Qv.Q.S.κ) : Z_for_piece m ⊆ (Qv.Q.cornerChart m).chart.imgBall :=
    Set.union_subset (Set.union_subset (hCar_sub_img m) (D m).boxSpec.B_box_sub_imgBall)
      (D m).hSout_sub_img
  have hZpiece_cl (m : Qv.Q.S.κ) : IsClosed (Z_for_piece m) :=
    ((Qv.swarm_closed_torus_carrier_compact m).isClosed.union (D m).boxSpec.B_box_isClosed).union
      (D m).hSout_cl
  have hZfor_cl (l : Qv.Q.S.κ) : IsClosed (Z_for l) := by
    have hBand_cl : IsClosed (Z_band l) := by
      have hFr_cpt : IsCompact ((Qv.Q.S.whitney l).framing '' {p : StandardHandle | (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) :=
        ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact).image
          (Qv.Q.S.whitney l).framing.continuous
      exact hFr_cpt.isClosed.inter
        ((((Qv.swarm_closed_torus_carrier_compact l).isClosed.union (D l).boxSpec.B_box_isClosed).union
          (sub24_exactNeckAndSlab_isClosed Qv l)).union (D l).hSout_cl)
    have hLF : LocallyFinite fun m : {m : Qv.Q.S.κ // m ≠ l} => Z_for_piece m.1 :=
      (hEx.toFull.cornerChart_lf.comp_injective Subtype.val_injective).subset fun m => hZpiece_sub_img m.1
    exact hBand_cl.union (hLF.isClosed_iUnion fun m => hZpiece_cl m.1)
  have hZfor_whit (l : Qv.Q.S.κ) : Disjoint (Set.range (Qv.Q.S.whitney l).core) (Z_for l) := by
    rw [Set.disjoint_left]
    rintro y ⟨x, rfl⟩ (⟨⟨p, hp716, hpEq⟩, hOwn⟩ | hFor)
    · have hp_ge : (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := hp716
      by_cases hp2 : (p.2 : Euc 2) = 0
      · have hp_core : (Qv.Q.S.whitney l).core p.1 = (Qv.Q.S.whitney l).core x := by
          have : p = (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hp2)
          rw [← hpEq]; change (Qv.Q.S.whitney l).framing (p.1, ⟨0, _⟩) = _; rw [← this]
        rw [← hp_core] at hOwn
        have hlt716 : ‖(p.1 : Euc 2)‖ < 7 / 16 := by
          rcases hOwn with ((hCar | hBox) | hNS) | hSec
          · obtain ⟨D_q, hDq_sub, _, hDq_cov, _⟩ := hEx.body_quarter_chart l
            exact mem_ball_zero_iff.mp (hDq_sub (hDq_cov p.1 hCar).1)
          · exact (D l).hBox_core_lt716 p.1 hBox
          · obtain ⟨x₀, _, ρ_g, a_k, _, _, hx0_band, _, hρg_pos, _, _, _, _, hak_0, _, hGraph⟩ :=
              s2b_exactNeck_local_graph_in_whitney Qv hLift l
            have hExt_eq : (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (p.1.1, 0)) =
                (Qv.Q.S.whitney l).core p.1 :=
              (Qv.Q.S.whitney l).extMap_eq (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
            have hp_eq : (p.1 : Euc 2) = a_k 0 :=
              (hGraph p.1.1 0 (mem_closedBall_zero_iff.mp p.1.2) (by rw [norm_zero]; exact hρg_pos.le)).mp
                (hExt_eq.symm ▸ hNS)
            rw [hp_eq, hak_0, ← hEx.bandStart_eq l]; exact hx0_band
          · exact (D l).hSout_core_lt716 p.1 hSec
        linarith
      · have hband : Qv.Q.bandStart l ≤ ‖(p.1 : Euc 2)‖ := by rw [hEx.bandStart_eq l]; exact hp_ge
        have hpeq := Qv.Q.band_regular_injective l (x, ⟨0, mem_closedBall_self zero_le_one⟩) p
          (Or.inl rfl) (Or.inr hband) (Or.inr hp2) hpEq.symm
        exact hp2 (congrArg (fun q : StandardHandle => (q.2 : Euc 2)) hpeq).symm
    · rcases Set.mem_iUnion.mp hFor with ⟨⟨m, hml⟩, (hCar | hBox) | hSec⟩
      · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear m l hml) hCar ⟨x, rfl⟩
      · exact Set.disjoint_left.mp ((D m).hBout_disj_forWhit l hml.symm)
          ((D m).boxSpec.B_box_sub_B_out hBox) ⟨x, rfl⟩
      · exact Set.disjoint_left.mp ((D m).hSout_disj_forWhit l hml.symm) hSec ⟨x, rfl⟩
  have hZfor_col (l : Qv.Q.S.κ) : Disjoint (Set.range (Qv.Q.S.outerCollar l).collarMap) (Z_for l) := by
    rw [Set.disjoint_left]
    rintro y hy (⟨_, ((hCar | hBox) | hNS) | hSec⟩ | hFor)
    · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear l l) hCar hy
    · exact Set.disjoint_left.mp ((D l).hBout_disj_col l) ((D l).boxSpec.B_box_sub_B_out hBox) hy
    · exact Set.disjoint_left.mp (sub24_exactNeckAndSlab_disj_collar Qv hLift l l) hy hNS
    · exact Set.disjoint_left.mp ((D l).hSout_disj_col l) hSec hy
    · rcases Set.mem_iUnion.mp hFor with ⟨⟨m, _⟩, (hCar | hBox) | hSec⟩
      · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear m l) hCar hy
      · exact Set.disjoint_left.mp ((D m).hBout_disj_col l) ((D m).boxSpec.B_box_sub_B_out hBox) hy
      · exact Set.disjoint_left.mp ((D m).hSout_disj_col l) hSec hy
  exact ⟨{
    boxSpec := fun l => (D l).boxSpec
    hBout_disj_sph := fun l m => (D l).hBout_disj_sph m
    D_nar := fun l => (D l).D_nar
    hNar_sub := fun l => (D l).hNar_sub
    r_nar := fun l => (D l).r_nar
    ε_box := fun l => (D l).ε_box
    hrnar0 := fun l => (D l).hrnar0
    hεbox0 := fun l => (D l).hεbox0
    hx_not_Bnar := fun l => (D l).hx_not_Bnar
    Z_for := Z_for
    hZfor_cl := hZfor_cl
    hZfor_whit := hZfor_whit
    hZfor_col := hZfor_col
    ρ_cap := fun l => (D l).ρ_cap
    hρ_cap := fun l => (D l).hρ_cap
    δ_cap := fun l => (D l).δ_cap
    hδ_cap := fun l => (D l).hδ_cap
    hForBox_sub_Zfor := fun l m hml y hy =>
      Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hml⟩, Or.inl (Or.inr hy)⟩)
    hForCar_sub_Zfor := fun l m hml y hy =>
      Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hml⟩, Or.inl (Or.inl hy)⟩)
    hBandCar_sub_Zfor := fun l y ⟨hFr, hOwn⟩ => Or.inl ⟨hFr, Or.inl hOwn⟩
    hNar_in_box_ext := fun l => (D l).hNar_in_box_ext
    hOutside_nar_ext := fun l => (D l).hOutside_nar_ext
    hNar_punc_dichot := fun l => (D l).hNar_punc_dichot
    hNar_disj_notCar := fun l => (D l).hNar_disj_notCar
    puncClass := fun l j => by
      rcases (D l).puncClass j with hA | hB | ⟨ε_s, a, b, c, d, D_dir, hε, h16, hDcl, hSubU, hIn, hStat, hOth⟩
      · exact Or.inl hA
      · exact Or.inr (Or.inl hB)
      · exact Or.inr (Or.inr ⟨ε_s, a, b, c, d, D_dir, hε, h16, hDcl, hIn, hStat,
          fun l' hl' y hy => Or.inr (Set.mem_iUnion.mpr ⟨⟨l, hl'.symm⟩, Or.inr (hSubU hy)⟩),
          fun y ⟨hFr, hS⟩ => Or.inl ⟨hFr, Or.inr (hSubU hS)⟩, hOth⟩)
  }⟩

end GlobalPreBundle

#print axioms sub24_exists_preS1_narrowBundle

end Poincare4DModern.Core
