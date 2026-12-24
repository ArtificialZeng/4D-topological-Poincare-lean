import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5BaseR3_02A_UnifiedSpec4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5Seal_03B2_M3PipeAndArc4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Unconditional `ExtraFull` — Module 02A: Body-Avoiding Thinning of `F'` & Model Inner-Half Bounds
(`BKKPR15_16Stage4_SwarmP1AExtra_02A_ThinFAvoidBody4D`)

Provides the zero-edit normal-bundle thinning of the Stage-3 sheet framings `F'` inside
`SwarmV5FineStage3QNF η_fill P A` so that EVERY `Set.range (FQ'.Q.B.S3.S.F' i).framing` is
disjoint from EVERY Clifford body thickening `(FQ'.Q.B.S3.pkg.lift k).model.toThickened.thickening`
(including diagonal `k`!). When fed directly into ALREADY-COMPILED `swarmW09C_exists_unifiedFourTubing`,
`T.imgBall_sub_F` immediately yields diagonal own-body avoidance for every tubing pipe without
touching `SwarmWhitney09C_Part6A3_UnifiedFourTubing4D.lean` or any frozen Frontier #2 file.

Also exports:
- Self-contained model inner-half own-body clearance for `swarmModelMeridianA` and
  `swarmModelMeridianB` (`{p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2}`), and
- Public arithmetic/finiteness helpers reused by `SwarmP1AExtra_02B_BaseM1WithOwnBody4D`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section ModelInnerBodyClearance

private lemma extra02A_euc4Fst_euc2Prod (w v : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (w, v)) = w := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (w, v))).1 = w; simp

private lemma extra02A_euc4Snd_euc2Prod (w v : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (w, v)) = v := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (w, v))).2 = v; simp

/-- Every point `z ∈ swarmModelStage.toThickened.thickening` lies in the Clifford radial disc
`(‖euc4FstCLM z‖ - 1)^2 + (‖euc4SndCLM z‖ - 1)^2 ≤ 2 / 64^2`. -/
theorem swarmP1AExtra_modelStage_thickening_norm_sq_le
    {z : Euc4} (hz : z ∈ swarmModelStage.toThickened.thickening) :
    (‖euc4FstCLM z‖ - 1) ^ 2 + (‖euc4SndCLM z‖ - 1) ^ 2 ≤ 2 / 64 ^ 2 := by
  rw [swarmModelStage.thickening_eq] at hz
  have hOfTwist : ∀ {θ φ v : Euc 2}, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
      let w := swarmPsiShift (a4CliffordTwist (torusThickMap θ φ v))
      (‖euc4FstCLM w‖ - 1) ^ 2 + (‖euc4SndCLM w‖ - 1) ^ 2 ≤ 2 / 64 ^ 2 := by
    intro θ φ v hθ hφ hv w
    have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv)
    have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv)
    have hpn := swarmPsiShift_norms (a4CliffordTwist (torusThickMap θ φ v))
    have htw := a4CliffordTwist_torusThickMap hθ hφ
      (abs_lt.mpr ⟨by linarith [hv0.1], by linarith [hv0.2]⟩)
      (abs_lt.mpr ⟨by linarith [hv1.1], by linarith [hv1.2]⟩)
    have hp1 : 0 < 1 + (v 0 + v 1) / 64 := by linarith [hv0.1, hv1.1]
    have hp2 : 0 < 1 + (v 0 - v 1) / 64 := by linarith [hv0.1, hv1.2]
    have hn1 : ‖euc4FstCLM w‖ = 1 + (v 0 + v 1) / 64 := by
      dsimp only [w]; rw [hpn.1, htw, extra02A_euc4Fst_euc2Prod, norm_smul, norm_neg,
        Real.norm_of_nonneg hp1.le, hθ, mul_one]
    have hn2 : ‖euc4SndCLM w‖ = 1 + (v 0 - v 1) / 64 := by
      dsimp only [w]; rw [hpn.2, htw, extra02A_euc4Snd_euc2Prod, norm_smul, norm_neg,
        Real.norm_of_nonneg hp2.le, hφ, mul_one]
    have hvsq : v 0 ^ 2 + v 1 ^ 2 ≤ 1 := by
      have h := EuclideanSpace.norm_sq_eq v
      rw [Fin.sum_univ_two] at h; simp only [Real.norm_eq_abs, sq_abs] at h
      nlinarith [norm_nonneg v]
    rw [hn1, hn2]; nlinarith
  rcases hz with ⟨_, ⟨q, hq, rfl⟩, rfl⟩ | hU
  · have hq1_ge : (1 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖ := by
      have h0 := hq (0 : Fin 1)
      have hc : punctureCenter 1 (0 : Fin 1) = 0 := by ext i; fin_cases i <;> simp [punctureCenter]
      have hr : punctureRadius 1 = 1 / 16 := by unfold punctureRadius; norm_num
      simpa [hc, hr] using h0
    let invq := EuclideanGeometry.inversion (0 : Euc2) (1 / 8) (q.1 : Euc 2)
    have hinv_norm : ‖invq‖ = (1 / 64 : ℝ) / ‖(q.1 : Euc 2)‖ := by
      dsimp only [invq]
      have h := EuclideanGeometry.dist_inversion_center (0 : Euc2) (q.1 : Euc 2) (1 / 8 : ℝ)
      rw [dist_zero_right, dist_zero_right, show (1 / 8 : ℝ) ^ 2 = 1 / 64 by norm_num] at h
      exact h
    have hinv_le : ‖invq‖ ≤ 1 / 4 := by rw [hinv_norm, div_le_iff₀ (by linarith)]; linarith
    have hi0 : |invq 0| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le invq 0).trans (by linarith)
    have hi1 : |invq 1| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le invq 1).trans (by linarith)
    have hEq : swarmModelStage.baseMap (handleToEuc4 q) =
        swarmPsiShift (a4CliffordTwist (torusThickMap (chordS1 (invq 0)) (chordS1 (invq 1)) q.2.1)) := by
      have h1 : swarmModelStage.baseMap (handleToEuc4 q) =
          swarmPsiShift (a4ModelStage.baseMap (handleToEuc4 q)) := rfl
      have h2 : a4ModelStage.baseMap (handleToEuc4 q) =
          a4CliffordTwist (a4RawBaseMap (handleToEuc4 q)) := rfl
      have h3 : a4RawBaseMap (handleToEuc4 q) = torusChordMap (euc2ProdToEuc4
          (EuclideanGeometry.inversion (0 : Euc2) (1 / 8) (euc4FstCLM (handleToEuc4 q)),
           euc4SndCLM (handleToEuc4 q))) := rfl
      have hfst : euc4FstCLM (handleToEuc4 q) = (q.1 : Euc 2) := extra02A_euc4Fst_euc2Prod q.1.1 q.2.1
      have hsnd : euc4SndCLM (handleToEuc4 q) = (q.2 : Euc 2) := extra02A_euc4Snd_euc2Prod q.1.1 q.2.1
      rw [h1, h2, h3, hfst, hsnd]
      change swarmPsiShift (a4CliffordTwist (torusThickMap
        (chordS1 (euc4FstCLM (euc2ProdToEuc4 (invq, q.2.1)) 0))
        (chordS1 (euc4FstCLM (euc2ProdToEuc4 (invq, q.2.1)) 1))
        (euc4SndCLM (euc2ProdToEuc4 (invq, q.2.1))))) = _
      simp [extra02A_euc4Fst_euc2Prod, extra02A_euc4Snd_euc2Prod]
    rw [hEq]
    exact hOfTwist (norm_chordS1 hi0) (norm_chordS1 hi1) (mem_closedBall_zero_iff.mp q.2.2)
  · rcases mem_iUnion.mp hU with ⟨_, _, ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, _⟩, rfl⟩, rfl⟩
    exact hOfTwist (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
      (mem_closedBall_zero_iff.mp v.2)

/-- Model meridian A inner half `{‖p.1‖ ≤ 1/2}` is strictly disjoint from
`swarmModelStage.toThickened.thickening` (`‖fst‖ ≤ 33/64 < 62/64`). -/
theorem swarmP1AExtra_modelMeridianA_inner_disj_body :
    Disjoint (swarmModelMeridianA.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2})
      swarmModelStage.toThickened.thickening := by
  rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hB
  have hc := abs_le.mp (Real.abs_cos_le_one ((p.2 : Euc 2) 1 / 8))
  have hs := abs_le.mp (Real.abs_sin_le_one ((p.2 : Euc 2) 1 / 8))
  have h1 : ‖euc4FstCLM (swarmModelMeridianA.framing p)‖ =
      (1 + (Real.cos ((p.2 : Euc 2) 1 / 8) + Real.sin ((p.2 : Euc 2) 1 / 8)) / 64) * ‖(p.1 : Euc 2)‖ := by
    change ‖euc4FstCLM (swarmMeridianAExt (handleToEuc4 p))‖ = _
    unfold swarmMeridianAExt handleToEuc4
    rw [extra02A_euc4Fst_euc2Prod, extra02A_euc4Fst_euc2Prod, extra02A_euc4Snd_euc2Prod,
      norm_smul, norm_swarmDiskShift2D, norm_neg, Real.norm_of_nonneg (by linarith [hc.1, hs.1])]
  have hle : ‖euc4FstCLM (swarmModelMeridianA.framing p)‖ ≤ 33 / 64 := by
    rw [h1]; nlinarith [hc.2, hs.2, norm_nonneg (p.1 : Euc 2), show ‖(p.1 : Euc 2)‖ ≤ 1 / 2 from hp]
  have hsq := swarmP1AExtra_modelStage_thickening_norm_sq_le hB
  nlinarith [sq_nonneg (‖euc4SndCLM (swarmModelMeridianA.framing p)‖ - 1)]

/-- Model meridian B inner half `{‖p.1‖ ≤ 1/2}` is strictly disjoint from
`swarmModelStage.toThickened.thickening` (`‖snd‖ ≤ 33/64 < 62/64`). -/
theorem swarmP1AExtra_modelMeridianB_inner_disj_body :
    Disjoint (swarmModelMeridianB.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2})
      swarmModelStage.toThickened.thickening := by
  rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hB
  have hc := abs_le.mp (Real.abs_cos_le_one ((p.2 : Euc 2) 1 / 8))
  have hs := abs_le.mp (Real.abs_sin_le_one ((p.2 : Euc 2) 1 / 8))
  have h2 : ‖euc4SndCLM (swarmModelMeridianB.framing p)‖ =
      (1 - (Real.cos ((p.2 : Euc 2) 1 / 8) - Real.sin ((p.2 : Euc 2) 1 / 8)) / 64) * ‖(p.1 : Euc 2)‖ := by
    change ‖euc4SndCLM (swarmMeridianBExt (handleToEuc4 p))‖ = _
    unfold swarmMeridianBExt handleToEuc4
    rw [extra02A_euc4Snd_euc2Prod, extra02A_euc4Snd_euc2Prod, extra02A_euc4Fst_euc2Prod,
      norm_smul, norm_swarmDiskShift2D, norm_neg, Real.norm_of_nonneg (by linarith [hc.2, hs.1])]
  have hle : ‖euc4SndCLM (swarmModelMeridianB.framing p)‖ ≤ 33 / 64 := by
    rw [h2]; nlinarith [hc.1, hs.2, norm_nonneg (p.1 : Euc 2), show ‖(p.1 : Euc 2)‖ ≤ 1 / 2 from hp]
  have hsq := swarmP1AExtra_modelStage_thickening_norm_sq_le hB
  nlinarith [sq_nonneg (‖euc4FstCLM (swarmModelMeridianB.framing p)‖ - 1)]

end ModelInnerBodyClearance

section ThinFAvoidAllBodies

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
private lemma extra02A_exists_radialThin_avoid_closed
    {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    {Z : Set M} (hZ_closed : IsClosed Z)
    (hcore : ∀ x : ClosedD2, D.core x ∉ Z)
    (hbdy : ∀ p : attachingRegion, b.map p ∉ Z) :
    ∃ (c δ_bdy : ℝ), 0 < c ∧ c < 1 ∧ 0 < δ_bdy ∧ δ_bdy < 1 ∧
      ∀ p : StandardHandle,
        D.extMap (normalThinMap4D (boostRadialThinProfile c δ_bdy) (handleToEuc4 p)) ∉ Z := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  have hδ_ex : ∃ δ_bdy : ℝ, 0 < δ_bdy ∧ δ_bdy < 1 ∧
      ∀ p : StandardHandle, 1 - δ_bdy < ‖(p.1 : Euc 2)‖ → D.framing p ∉ Z := by
    let B : Set StandardHandle := D.framing ⁻¹' Z
    have hB_cpt : IsCompact B := (hZ_closed.preimage D.framing.continuous).isCompact
    by_cases hne : B.Nonempty
    · obtain ⟨pm, hpm, hmax⟩ :=
        hB_cpt.exists_isMaxOn hne (continuous_subtype_val.comp continuous_fst).norm.continuousOn
      have hlt1 : ‖(pm.1 : Euc 2)‖ < 1 := by
        refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp pm.1.2) fun heq => ?_
        let q : attachingRegion := ⟨pm, mem_sphere_zero_iff_norm.mpr heq⟩
        exact hbdy q (D.agrees_boundary q ▸ hpm)
      refine ⟨(1 - ‖(pm.1 : Euc 2)‖) / 2, by linarith, by linarith [norm_nonneg (pm.1 : Euc 2)],
        fun p hp hpZ => ?_⟩
      have hle : ‖(p.1 : Euc 2)‖ ≤ ‖(pm.1 : Euc 2)‖ := hmax hpZ
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1 / 2, by norm_num, by norm_num, fun p _ hpZ => ?_⟩
      have : p ∈ B := hpZ; rw [hne] at this; exact this
  obtain ⟨δ_bdy, hδ0, hδ1, hδ_av⟩ := hδ_ex
  have hc_ex : ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ (u v : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 - δ_bdy →
        D.extMap (euc2ProdToEuc4 (u.1, c • v.1)) ∉ Z := by
    have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    let f : (ClosedD2 × ClosedD2) × Set.Icc (0 : ℝ) 1 → M := fun q =>
      D.extMap (euc2ProdToEuc4 (q.1.1.1, q.2.1 • q.1.2.1))
    have hf_cont : Continuous f :=
      D.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
          ((continuous_subtype_val.comp continuous_snd).smul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))))
    let S_bad : Set ((ClosedD2 × ClosedD2) × Set.Icc (0 : ℝ) 1) :=
      {q | ‖(q.1.1 : Euc 2)‖ ≤ 1 - δ_bdy} ∩ (f ⁻¹' Z)
    have hS_cl : IsClosed S_bad :=
      (isClosed_le (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).norm
        continuous_const).inter (hZ_closed.preimage hf_cont)
    have hS_cpt : IsCompact S_bad := hS_cl.isCompact
    by_cases hne : S_bad.Nonempty
    · obtain ⟨qm, hqm, hmin⟩ := hS_cpt.exists_isMinOn hne
        (continuous_subtype_val.comp continuous_snd).continuousOn
      have hpos : 0 < qm.2.1 := lt_of_le_of_ne qm.2.2.1 fun h0 => by
        have hm : D.extMap (euc2ProdToEuc4 (qm.1.1.1, qm.2.1 • qm.1.2.1)) ∈ Z := hqm.2
        rw [← h0, zero_smul] at hm
        have heq : D.extMap (euc2ProdToEuc4 (qm.1.1.1, (0 : Euc 2))) = D.core qm.1.1 :=
          D.extMap_eq (qm.1.1, ⟨0, mem_closedBall_self zero_le_one⟩)
        exact hcore qm.1.1 (heq ▸ hm)
      let c0 : ℝ := min (1 / 2) (qm.2.1 / 2)
      have hc0_pos : 0 < c0 := lt_min (by norm_num) (by linarith)
      have hc0_lt1 : c0 < 1 := (min_le_left _ _).trans_lt (by norm_num)
      refine ⟨c0, hc0_pos, hc0_lt1, fun u v hu hm => ?_⟩
      let c_pt : Set.Icc (0 : ℝ) 1 := ⟨c0, hc0_pos.le, hc0_lt1.le⟩
      have hmem_bad : ((u, v), c_pt) ∈ S_bad := ⟨hu, hm⟩
      have hle : qm.2.1 ≤ c0 := hmin hmem_bad
      have hlt : c0 < qm.2.1 := (min_le_right _ _).trans_lt (by linarith)
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1 / 2, by norm_num, by norm_num, fun u v hu hm => ?_⟩
      have hmem : ((u, v), (⟨1 / 2, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) ∈ S_bad := ⟨hu, hm⟩
      rw [hne] at hmem; exact hmem
  obtain ⟨c, hc0, hc1, hc_av⟩ := hc_ex
  refine ⟨c, δ_bdy, hc0, hc1, hδ0, hδ1, fun p => ?_⟩
  have hnm : normalThinMap4D (boostRadialThinProfile c δ_bdy) (handleToEuc4 p) =
      euc2ProdToEuc4 (p.1.1, boostRadialThinProfile c δ_bdy p.1.1 • p.2.1) := by
    simp [normalThinMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [hnm]
  by_cases hle : ‖(p.1 : Euc 2)‖ ≤ 1 - δ_bdy
  · rw [boostRadialThinProfile_eq_c hδ0 hle]; exact hc_av p.1 p.2 hle
  · push Not at hle
    have hbd := boostRadialThinProfile_bounds (δ_bdy := δ_bdy) hc1.le p.1.1
    have hv_le : ‖boostRadialThinProfile c δ_bdy p.1.1 • p.2.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (hc0.le.trans hbd.1)]
      nlinarith [hbd.2, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]
    let q : StandardHandle := (p.1, ⟨boostRadialThinProfile c δ_bdy p.1.1 • p.2.1,
      mem_closedBall_zero_iff.mpr hv_le⟩)
    change D.extMap (handleToEuc4 q) ∉ Z
    rw [D.extMap_eq q]
    exact hδ_av q hle

private lemma extra02A_isOpenEmbedding_scaleTube {base : Set (Euc 2)} {rad : ℝ}
    {ρ : Euc 2 → ℝ} (hρ_cont : Continuous ρ) (hρ_pos : ∀ u, 0 < ρ u) (hρ_le1 : ∀ u, ρ u ≤ 1) :
    IsOpenEmbedding (fun p : base × Metric.ball (0 : Euc 2) rad =>
      (p.1, (⟨ρ p.1.1 • p.2.1, mem_ball_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (hρ_pos p.1.1).le]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hρ_le1 p.1.1)).trans_lt
          (mem_ball_zero_iff.mp p.2.2))⟩ : Metric.ball (0 : Euc 2) rad))) := by
  let φ : base × Metric.ball (0 : Euc 2) rad → base × Metric.ball (0 : Euc 2) rad :=
    fun p => (p.1, ⟨ρ p.1.1 • p.2.1, mem_ball_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (hρ_pos p.1.1).le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hρ_le1 p.1.1)).trans_lt
        (mem_ball_zero_iff.mp p.2.2))⟩)
  let V : Set (base × Metric.ball (0 : Euc 2) rad) :=
    {q | ‖(q.2 : Euc 2)‖ < ρ q.1.1 * rad}
  have hV_open : IsOpen V := isOpen_lt
    (continuous_subtype_val.comp continuous_snd).norm
    ((hρ_cont.comp (continuous_subtype_val.comp continuous_fst)).mul continuous_const)
  have hφ_mem : ∀ p, φ p ∈ V := fun p => by
    change ‖ρ p.1.1 • p.2.1‖ < ρ p.1.1 * rad
    rw [norm_smul, Real.norm_of_nonneg (hρ_pos p.1.1).le]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp p.2.2) (hρ_pos p.1.1)
  let h : (base × Metric.ball (0 : Euc 2) rad) ≃ₜ V := {
    toFun := fun p => ⟨φ p, hφ_mem p⟩
    invFun := fun q => (q.1.1, ⟨(ρ q.1.1.1)⁻¹ • q.1.2.1, mem_ball_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hρ_pos q.1.1.1)).le, ← div_eq_inv_mul]
      exact (div_lt_iff₀ (hρ_pos q.1.1.1)).mpr (by rw [mul_comm]; exact q.2))⟩)
    left_inv := fun p => Prod.ext rfl (Subtype.ext (by
      change (ρ p.1.1)⁻¹ • (ρ p.1.1 • p.2.1) = p.2.1
      rw [inv_smul_smul₀ (hρ_pos p.1.1).ne']))
    right_inv := fun q => Subtype.ext (Prod.ext rfl (Subtype.ext (by
      change ρ q.1.1.1 • ((ρ q.1.1.1)⁻¹ • q.1.2.1) = q.1.2.1
      rw [smul_inv_smul₀ (hρ_pos q.1.1.1).ne'])))
    continuous_toFun := Continuous.subtype_mk
      (continuous_fst.prodMk (Continuous.subtype_mk
        ((hρ_cont.comp (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp continuous_snd)) _)) _
    continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
      (Continuous.subtype_mk
        (((hρ_cont.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).inv₀
          (fun q => (hρ_pos q.1.1.1).ne')).smul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))) _)
  }
  exact hV_open.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding

omit [SecondCountableTopology M] in
private lemma extra02A_lift_obs_eq {Obs₁ Obs₂ : Set M} (hObs : Obs₁ = Obs₂)
    (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    (h1 : K ⊆ Obs₁) (h2 : K ⊆ Obs₂) (hb1 hb2 hp1 hp2) :
    let L₁ := swarmLiftCliffordModel C hR h1 hb1 hp1
    let L₂ := swarmLiftCliffordModel C hR h2 hb2 hp2
    L₁.model.toThickened.thickening = L₂.model.toThickened.thickening ∧
    L₁.model.toThickened.coreSurface = L₂.model.toThickened.coreSurface ∧
    L₁.punctureCap.disc.framing = L₂.punctureCap.disc.framing ∧
    L₁.meridianA.framing = L₂.meridianA.framing ∧
    L₁.meridianB.framing = L₂.meridianB.framing ∧
    L₁.meridianA.core = L₂.meridianA.core ∧
    L₁.meridianB.core = L₂.meridianB.core ∧
    discCoreMap4D L₁.meridianA = discCoreMap4D L₂.meridianA ∧
    discCoreMap4D L₁.meridianB = discCoreMap4D L₂.meridianB := by
  subst hObs; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [SecondCountableTopology M] in
private def extra02A_castExcision {κ : Type} {f : κ → Set M} {η_fill : ControlRadius}
    {Obs₁ Obs₂ : Set M} (hObs : Obs₁ = Obs₂)
    (e : P1ARelativeCollarExcision f r η_fill Obs₁) :
    P1ARelativeCollarExcision f r η_fill Obs₂ := by
  subst hObs; exact e

/-- **Unconditional Fine Stage-3 QNF Bundle with Body-Avoiding Sheet Framings `F'`**
(`swarmP1AExtra_exists_fineStage3QNF_F_avoid_body`):
Normal-thins each `FQ.Q.B.S3.S.F' i` off `⋃ k, (lift k).model.toThickened.thickening` while
preserving all cores, `G'`, Whitney discs, outer collars, corner charts, Clifford models,
`pushTubes`, `charts`, `excision`, QNF, and double-fine diameter control verbatim. -/
theorem swarmP1AExtra_exists_fineStage3QNF_F_avoid_body
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    ∃ FQ' : SwarmV5FineStage3QNF η_fill P A,
      ∀ (i : ι) (k : FQ'.Q.B.S3.S.κ),
        Disjoint (Set.range (FQ'.Q.B.S3.S.F' i).framing)
          (FQ'.Q.B.S3.pkg.lift k).model.toThickened.thickening := by
  classical
  obtain ⟨FQ⟩ := swarmV5BaseR3_exists_fineStage3QNF η_fill P A
  let QNF := FQ.Q
  let B := QNF.B
  let S3 := B.S3
  let S := S3.S
  let pkg := S3.pkg
  let Z_body : Set M := ⋃ k : S.κ, (pkg.lift k).model.toThickened.thickening
  have hZ_closed : IsClosed Z_body :=
    (pkg.CC.locally_finite.subset fun k =>
      Set.subset_union_left.trans (pkg.body_and_puncture_subset_imgBall k)).isClosed_iUnion
      fun k => (pkg.lift k).model.toThickened.isCompact_thickening.isClosed
  have hZ_disj_obs : Disjoint Z_body (stage3WhitneyObstacle P S.F') :=
    Set.disjoint_iUnion_left.mpr fun k => by
      rw [pkg.lift_eq_canonical k]
      exact pkg.CC.body_clear k
  have hThin_ex (i : ι) :
      ∃ (c δ_bdy : ℝ), 0 < c ∧ c < 1 ∧ 0 < δ_bdy ∧ δ_bdy < 1 ∧
        ∀ p : StandardHandle,
          (S.F' i).extMap (normalThinMap4D (boostRadialThinProfile c δ_bdy) (handleToEuc4 p)) ∉ Z_body :=
    extra02A_exists_radialThin_avoid_closed (S.F' i) hZ_closed
      (fun x hx => Set.disjoint_left.mp hZ_disj_obs hx (Or.inr (Set.mem_iUnion.mpr ⟨i, x, rfl⟩)))
      (fun p hp => Set.disjoint_left.mp hZ_disj_obs hp
        (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, p, rfl⟩))))
  choose c δ_bdy hc0 hc1 hδ0 hδ1 hAvoid using hThin_ex
  let ρ (i : ι) : Euc 2 → ℝ := boostRadialThinProfile (c i) (δ_bdy i)
  have hρ_cd (i : ι) : ContDiff ℝ ∞ (ρ i) := contDiff_boostRadialThinProfile (hδ0 i) (hδ1 i)
  have hρ_pos (i : ι) (u : Euc 2) : 0 < ρ i u :=
    (hc0 i).trans_le (boostRadialThinProfile_bounds (δ_bdy := δ_bdy i) (hc1 i).le u).1
  have hρ_le1 (i : ι) (u : Euc 2) : ρ i u ≤ 1 :=
    (boostRadialThinProfile_bounds (δ_bdy := δ_bdy i) (hc1 i).le u).2
  have hρ_bdy (i : ι) (u : Euc 2) (hu : ‖u‖ = 1) : ρ i u = 1 :=
    boostRadialThinProfile_eq_one (hδ0 i) hu.ge
  let F'_thin (i : ι) : CInfFramedDisc (P.boundary i) :=
    thinCInfFramedDisc (S.F' i) (S.F'_bij i) (ρ i) (hρ_cd i) (hρ_pos i) (hρ_le1 i) (hρ_bdy i)
  let ψ (i : ι) : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨ρ i p.1.1 • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (hρ_pos i p.1.1).le]
      nlinarith [hρ_le1 i p.1.1, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1])⟩)
  have hψ_cont (i : ι) : Continuous (ψ i) :=
    continuous_fst.prodMk (Continuous.subtype_mk
      (((hρ_cd i).continuous.comp (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd)) _)
  have hψ_inj (i : ι) : Function.Injective (ψ i) := fun p q h => by
    have h1 : p.1 = q.1 := by simpa [ψ] using congrArg Prod.fst h
    have h2 : ρ i p.1.1 • p.2.1 = ρ i q.1.1 • q.2.1 := by
      simpa [ψ] using congrArg (fun x : StandardHandle => x.2.1) h
    rw [h1] at h2
    have h3 := congrArg ((ρ i q.1.1)⁻¹ • ·) h2
    rw [inv_smul_smul₀ (hρ_pos i q.1.1).ne', inv_smul_smul₀ (hρ_pos i q.1.1).ne'] at h3
    exact Prod.ext h1 (Subtype.ext h3)
  have hF'_framing (i : ι) (p : StandardHandle) :
      (F'_thin i).framing p = (S.F' i).framing (ψ i p) := by
    change (S.F' i).extMap (normalThinMap4D (ρ i) (handleToEuc4 p)) = (S.F' i).framing (ψ i p)
    have hnm : normalThinMap4D (ρ i) (handleToEuc4 p) = handleToEuc4 (ψ i p) := by
      simp [normalThinMap4D, handleToEuc4, ψ, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hnm, (S.F' i).extMap_eq]
  have hΨ_core (i : ι) (u : Euc 2) :
      normalThinMap4D (ρ i) (euc2ProdToEuc4 (u, (0 : Euc 2))) = euc2ProdToEuc4 (u, (0 : Euc 2)) := by
    simp [normalThinMap4D, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hF'_core_pt (i : ι) (x : ClosedD2) : (F'_thin i).core x = (S.F' i).core x :=
    reframeCInfFramedDisc_core _ _ _ _ _ _ _ (hΨ_core i) x
  have hF'_core (i : ι) : (F'_thin i).core = (S.F' i).core :=
    ContinuousMap.ext (hF'_core_pt i)
  have hF'_coreMap (i : ι) : discCoreMap4D (F'_thin i) = discCoreMap4D (S.F' i) :=
    reframeCInfFramedDisc_discCoreMap4D _ _ _ _ _ _ _ (hΨ_core i)
  have hF'_rng_sub (i : ι) : Set.range (F'_thin i).framing ⊆ Set.range (S.F' i).framing :=
    reframeCInfFramedDisc_range_subset _ _ _ _ _ _ _
  have hF'_disj_Z (i : ι) : Disjoint (Set.range (F'_thin i).framing) Z_body := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hpZ
    exact hAvoid i p hpZ
  have hObs_eq : stage3WhitneyObstacle P F'_thin = stage3WhitneyObstacle P S.F' := by
    unfold stage3WhitneyObstacle; congr 1; ext y; simp [hF'_core_pt]
  have hsheet : sheetCore F'_thin S.G' = sheetCore S.F' S.G' := by
    funext a; cases a with
    | inl p => exact hF'_core_pt p.1 p.2
    | inr p => rfl
  let wp' (k : S.κ) : Stage3WhitneyDoublePointPair P F'_thin := {
    firstDisc := (S.whitneyPair k).firstDisc
    secondDisc := (S.whitneyPair k).secondDisc
    firstPoint := (S.whitneyPair k).firstPoint
    secondPoint := (S.whitneyPair k).secondPoint
    distinct := (S.whitneyPair k).distinct
    same_image := fun s => by rw [hF'_core_pt, hF'_core_pt]; exact (S.whitneyPair k).same_image s
    signed := fun s => by rw [hF'_coreMap, hF'_coreMap]; exact (S.whitneyPair k).signed s
  }
  let bW' (k : S.κ) : FramedDiskBoundary M (stage3WhitneyObstacle P F'_thin) := {
    map := (S.b_W k).map
    isEmbedding := (S.b_W k).isEmbedding
    disjoint_obstacle := hObs_eq.symm ▸ (S.b_W k).disjoint_obstacle
  }
  let W' (k : S.κ) : CInfFramedDisc (bW' k) := {
    framing := (S.whitney k).framing
    agrees_boundary := (S.whitney k).agrees_boundary
    disjoint_K := hObs_eq.symm ▸ (S.whitney k).disjoint_K
    locally_injective := (S.whitney k).locally_injective
    extMap := (S.whitney k).extMap
    contMDiff_extMap := (S.whitney k).contMDiff_extMap
    extMap_eq := (S.whitney k).extMap_eq
  }
  let oc' (k : S.κ) : OuterWhitneyCollar4D (bW' k) (S.b_W_K k) := {
    hK_sub := hObs_eq.symm ▸ (S.outerCollar k).hK_sub
    collarMap := (S.outerCollar k).collarMap
    isEmbedding := (S.outerCollar k).isEmbedding
    isOpen_collarInt := (S.outerCollar k).isOpen_collarInt
    seam_eq := (S.outerCollar k).seam_eq
    outer_eq := (S.outerCollar k).outer_eq
    disjoint_K := (S.outerCollar k).disjoint_K
  }
  let S' : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill) := {
    F' := F'_thin
    G' := S.G'
    F'_bij := fun i p => reframeCInfFramedDisc_bij _ _ _ _ _ _ _ p
    F'_dp_open := fun i x y hne hEq => S.F'_dp_open i x y hne (by simpa [hF'_core_pt] using hEq)
    F'_small := fun i => (S.F'_small i).mono (hF'_rng_sub i)
    G'_small := S.G'_small
    FG'_lf := S.FG'_lf.subset fun i => Set.union_subset_union_left _ (hF'_rng_sub i)
    F'_int_disj_bdy := fun i =>
      (S.F'_int_disj_bdy i).mono_left (reframeCInfFramedDisc_int_subset _ _ _ _ _ _ _)
    F'_disj_bdy_ne := fun i j hij => (S.F'_disj_bdy_ne i j hij).mono_left (hF'_rng_sub i)
    G'_bij := S.G'_bij
    G'_disj_bdy := S.G'_disj_bdy
    geom_dual_diag := fun i => by
      obtain ⟨x, u, h⟩ := S.geom_dual_diag i; exact ⟨x, u, (hF'_core_pt i x).trans h⟩
    geom_dual_diag_unique := fun i x₁ x₂ u₁ u₂ h1 h2 =>
      S.geom_dual_diag_unique i x₁ x₂ u₁ u₂ (by simpa [hF'_core_pt] using h1) (by simpa [hF'_core_pt] using h2)
    geom_dual_off_diag := fun i j hij => by
      have hrg : Set.range (F'_thin i).core = Set.range (S.F' i).core := by ext y; simp [hF'_core_pt]
      rw [hrg]; exact S.geom_dual_off_diag i j hij
    geom_dual_transverse := fun i x u hEq => by
      rw [hF'_coreMap i]; exact S.geom_dual_transverse i x u (by simpa [hF'_core_pt] using hEq)
    FF_ne_balanced := fun i j hij => by
      have hset : {p : ClosedD2 × ClosedD2 | (F'_thin i).core p.1 = (F'_thin j).core p.2} =
          {p : ClosedD2 × ClosedD2 | (S.F' i).core p.1 = (S.F' j).core p.2} := by
        ext p; simp [hF'_core_pt]
      rw [hset, hF'_coreMap i, hF'_coreMap j]; exact S.FF_ne_balanced i j hij
    FF_self_balanced := fun i => by
      have hset : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (F'_thin i).core p.1 = (F'_thin i).core p.2} =
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (S.F' i).core p.1 = (S.F' i).core p.2} := by
        ext p; simp [hF'_core_pt]
      rw [hset, hF'_coreMap i]; exact S.FF_self_balanced i
    no_triple := fun a b c hab hac hbc hEq => by
      rw [hsheet] at hEq ⊢; exact S.no_triple a b c hab hac hbc hEq
    κ := S.κ
    whitneyPair := wp'
    whitneyPair_covers := fun i j x y hne hEq => by
      obtain ⟨k, s, hk⟩ := S.whitneyPair_covers i j x y hne (by simpa [hF'_core_pt] using hEq)
      exact ⟨k, s, by simpa [wp', hF'_core_pt] using hk⟩
    b_W := bW'
    b_W_pw := S.b_W_pw
    whitney := W'
    whitney_small := S.whitney_small
    whitney_lf := S.whitney_lf
    whitney_bij_fderiv := S.whitney_bij_fderiv
    whitney_dp_open := S.whitney_dp_open
    whitney_finite_dp := S.whitney_finite_dp
    b_W_K := S.b_W_K
    outerCollar := oc'
    whitneyPair_in_collar := fun k s => by
      change (F'_thin (S.whitneyPair k).firstDisc).core ((S.whitneyPair k).firstPoint s) ∈ _
      rw [hF'_core_pt]; exact S.whitneyPair_in_collar k s
    outerCollar_small := S.outerCollar_small
    outerCollar_lf := S.outerCollar_lf
    outerCollar_pw := S.outerCollar_pw
    outerCollar_avoid_bdy := S.outerCollar_avoid_bdy
    movingDisc := S.movingDisc
    movingPatch := fun k => ψ (S.movingDisc k) ⁻¹' (S.movingPatch k)
    movingPatch_open := fun k => (S.movingPatch_open k).preimage (hψ_cont (S.movingDisc k))
    moving_inj := fun k p hp q hq hEq => by
      change (F'_thin (S.movingDisc k)).framing p = (F'_thin (S.movingDisc k)).framing q at hEq
      rw [hF'_framing, hF'_framing] at hEq
      exact hψ_inj (S.movingDisc k) (S.moving_inj k hp hq hEq)
  }
  have hFixed_eq : S'.pushoutFixedSet = S.pushoutFixedSet := by
    ext y; constructor
    · rintro (h | h)
      · exact Or.inl ((Set.ext_iff.mp hObs_eq y).mp h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl ((Set.ext_iff.mp hObs_eq y).mpr h)
      · exact Or.inr h
  let pushTubes' : S'.Stage3FramingPushoutTubes := {
    tube := fun i =>
      let t := S3.pushTubes.tube i
      { base := t.base
        base_open := t.base_open
        base_subset := t.base_subset
        radius := t.radius
        radius_gt_one := t.radius_gt_one
        map := fun p => t.map (p.1, ⟨ρ i p.1.1 • p.2.1, mem_ball_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (hρ_pos i p.1.1).le]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hρ_le1 i p.1.1)).trans_lt
            (mem_ball_zero_iff.mp p.2.2))⟩)
        isOpenEmbedding := t.isOpenEmbedding.comp
          (extra02A_isOpenEmbedding_scaleTube (hρ_cd i).continuous (hρ_pos i) (hρ_le1 i))
        extends_framing := fun u v => by
          let v' : ClosedD2 := ⟨ρ i u.1 • v.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (hρ_pos i u.1).le]
            nlinarith [hρ_le1 i u.1, mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1])⟩
          have he := t.extends_framing u v'
          change t.map (u, ⟨v'.1, _⟩) = (F'_thin i).framing _
          rw [he, hF'_framing]
        fixed_on_axis := fun p hp => by
          rw [hFixed_eq] at hp
          have h0 : ρ i p.1.1 • p.2.1 = 0 := t.fixed_on_axis _ hp
          exact (smul_eq_zero.mp h0).resolve_left (hρ_pos i p.1.1).ne'
        small := t.small.mono (by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩) }
    pairwise_disjoint := fun i j hij =>
      (S3.pushTubes.pairwise_disjoint hij).mono
        (by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩) (by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩)
    covers := fun i p hp => by
      rw [hFixed_eq] at hp; change (F'_thin i).framing p ∉ _ at hp; rw [hF'_framing] at hp
      exact S3.pushTubes.covers i (ψ i p) hp
    avoids_inner_half := fun i k =>
      (S3.pushTubes.avoids_inner_half i k).mono_left (hF'_rng_sub i)
  }
  let charts' : S'.OuterCollarMatchesTwistedModel := {
    moving_sheet := fun k => by
      rintro _ ⟨p, hp, rfl⟩
      change (F'_thin (S.movingDisc k)).framing p ∈ _
      rw [hF'_framing]; exact S3.charts.moving_sheet k ⟨ψ (S.movingDisc k) p, hp, rfl⟩
    moving_frontier := fun k p hp => by
      have hcl : ψ (S.movingDisc k) p ∈ closure (S.movingPatch k) :=
        (hψ_cont (S.movingDisc k)).closure_preimage_subset (S.movingPatch k) hp.1
      change (F'_thin (S.movingDisc k)).framing p ∉ _
      rw [hF'_framing]; exact S3.charts.moving_frontier k (ψ (S.movingDisc k) p) ⟨hcl, hp.2⟩
    collisions_covered := fun i j p q hne hEq => by
      change (F'_thin i).framing p = (F'_thin j).framing q at hEq
      rw [hF'_framing, hF'_framing] at hEq
      have hne' : (i, ψ i p) ≠ (j, ψ j q) := fun h => by
        have hi : i = j := congrArg Prod.fst h; subst hi
        exact hne (Prod.ext rfl (hψ_inj i (congrArg Prod.snd h)))
      change (F'_thin i).framing p ∈ _; rw [hF'_framing]
      exact S3.charts.collisions_covered i j (ψ i p) (ψ j q) hne' hEq
    stationary_sheet := fun k i p hp hnot => by
      change (F'_thin i).framing p ∈ _ at hp ⊢; rw [hF'_framing] at hp ⊢
      exact S3.charts.stationary_sheet k i (ψ i p) hp
        (fun h => hnot ⟨h.1, by cases h.1; exact h.2⟩)
    stationary_injective := fun k i j p q hp hni hnj hEq => by
      change (F'_thin i).framing p ∈ _ at hp; change (F'_thin i).framing p = (F'_thin j).framing q at hEq
      rw [hF'_framing] at hp hEq; rw [hF'_framing] at hEq
      obtain ⟨hi, hpq⟩ := S3.charts.stationary_injective k i j (ψ i p) (ψ j q) hp
        (fun h => hni ⟨h.1, by cases h.1; exact h.2⟩)
        (fun h => hnj ⟨h.1, by cases h.1; exact h.2⟩) hEq
      cases hi; exact ⟨rfl, hψ_inj i hpq⟩
  }
  let CC' : SwarmW07CleanCornerChart S' (stage4PieceRadius_A3 η_fill) S3.cornerSide := {
    chart := fun k =>
      { chart := (pkg.CC.chart k).chart
        center_eq := (pkg.CC.chart k).center_eq.trans (hF'_core_pt _ _).symm
        scale_four := (pkg.CC.chart k).scale_four
        imgBall_small := (pkg.CC.chart k).imgBall_small
        planeA_subset := by
          have hrg : Set.range (F'_thin (S.whitneyPair k).firstDisc).core =
              Set.range (S.F' (S.whitneyPair k).firstDisc).core := by ext y; simp [hF'_core_pt]
          change _ ⊆ Set.range (F'_thin (S.whitneyPair k).firstDisc).core
          rw [hrg]; exact (pkg.CC.chart k).planeA_subset
        planeB_subset := by
          have hrg : Set.range (F'_thin (S.whitneyPair k).secondDisc).core =
              Set.range (S.F' (S.whitneyPair k).secondDisc).core := by ext y; simp [hF'_core_pt]
          change _ ⊆ Set.range (F'_thin (S.whitneyPair k).secondDisc).core
          rw [hrg]; exact (pkg.CC.chart k).planeB_subset }
    clean := fun k z hz hObs => pkg.CC.clean k z hz (by change _ ∈ stage3WhitneyObstacle P F'_thin at hObs; rwa [hObs_eq] at hObs)
    planeA := fun k z hz hA => by
      obtain ⟨x, hx⟩ := pkg.CC.planeA k z hz hA
      exact ⟨x, (hF'_core_pt _ x).trans hx⟩
    planeB := fun k z hz hB => by
      obtain ⟨x, hx⟩ := pkg.CC.planeB k z hz hB
      exact ⟨x, (hF'_core_pt _ x).trans hx⟩
    avoids_K_bdy := pkg.CC.avoids_K_bdy
    no_other_dp := fun k z hz hz0 i j x y hne hx hy =>
      pkg.CC.no_other_dp k z hz hz0 i j x y hne
        ((hF'_core_pt i x).symm.trans hx) ((hF'_core_pt j y).symm.trans hy)
    avoids_G := pkg.CC.avoids_G
    pairwise_disjoint := pkg.CC.pairwise_disjoint
    locally_finite := pkg.CC.locally_finite
  }
  have hLift_eq (k : S.κ) :=
    extra02A_lift_obs_eq hObs_eq (pkg.CC.chart k).chart (pkg.CC.chart k).scale_four
      (swarmW05_K_subset_obstacle S') (swarmW05_K_subset_obstacle S)
      (CC'.body_clear k) (pkg.CC.body_clear k) (CC'.puncture_clear k) (pkg.CC.puncture_clear k)
  have hTh_eq (k : S.κ) :
      (CC'.cliffordModel k).model.toThickened.thickening = (pkg.lift k).model.toThickened.thickening := by
    rw [pkg.lift_eq_canonical k]; exact (hLift_eq k).1
  have hCs_eq (k : S.κ) :
      (CC'.cliffordModel k).model.toThickened.coreSurface = (pkg.lift k).model.toThickened.coreSurface := by
    rw [pkg.lift_eq_canonical k]; exact (hLift_eq k).2.1
  have hPf_eq (k : S.κ) :
      (CC'.cliffordModel k).punctureCap.disc.framing = (pkg.lift k).punctureCap.disc.framing := by
    rw [pkg.lift_eq_canonical k]; exact (hLift_eq k).2.2.1
  have hMAf_eq (k : S.κ) :
      (CC'.cliffordModel k).meridianA.framing = (pkg.lift k).meridianA.framing := by
    rw [pkg.lift_eq_canonical k]; exact (hLift_eq k).2.2.2.1
  have hMBf_eq (k : S.κ) :
      (CC'.cliffordModel k).meridianB.framing = (pkg.lift k).meridianB.framing := by
    rw [pkg.lift_eq_canonical k]; exact (hLift_eq k).2.2.2.2.1
  have hMAc_eq (k : S.κ) :
      (CC'.cliffordModel k).meridianA.core = (pkg.lift k).meridianA.core := by
    rw [pkg.lift_eq_canonical k]; exact (hLift_eq k).2.2.2.2.2.1
  have hMBc_eq (k : S.κ) :
      (CC'.cliffordModel k).meridianB.core = (pkg.lift k).meridianB.core := by
    rw [pkg.lift_eq_canonical k]; exact (hLift_eq k).2.2.2.2.2.2.1
  have hMAcm_eq (k : S.κ) :
      discCoreMap4D (CC'.cliffordModel k).meridianA = discCoreMap4D (pkg.lift k).meridianA := by
    rw [pkg.lift_eq_canonical k]; exact (hLift_eq k).2.2.2.2.2.2.2.1
  have hMBcm_eq (k : S.κ) :
      discCoreMap4D (CC'.cliffordModel k).meridianB = discCoreMap4D (pkg.lift k).meridianB := by
    rw [pkg.lift_eq_canonical k]; exact (hLift_eq k).2.2.2.2.2.2.2.2
  let pkg' : SwarmW07CliffordPackage S' S3.cornerSide := {
    CC := CC'
    clifford := pkg.clifford
    clifford_torus := pkg.clifford_torus
    clifford_tubNhd := pkg.clifford_tubNhd
    clifford_capA := pkg.clifford_capA
    clifford_capB := pkg.clifford_capB
    lift := CC'.cliffordModel
    lift_eq_canonical := fun _ => rfl
    q := pkg.q
    q_eq := pkg.q_eq
    q_core := pkg.q_core
    q_clean := pkg.q_clean
    body_hit := fun k => by rw [hCs_eq k]; exact pkg.body_hit k
    body_off_diag := fun k l hkl => by rw [hCs_eq k]; exact pkg.body_off_diag k l hkl
    body_foreign_whitney_clear := fun k l hkl => by rw [hTh_eq k]; exact pkg.body_foreign_whitney_clear k l hkl
    body_own_whitney_model := fun k => by rw [hTh_eq k, hPf_eq k]; exact pkg.body_own_whitney_model k
    body_transverse := pkg.body_transverse
    body_pw := fun k l hkl => by dsimp only; rw [hTh_eq k, hTh_eq l]; exact pkg.body_pw hkl
    puncture_avoids_whitney := fun k => by rw [hPf_eq k]; exact pkg.puncture_avoids_whitney k
    puncture_foreign_clear := fun k l hkl => by rw [hPf_eq k, hTh_eq l, hPf_eq l]; exact pkg.puncture_foreign_clear k l hkl
    body_collar_clear := fun k l => by rw [hTh_eq k]; exact pkg.body_collar_clear k l
    puncture_collar_clear := fun k l => by rw [hPf_eq k]; exact pkg.puncture_collar_clear k l
    meridianA_unique_hit := fun k => by
      obtain ⟨x, y, hhit, htr, huniq⟩ := pkg.meridianA_unique_hit k
      refine ⟨x, y, ?_, ?_, ?_⟩
      · change (CC'.cliffordModel k).meridianA.core x = (F'_thin _).core y
        rw [hMAc_eq k, hF'_core_pt]; exact hhit
      · rw [hMAcm_eq k]; change IsManifoldTransverseAt 4 _ (discCoreMap4D (F'_thin _)) _ _
        rw [hF'_coreMap]; exact htr
      · intro l u v hEq
        change (CC'.cliffordModel k).meridianA.core u = (F'_thin l).core v at hEq
        rw [hMAc_eq k, hF'_core_pt] at hEq; exact huniq l u v hEq
    meridianB_unique_hit := fun k => by
      obtain ⟨x, y, hhit, htr, huniq⟩ := pkg.meridianB_unique_hit k
      refine ⟨x, y, ?_, ?_, ?_⟩
      · change (CC'.cliffordModel k).meridianB.core x = (F'_thin _).core y
        rw [hMBc_eq k, hF'_core_pt]; exact hhit
      · rw [hMBcm_eq k]; change IsManifoldTransverseAt 4 _ (discCoreMap4D (F'_thin _)) _ _
        rw [hF'_coreMap]; exact htr
      · intro l u v hEq
        change (CC'.cliffordModel k).meridianB.core u = (F'_thin l).core v at hEq
        rw [hMBc_eq k, hF'_core_pt] at hEq; exact huniq l u v hEq
  }
  have hBodyObs_eq : pkg'.bodyObstacle_v4 = pkg.bodyObstacle_v4 := by
    ext y; constructor
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inl ((Set.ext_iff.mp hObs_eq y).mp h))
      · exact Or.inl (Or.inr h)
      · rcases Set.mem_iUnion.mp h with ⟨k, hB | hP⟩
        · exact Or.inr (Set.mem_iUnion.mpr ⟨k, Or.inl (hTh_eq k ▸ hB)⟩)
        · exact Or.inr (Set.mem_iUnion.mpr ⟨k, Or.inr (hPf_eq k ▸ hP)⟩)
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inl ((Set.ext_iff.mp hObs_eq y).mpr h))
      · exact Or.inl (Or.inr h)
      · rcases Set.mem_iUnion.mp h with ⟨k, hB | hP⟩
        · exact Or.inr (Set.mem_iUnion.mpr ⟨k, Or.inl ((hTh_eq k).symm ▸ hB)⟩)
        · exact Or.inr (Set.mem_iUnion.mpr ⟨k, Or.inr ((hPf_eq k).symm ▸ hP)⟩)
  let S3' : SwarmW09Stage3Package η_fill P := {
    S := S'
    pushTubes := pushTubes'
    charts := charts'
    excision := extra02A_castExcision hObs_eq.symm S3.excision
    collarDomain := S3.collarDomain
    collarExt := S3.collarExt
    collarDomain_open := S3.collarDomain_open
    collarDomain_contains := S3.collarDomain_contains
    collarExt_smooth := S3.collarExt_smooth
    collarExt_regular := S3.collarExt_regular
    collarExt_eq := S3.collarExt_eq
    inner_match := S3.inner_match
    central_core_clear := S3.central_core_clear
    foreign_core_clear := S3.foreign_core_clear
    bandStart := S3.bandStart
    bandStart_pos := S3.bandStart_pos
    bandStart_lt_half := S3.bandStart_lt_half
    band_regular_injective := S3.band_regular_injective
    band_own_clear := S3.band_own_clear
    band_foreign_clear := S3.band_foreign_clear
    whitney_transverse := S3.whitney_transverse
    whitney_no_triple := S3.whitney_no_triple
    cornerSide := S3.cornerSide
    pkg := pkg'
    private_hit_room := S3.private_hit_room
  }
  let B' : SwarmW12PreparedStage3Bundle η_fill P A := {
    setup := B.setup
    S3 := S3'
    eκ := B.eκ
    hcoreF := fun i => (hF'_core i).trans (B.hcoreF i)
    hcoreMapF := fun i => (hF'_coreMap i).trans (B.hcoreMapF i)
    hG_eq := B.hG_eq
    hpair_fst := B.hpair_fst
    hpair_snd := B.hpair_snd
    houterCollar_eq := B.houterCollar_eq
    hchart_eq := B.hchart_eq
    hZcore_disj_bodyObs := by change Disjoint _ pkg'.bodyObstacle_v4; rw [hBodyObs_eq]; exact B.hZcore_disj_bodyObs
    hZfine_disj_bodyObs := by change Disjoint _ pkg'.bodyObstacle_v4; rw [hBodyObs_eq]; exact B.hZfine_disj_bodyObs
    hmerA_raw_disj_collar := fun k l => by change Disjoint (Set.range (CC'.cliffordModel k).meridianA.framing) _; rw [hMAf_eq k]; exact B.hmerA_raw_disj_collar k l
    hmerB_raw_disj_collar := fun k l => by change Disjoint (Set.range (CC'.cliffordModel k).meridianB.framing) _; rw [hMBf_eq k]; exact B.hmerB_raw_disj_collar k l
    hmerA_raw_disj_whitney := fun k l => by change Disjoint (Set.range (CC'.cliffordModel k).meridianA.framing) _; rw [hMAf_eq k]; exact B.hmerA_raw_disj_whitney k l
    hmerB_raw_disj_whitney := fun k l => by change Disjoint (Set.range (CC'.cliffordModel k).meridianB.framing) _; rw [hMBf_eq k]; exact B.hmerB_raw_disj_whitney k l
    hF_small := fun i => (B.hF_small i).mono (hF'_rng_sub i)
    hF_lf := B.hF_lf.subset hF'_rng_sub
    hF_bij := S'.F'_bij
    hG_bij := B.hG_bij
  }
  let QNF' : SwarmW09CStage3BundleWithQNF η_fill P A := {
    B := B'
    hQNF_own_sub := QNF.hQNF_own_sub
    hQNF_own_surj := QNF.hQNF_own_surj
    hQNF_foreign := QNF.hQNF_foreign
    hWd_band := QNF.hWd_band
    hCol_disj_of_not_thick := QNF.hCol_disj_of_not_thick
    hCol_all_disj_of_not_thick := QNF.hCol_all_disj_of_not_thick
    hBand_all_disj_of_not_thick := QNF.hBand_all_disj_of_not_thick
  }
  let FQ' : SwarmV5FineStage3QNF η_fill P A := {
    Q := QNF'
    bandStart_eq := FQ.bandStart_eq
    W_small_doubleFine := FQ.W_small_doubleFine
    W_self_band_clear := FQ.W_self_band_clear
    W_outer_clear := FQ.W_outer_clear
    hQNF_own_inj := FQ.hQNF_own_inj
  }
  refine ⟨FQ', fun i k => ?_⟩
  change Disjoint (Set.range (F'_thin i).framing) (CC'.cliffordModel k).model.toThickened.thickening
  rw [hTh_eq k]
  exact (hF'_disj_Z i).mono_right (Set.subset_iUnion (fun l => (pkg.lift l).model.toThickened.thickening) k)

end ThinFAvoidAllBodies

/-- Given any `SwarmW09CUnifiedFourTubing QNF` over a body-avoiding sheet family `F'`, the inner
half `{‖q.1‖ ≤ 1/2}` of both tubed meridian discs (`t = 0, 1`) is disjoint from its OWN Clifford
body thickening `(pkg.lift k).model.toThickened.thickening`. -/
lemma swarmP1AExtra_tubed_inner_disj_ownBody
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (QNF : SwarmW09CStage3BundleWithQNF η_fill P A)
    (T : SwarmW09CUnifiedFourTubing QNF)
    (hF_disj_body : ∀ (i : ι) (k : QNF.B.S3.S.κ),
      Disjoint (Set.range (QNF.B.S3.S.F' i).framing)
        (QNF.B.S3.pkg.lift k).model.toThickened.thickening)
    (k : QNF.B.S3.S.κ) (b : Bool) :
    Disjoint
      ((T.M_tubed (k, if b then 1 else 0)).framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 1 / 2})
      (QNF.B.S3.pkg.lift k).model.toThickened.thickening := by
  let pkg := QNF.B.S3.pkg
  have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
  have hraw_disj (q' : StandardHandle) (hq' : ‖(q'.1 : Euc 2)‖ ≤ 1 / 2)
      (hEq : pkg.rawMeridianFraming k b q' ∈ (pkg.lift k).model.toThickened.thickening) : False := by
    have hB_img : pkg.rawMeridianFraming k b q' ∈
        (pkg.CC.chart k).chart.scaledEmbed '' swarmModelStage.toThickened.thickening := by
      rw [pkg.lift_eq_canonical k] at hEq; exact hEq
    obtain ⟨z, hz, hzEq⟩ := hB_img
    have hInj4 := (pkg.CC.chart k).chart.scaledEmbed_injOn (pkg.CC.chart k).scale_four.le
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 := h24 (swarmModelStage_thickening_subset_ball2 hz)
    cases b
    · have hraw_eq : pkg.rawMeridianFraming k false q' =
          (pkg.CC.chart k).chart.scaledEmbed (swarmModelMeridianA.framing q') := by
        change (pkg.lift k).meridianA.framing q' = _; rw [pkg.lift_eq_canonical k]; rfl
      rw [hraw_eq] at hzEq
      exact Set.disjoint_left.mp swarmP1AExtra_modelMeridianA_inner_disj_body ⟨q', hq', rfl⟩
        (hInj4 hz4 (h24 (swarmModelMeridianA_framing_subset_ball2 ⟨q', rfl⟩)) hzEq ▸ hz)
    · have hraw_eq : pkg.rawMeridianFraming k true q' =
          (pkg.CC.chart k).chart.scaledEmbed (swarmModelMeridianB.framing q') := by
        change (pkg.lift k).meridianB.framing q' = _; rw [pkg.lift_eq_canonical k]; rfl
      rw [hraw_eq] at hzEq
      exact Set.disjoint_left.mp swarmP1AExtra_modelMeridianB_inner_disj_body ⟨q', hq', rfl⟩
        (hInj4 hz4 (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨q', rfl⟩)) hzEq ▸ hz)
  rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ hB
  by_cases h316 : (3 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖
  · rw [T.outer_eq_316 (k, if b then 1 else 0) q h316] at hB
    exact hraw_disj q hq (by cases b <;> exact hB)
  · rcases T.in_added (k, if b then 1 else 0) q (lt_of_not_ge h316) with (⟨q', hq', hqEq⟩ | himg) | hg
    · rw [← hqEq] at hB
      exact hraw_disj q' (le_trans hq' (by norm_num)) (by cases b <;> exact hB)
    · exact Set.disjoint_left.mp (hF_disj_body (swarmW09CFourTarget QNF (k, if b then 1 else 0)) k)
        (T.imgBall_sub_F _ himg) hB
    · exact Set.disjoint_left.mp (T.g_clear_disj_charts (k, if b then 1 else 0) k) hg
        (Set.image_mono h24 ((pkg.lift k).body_in_ball2 hB))

#print axioms swarmP1AExtra_modelStage_thickening_norm_sq_le
#print axioms swarmP1AExtra_modelMeridianA_inner_disj_body
#print axioms swarmP1AExtra_modelMeridianB_inner_disj_body
#print axioms swarmP1AExtra_exists_fineStage3QNF_F_avoid_body

end Poincare4DModern.Core
