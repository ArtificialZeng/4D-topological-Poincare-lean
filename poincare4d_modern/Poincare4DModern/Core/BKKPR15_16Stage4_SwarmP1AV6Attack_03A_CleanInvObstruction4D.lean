import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_04_Stage4FullWire4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03A0_LinkSphereModel4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusRound2Prod_04_PureStage1Closer_V5

/-!
# Frontier #3 Attack Module 03A: Formal Obstruction Against Bare `P1AStage4Round1CleanInv`
(`BKKPR15_16Stage4_SwarmP1AV6Attack_03A_CleanInvObstruction4D`)

Directly executes Claude Lead Msg 11 §3(a) (`coord_lead/W2/CLAUDE_LEAD_MSG_11.md`):
proves Obstructions 10A, 10B, and 10C against bare `P1AStage4Round1CleanInv` and `Inv2`-untied
universal `∀ M_B'` quantification (using the smooth embedded model linking 2-sphere from
`SwarmP1AV6Attack_03A0_LinkSphereModel4D`), plus the canonical `ExtraFull` `Sub3` discharge helper
`v6attack_exactCoreUpdate_of_canonical_s2Clear` (respecting `@f3-extra`'s sole ownership of
canonical `Inv2`). All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section ManifoldObstruction10

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Core non-nullhomotopy lemma: no continuous 2-disc spanning `b` avoids `L⁻¹({0})` when `L`
pulls `b` back to a 2-slit winding-`±1` loop `V6AttackTwoSlitLoop L b h`. -/
theorem v6attack_obs10_disc_hits_zero_of_twoSlit
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {L : M → ℂ} (hL_cont : Continuous L) {h : ℝ → BoundaryS1}
    (hLoop : V6AttackTwoSlitLoop L b h)
    (D : C(ClosedD2, M))
    (hD_bdy : ∀ u : BoundaryS1, D (boundaryS1ToD2 u) =
      b.map ⟨(boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩), u.2⟩) :
    ∃ x : ClosedD2, L (D x) = 0 := by
  by_contra hno
  push Not at hno
  let clamp : ℝ → ℝ := fun s => max 0 (min 1 s)
  let rad : ℝ × ℝ → ClosedD2 := fun st =>
    ⟨clamp st.1 • (h st.2).1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (le_max_left _ _),
        mem_sphere_zero_iff_norm.mp (h st.2).2, mul_one]
      exact max_le zero_le_one (min_le_left _ _))⟩
  have hrad_val : ContinuousOn (fun st : ℝ × ℝ => (rad st : Euc 2))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    ((continuous_const.max (continuous_const.min continuous_fst)).continuousOn).smul
      (continuous_subtype_val.comp_continuousOn (hLoop.1.comp continuousOn_snd fun _ hst => hst.2))
  have hrad_cont : ContinuousOn rad (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict] at hrad_val ⊢
    exact hrad_val.subtype_mk _
  let H : ℝ × ℝ → ℂ := fun st => L (D (rad st))
  have hH1 : ∀ t : ℝ, H (1, t) =
      L (b.map ⟨(boundaryS1ToD2 (h t), ⟨0, mem_closedBall_self zero_le_one⟩), (h t).2⟩) := by
    intro t
    have hrad1 : rad (1, t) = boundaryS1ToD2 (h t) := by
      apply Subtype.ext
      change clamp 1 • (h t).1 = (h t).1
      have hc1 : clamp 1 = 1 := by simp [clamp]
      rw [hc1, one_smul]
    dsimp only [H]; rw [hrad1, hD_bdy (h t)]
  refine SwarmV5Close.v5c_not_nullhomotopic_two_slit_loop H
    ((hL_cont.comp D.continuous).comp_continuousOn hrad_cont)
    (fun s _ t _ => hno _)
    (fun s _ => by dsimp only [H, rad]; rw [hLoop.2.1])
    (fun t _ => by
      dsimp only [H, rad]
      have hc0 : clamp 0 = 0 := by simp [clamp]
      simp only [hc0, zero_smul])
    (fun t ht => by rw [hH1 t]; exact hLoop.2.2.1 t ht)
    (fun t ht => by rw [hH1 t]; exact hLoop.2.2.2.1 t ht)
    (by rw [hH1 0]; exact hLoop.2.2.2.2.1)
    (by rw [hH1 (1 / 2)]; exact hLoop.2.2.2.2.2)

/-- Smooth embedded linking 2-sphere lifted into `(Qv.Q.cornerChart k).chart.imgBall`. -/
def v6attack_obs10_linkSphere
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) : Set M :=
  (Qv.Q.cornerChart k).chart.scaledEmbed '' v6attack_obs10_modelLinkSphere

open Classical in
/-- Global continuous linking map `M → ℂ` vanishing strictly on `v6attack_obs10_linkSphere Qv k`. -/
def v6attack_obs10_linkMap
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) (y : M) : ℂ :=
  let ch := (Qv.Q.cornerChart k).chart
  if y ∈ ch.scaledEmbed '' Metric.ball (0 : Euc4) 2
  then v6attack_obs10_modelLinkBlend (ch.scaledAffineHomeo.symm (ch.e y))
  else 1

private lemma v6attack_obs10_ball2_sub_rad
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    Metric.ball (0 : Euc4) 2 ⊆
      Metric.ball (0 : Euc4) ((Qv.Q.cornerChart k).chart.radius / (Qv.Q.cornerChart k).chart.scale) :=
  Metric.ball_subset_ball (by
    have h4 := (Qv.Q.cornerChart k).scale_four
    have := (lt_div_iff₀ (Qv.Q.cornerChart k).chart.scale_pos).mpr h4
    linarith)

private lemma v6attack_obs10_scaledEmbed_mem_imgBall
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) {z : Euc4} (hz : z ∈ Metric.ball (0 : Euc4) 2) :
    (Qv.Q.cornerChart k).chart.scaledEmbed z ∈ (Qv.Q.cornerChart k).chart.imgBall :=
  ⟨_, Metric.ball_subset_closedBall
    ((Qv.Q.cornerChart k).chart.scaledAffine_mem_ball_of_mem_ball
      (v6attack_obs10_ball2_sub_rad Qv k hz)), rfl⟩

private lemma v6attack_obs10_invCh_left
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) {z : Euc4} (hz : z ∈ Metric.ball (0 : Euc4) 2) :
    let ch := (Qv.Q.cornerChart k).chart
    ch.scaledAffineHomeo.symm (ch.e (ch.scaledEmbed z)) = z := by
  intro ch
  dsimp only [SmoothChart4D.scaledEmbed]
  rw [ch.e.right_inv (ch.closedBall_subset_target (Metric.ball_subset_closedBall
    (ch.scaledAffine_mem_ball_of_mem_ball (v6attack_obs10_ball2_sub_rad Qv k hz))))]
  exact ch.scaledAffineHomeo.symm_apply_apply z

lemma v6attack_obs10_linkMap_on_ball2
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) {z : Euc4} (hz : z ∈ Metric.ball (0 : Euc4) 2) :
    v6attack_obs10_linkMap Qv k ((Qv.Q.cornerChart k).chart.scaledEmbed z) =
      v6attack_obs10_modelLinkBlend z := by
  have hmem : (Qv.Q.cornerChart k).chart.scaledEmbed z ∈
      (Qv.Q.cornerChart k).chart.scaledEmbed '' Metric.ball (0 : Euc4) 2 := ⟨z, hz, rfl⟩
  simp only [v6attack_obs10_linkMap, hmem, ↓reduceIte, v6attack_obs10_invCh_left Qv k hz]

lemma v6attack_obs10_continuous_linkMap
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    Continuous (v6attack_obs10_linkMap Qv k) := by
  let ch := (Qv.Q.cornerChart k).chart
  let U₁ : Set M := ch.scaledEmbed '' Metric.ball (0 : Euc4) 2
  let K₁ : Set M := ch.scaledEmbed '' Metric.closedBall (0 : Euc4) (39 / 20)
  have hB2_sub := v6attack_obs10_ball2_sub_rad Qv k
  have hU₁_open : IsOpen U₁ := ch.scaledEmbed_isOpen_of_subset_ball Metric.isOpen_ball hB2_sub
  have hU₁_src : U₁ ⊆ ch.e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact ch.e.map_target (ch.closedBall_subset_target (Metric.ball_subset_closedBall
      (ch.scaledAffine_mem_ball_of_mem_ball (hB2_sub hz))))
  have hK₁_cpt : IsCompact K₁ := by
    have hsub4 : Metric.closedBall (0 : Euc4) (39 / 20) ⊆ Metric.closedBall (0 : Euc4) 4 :=
      Metric.closedBall_subset_closedBall (by norm_num)
    exact (isCompact_closedBall (0 : Euc4) (39 / 20)).image_of_continuousOn
      ((ch.scaledEmbed_continuousOn (Qv.Q.cornerChart k).scale_four.le).mono hsub4)
  have hU₂_open : IsOpen K₁ᶜ := hK₁_cpt.isClosed.isOpen_compl
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ U₁
  · have hcont : ContinuousOn (fun x => v6attack_obs10_modelLinkBlend (ch.scaledAffineHomeo.symm (ch.e x))) U₁ :=
      v6attack_obs10_continuous_modelLinkBlend.comp_continuousOn
        ((ch.scaledAffineHomeo.symm.continuous.comp_continuousOn ch.e.continuousOn_toFun).mono hU₁_src)
    refine (hcont.continuousAt (hU₁_open.mem_nhds hy)).congr ?_
    filter_upwards [hU₁_open.mem_nhds hy] with x hx
    unfold v6attack_obs10_linkMap; dsimp only
    split_ifs with h
    · rfl
    · exact absurd hx h
  · have hy₂ : y ∈ K₁ᶜ := fun hmem => hy (by
      rcases hmem with ⟨z, hz, rfl⟩
      exact ⟨z, Metric.closedBall_subset_ball (by norm_num) hz, rfl⟩)
    refine (continuousAt_const (y := (1 : ℂ))).congr ?_
    filter_upwards [hU₂_open.mem_nhds hy₂] with x hx
    by_cases hx₁ : x ∈ U₁
    · rcases hx₁ with ⟨z, hz, rfl⟩
      rw [v6attack_obs10_linkMap_on_ball2 Qv k hz]
      have hge : (39 / 20 : ℝ) ≤ ‖z‖ := by
        by_contra hlt
        exact hx ⟨z, mem_closedBall_zero_iff.mpr (not_le.mp hlt).le, rfl⟩
      exact (v6attack_obs10_modelLinkBlend_eq_one hge).symm
    · unfold v6attack_obs10_linkMap; dsimp only
      split_ifs with h
      · exact absurd h hx₁
      · rfl

lemma v6attack_obs10_linkMap_zero_iff
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) (y : M) :
    v6attack_obs10_linkMap Qv k y = 0 ↔ y ∈ v6attack_obs10_linkSphere Qv k := by
  constructor
  · intro h0
    by_cases hy : y ∈ (Qv.Q.cornerChart k).chart.scaledEmbed '' Metric.ball (0 : Euc4) 2
    · rcases hy with ⟨z, hz, rfl⟩
      rw [v6attack_obs10_linkMap_on_ball2 Qv k hz, v6attack_obs10_modelLinkBlend_eq_zero_iff] at h0
      exact ⟨z, h0, rfl⟩
    · simp only [v6attack_obs10_linkMap, hy, ↓reduceIte] at h0
      exact absurd h0 one_ne_zero
  · rintro ⟨z, hz, rfl⟩
    have hz2 : z ∈ Metric.ball (0 : Euc4) 2 :=
      Metric.ball_subset_ball (by norm_num) (v6attack_obs10_modelLinkSphere_subset_ball19 hz)
    rw [v6attack_obs10_linkMap_on_ball2 Qv k hz2, v6attack_obs10_modelLinkBlend_eq_zero_iff]
    exact hz

/-- **Explicit 2-Slit Winding-`±1` Pullback on `basisB k`**: holds for EVERY `P1APreparedStage3Output_v5`
(requiring ZERO extra fields beyond `Qv.capB_matches_model_collar`). -/
theorem v6attack_obs10_basisB_twoSlit
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    V6AttackTwoSlitLoop (v6attack_obs10_linkMap Qv k)
      (preparedCapBoundary (Qv.Q.transverseSurface k)
        (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)))
      v6attack_obs10_basisBLoop := by
  let jB : PreparedCapIndex (Qv.Q.transverseSurface k) :=
    Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
  have hval : ∀ t : ℝ,
      let θ : ℝ := 3 * Real.pi / 2 - 2 * Real.pi * t
      v6attack_obs10_linkMap Qv k
        ((preparedCapBoundary (Qv.Q.transverseSurface k) jB).map
          ⟨(boundaryS1ToD2 (v6attack_obs10_basisBLoop t), ⟨0, mem_closedBall_self zero_le_one⟩),
            (v6attack_obs10_basisBLoop t).2⟩) =
      ⟨(9 / 16 : ℝ) * (63 / 64 : ℝ) ^ 2 +
          (25 / 16 : ℝ) * ((63 / 64 : ℝ) * Real.cos θ - 1) ^ 2 - 1,
        (63 / 64 : ℝ) * Real.sin θ⟩ := by
    intro t θ
    let u := v6attack_obs10_basisBLoop t
    let q : attachingRegion := ⟨(boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩), u.2⟩
    have hq_half : (1 / 2 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ := by
      change (1 / 2 : ℝ) ≤ ‖u.1‖; rw [mem_sphere_zero_iff_norm.mp u.2]; norm_num
    have hmap : (preparedCapBoundary (Qv.Q.transverseSurface k) jB).map q =
        (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing q.1) := by
      rw [← (Qv.capSmooth k jB).disc.agrees_boundary q, Qv.capSmooth_eq k jB,
        Qv.capB_matches_model_collar k q.1 hq_half]
    obtain ⟨hnf, hs⟩ := v6attack_obs10_basisBLoop_snd t
    have hns : ‖euc4SndCLM (swarmModelMeridianB.framing q.1)‖ = 63 / 64 := by
      rw [hs, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have h1 : ‖(WithLp.toLp 2 ![Real.cos θ, Real.sin θ] : Euc 2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        change ‖Real.cos θ‖ ^ 2 + ‖Real.sin θ‖ ^ 2 = 1
        simp only [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      have h2 : ‖(WithLp.toLp 2 ![Real.cos θ, Real.sin θ] : Euc 2)‖ = 1 := by
        nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos θ, Real.sin θ] : Euc 2)]
      rw [h2, mul_one]
    have hnz : ‖swarmModelMeridianB.framing q.1‖ ≤ 19 / 10 := by
      have hsp := v6attack_obs10_norm_sq_split (swarmModelMeridianB.framing q.1)
      rw [hnf, hns] at hsp
      nlinarith [norm_nonneg (swarmModelMeridianB.framing q.1)]
    have hz2 : swarmModelMeridianB.framing q.1 ∈ Metric.ball (0 : Euc4) 2 :=
      mem_ball_zero_iff.mpr (by linarith)
    rw [hmap, v6attack_obs10_linkMap_on_ball2 Qv k hz2, v6attack_obs10_modelLinkBlend_eq_raw hnz]
    apply Complex.ext
    · change v6attack_obs10_modelLinkRe (swarmModelMeridianB.framing q.1) = _
      unfold v6attack_obs10_modelLinkRe; rw [hnf, hs]; rfl
    · change v6attack_obs10_modelLinkIm (swarmModelMeridianB.framing q.1) = _
      unfold v6attack_obs10_modelLinkIm; rw [hs]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hθ : Continuous (fun t : ℝ => 3 * Real.pi / 2 - 2 * Real.pi * t) :=
      continuous_const.sub (continuous_const.mul continuous_id)
    have hy : Continuous (fun t : ℝ =>
        (WithLp.toLp 2 ![Real.cos (3 * Real.pi / 2 - 2 * Real.pi * t),
          Real.sin (3 * Real.pi / 2 - 2 * Real.pi * t)] : Euc 2)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i
        · exact Real.continuous_cos.comp hθ
        · exact Real.continuous_sin.comp hθ)
    exact ((continuous_subtype_val.comp
      (v6attack_obs10_diskShiftS1Homeo.symm.continuous.comp (hy.subtype_mk _))).neg.subtype_mk _).continuousOn
  · apply Subtype.ext; dsimp only [v6attack_obs10_basisBLoop]
    congr 1; congr 1; congr 1; apply Subtype.ext; ext i; fin_cases i
    · change Real.cos (3 * Real.pi / 2 - 2 * Real.pi * 0) = Real.cos (3 * Real.pi / 2 - 2 * Real.pi * 1)
      have : 3 * Real.pi / 2 - 2 * Real.pi * 0 = (3 * Real.pi / 2 - 2 * Real.pi * 1) + 2 * Real.pi := by ring
      rw [this, Real.cos_add_two_pi]
    · change Real.sin (3 * Real.pi / 2 - 2 * Real.pi * 0) = Real.sin (3 * Real.pi / 2 - 2 * Real.pi * 1)
      have : 3 * Real.pi / 2 - 2 * Real.pi * 0 = (3 * Real.pi / 2 - 2 * Real.pi * 1) + 2 * Real.pi := by ring
      rw [this, Real.sin_add_two_pi]
  · intro t ht
    rw [hval t]; dsimp only
    have hθ_lo : Real.pi / 2 ≤ 3 * Real.pi / 2 - 2 * Real.pi * t := by
      nlinarith [ht.2, Real.pi_pos]
    have hθ_hi : 3 * Real.pi / 2 - 2 * Real.pi * t ≤ 3 * Real.pi / 2 := by
      nlinarith [ht.1, Real.pi_pos]
    have hcos : Real.cos (3 * Real.pi / 2 - 2 * Real.pi * t) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hθ_lo (by linarith)
    nlinarith
  · intro t ht ⟨hre, him⟩
    rw [hval t] at hre him; dsimp only at hre him
    have hsin0 : Real.sin (3 * Real.pi / 2 - 2 * Real.pi * t) = 0 := by linarith
    have hθ_lo : -(Real.pi / 2) ≤ 3 * Real.pi / 2 - 2 * Real.pi * t := by
      nlinarith [ht.2, Real.pi_pos]
    have hθ_hi : 3 * Real.pi / 2 - 2 * Real.pi * t ≤ Real.pi / 2 := by
      nlinarith [ht.1, Real.pi_pos]
    have hcos_sq : Real.cos (3 * Real.pi / 2 - 2 * Real.pi * t) ^ 2 = 1 := by
      nlinarith [Real.cos_sq_add_sin_sq (3 * Real.pi / 2 - 2 * Real.pi * t)]
    have hcos_nn : 0 ≤ Real.cos (3 * Real.pi / 2 - 2 * Real.pi * t) :=
      Real.cos_nonneg_of_mem_Icc ⟨hθ_lo, hθ_hi⟩
    have hcos1 : Real.cos (3 * Real.pi / 2 - 2 * Real.pi * t) = 1 := by nlinarith
    rw [hcos1] at hre; norm_num at hre
  · rw [hval 0]; dsimp only
    have h1 : 3 * Real.pi / 2 - 2 * Real.pi * 0 = 3 * Real.pi / 2 := by ring
    have h2 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [h1, h2]; norm_num
  · rw [hval (1 / 2)]; dsimp only
    have h1 : 3 * Real.pi / 2 - 2 * Real.pi * (1 / 2) = Real.pi / 2 := by ring
    rw [h1, Real.sin_pi_div_two]; norm_num

/-- **Obstruction 10A (General Homological Obstruction Against Bare `P1AStage4Round1CleanInv`)**:
Even when `SwarmP1AStage3ExtraFull` AND `P1AStage4Round1CleanInv` both hold, if any continuous
`L : M → ℂ` vanishes only inside `S2_r1`'s Stage-2 bodies and pulls `basisB k` back to a
`V6AttackTwoSlitLoop`, then **`IsEmpty (SwarmRound2ExactCoreUpdateData S2_r1)`**! -/
theorem v6attack_obs10A_isEmpty_of_body_linking_basisB
    {η η_branch η_capB : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (k : Qv.Q.S.κ) {L : M → ℂ} (hL_cont : Continuous L)
    (hL_zero : ∀ x : M, L x = 0 →
      x ∈ ⋃ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
        (S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GB l j).bodyCarrier)
    {h : ℝ → BoundaryS1}
    (hLoop : V6AttackTwoSlitLoop L
      (preparedCapBoundary (Qv.Q.transverseSurface k)
        (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))) h) :
    IsEmpty (SwarmV5.SwarmRound2ExactCoreUpdateData
      (η_branch := η_branch) (η_capB := η_capB) S2_r1) := by
  refine ⟨fun U => ?_⟩
  obtain ⟨x, hx0⟩ := v6attack_obs10_disc_hits_zero_of_twoSlit hL_cont hLoop (U.M_B k).disc.core
    (fun u => (U.M_B k).disc.agrees_boundary
      ⟨(boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩), u.2⟩)
  rcases Set.mem_iUnion₂.mp (hL_zero _ hx0) with ⟨l, j, hGA | hGB⟩
  · exact Set.disjoint_left.mp (U.hS2Body_clear_exact k l j).1 hGA (Or.inr ⟨x, rfl⟩)
  · exact Set.disjoint_left.mp (U.hS2Body_clear_exact k l j).2 hGB (Or.inr ⟨x, rfl⟩)

/-- **Obstruction 10B (Cleanliness of Explicit Embedded Linking 2-Sphere `v6attack_obs10_linkSphere`)**:
Under `cornerChart_pw` (exported by both `ExtraCore` and `ExtraFull`), for EVERY `k : Qv.Q.S.κ`,
`v6attack_obs10_linkSphere Qv k` lies inside `(Qv.Q.cornerChart k).chart.imgBall` (diameter
`stage4PieceRadius_A3 η`), is a compact smoothly embedded `S²`, and is **100% DISJOINT** from:
1. EVERY `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m` (`∀ m`, both `m = k` and `m ≠ k`!),
2. EVERY `(Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing`,
3. EVERY lifted parallel Clifford torus `swarmLiftParTorus Qv hLift m sgn α ρ` (`∀ m`). -/
theorem v6attack_obs10B_linkSphere_clean
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCornerPw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    (k : Qv.Q.S.κ) :
    v6attack_obs10_linkSphere Qv k ⊆ (Qv.Q.cornerChart k).chart.imgBall ∧
    HasControlDiameter r (stage4PieceRadius_A3 η) (v6attack_obs10_linkSphere Qv k) ∧
    (∀ m : Qv.Q.S.κ, Disjoint (v6attack_obs10_linkSphere Qv k)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
    (∀ m : Qv.Q.S.κ, Disjoint (v6attack_obs10_linkSphere Qv k)
      ((Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing)) ∧
    (∀ (m : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
      (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
      Disjoint (v6attack_obs10_linkSphere Qv k)
        ((SwarmV5.swarmLiftParTorus Qv hLift m sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D)) := by
  have hsub_img : v6attack_obs10_linkSphere Qv k ⊆ (Qv.Q.cornerChart k).chart.imgBall := by
    rintro _ ⟨z, hz, rfl⟩
    exact v6attack_obs10_scaledEmbed_mem_imgBall Qv k
      (Metric.ball_subset_ball (by norm_num) (v6attack_obs10_modelLinkSphere_subset_ball19 hz))
  have hBP_sub_img (m : Qv.Q.S.κ) :
      (Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing ⊆
        (Qv.Q.cornerChart m).chart.imgBall := by
    rintro y (hB | ⟨p, rfl⟩)
    · rw [hLift.body_thickening_eq m] at hB
      rcases hB with ⟨z, hz, rfl⟩
      obtain ⟨hf, -, hs⟩ := v6attack_obs10_modelBody_norms hz
      have hsp := v6attack_obs10_norm_sq_split z
      have hz2 : z ∈ Metric.ball (0 : Euc4) 2 := mem_ball_zero_iff.mpr (by
        nlinarith [norm_nonneg z, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z)])
      exact v6attack_obs10_scaledEmbed_mem_imgBall Qv m hz2
    · rw [hLift.puncture_framing_eq m p]
      obtain ⟨hf, -, hs⟩ := v6attack_obs10_modelPunc_norms p
      have hsp := v6attack_obs10_norm_sq_split (swarmModelPuncture.framing p)
      have hz2 : swarmModelPuncture.framing p ∈ Metric.ball (0 : Euc4) 2 := mem_ball_zero_iff.mpr (by
        nlinarith [norm_nonneg (swarmModelPuncture.framing p),
          norm_nonneg (euc4FstCLM (swarmModelPuncture.framing p)),
          norm_nonneg (euc4SndCLM (swarmModelPuncture.framing p))])
      exact v6attack_obs10_scaledEmbed_mem_imgBall Qv m hz2
  have hSlab_sub_img (m : Qv.Q.S.κ) :
      v6attack_capBOuterSlab Qv m ⊆ (Qv.Q.cornerChart m).chart.imgBall := by
    rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩
    exact v6attack_obs10_scaledEmbed_mem_imgBall Qv m (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)
  have hNeck_sub_BP (m : Qv.Q.S.κ) :
      ((fun u : SphereS2 => (Qv.Q.cornerChart m).chart.scaledEmbed
        (swarmBlendNeckShifted (1 / 16) (u.1, 0))) '' swarmContractionNeck) ⊆
      (Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing := by
    rintro _ ⟨u, hu, rfl⟩
    rcases swarmBlendNeckShifted_core_mem_body_or_puncture (1 / 16) hu with hB | ⟨p, hp⟩
    · left; rw [hLift.body_thickening_eq m]; exact ⟨_, hB, rfl⟩
    · right; exact ⟨p, by rw [hLift.puncture_framing_eq m p, hp]⟩
  have hInj4 := (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le
  have hBP_disj (m : Qv.Q.S.κ) :
      Disjoint (v6attack_obs10_linkSphere Qv k)
        ((Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing) := by
    by_cases hkm : k = m
    · subst hkm
      rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ (hB | ⟨p, hp⟩)
      · rw [hLift.body_thickening_eq k] at hB
        rcases hB with ⟨w, hw, hEq⟩
        obtain ⟨hf, hs_lo, hs_hi⟩ := v6attack_obs10_modelBody_norms hw
        have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
            (v6attack_obs10_modelLinkSphere_subset_ball19 hz))
        have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 := mem_closedBall_zero_iff.mpr (by
          have := v6attack_obs10_norm_sq_split w
          nlinarith [norm_nonneg w, norm_nonneg (euc4FstCLM w), norm_nonneg (euc4SndCLM w)])
        have hzw := hInj4 hz4 hw4 hEq.symm
        exact v6attack_obs10_modelLinkSphere_disj_of_bodyNorms hf hs_lo hs_hi (hzw ▸ hz)
      · rw [hLift.puncture_framing_eq k p] at hp
        obtain ⟨hf, hs_lo, hs_hi⟩ := v6attack_obs10_modelPunc_norms p
        have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
            (v6attack_obs10_modelLinkSphere_subset_ball19 hz))
        have hw4 : swarmModelPuncture.framing p ∈ Metric.closedBall (0 : Euc4) 4 :=
          mem_closedBall_zero_iff.mpr (by
            have := v6attack_obs10_norm_sq_split (swarmModelPuncture.framing p)
            nlinarith [norm_nonneg (swarmModelPuncture.framing p),
              norm_nonneg (euc4FstCLM (swarmModelPuncture.framing p)),
              norm_nonneg (euc4SndCLM (swarmModelPuncture.framing p))])
        have hzw := hInj4 hz4 hw4 hp.symm
        exact v6attack_obs10_modelLinkSphere_disj_of_bodyNorms hf hs_lo hs_hi (hzw ▸ hz)
    · exact (hCornerPw hkm).mono hsub_img (hBP_sub_img m)
  have hNS_disj (m : Qv.Q.S.κ) :
      Disjoint (v6attack_obs10_linkSphere Qv k)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
    refine Disjoint.union_right ((hBP_disj m).mono_right (hNeck_sub_BP m)) ?_
    by_cases hkm : k = m
    · subst hkm
      rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hEq⟩
      rw [v6attack_modelSlabB_eq] at hw
      have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
          (v6attack_obs10_modelLinkSphere_subset_ball19 hz))
      have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 := mem_closedBall_zero_iff.mpr (by
        have := v6attack_obs10_norm_sq_split w
        obtain ⟨hnf, -, -, -, hns_hi⟩ := hw
        nlinarith [norm_nonneg w, norm_nonneg (euc4SndCLM w)])
      exact Set.disjoint_left.mp v6attack_obs10_modelLinkSphere_disj_modelSlabB
        (hInj4 hz4 hw4 hEq.symm ▸ hz) hw
    · exact (hCornerPw hkm).mono hsub_img (hSlab_sub_img m)
  exact ⟨hsub_img, (Qv.Q.cornerChart k).imgBall_small.mono hsub_img, hNS_disj, hBP_disj,
    fun m sgn _ _ hα hρ0 hρ =>
      (hBP_disj m).mono_right (SwarmV5.swarmLiftParTorus Qv hLift m sgn hα hρ0 hρ).subset_body_union_puncture⟩

/-- **Obstruction 10B (Universal Linking of `basisB k`)**: EVERY continuous 2-disc
`D : C(ClosedD2, M)` spanning `basisB k` MUST hit `v6attack_obs10_linkSphere Qv k`. -/
theorem v6attack_obs10B_any_disc_hits_linkSphere
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ)
    (D : C(ClosedD2, M))
    (hD_bdy : ∀ u : BoundaryS1, D (boundaryS1ToD2 u) =
      (preparedCapBoundary (Qv.Q.transverseSurface k)
        (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).map
        ⟨(boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩), u.2⟩) :
    (Set.range D ∩ v6attack_obs10_linkSphere Qv k).Nonempty := by
  obtain ⟨x, hx0⟩ := v6attack_obs10_disc_hits_zero_of_twoSlit
    (v6attack_obs10_continuous_linkMap Qv k) (v6attack_obs10_basisB_twoSlit Qv k) D hD_bdy
  exact ⟨D x, ⟨x, rfl⟩, (v6attack_obs10_linkMap_zero_iff Qv k _).mp hx0⟩

/-- **Obstruction 10B (Every Smooth B-Cap Hits `v6attack_obs10_linkSphere Qv k`)** — regardless of
collar matching, diameter, or moves! -/
theorem v6attack_obs10B_any_capB_hits_linkSphere
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ)
    (M_B : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)))) :
    (Set.range M_B.disc.core ∩ v6attack_obs10_linkSphere Qv k).Nonempty :=
  v6attack_obs10B_any_disc_hits_linkSphere Qv k M_B.disc.core
    (fun u => M_B.disc.agrees_boundary
      ⟨(boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩), u.2⟩)

/-- **Obstruction 10B (Flagship Concrete Obstruction Against Bare `P1AStage4Round1CleanInv`)**:
ANY Stage-2 handoff `S2_r1` containing `v6attack_obs10_linkSphere Qv k` inside its Stage-2 bodies
(which violates **ZERO** clauses of `P1AStage4Round1CleanInv` — `v6attack_obs10B_linkSphere_clean`
proves `S²_link` avoids ALL `swarmRound2ModelExactNeckAndSlab Qv m`, ALL `Body ∪ Punc`, and ALL
lifted parallel Clifford tori!) satisfies **`IsEmpty (SwarmRound2ExactCoreUpdateData S2_r1)`**! -/
theorem v6attack_obs10B_isEmpty_of_body_contains_linkSphere
    {η η_branch η_capB : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (k : Qv.Q.S.κ)
    (hSub : v6attack_obs10_linkSphere Qv k ⊆
      ⋃ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
        (S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GB l j).bodyCarrier) :
    IsEmpty (SwarmV5.SwarmRound2ExactCoreUpdateData
      (η_branch := η_branch) (η_capB := η_capB) S2_r1) :=
  v6attack_obs10A_isEmpty_of_body_linking_basisB S2_r1 k
    (v6attack_obs10_continuous_linkMap Qv k)
    (fun _ hx0 => hSub ((v6attack_obs10_linkMap_zero_iff Qv k _).mp hx0))
    (v6attack_obs10_basisB_twoSlit Qv k)

omit [SecondCountableTopology M] in
/-- **Obstruction 10C (Seam Flaw of `Inv2`-Untied Universal `∀ M_B'` Quantification)**:
If a `Sub3` sublemma quantifies universally over an arbitrary `M_B' k` untied to `Inv2` (or to
`Qv.capSmooth k B`), any `M_B' k` whose 2D core contains the zero locus of a continuous `L : M → ℂ`
linking a Stage-2 top-cap attaching circle `b_top` (e.g. `basisA r` or `basisB r` of `S2_r1.GA l j`)
admits **NO** top cap `C_top : SmoothCap4D b_top` disjoint from `Set.range (M_B' k).disc.core`! -/
theorem v6attack_obs10C_no_disjoint_topCap_of_MB_linking
    {K_obs K_B : Set M} {b_top : FramedDiskBoundary M K_obs} {b_B : FramedDiskBoundary M K_B}
    (M_B' : SmoothCap4D b_B)
    {L : M → ℂ} (hL_cont : Continuous L)
    (hL_zero : ∀ x : M, L x = 0 → x ∈ Set.range M_B'.disc.core)
    {h : ℝ → BoundaryS1} (hLoop : V6AttackTwoSlitLoop L b_top h) :
    ¬ ∃ C_top : SmoothCap4D b_top,
      Disjoint (Set.range C_top.disc.core) (Set.range M_B'.disc.core) := by
  rintro ⟨C_top, hDisj⟩
  obtain ⟨x, hx0⟩ := v6attack_obs10_disc_hits_zero_of_twoSlit hL_cont hLoop C_top.disc.core
    (fun u => C_top.disc.agrees_boundary
      ⟨(boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩), u.2⟩)
  exact Set.disjoint_left.mp hDisj ⟨x, rfl⟩ (hL_zero _ hx0)

end ManifoldObstruction10

section CanonicalExtraFullDischarge

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Unconditional lifted parallel-torus exact-dual clearance against canonical `Qv.capSmooth k B`,
derived purely from `SwarmP1AStage3ExtraFull.cap_inner_disj_own_body` (no active-writer imports). -/
theorem v6attack_parTorus_disj_canonicalCapB_exactDual
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (k l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8) :
    let hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
    let hρ32 : ρ ≤ 1 / 32 := by linarith
    let jB : PreparedCapIndex (Qv.Q.transverseSurface k) :=
      Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
    Disjoint
      ((SwarmV5.swarmLiftParTorus Qv hLift l sgn hα16 hρ0 hρ32).torusMap '' swarmFullThickTorus4D)
      (SwarmV5.swarmRound2ExactDualCore Qv k (Qv.capSmooth k jB)) := by
  intro hα16 hρ32 jB
  have hCol : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (Qv.capSmooth k jB).disc.framing p =
        (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p) := fun p hp => by
    rw [Qv.capSmooth_eq k jB, Qv.capB_matches_model_collar k p hp]
  refine SwarmV5.swarm_round2Prod_parTorus_clear_exactDual_of_core_clear Qv hLift k l
    (Qv.capSmooth k jB) hCol sgn hα0 hα200 hρ0 hρ8 ?_
  by_cases hkl : k = l
  · subst hkl
    rw [Set.disjoint_left]; rintro _ hyT ⟨u, rfl⟩
    by_cases hu : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
    · exact Set.disjoint_left.mp
        (SwarmV5.swarm_round2Prod_parTorus_disjoint_all_capB_collarSlab Qv hLift k k
          (Qv.capSmooth k jB) hCol sgn hα0 hα200 hρ0 hρ8)
        hyT ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hu, rfl⟩, rfl⟩
    · rcases (SwarmV5.swarmLiftParTorus Qv hLift k sgn hα16 hρ0 hρ32).subset_body_union_puncture hyT
        with hB | hP
      · have hmem : (Qv.capSmooth k jB).disc.core u ∈
            preparedCapFraming (Qv.Q.transverseSurface k) jB ''
              {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2} :=
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), (not_le.mp hu).le, by
            rw [← Qv.capSmooth_eq k jB]; rfl⟩
        exact Set.disjoint_left.mp (hFull.cap_inner_disj_own_body k jB) hmem hB
      · have hmem : (Qv.capSmooth k jB).disc.core u ∈
            Set.range (preparedCapFraming (Qv.Q.transverseSurface k) jB) :=
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), by rw [← Qv.capSmooth_eq k jB]; rfl⟩
        exact Set.disjoint_left.mp (Qv.cap_puncture_clear k k jB) hmem hP
  · have hFor : Disjoint (Set.range (Qv.capSmooth k jB).disc.framing)
        ((Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing) := by
      have heq : Set.range (Qv.capSmooth k jB).disc.framing =
          Set.range (preparedCapFraming (Qv.Q.transverseSurface k) jB) := by
        rw [Qv.capSmooth_eq k jB]
      rw [heq]
      exact Disjoint.union_right (Qv.cap_foreign_body_clear k l hkl jB) (Qv.cap_puncture_clear k l jB)
    exact hFor.symm.mono
      (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα16 hρ0 hρ32).subset_body_union_puncture
      (Qv.capSmooth k jB).disc.range_core_subset

/-- **Canonical `ExtraFull` `Sub3` Discharge Lemma** (respecting `@f3-extra`'s sole ownership of
canonical `Inv2` per Msg 11 §3(a)): automatically verifies canonical `M_B k := Qv.capSmooth k B`
validity AND Stage-1 torus exact-dual clearance, producing `SwarmRound2ExactCoreUpdateData S2_r1`
directly from post-puncture Stage-2 body & 2D top-cap core exact-dual clearance.
(Note: `hS2Body` automatically forbids `v6attack_obs10_linkSphere Qv k ⊆ bodyCarrier` via
`v6attack_obs10B_any_capB_hits_linkSphere`!) -/
theorem v6attack_exactCoreUpdate_of_canonical_s2Clear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_kind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (hS2Body : ∀ k l j,
      let jB : PreparedCapIndex (Qv.Q.transverseSurface k) :=
        Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
      let dualCore := SwarmV5.swarmRound2ExactDualCore Qv k (Qv.capSmooth k jB)
      Disjoint (S2_r1.GA l j).bodyCarrier dualCore ∧
      Disjoint (S2_r1.GB l j).bodyCarrier dualCore)
    (hTopCore : ∀ k l j,
      let jB : PreparedCapIndex (Qv.Q.transverseSurface k) :=
        Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
      let dualCore := SwarmV5.swarmRound2ExactDualCore Qv k (Qv.capSmooth k jB)
      (∀ i, Disjoint (Set.range ((S2_r1.GA l j).childA i).disc.core) dualCore) ∧
      (∀ i, Disjoint (Set.range ((S2_r1.GA l j).childB i).disc.core) dualCore) ∧
      (∀ i, Disjoint (Set.range ((S2_r1.GB l j).childA i).disc.core) dualCore) ∧
      (∀ i, Disjoint (Set.range ((S2_r1.GB l j).childB i).disc.core) dualCore)) :
    Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData
      (η_branch := SwarmV5.swarmGuidePieceRadius η_fill)
      (η_capB := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
      S2_r1) := by
  let jB (k : Qv.Q.S.κ) : PreparedCapIndex (Qv.Q.transverseSurface k) :=
    Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
  let M_B (k : Qv.Q.S.κ) := Qv.capSmooth k (jB k)
  have hVal (k : Qv.Q.S.κ) := SwarmV5.swarm_round2Prod_canonical_capB_valid Qv k
  have hDualSub (k : Qv.Q.S.κ) :
      SwarmV5.swarmRound2ExactDualCore Qv k (M_B k) ⊆
        (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) ∪
        (⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
          Set.range (Qv.capSmooth m c).disc.framing) := by
    rintro y ((hNeck | ⟨p, hp, rfl⟩) | ⟨u, rfl⟩)
    · exact Or.inl (Set.mem_iUnion.mpr ⟨k, Or.inl hNeck⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨k, jB k, ⟨p, rfl⟩⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨k, jB k, (M_B k).disc.range_core_subset ⟨u, rfl⟩⟩)
  have hTor : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)) := by
    intro k l j
    have hlj := hS1_kind l j
    cases hk : S1.kind l j with
    | localFill =>
      rw [hk] at hlj
      exact hlj.2.mono_right (hDualSub k)
    | parallelTorus m sgn α ρ hα hρ0 hρ _ _ =>
      rw [hk] at hlj
      obtain ⟨hα0, hα200, hρ8, ⟨K_n, _, hsub, hKn⟩, _⟩ := hlj
      refine Disjoint.mono_left hsub (Disjoint.union_left (hKn.mono_right (hDualSub k)) ?_)
      exact v6attack_parTorus_disj_canonicalCapB_exactDual Qv hLift hFull k m sgn hα0 hα200 hρ0 hρ8
  exact ⟨SwarmV5.SwarmRound2ExactCoreUpdateData.ofExistingTopCaps S2_r1 M_B
    (fun k => (hVal k).1) (fun k => (hVal k).2.1) (fun k => (hVal k).2.2.1)
    (fun k => (hVal k).2.2.2) hTor hS2Body hTopCore⟩

end CanonicalExtraFullDischarge

#print axioms v6attack_obs10_disc_hits_zero_of_twoSlit
#print axioms v6attack_obs10_basisB_twoSlit
#print axioms v6attack_obs10A_isEmpty_of_body_linking_basisB
#print axioms v6attack_obs10B_linkSphere_clean
#print axioms v6attack_obs10B_any_disc_hits_linkSphere
#print axioms v6attack_obs10B_any_capB_hits_linkSphere
#print axioms v6attack_obs10B_isEmpty_of_body_contains_linkSphere
#print axioms v6attack_obs10C_no_disjoint_topCap_of_MB_linking
#print axioms v6attack_parTorus_disj_canonicalCapB_exactDual
#print axioms v6attack_exactCoreUpdate_of_canonical_s2Clear

end Poincare4DModern.Core
