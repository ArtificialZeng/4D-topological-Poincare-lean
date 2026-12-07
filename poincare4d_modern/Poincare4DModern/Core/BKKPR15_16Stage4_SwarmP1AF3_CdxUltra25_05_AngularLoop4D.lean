import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_02_OpenBaseClear4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_06B2_SingleStageCorridorPushout4D

/-! An explicit angular excursion allowing a full normal circle in the
extension of an actual Stage-1 parallel torus. A closed path, not a
punctured torus or a cap-factory construction. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

def cdxUltra25_loopTheta (t : ℝ) : ℝ :=
  -Real.pi + (Real.pi / 2) * max 0 (min 1 (min t (3 - t)))

def cdxUltra25_loopTurn (t : ℝ) : ℝ :=
  (2 * Real.pi) * max 0 (min 1 (t - 1))

def cdxUltra25_loopNormal (e t : ℝ) : Euc 2 :=
  (1 + e) • rotAngle2D (cdxUltra25_loopTurn t) torusAntiE0

def cdxUltra25_loopLift (e t : ℝ) : Euc4 :=
  torusThickMap (rotAngle2D (cdxUltra25_loopTheta t) torusBaseE0)
    torusAntiE0 (cdxUltra25_loopNormal e t)

private lemma cdxUltra25_loopLift_continuous (e : ℝ) :
    Continuous (cdxUltra25_loopLift e) := by
  have hθ : Continuous cdxUltra25_loopTheta := by unfold cdxUltra25_loopTheta; fun_prop
  have ht : Continuous cdxUltra25_loopTurn := by unfold cdxUltra25_loopTurn; fun_prop
  exact s32c_torusThickMap_continuous.comp
    (((contDiff_rotAngle2D.continuous.comp (hθ.prodMk continuous_const)).prodMk
      continuous_const).prodMk
      ((continuous_const : Continuous (fun _ : ℝ => (1 + e : ℝ))).smul (contDiff_rotAngle2D.continuous.comp
        (ht.prodMk continuous_const))))

private lemma cdxUltra25_loop_theta_middle {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    cdxUltra25_loopTheta t = -Real.pi / 2 := by
  unfold cdxUltra25_loopTheta
  rw [min_eq_left (le_min ht1 (by linarith)), max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
  ring

private lemma cdxUltra25_loop_normal_outer {e t : ℝ} (ht : t ≤ 1 ∨ 2 ≤ t) :
    cdxUltra25_loopNormal e t = (1+e) • torusAntiE0 := by
  rcases ht with h | h
  · have hT : cdxUltra25_loopTurn t = 0 := by
      unfold cdxUltra25_loopTurn
      rw [min_eq_right (by linarith : t - 1 ≤ 1), max_eq_left (by linarith : t - 1 ≤ 0), mul_zero]
    simp [cdxUltra25_loopNormal, hT, rotAngle2D_zero]
  · have hT : cdxUltra25_loopTurn t = 2 * Real.pi := by
      unfold cdxUltra25_loopTurn
      rw [min_eq_left (by linarith : (1 : ℝ) ≤ t-1), max_eq_right (by norm_num : (0 : ℝ) ≤ 1), mul_one]
    have hRot : rotAngle2D (2 * Real.pi) torusAntiE0 = torusAntiE0 := by
      ext i; fin_cases i <;>
        simp [rotAngle2D, torusAntiE0, Real.cos_two_pi, Real.sin_two_pi]
    simp [cdxUltra25_loopNormal, hT, hRot]

private lemma cdxUltra25_loop_lift_endpoints (e : ℝ) :
    cdxUltra25_loopLift e 0 = cdxUltra25_loopLift e 3 := by
  unfold cdxUltra25_loopLift
  rw [cdxUltra25_loop_normal_outer (Or.inl (by norm_num)),
    cdxUltra25_loop_normal_outer (Or.inr (by norm_num))]
  have hθ : cdxUltra25_loopTheta 0 = cdxUltra25_loopTheta 3 := by
    unfold cdxUltra25_loopTheta
    norm_num
  rw [hθ]

/-- There is a closed angularly detoured normal loop of strict branch-scale
control diameter, lying outside the actual Stage-1 thickening of its
designated parallel torus and disjoint from the full B-boundary union. The
entire expanded normal circle at the intermediate meridian is traversed. -/
theorem cdxUltra25_exists_angular_detoured_normal_loop
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hpar : S1.isParTorus k j) :
    ∃ e : ℝ, 0 < e ∧ e < 1 / 4 ∧
      let L := (S1.t k).torusMap j ∘ cdxUltra25_loopLift e
      ContinuousOn L (Icc (0 : ℝ) 3) ∧ L 0 = L 3 ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (L '' Icc (0 : ℝ) 3) ∧
      Disjoint (L '' Icc (0 : ℝ) 3) (v6StepDKbB Qv) ∧
      Disjoint (L '' Icc (0 : ℝ) 3) ((S1.t k).torusMap j '' modelPuncturedTorus4D) ∧
      (∀ t ∈ Icc (1 : ℝ) 2, cdxUltra25_loopLift e t =
        torusThickMap (rotAngle2D (-Real.pi / 2) torusBaseE0) torusAntiE0
          ((1+e) • rotAngle2D ((2 * Real.pi) * (t-1)) torusAntiE0)) := by
  classical
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  let i : SwarmV5.SwarmStage1ParPunctureIdx S1 := ⟨k,j,hpar⟩
  obtain ⟨δ, hδ0, hδsub⟩ := v0_isCompact_modelPuncturedTorus4D.exists_thickening_subset_open
    (V.hVinj_open i) (V.hMod_Vinj i)
  have hKd := hKind k j
  have hEx := hExt k j
  cases hk : S1.kind k j with
  | localFill =>
    simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
  | parallelTorus m sg α ρ hα hρ0 hρ hA hB =>
    rw [hk] at hKd hEx
    obtain ⟨hα0,hα200,hρ8,_,_⟩ := hKd
    obtain ⟨εext,hεext0,hEq⟩ := hEx
    let e := min (1/8 : ℝ) (min (δ/2) (εext/2))
    have he0 : 0 < e := lt_min (by norm_num) (lt_min (half_pos hδ0) (half_pos hεext0))
    have he8 : e ≤ 1/8 := min_le_left _ _
    have heδ : e < δ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδ0)
    have heε : e < εext := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hεext0)
    let θ (t : ℝ) : BoundaryS1 := ⟨rotAngle2D (cdxUltra25_loopTheta t) torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    let φ : BoundaryS1 := ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩
    let v : ℝ → Euc 2 := cdxUltra25_loopNormal e
    have hv (t : ℝ) : ‖v t‖ = 1 + e := by
      dsimp [v, cdxUltra25_loopNormal]
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_torusAntiE0, mul_one]
    have hQ (t : ℝ) : (7/16 : ℝ)^2 < ‖(θ t : Euc 2) - torusBaseE0‖^2 +
        ‖(φ : Euc 2) - torusBaseE0‖^2 := by
      have hφ : ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 = 4 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [φ,torusAntiE0,torusBaseE0]; norm_num
      rw [hφ]; nlinarith [sq_nonneg ‖(θ t : Euc 2) - torusBaseE0‖]
    have hPunc (t : ℝ) : (θ t, φ) ∈ torusPunctured2D := by
      change (1/16 : ℝ) ≤ _
      nlinarith [hQ t]
    have hv0 (t : ℝ) : |v t 0| < 5/4 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v t) 0).trans_lt (by rw [hv]; linarith)
    have hv1 (t : ℝ) : |v t 1| < 5/4 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v t) 1).trans_lt (by rw [hv]; linarith)
    have hDom (t : ℝ) : cdxUltra25_loopLift e t ∈ V.V_inj i := by
      obtain ⟨v₀,hv₀,hd⟩ := r2b_torusThickMap_dist_v_proj (θ := θ t) (φ := φ)
        (v := v t) he0.le (by rw [hv]; linarith : ‖v t‖ ≤ 1 + 2 * e)
      apply hδsub
      exact Metric.mem_thickening_iff.mpr
        ⟨torusThickMap (θ t).1 φ.1 v₀,
          ⟨((θ t,φ),⟨v₀,mem_closedBall_zero_iff.mpr hv₀⟩),⟨hPunc t,trivial⟩,rfl⟩,
          hd.trans_lt heδ⟩
    have hLift_not_model (t : ℝ) : cdxUltra25_loopLift e t ∉ modelPuncturedTorus4D := by
      rintro ⟨⟨⟨θ₀,φ₀⟩,v₀⟩,_,heq⟩
      have h := (torusThickInv_leftInverse_open (norm_eq_one_of_boundaryS1 (θ t))
        (norm_eq_one_of_boundaryS1 φ) ((hv0 t).trans (by norm_num))
        ((hv1 t).trans (by norm_num))).2.2.1
      have h' := (torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 θ₀)
        (norm_eq_one_of_boundaryS1 φ₀) (mem_closedBall_zero_iff.mp v₀.2)).2.2
      change torusThickMap θ₀.1 φ₀.1 v₀.1 = torusThickMap (θ t).1 φ.1 (v t) at heq
      rw [heq,h] at h'
      have hv_le := mem_closedBall_zero_iff.mp v₀.2
      rw [← h', hv] at hv_le
      linarith
    refine ⟨e,he0,by linarith, ?_⟩
    dsimp only
    refine ⟨((S1.t k).htor_cd j).continuousOn.comp (cdxUltra25_loopLift_continuous e).continuousOn
      (fun t _ => V.hVinj_dom i (hDom t)),
      congrArg ((S1.t k).torusMap j) (cdxUltra25_loop_lift_endpoints e),
      ?_, ?_, ?_, ?_⟩
    · exact (V.hUtor_small i).mono (by
        rintro _ ⟨t,_,rfl⟩
        exact V.hVinj_Utor i ⟨_,hDom t,rfl⟩)
    · rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩
      change (S1.t k).torusMap j (torusThickMap (θ t).1 φ.1 (v t)) ∉ _
      rw [(hEq (θ t) φ (v t) (hQ t) (by rw [hv]; linarith)).2,
        (SwarmV5.swarmLiftParTorus Qv hLift m sg hα hρ0 hρ).torusMap_eq]
      by_cases hm : 1 ≤ t ∧ t ≤ 2
      · change (Qv.Q.cornerChart m).chart.scaledEmbed
          (swarmParTorusMap sg α ρ (torusThickMap
            (rotAngle2D (cdxUltra25_loopTheta t) torusBaseE0) φ.1 (v t))) ∉ _
        rw [cdxUltra25_loop_theta_middle hm.1 hm.2]
        exact r2b_parTorus_neg_quad_disj_v6KbB Qv hLift hCorner_pw m sg hα0 hα200 hρ0 hρ8
          le_rfl (by linarith [Real.pi_pos]) φ (hv0 t) (hv1 t)
      · have hOuter : t ≤ 1 ∨ 2 ≤ t := by
          by_cases h1 : 1 ≤ t
          · right; exact le_of_not_ge (fun h2 => hm ⟨h1,h2⟩)
          · exact Or.inl (le_of_not_ge h1)
        apply cdxUltra25_parTorus_off_v6KbB_of_wall Qv hLift hCorner_pw hα0 hα200 hρ0 hρ8
          (θ t) φ (hv0 t) (hv1 t)
        apply cdxUltra25_v_off_wall_of_norm_gt_one_and_y_le_half (by rw [hv]; linarith)
        change |cdxUltra25_loopNormal e t 1| ≤ 1 / 2
        rw [cdxUltra25_loop_normal_outer hOuter]
        simp [torusAntiE0]
    · rw [Set.disjoint_left]
      rintro _ ⟨t,_,rfl⟩ ⟨z,hz,heq⟩
      exact hLift_not_model t ((V.hVinj_inj i (V.hMod_Vinj i hz) (hDom t) heq) ▸ hz)
    · intro t ht
      unfold cdxUltra25_loopLift cdxUltra25_loopNormal cdxUltra25_loopTurn
      rw [cdxUltra25_loop_theta_middle ht.1 ht.2,
        min_eq_right (by linarith [ht.2] : t - 1 ≤ 1), max_eq_right (by linarith [ht.1] : 0 ≤ t - 1)]

#print axioms cdxUltra25_exists_angular_detoured_normal_loop
end Poincare4DModern.Core
