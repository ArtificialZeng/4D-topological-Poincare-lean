import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_Attack_DualDisj_Winding4D

/-!
# AGY #58 — Exact Collar-to-Whitney-Circle Obstruction for `SwarmW12PreparedStage3Bundle`

Proves `swarmW12_no_dualDisjoint_bundle_of_linking_model` using the discrete winding obstruction
from `BKKPR15_16Stage4_SwarmWhitney12_Attack_DualDisj_Winding4D`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter BigOperators
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 3: Exact Collar-to-Whitney-Circle Homotopy for `SwarmW12PreparedStage3Bundle` -/

section PreparedBundleObstruction

private def close2ThetaCrit : ℝ := Real.arcsin close2SCrit
private def close2Theta1 : ℝ := -Real.pi - close2ThetaCrit
private def close2Theta2 : ℝ := close2ThetaCrit
private def close2Theta3 : ℝ := Real.pi - close2ThetaCrit

private lemma close2ThetaCrit_bounds : -(Real.pi / 2) < close2ThetaCrit ∧ close2ThetaCrit < 0 := by
  unfold close2ThetaCrit
  have hb := close2SCrit_bounds
  constructor
  · calc -(Real.pi / 2) = Real.arcsin (-1) := Real.arcsin_neg_one.symm
      _ < Real.arcsin close2SCrit := Real.arcsin_lt_arcsin le_rfl hb.1 (by linarith)
  · calc Real.arcsin close2SCrit < Real.arcsin 0 := Real.arcsin_lt_arcsin hb.1.le hb.2 (by norm_num)
      _ = 0 := Real.arcsin_zero

private lemma sin_close2ThetaCrit : Real.sin close2ThetaCrit = close2SCrit :=
  Real.sin_arcsin close2SCrit_bounds.1.le (by linarith [close2SCrit_bounds.2])

private lemma cos_close2ThetaCrit : Real.cos close2ThetaCrit = Real.sqrt (2 / 3) := by
  have hsq : Real.cos close2ThetaCrit ^ 2 = 2 / 3 := by
    have h1 := Real.sin_sq_add_cos_sq close2ThetaCrit
    rw [sin_close2ThetaCrit, close2SCrit_sq] at h1; linarith
  have hnn : 0 ≤ Real.cos close2ThetaCrit := Real.cos_arcsin_nonneg _
  rw [← Real.sqrt_sq hnn, hsq]

private lemma sin_le_close2SCrit_on_bottom {θ : ℝ} (hlo : close2Theta1 ≤ θ) (hhi : θ ≤ close2Theta2) :
    Real.sin θ ≤ close2SCrit := by
  have hcrit := close2ThetaCrit_bounds
  rcases le_or_gt θ (-(Real.pi / 2)) with h | h
  · have harg : Real.sin θ = Real.sin (-Real.pi - θ) := by
      have : -Real.pi - θ = Real.pi - (θ + 2 * Real.pi) := by ring
      rw [this, Real.sin_pi_sub, Real.sin_add_two_pi]
    rw [harg, ← sin_close2ThetaCrit]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by unfold close2Theta1 at hlo; linarith)
  · rw [← sin_close2ThetaCrit]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two h.le (by linarith) hhi

private lemma close2SCrit_le_sin_on_top {θ : ℝ} (hlo : close2Theta2 ≤ θ) (hhi : θ ≤ close2Theta3) :
    close2SCrit ≤ Real.sin θ := by
  have hcrit := close2ThetaCrit_bounds
  rcases le_or_gt θ (Real.pi / 2) with h | h
  · rw [← sin_close2ThetaCrit]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hlo
  · have harg : Real.sin θ = Real.sin (Real.pi - θ) := (Real.sin_pi_sub θ).symm
    rw [harg, ← sin_close2ThetaCrit]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
      (by unfold close2Theta3 at hhi; linarith)

private def lensAngle (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then (1 - 2 * t) * close2Theta1 + (2 * t) * close2Theta2
  else (2 - 2 * t) * close2Theta2 + (2 * t - 1) * close2Theta3

private lemma continuous_lensAngle : Continuous lensAngle := by
  have h1 : ContinuousOn (fun t : ℝ => (1 - 2 * t) * close2Theta1 + (2 * t) * close2Theta2)
      (Set.Iic (1 / 2 : ℝ)) := by fun_prop
  have h2 : ContinuousOn (fun t : ℝ => (2 - 2 * t) * close2Theta2 + (2 * t - 1) * close2Theta3)
      (Set.Ici (1 / 2 : ℝ)) := by fun_prop
  rw [← continuousOn_univ, show (Set.univ : Set ℝ) = Set.Iic (1 / 2 : ℝ) ∪ Set.Ici (1 / 2 : ℝ) by
    ext t; simp]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
  · refine h1.congr fun t ht => ?_
    have hle : t ≤ 1 / 2 := ht
    unfold lensAngle; simp only [hle, ↓reduceIte]
  · refine h2.congr fun t ht => ?_
    have hge : 1 / 2 ≤ t := ht
    unfold lensAngle
    by_cases hle : t ≤ 1 / 2
    · have : t = 1 / 2 := le_antisymm hle hge; subst this
      simp only [le_rfl, ↓reduceIte]; ring
    · simp only [hle, ↓reduceIte]

private def unitVec2 (θ : ℝ) : Euc 2 := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private lemma norm_unitVec2 (θ : ℝ) : ‖unitVec2 θ‖ = 1 := by
  have hsq : ‖unitVec2 θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [unitVec2, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (unitVec2 θ)]

private lemma lensCorner_pos_eq :
    close2RhoLens (Real.sin close2Theta2) • unitVec2 close2Theta2 =
      WithLp.toLp 2 ![Real.sqrt (1 / 2), -1 / 2] := by
  have hs : Real.sin close2Theta2 = close2SCrit := sin_close2ThetaCrit
  have hc : Real.cos close2Theta2 = Real.sqrt (2 / 3) := cos_close2ThetaCrit
  have hρ : close2RhoLens (Real.sin close2Theta2) = Real.sqrt 3 / 2 := by
    rw [hs]; unfold close2RhoLens; simp only [le_rfl, ↓reduceIte]; unfold close2SCrit
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
  rw [hρ]; ext i; fin_cases i
  · change (Real.sqrt 3 / 2) * Real.cos close2Theta2 = Real.sqrt (1 / 2)
    rw [hc]
    have hnn1 : 0 ≤ Real.sqrt 3 / 2 * Real.sqrt (2 / 3) := by positivity
    have hnn2 : 0 ≤ Real.sqrt (1 / 2) := Real.sqrt_nonneg _
    have hsq : (Real.sqrt 3 / 2 * Real.sqrt (2 / 3)) ^ 2 = Real.sqrt (1 / 2) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num)]; ring
    nlinarith
  · change (Real.sqrt 3 / 2) * Real.sin close2Theta2 = -1 / 2
    rw [hs]; unfold close2SCrit
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']

private lemma lensCorner_neg_eq :
    close2RhoLens (Real.sin close2Theta1) • unitVec2 close2Theta1 =
      WithLp.toLp 2 ![-Real.sqrt (1 / 2), -1 / 2] := by
  have hs : Real.sin close2Theta1 = close2SCrit := by
    unfold close2Theta1
    have : -Real.pi - close2ThetaCrit = Real.pi - (close2ThetaCrit + 2 * Real.pi) := by ring
    rw [this, Real.sin_pi_sub, Real.sin_add_two_pi]; exact sin_close2ThetaCrit
  have hc : Real.cos close2Theta1 = -Real.sqrt (2 / 3) := by
    unfold close2Theta1
    rw [show -Real.pi - close2ThetaCrit = -(close2ThetaCrit + Real.pi) by ring,
      Real.cos_neg, Real.cos_add_pi, cos_close2ThetaCrit]
  have hρ : close2RhoLens (Real.sin close2Theta1) = Real.sqrt 3 / 2 := by
    rw [hs]; unfold close2RhoLens; simp only [le_rfl, ↓reduceIte]; unfold close2SCrit
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
  rw [hρ]; ext i; fin_cases i
  · change (Real.sqrt 3 / 2) * Real.cos close2Theta1 = -Real.sqrt (1 / 2)
    rw [hc]
    have hnn1 : 0 ≤ Real.sqrt 3 / 2 * Real.sqrt (2 / 3) := by positivity
    have hnn2 : 0 ≤ Real.sqrt (1 / 2) := Real.sqrt_nonneg _
    have hsq : (Real.sqrt 3 / 2 * Real.sqrt (2 / 3)) ^ 2 = Real.sqrt (1 / 2) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num)]; ring
    nlinarith
  · change (Real.sqrt 3 / 2) * Real.sin close2Theta1 = -1 / 2
    rw [hs]; unfold close2SCrit
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']

/-- **Master `SwarmW12PreparedStage3Bundle` Obstruction Theorem**:
For ANY `η_fill`, `r`, `K`, `P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K (Fin 3)`,
and `A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))`
on `M = Euc4` satisfying:
- `(A.F 0).core = witnessDisc0.core` and `(A.F 1).core = witnessDisc1.core`,
- `(A.F 2).core` is disjoint from `(A.F 0).core` and `(A.F 1).core` and injective,
- `Set.range (A.G 2).core = {x : Euc4 | swarmW12LinkMap x = 0}`,
NO `B : SwarmW12PreparedStage3Bundle η_fill P A` can have Whitney cores disjoint from all `A.G i`. -/
theorem swarmW12_no_dualDisjoint_bundle_of_linking_model
    {η_fill : ControlRadius} {r : Euc4 → HalfLine} {K : Set Euc4}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K (Fin 3)}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (hF0 : (A.F 0).core = witnessDisc0.core)
    (hF1 : (A.F 1).core = witnessDisc1.core)
    (hF2_inj : Function.Injective (A.F 2).core)
    (hF2_disj0 : Disjoint (Set.range (A.F 2).core) (Set.range witnessDisc0.core))
    (hF2_disj1 : Disjoint (Set.range (A.F 2).core) (Set.range witnessDisc1.core))
    (hG2 : Set.range (A.G 2).core = {x : Euc4 | swarmW12LinkMap x = 0})
    (B : SwarmW12PreparedStage3Bundle η_fill P A) :
    ¬ (∀ (l : B.S3.S.κ) (i : Fin 3),
        Disjoint (Set.range (B.S3.S.whitney l).core) (Set.range (A.G i).core)) := by
  intro hWG
  have hdp_pos : (B.S3.S.F' 0).core xPosEuc4 = (B.S3.S.F' 1).core xPosEuc4 := by
    rw [B.hcoreF 0, B.hcoreF 1, hF0, hF1]
    exact (witnessDisc0_inter_witnessDisc1_exact xPosEuc4 xPosEuc4).mpr (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨l, _, _⟩ := B.S3.S.whitneyPair_covers 0 1 xPosEuc4 xPosEuc4
    (by intro h; have := congrArg Prod.fst h; norm_num at this) hdp_pos
  set k : B.setup.C.F.D.κ := B.eκ l
  set r_e : ℝ := (B.setup.itemR k).r_e
  set m : ℤ := (B.setup.C.F.W k).m
  set Φ_col : Euc4 → Euc4 := B.setup.C.F.Φ_col k
  have hr_e_pos : 0 < r_e := (B.setup.itemR k).hr_e_pos
  have hr_e_le4 : r_e ≤ 1 / 4 := (B.setup.itemR k).hr_e_le
  have hpair_ne : (B.setup.C.F.D.pair k).firstDisc ≠ (B.setup.C.F.D.pair k).secondDisc := by
    intro heq
    have hsame := (B.setup.C.F.D.pair k).same_image true
    have hdist := (B.setup.C.F.D.pair k).distinct true
    rw [heq] at hsame hdist
    have hpt_ne : (B.setup.C.F.D.pair k).firstPoint true ≠ (B.setup.C.F.D.pair k).secondPoint true :=
      fun h => hdist (by rw [h])
    generalize hi : (B.setup.C.F.D.pair k).secondDisc = idx at hsame
    fin_cases idx <;> dsimp only at hsame
    · change (A.F 0).core _ = (A.F 0).core _ at hsame
      rw [hF0] at hsame; exact hpt_ne (witnessDisc0_core_injective hsame)
    · change (A.F 1).core _ = (A.F 1).core _ at hsame
      rw [hF1] at hsame; exact hpt_ne (witnessDisc1_core_injective hsame)
    · exact hpt_ne (hF2_inj hsame)
  have hpair_01 : ((B.setup.C.F.D.pair k).firstDisc = 0 ∧ (B.setup.C.F.D.pair k).secondDisc = 1) ∨
      ((B.setup.C.F.D.pair k).firstDisc = 1 ∧ (B.setup.C.F.D.pair k).secondDisc = 0) := by
    have hsame := (B.setup.C.F.D.pair k).same_image true
    generalize ha : (B.setup.C.F.D.pair k).firstDisc = a at hsame hpair_ne
    generalize hb : (B.setup.C.F.D.pair k).secondDisc = b at hsame hpair_ne
    fin_cases a <;> fin_cases b <;> dsimp only at hsame hpair_ne ⊢
    · exact False.elim (hpair_ne rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · change (A.F 0).core _ = (A.F 2).core _ at hsame
      rw [hF0] at hsame
      exact False.elim (Set.disjoint_left.mp hF2_disj0 ⟨_, rfl⟩ ⟨_, hsame⟩)
    · exact Or.inr ⟨rfl, rfl⟩
    · exact False.elim (hpair_ne rfl)
    · change (A.F 1).core _ = (A.F 2).core _ at hsame
      rw [hF1] at hsame
      exact False.elim (Set.disjoint_left.mp hF2_disj1 ⟨_, rfl⟩ ⟨_, hsame⟩)
    · change (A.F 2).core _ = (A.F 0).core _ at hsame
      rw [hF0] at hsame
      exact False.elim (Set.disjoint_left.mp hF2_disj0 ⟨_, rfl⟩ ⟨_, hsame.symm⟩)
    · change (A.F 2).core _ = (A.F 1).core _ at hsame
      rw [hF1] at hsame
      exact False.elim (Set.disjoint_left.mp hF2_disj1 ⟨_, rfl⟩ ⟨_, hsame.symm⟩)
    · exact False.elim (hpair_ne rfl)
  let colMap (w : Euc 2) : Euc4 :=
    Φ_col (topTwistDiffeo m (mkEuc4 0 (close2Psi2 r_e w 0) (close2Psi2 r_e w 1) 0))
  let wRad (s t : ℝ) : Euc 2 :=
    ((2 - 2 * s) * (1 / 8) + (2 * s - 1) * close2RhoLens (Real.sin (lensAngle t))) •
      unitVec2 (lensAngle t)
  let discPt (s t : ℝ) : ClosedD2 :=
    ⟨(2 * max 0 (min (1 / 2) s)) • unitVec2 (lensAngle t), by
      rw [mem_closedBall_zero_iff, norm_smul, norm_unitVec2, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      have : max (0 : ℝ) (min (1 / 2) s) ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
      linarith⟩
  let H' : ℝ × ℝ → Euc4 := fun p =>
    if p.1 ≤ 1 / 2 then (B.S3.S.whitney l).core (discPt p.1 p.2)
    else colMap (wRad p.1 p.2)
  have hseam : ∀ θ : ℝ,
      (B.S3.S.whitney l).core ⟨unitVec2 θ, by rw [mem_closedBall_zero_iff, norm_unitVec2]⟩ =
        colMap ((1 / 8 : ℝ) • unitVec2 θ) := by
    intro θ
    let uD : ClosedD2 := ⟨unitVec2 θ, by rw [mem_closedBall_zero_iff, norm_unitVec2]⟩
    let att : attachingRegion := ⟨(uD, ⟨0, mem_closedBall_self zero_le_one⟩), by
      change (uD : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1
      rw [mem_sphere_zero_iff_norm]; exact norm_unitVec2 θ⟩
    have h1 : (B.S3.S.whitney l).core uD = (B.S3.S.b_W l).map att :=
      (B.S3.S.whitney l).agrees_boundary att
    let seamPt : outerCollarAnnulus :=
      ⟨(⟨(1 / 2 : ℝ) • (uD : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
          norm_unitVec2]; norm_num⟩, ⟨0, mem_closedBall_self zero_le_one⟩), by
        change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • unitVec2 θ‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_unitVec2]; norm_num⟩
    have h2 : (B.S3.S.b_W l).map att = (B.S3.S.outerCollar l).collarMap seamPt :=
      ((B.S3.S.outerCollar l).seam_eq att).symm
    have h3 := congrFun (B.houterCollar_eq l) seamPt
    have h4 : (B.setup.col.outerCollar k).collarMap seamPt =
        Φ_col (topTwistDiffeo m (close2CollarEmbed r_e
          (euc2ProdToEuc4 ((1 / 2 : ℝ) • unitVec2 θ, 0)))) := by
      change (B.setup.itemR k).outerCollar.collarMap seamPt = _
      rw [← (B.setup.itemR k).collarExt_eq, (B.setup.itemR k).collarExt_def]; rfl
    have hrad : close2RadU ((1 / 2 : ℝ) • unitVec2 θ) = (1 / 8 : ℝ) • unitVec2 θ := by
      have hn : ‖(1 / 2 : ℝ) • unitVec2 θ‖ = 1 / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_unitVec2]; norm_num
      rw [close2RadU_eq_exact (by rw [hn]; norm_num) (by rw [hn]; unfold close2RadUA; norm_num), hn]
      rw [smul_smul]; norm_num
    have hce : close2CollarEmbed r_e (euc2ProdToEuc4 ((1 / 2 : ℝ) • unitVec2 θ, 0)) =
        mkEuc4 0 (close2Psi2 r_e ((1 / 8 : ℝ) • unitVec2 θ) 0)
          (close2Psi2 r_e ((1 / 8 : ℝ) • unitVec2 θ) 1) 0 := by
      have hv0 : close2RadV close2EtaH (0 : Euc 2) = 0 := by simp [close2RadV]
      have hfix : close2ToStraightW (euc2ProdToEuc4 ((1 / 2 : ℝ) • unitVec2 θ, 0)) =
          mkEuc4 0 (((1 / 8 : ℝ) • unitVec2 θ) 0) (((1 / 8 : ℝ) • unitVec2 θ) 1) 0 := by
        unfold close2ToStraightW
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, hv0, hrad]
        simpa using close2Straighten_eq_self_of_x0_zero (η := close2EtaH) close2EtaH_pos
          (by linarith [close2EtaH_le_const])
          (y := mkEuc4 0 (((1 / 8 : ℝ) • unitVec2 θ) 0) (((1 / 8 : ℝ) • unitVec2 θ) 1) 0) rfl
      have hfix0 : close2ToStraightW (euc2ProdToEuc4 ((1 / 2 : ℝ) • unitVec2 θ, 0)) 0 = 0 := by
        rw [hfix]; rfl
      have hfix1 : close2ToStraightW (euc2ProdToEuc4 ((1 / 2 : ℝ) • unitVec2 θ, 0)) 1 =
          ((1 / 8 : ℝ) • unitVec2 θ) 0 := by rw [hfix]; rfl
      have hfix2 : close2ToStraightW (euc2ProdToEuc4 ((1 / 2 : ℝ) • unitVec2 θ, 0)) 2 =
          ((1 / 8 : ℝ) • unitVec2 θ) 1 := by rw [hfix]; rfl
      have hfix3 : close2ToStraightW (euc2ProdToEuc4 ((1 / 2 : ℝ) • unitVec2 θ, 0)) 3 = 0 := by
        rw [hfix]; rfl
      have hw2 : (WithLp.toLp 2 ![close2ToStraightW (euc2ProdToEuc4 ((1 / 2 : ℝ) • unitVec2 θ, 0)) 1,
          close2ToStraightW (euc2ProdToEuc4 ((1 / 2 : ℝ) • unitVec2 θ, 0)) 2] : Euc 2) =
          (1 / 8 : ℝ) • unitVec2 θ := by
        ext i; fin_cases i
        · exact hfix1
        · exact hfix2
      unfold close2CollarEmbed
      rw [hfix0, hfix3, hw2]
      ext i; fin_cases i <;> simp [mkEuc4]
    rw [h1, h2, h3, h4, hce]
  have hcol_thick : ∀ w : Euc 2, 3 / 128 ≤ ‖w‖ →
      mkEuc4 0 (close2Psi2 r_e w 0) (close2Psi2 r_e w 1) 0 ∈
        Metric.thickening r_e parabLensBdry4D := by
    intro w hw
    obtain ⟨q, hq, hdist⟩ := close2Psi2_mem_thickening hr_e_pos hr_e_le4 hw
    rw [Metric.mem_thickening_iff]
    refine ⟨mkEuc4 0 (q 0) (q 1) 0, ⟨rfl, rfl, hq.1, hq.2⟩, ?_⟩
    have hdeq : dist (mkEuc4 0 (close2Psi2 r_e w 0) (close2Psi2 r_e w 1) 0) (mkEuc4 0 (q 0) (q 1) 0) =
        dist (close2Psi2 r_e w) q := by
      rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
        Fin.sum_univ_four, Fin.sum_univ_two]
      simp [mkEuc4]
    rw [hdeq]; linarith
  have hcol_in_N : ∀ w : Euc 2, 3 / 128 ≤ ‖w‖ → colMap w ∈ interior (B.setup.C.F.N k) := by
    intro w hw
    have hm1 := hcol_thick w hw
    have hm2 : mkEuc4 0 (close2Psi2 r_e w 0) (close2Psi2 r_e w 1) 0 ∈
        Metric.thickening (B.setup.ρ_tw_safe k) parabLensBdry4D :=
      Metric.thickening_mono (B.setup.hr_e_le_tw k) parabLensBdry4D hm1
    have hm3 : topTwistDiffeo m (mkEuc4 0 (close2Psi2 r_e w 0) (close2Psi2 r_e w 1) 0) ∈
        Metric.thickening (B.setup.C.F.ρ_c k) parabLensBdry4D :=
      Metric.thickening_mono (B.setup.C.F.ρ_cl_le k) parabLensBdry4D (B.setup.htw_safe_cl k hm2)
    exact B.setup.C.F.Φ_sub k ⟨_, hm3, rfl⟩
  have hwRad_norm : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ t : ℝ, 3 / 128 ≤ ‖wRad s t‖ := by
    intro s hs t
    dsimp only [wRad]
    have hρ_lo : 1 / 4 < close2RhoLens (Real.sin (lensAngle t)) :=
      (close2RhoLens_bounds (Real.neg_one_le_sin _) (Real.sin_le_one _)).1
    have hcoeff : 1 / 8 ≤ (2 - 2 * s) * (1 / 8) + (2 * s - 1) * close2RhoLens (Real.sin (lensAngle t)) := by
      nlinarith [hs.1, hs.2, hρ_lo]
    rw [norm_smul, norm_unitVec2, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hH'_cont : ContinuousOn H' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hU : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 =
        (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1) ∪
        (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      ext ⟨s, t⟩; simp only [mem_prod, mem_union, mem_Icc]
      constructor
      · rintro ⟨⟨hs0, hs1⟩, ht⟩
        rcases le_or_gt s (1 / 2) with h | h
        · exact Or.inl ⟨⟨hs0, h⟩, ht⟩
        · exact Or.inr ⟨⟨h.le, hs1⟩, ht⟩
      · rintro (⟨⟨hs0, hs1⟩, ht⟩ | ⟨⟨hs0, hs1⟩, ht⟩) <;> exact ⟨⟨by linarith, by linarith⟩, ht⟩
    rw [hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)
    · have hdisc : Continuous (fun p : ℝ × ℝ => (B.S3.S.whitney l).core (discPt p.1 p.2)) := by
        refine (B.S3.S.whitney l).core.continuous.comp (Continuous.subtype_mk ?_ _)
        have hunit : Continuous (fun p : ℝ × ℝ => unitVec2 (lensAngle p.2)) := by
          refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
          fin_cases i
          · exact Real.continuous_cos.comp (continuous_lensAngle.comp continuous_snd)
          · exact Real.continuous_sin.comp (continuous_lensAngle.comp continuous_snd)
        exact ((continuous_const.mul (continuous_const.max (continuous_const.min continuous_fst))).smul hunit)
      exact hdisc.continuousOn.congr fun p hp => by dsimp only [H']; simp only [hp.1.2, ↓reduceIte]
    · have hwRad_cont : ContinuousOn (fun p : ℝ × ℝ => wRad p.1 p.2)
          (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        have hsin : Continuous (fun p : ℝ × ℝ => Real.sin (lensAngle p.2)) :=
          Real.continuous_sin.comp (continuous_lensAngle.comp continuous_snd)
        have hρ_cont : ContinuousOn (fun p : ℝ × ℝ => close2RhoLens (Real.sin (lensAngle p.2)))
            (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
          continuousOn_close2RhoLens.comp hsin.continuousOn (fun p _ => ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)
        have hunit : Continuous (fun p : ℝ × ℝ => unitVec2 (lensAngle p.2)) := by
          refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
          fin_cases i
          · exact Real.continuous_cos.comp (continuous_lensAngle.comp continuous_snd)
          · exact Real.continuous_sin.comp (continuous_lensAngle.comp continuous_snd)
        exact (((continuousOn_const.sub (continuousOn_const.mul continuousOn_fst)).mul continuousOn_const).add
          (((continuousOn_const.mul continuousOn_fst).sub continuousOn_const).mul hρ_cont)).smul hunit.continuousOn
      have hpsi_cont : ContinuousOn (fun p : ℝ × ℝ =>
            mkEuc4 0 (close2Psi2 r_e (wRad p.1 p.2) 0) (close2Psi2 r_e (wRad p.1 p.2) 1) 0)
          (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        have h1 : ContinuousOn (fun p : ℝ × ℝ => close2Psi2 r_e (wRad p.1 p.2))
            (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
          (contDiff_close2Psi2 hr_e_pos hr_e_le4).continuous.comp_continuousOn hwRad_cont
        have hp0 : ContinuousOn (fun p : ℝ × ℝ => close2Psi2 r_e (wRad p.1 p.2) 0) _ :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn h1
        have hp1 : ContinuousOn (fun p : ℝ × ℝ => close2Psi2 r_e (wRad p.1 p.2) 1) _ :=
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn h1
        exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp_continuousOn
          (continuousOn_pi.mpr fun i => by fin_cases i <;> [exact continuousOn_const; exact hp0; exact hp1; exact continuousOn_const])
      have htw_cont : ContinuousOn (topTwistDiffeo m) (Metric.thickening (B.setup.C.F.ρ_c k) parabLensBdry4D) :=
        (topTwistDiffeo_contDiffOn m (B.setup.C.F.ρ_c_lt k)).continuousOn
      have hΦ_cont : ContinuousOn Φ_col (Metric.thickening (B.setup.C.F.ρ_c k) parabLensBdry4D) :=
        (B.setup.C.F.Φ_smooth k).continuousOn
      have hcol_cont : ContinuousOn (fun p : ℝ × ℝ => colMap (wRad p.1 p.2))
          (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        have htw_comp : ContinuousOn (fun p : ℝ × ℝ =>
              topTwistDiffeo m (mkEuc4 0 (close2Psi2 r_e (wRad p.1 p.2) 0) (close2Psi2 r_e (wRad p.1 p.2) 1) 0))
            (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
          htw_cont.comp hpsi_cont fun p hp =>
            Metric.thickening_mono (by linarith [B.setup.hr_e_lt_ρc k, B.setup.C.F.ρ_c_pos k]) parabLensBdry4D
              (hcol_thick (wRad p.1 p.2) (hwRad_norm p.1 hp.1 p.2))
        exact hΦ_cont.comp htw_comp fun p hp =>
          Metric.thickening_mono (B.setup.C.F.ρ_cl_le k) parabLensBdry4D
            (B.setup.htw_safe_cl k (Metric.thickening_mono (B.setup.hr_e_le_tw k) parabLensBdry4D
              (hcol_thick (wRad p.1 p.2) (hwRad_norm p.1 hp.1 p.2))))
      refine hcol_cont.congr fun p hp => ?_
      dsimp only [H']
      by_cases hle : p.1 ≤ 1 / 2
      · have hs : p.1 = 1 / 2 := le_antisymm hle hp.1.1
        simp only [hle, ↓reduceIte]; rw [hs]
        have hd : discPt (1 / 2) p.2 = ⟨unitVec2 (lensAngle p.2), by rw [mem_closedBall_zero_iff, norm_unitVec2]⟩ := by
          apply Subtype.ext; dsimp [discPt]; norm_num
        have hw : wRad (1 / 2) p.2 = (1 / 8 : ℝ) • unitVec2 (lensAngle p.2) := by
          dsimp [wRad]; norm_num
        rw [hd, hw, hseam]
      · simp only [hle, ↓reduceIte]
  have hH'_avoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, swarmW12LinkMap (H' (s, t)) ≠ 0 := by
    intro s hs t _ h0
    have hmemG2 : H' (s, t) ∈ Set.range (A.G 2).core := by rw [hG2]; exact h0
    dsimp only [H'] at hmemG2
    split_ifs at hmemG2 with hle
    · exact Set.disjoint_left.mp (hWG l 2) ⟨discPt s t, rfl⟩ hmemG2
    · have hN := interior_subset (hcol_in_N (wRad s t) (hwRad_norm s ⟨(not_le.mp hle).le, hs.2⟩ t))
      exact Set.disjoint_left.mp (B.setup.C.F.N_avoid k) hN (Or.inr (mem_iUnion.mpr ⟨2, hmemG2⟩))
  have hangle_per : lensAngle 1 = lensAngle 0 + 2 * Real.pi := by
    unfold lensAngle close2Theta1 close2Theta3
    norm_num; ring
  have hunit_per : unitVec2 (lensAngle 1) = unitVec2 (lensAngle 0) := by
    rw [hangle_per]; ext i; fin_cases i
    · change Real.cos (lensAngle 0 + 2 * Real.pi) = Real.cos (lensAngle 0); exact Real.cos_add_two_pi _
    · change Real.sin (lensAngle 0 + 2 * Real.pi) = Real.sin (lensAngle 0); exact Real.sin_add_two_pi _
  have hH'_per : ∀ s ∈ Set.Icc (0 : ℝ) 1, H' (s, 0) = H' (s, 1) := fun s _ => by
    dsimp only [H']
    split_ifs
    · congr 1; apply Subtype.ext; dsimp [discPt]; rw [hunit_per]
    · congr 1; dsimp [wRad]; rw [hangle_per, Real.sin_add_two_pi, ← hangle_per, hunit_per]
  have hH'_const : ∀ t ∈ Set.Icc (0 : ℝ) 1, H' (0, t) = H' (0, 0) := fun t _ => by
    dsimp only [H']
    have h0le : (0 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [h0le, ↓reduceIte]
    congr 1; apply Subtype.ext; dsimp [discPt]; norm_num
  have hr_e_lt_8c : r_e / 2 < 4 * B.setup.C.F.c k := by
    have h1 := B.setup.hr_e_lt_corner k
    have h2 := B.setup.h16ε_le_c k
    have h3 := (B.setup.itemC k).hε_c_pos
    linarith
  have htop_first : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      H' (1, t) ∈ Set.range (A.F (B.setup.C.F.D.pair k).firstDisc).core := by
    intro t ht
    have hH1 : H' (1, t) = colMap (close2RhoLens (Real.sin (lensAngle t)) • unitVec2 (lensAngle t)) := by
      dsimp only [H']
      have hn1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
      simp only [hn1, ↓reduceIte]; congr 1; dsimp [wRad]; norm_num
    rw [hH1]
    set θ := lensAngle t
    set w : Euc 2 := close2RhoLens (Real.sin θ) • unitVec2 θ
    have hθ_mem : close2Theta1 ≤ θ ∧ θ ≤ close2Theta2 := by
      dsimp only [θ, lensAngle]; simp only [ht.2, ↓reduceIte]
      have hle : close2Theta1 ≤ close2Theta2 := by
        unfold close2Theta1 close2Theta2; linarith [close2ThetaCrit_bounds.1, close2ThetaCrit_bounds.2]
      constructor <;> nlinarith [ht.1, ht.2, hle]
    have hsin_le : Real.sin θ ≤ close2SCrit := sin_le_close2SCrit_on_bottom hθ_mem.1 hθ_mem.2
    have hsin_neg : Real.sin θ < 0 := lt_of_le_of_lt hsin_le close2SCrit_bounds.2
    have hw1 : w 1 = -1 / 2 := by
      change close2RhoLens (Real.sin θ) * Real.sin θ = -1 / 2
      unfold close2RhoLens; simp only [hsin_le, ↓reduceIte]; field_simp [hsin_neg.ne]
    have hpsiF : close2Psi2 r_e w 1 = close2Psi2 r_e w 0 ^ 2 - 1 :=
      (close2Psi2_mem_sheetF_iff hr_e_pos hr_e_le4 w).mpr hw1
    have hmkF : mkEuc4 0 (close2Psi2 r_e w 0) (close2Psi2 r_e w 1) 0 =
        parabSheetF (WithLp.toLp 2 ![close2Psi2 r_e w 0, 0]) := by
      ext i; fin_cases i <;> simp [mkEuc4, parabSheetF, hpsiF]
    have hwnorm : 3 / 128 ≤ ‖w‖ := by
      dsimp only [w]
      have hρ := (close2RhoLens_bounds (Real.neg_one_le_sin θ) (Real.sin_le_one θ)).1
      rw [norm_smul, norm_unitVec2, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
    obtain ⟨q, hq, hdist⟩ := close2Psi2_mem_thickening hr_e_pos hr_e_le4 hwnorm
    have hcoord_le : |close2Psi2 r_e w 0| < 1 + 4 * B.setup.C.F.c k := by
      have hdiff : |close2Psi2 r_e w 0 - q 0| ≤ dist (close2Psi2 r_e w) q := by
        rw [dist_eq_norm]; simpa using PiLp.norm_apply_le (close2Psi2 r_e w - q) (0 : Fin 2)
      have htri := abs_add_le (close2Psi2 r_e w 0 - q 0) (q 0)
      rw [sub_add_cancel] at htri
      linarith [hq.1]
    dsimp only [colMap]
    rw [hmkF, topTwistDiffeo_fixes_parabSheetF]
    exact B.setup.C.F.model_F_core k (close2Psi2 r_e w 0) 0 hcoord_le
      (by rw [abs_zero]; exact B.setup.C.F.c_pos k)
  have htop_second : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1,
      H' (1, t) ∈ Set.range (A.F (B.setup.C.F.D.pair k).secondDisc).core := by
    intro t ht
    have hH1 : H' (1, t) = colMap (close2RhoLens (Real.sin (lensAngle t)) • unitVec2 (lensAngle t)) := by
      dsimp only [H']
      have hn1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
      simp only [hn1, ↓reduceIte]; congr 1; dsimp [wRad]; norm_num
    rw [hH1]
    set θ := lensAngle t
    set w : Euc 2 := close2RhoLens (Real.sin θ) • unitVec2 θ
    have hθ_mem : close2Theta2 ≤ θ ∧ θ ≤ close2Theta3 := by
      dsimp only [θ, lensAngle]
      have hle : close2Theta2 ≤ close2Theta3 := by
        unfold close2Theta2 close2Theta3; linarith [close2ThetaCrit_bounds.1, close2ThetaCrit_bounds.2, Real.pi_pos]
      by_cases hhalf : t ≤ 1 / 2
      · have heq : t = 1 / 2 := le_antisymm hhalf ht.1
        simp only [hhalf, ↓reduceIte]; rw [heq]; norm_num; exact hle
      · simp only [hhalf, ↓reduceIte]; constructor <;> nlinarith [ht.1, ht.2, hle]
    have hsin_ge : close2SCrit ≤ Real.sin θ := close2SCrit_le_sin_on_top hθ_mem.1 hθ_mem.2
    have hwG : w 1 = close2G0 (w 0) := by
      set s := Real.sin θ
      set w₀ := close2W0TopClamped s
      have hρ_eq : close2RhoLens s = Real.sqrt (w₀ ^ 2 + close2G0 w₀ ^ 2) := close2RhoLens_eq_top hsin_ge
      have hst : close2G0 w₀ / Real.sqrt (w₀ ^ 2 + close2G0 w₀ ^ 2) = s :=
        close2STop_close2W0TopClamped hsin_ge (Real.sin_le_one θ)
      have hrad_pos : 0 < Real.sqrt (w₀ ^ 2 + close2G0 w₀ ^ 2) := close2G0_rad_pos w₀
      have hw1_eq : w 1 = close2G0 w₀ := by
        change close2RhoLens s * s = close2G0 w₀
        rw [hρ_eq, ← hst, mul_div_cancel₀ _ hrad_pos.ne']
      have hw0_sq : w 0 ^ 2 = w₀ ^ 2 := by
        change (close2RhoLens s * Real.cos θ) ^ 2 = w₀ ^ 2
        have hrsq_pos : 0 < w₀ ^ 2 + close2G0 w₀ ^ 2 := lt_trans (by norm_num) (close2G0_rad_sq_gt w₀)
        rw [mul_pow, hρ_eq, Real.sq_sqrt hrsq_pos.le,
          show Real.cos θ ^ 2 = 1 - s ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]
        have hg_sq : close2G0 w₀ ^ 2 = (w₀ ^ 2 + close2G0 w₀ ^ 2) * s ^ 2 := by
          have := congrArg (· ^ 2) hst
          rw [div_pow, Real.sq_sqrt hrsq_pos.le] at this
          rw [← this, mul_div_cancel₀ _ hrsq_pos.ne']
        linarith
      have habs : w 0 = w₀ ∨ w 0 = -w₀ := sq_eq_sq_iff_eq_or_eq_neg.mp hw0_sq
      rw [hw1_eq]
      rcases habs with h | h
      · rw [h]
      · rw [h, close2G0_even]
    have hpsiG : close2Psi2 r_e w 1 = 1 - close2Psi2 r_e w 0 ^ 2 :=
      (close2Psi2_mem_sheetG_iff hr_e_pos hr_e_le4 w).mpr hwG
    have hmkG : mkEuc4 0 (close2Psi2 r_e w 0) (close2Psi2 r_e w 1) 0 =
        parabSheetG (WithLp.toLp 2 ![0, close2Psi2 r_e w 0]) := by
      ext i; fin_cases i <;> simp [mkEuc4, parabSheetG, hpsiG]
    have hwnorm : 3 / 128 ≤ ‖w‖ := by
      dsimp only [w]
      have hρ := (close2RhoLens_bounds (Real.neg_one_le_sin θ) (Real.sin_le_one θ)).1
      rw [norm_smul, norm_unitVec2, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
    obtain ⟨q, hq, hdist⟩ := close2Psi2_mem_thickening hr_e_pos hr_e_le4 hwnorm
    have hcoord_le : |close2Psi2 r_e w 0| < 1 + 4 * B.setup.C.F.c k := by
      have hdiff : |close2Psi2 r_e w 0 - q 0| ≤ dist (close2Psi2 r_e w) q := by
        rw [dist_eq_norm]; simpa using PiLp.norm_apply_le (close2Psi2 r_e w - q) (0 : Fin 2)
      have htri := abs_add_le (close2Psi2 r_e w 0 - q 0) (q 0)
      rw [sub_add_cancel] at htri
      linarith [hq.1]
    dsimp only [colMap]
    rw [hmkG, topTwistDiffeo_fixes_parabSheetG]
    exact B.setup.C.F.model_G_core k (close2Psi2 r_e w 0) 0 hcoord_le
      (by rw [abs_zero]; exact B.setup.C.F.c_pos k)
  have hcorner0_eq : H' (1, 0) = Φ_col (mkEuc4 0 (-1) 0 0) := by
    have hH1 : H' (1, 0) = colMap (close2RhoLens (Real.sin close2Theta1) • unitVec2 close2Theta1) := by
      dsimp only [H']
      have hn1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
      simp only [hn1, ↓reduceIte]; congr 1; dsimp [wRad, lensAngle]; norm_num
    rw [hH1, lensCorner_neg_eq]
    dsimp only [colMap]
    have hdp := close2Psi2_dp hr_e_pos hr_e_le4 false
    simp only [Bool.false_eq_true, ↓reduceIte] at hdp
    rw [hdp]
    have hmk : mkEuc4 0 ((WithLp.toLp 2 ![(-1 : ℝ), 0] : Euc 2) 0)
        ((WithLp.toLp 2 ![(-1 : ℝ), 0] : Euc 2) 1) 0 = mkEuc4 0 (-1) 0 0 := by
      ext i; fin_cases i <;> simp [mkEuc4]
    rw [hmk, topTwistDiffeo_fixes_parabLensBdry4D m ⟨rfl, rfl, by simp, Or.inl (by norm_num)⟩]
  have hcornerHalf_eq : H' (1, 1 / 2) = Φ_col (mkEuc4 0 1 0 0) := by
    have hH1 : H' (1, 1 / 2) = colMap (close2RhoLens (Real.sin close2Theta2) • unitVec2 close2Theta2) := by
      dsimp only [H']
      have hn1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
      simp only [hn1, ↓reduceIte]; congr 1; dsimp [wRad, lensAngle]; norm_num
    rw [hH1, lensCorner_pos_eq]
    dsimp only [colMap]
    have hdp := close2Psi2_dp hr_e_pos hr_e_le4 true
    simp only [↓reduceIte] at hdp
    rw [hdp]
    have hmk : mkEuc4 0 ((WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) 0)
        ((WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) 1) 0 = mkEuc4 0 1 0 0 := by
      ext i; fin_cases i <;> simp [mkEuc4]
    rw [hmk, topTwistDiffeo_fixes_parabLensBdry4D m ⟨rfl, rfl, by simp, Or.inl (by norm_num)⟩]
  have hcorners_ne : H' (1, 0) ≠ H' (1, 1 / 2) := by
    rw [hcorner0_eq, hcornerHalf_eq]
    intro hEq
    have hinj := B.setup.C.F.Φ_inj k
      (Metric.self_subset_thickening (B.setup.C.F.ρ_c_pos k) parabLensBdry4D
        ⟨rfl, rfl, by simp [mkEuc4], Or.inl (by simp [mkEuc4])⟩)
      (Metric.self_subset_thickening (B.setup.C.F.ρ_c_pos k) parabLensBdry4D
        ⟨rfl, rfl, by simp [mkEuc4], Or.inl (by simp [mkEuc4])⟩) hEq
    have := congrArg (fun z : Euc4 => z 1) hinj
    simp [mkEuc4] at this; norm_num at this
  have hpt_is_dp : ∀ p : Euc4, p ∈ Set.range witnessDisc0.core → p ∈ Set.range witnessDisc1.core →
      p = witnessDisc0.core xPosEuc4 ∨ p = witnessDisc0.core xNegEuc4 := by
    rintro p ⟨u, rfl⟩ ⟨v, hv⟩
    rcases (witnessDisc0_inter_witnessDisc1_exact u v).mp hv.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hpair_01 with ⟨hd0, hd1⟩ | ⟨hd0, hd1⟩
  · have hF0_mem : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), H' (1, t) ∈ Set.range witnessDisc0.core := fun t ht => by
      have := htop_first t ht; rw [hd0, hF0] at this; exact this
    have hF1_mem : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, H' (1, t) ∈ Set.range witnessDisc1.core := fun t ht => by
      have := htop_second t ht; rw [hd1, hF1] at this; exact this
    have h0_dp := hpt_is_dp _ (hF0_mem 0 (left_mem_Icc.mpr (by norm_num)))
      (by rw [hH'_per 1 (right_mem_Icc.mpr zero_le_one)]; exact hF1_mem 1 (right_mem_Icc.mpr (by norm_num)))
    have hhalf_dp := hpt_is_dp _ (hF0_mem (1 / 2) (right_mem_Icc.mpr (by norm_num)))
      (hF1_mem (1 / 2) (left_mem_Icc.mpr (by norm_num)))
    have hend : (H' (1, 0) = witnessDisc0.core xPosEuc4 ∧ H' (1, 1 / 2) = witnessDisc0.core xNegEuc4) ∨
        (H' (1, 0) = witnessDisc0.core xNegEuc4 ∧ H' (1, 1 / 2) = witnessDisc0.core xPosEuc4) := by
      rcases h0_dp with h0 | h0 <;> rcases hhalf_dp with hh | hh
      · exact False.elim (hcorners_ne (h0.trans hh.symm))
      · exact Or.inl ⟨h0, hh⟩
      · exact Or.inr ⟨h0, hh⟩
      · exact False.elim (hcorners_ne (h0.trans hh.symm))
    obtain ⟨s, hs, t, ht, hzero⟩ :=
      swarmW12_model_whitney_disc_hits_linking_sphere H' hH'_cont hH'_per hH'_const hF0_mem hF1_mem hend
    exact hH'_avoid s hs t ht hzero
  · let sh : ℝ → ℝ := fun t => if t ≤ 1 / 2 then t + 1 / 2 else t - 1 / 2
    let Hsh : ℝ × ℝ → Euc4 := fun p => H' (p.1, sh p.2)
    have hsh_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, sh t ∈ Set.Icc (0 : ℝ) 1 := fun t ht => by
      dsimp [sh]; split_ifs with h
      · exact ⟨by linarith [ht.1], by linarith⟩
      · exact ⟨by linarith, by linarith [ht.2]⟩
    have hHsh_cont : ContinuousOn Hsh (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      have hU : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 =
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (1 / 2)) ∪
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 / 2 : ℝ) 1) := by
        ext ⟨s, t⟩; simp only [mem_prod, mem_union, mem_Icc]
        constructor
        · rintro ⟨hs, ht0, ht1⟩
          rcases le_or_gt t (1 / 2) with h | h
          · exact Or.inl ⟨hs, ht0, h⟩
          · exact Or.inr ⟨hs, h.le, ht1⟩
        · rintro (⟨hs, ht0, ht1⟩ | ⟨hs, ht0, ht1⟩) <;> exact ⟨hs, by linarith, by linarith⟩
      rw [hU]
      refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc)
        (isClosed_Icc.prod isClosed_Icc)
      · have hmap : ContinuousOn (fun p : ℝ × ℝ => (p.1, p.2 + (1 / 2 : ℝ)))
            (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (1 / 2)) :=
          continuousOn_fst.prodMk (continuousOn_snd.add continuousOn_const)
        refine (hH'_cont.comp hmap fun p hp =>
          ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩).congr ?_
        intro p hp; dsimp [Hsh, sh]; simp only [hp.2.2, ↓reduceIte]
      · have hmap : ContinuousOn (fun p : ℝ × ℝ => (p.1, p.2 - (1 / 2 : ℝ)))
            (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 / 2 : ℝ) 1) :=
          continuousOn_fst.prodMk (continuousOn_snd.sub continuousOn_const)
        refine (hH'_cont.comp hmap fun p hp =>
          ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩).congr ?_
        intro p hp; dsimp [Hsh, sh]
        by_cases hle : p.2 ≤ 1 / 2
        · have heq : p.2 = 1 / 2 := le_antisymm hle hp.2.1
          simp only [hle, ↓reduceIte]; rw [heq]; norm_num; exact (hH'_per p.1 hp.1).symm
        · simp only [hle, ↓reduceIte]
    have hHsh_per : ∀ s ∈ Set.Icc (0 : ℝ) 1, Hsh (s, 0) = Hsh (s, 1) := fun s _ => by
      dsimp [Hsh, sh]; norm_num
    have hHsh_const : ∀ t ∈ Set.Icc (0 : ℝ) 1, Hsh (0, t) = Hsh (0, 0) := fun t ht => by
      dsimp [Hsh]
      exact (hH'_const (sh t) (hsh_mem t ht)).trans (hH'_const (sh 0) (hsh_mem 0 (left_mem_Icc.mpr zero_le_one))).symm
    have hF0_mem : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), Hsh (1, t) ∈ Set.range witnessDisc0.core := fun t ht => by
      dsimp [Hsh, sh]; simp only [ht.2, ↓reduceIte]
      have := htop_second (t + 1 / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [hd1, hF0] at this; exact this
    have hF1_mem : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, Hsh (1, t) ∈ Set.range witnessDisc1.core := fun t ht => by
      change H' (1, sh t) ∈ Set.range witnessDisc1.core
      dsimp only [sh]
      by_cases hle : t ≤ 1 / 2
      · have heq : t = 1 / 2 := le_antisymm hle ht.1
        simp only [hle, ↓reduceIte]; rw [heq]
        have h1eq : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
        rw [h1eq, ← hH'_per 1 (right_mem_Icc.mpr zero_le_one)]
        have := htop_first 0 (left_mem_Icc.mpr (by norm_num))
        rw [hd0, hF1] at this; exact this
      · simp only [hle, ↓reduceIte]
        have := htop_first (t - 1 / 2) ⟨by linarith, by linarith [ht.2]⟩
        rw [hd0, hF1] at this; exact this
    have h0_dp := hpt_is_dp _ (hF0_mem 0 (left_mem_Icc.mpr (by norm_num)))
      (by rw [hHsh_per 1 (right_mem_Icc.mpr zero_le_one)]; exact hF1_mem 1 (right_mem_Icc.mpr (by norm_num)))
    have hhalf_dp := hpt_is_dp _ (hF0_mem (1 / 2) (right_mem_Icc.mpr (by norm_num)))
      (hF1_mem (1 / 2) (left_mem_Icc.mpr (by norm_num)))
    have hsh_ne : Hsh (1, 0) ≠ Hsh (1, 1 / 2) := by
      have h0 : Hsh (1, 0) = H' (1, 1 / 2) := by dsimp [Hsh, sh]; norm_num
      have hh : Hsh (1, 1 / 2) = H' (1, 0) := by
        dsimp [Hsh, sh]; norm_num; exact (hH'_per 1 (right_mem_Icc.mpr zero_le_one)).symm
      rw [h0, hh]; exact hcorners_ne.symm
    have hend : (Hsh (1, 0) = witnessDisc0.core xPosEuc4 ∧ Hsh (1, 1 / 2) = witnessDisc0.core xNegEuc4) ∨
        (Hsh (1, 0) = witnessDisc0.core xNegEuc4 ∧ Hsh (1, 1 / 2) = witnessDisc0.core xPosEuc4) := by
      rcases h0_dp with h0 | h0 <;> rcases hhalf_dp with hh | hh
      · exact False.elim (hsh_ne (h0.trans hh.symm))
      · exact Or.inl ⟨h0, hh⟩
      · exact Or.inr ⟨h0, hh⟩
      · exact False.elim (hsh_ne (h0.trans hh.symm))
    obtain ⟨s, hs, t, ht, hzero⟩ :=
      swarmW12_model_whitney_disc_hits_linking_sphere Hsh hHsh_cont hHsh_per hHsh_const hF0_mem hF1_mem hend
    exact hH'_avoid s hs (sh t) (hsh_mem t ht) hzero

end PreparedBundleObstruction

end Poincare4DModern.Core
