import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_04A2_TubePush4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_06C1_SmoothTransvAndBaseClear4D

/-!
# Frontier #3 `Sub2.4` Parallel-Neck Repair — Module 04B1A: Whitney Core Push Helpers
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_04B1A_CoreHelpers4D`)

Modular geometric helpers for `04B1B_CorePush4D`:
1. `sub24Neck_ofRoundBall_disc`: exact closed-ball characterization of `EmbeddedDisc2D.ofRoundBall`,
2. `sub24Neck_meridian_cap_glue_segment`: straight-line radial collar gluing of a meridian cap on a
   ball `Metric.closedBall x₀ δ_ball`,
3. `sub24Neck_whitney_core_bdry_in_baseObs` & `sub24Neck_whitney_core_avoid_Kcur`,
4. `sub24Neck_dp_discs_for_label`: finite pairwise-disjoint `EmbeddedDisc2D` family of incident
   double-point balls around label `l` (for `02C.sub24Neck_exists_clean_path_openD2`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff unitInterval Classical

section CorePushHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

lemma sub24Neck_ofRoundBall_disc (c : Euc 2) {rad : ℝ} (hrad : 0 < rad) :
    (EmbeddedDisc2D.ofRoundBall c hrad).disc = Metric.closedBall c rad := by
  ext y; constructor
  · rintro ⟨u, hu, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    change ‖(c + rad • u) - c‖ ≤ rad
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrad.le]
    nlinarith [mem_closedBall_zero_iff.mp hu]
  · intro hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    refine ⟨rad⁻¹ • (y - c), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrad.le),
        inv_mul_le_iff₀ hrad]
      linarith
    · change c + rad • (rad⁻¹ • (y - c)) = y
      rw [smul_smul, mul_inv_cancel₀ hrad.ne', one_smul, add_sub_cancel]

/-- Glues a meridian cap `D_base` at `x₀` (boundary radius `1 + ε`) with the straight-line
cylinder from any `x ∈ Metric.closedBall x₀ δ_ball` to `x₀`. -/
lemma sub24Neck_meridian_cap_glue_segment
    {Ψ : Euc4 → M} {U_Ψ : Set Euc4}
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_Ψ)
    {A_ret : Set (Euc 2)} {x₀ x : Euc 2} {δ_ball ε : ℝ}
    (hε0 : 0 < ε) (hx : x ∈ Metric.closedBall x₀ δ_ball)
    (hBall_ret : Metric.closedBall x₀ δ_ball ⊆ A_ret)
    (hRet_inj : Set.InjOn Ψ (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) (1 + ε))))
    (hBall_UF : euc2ProdToEuc4 '' (Metric.closedBall x₀ δ_ball ×ˢ Metric.closedBall (0 : Euc 2) (1 + ε)) ⊆ U_Ψ)
    {K_avoid U_shell : Set M}
    (hBall_avoid : Disjoint (Ψ '' (euc2ProdToEuc4 '' (Metric.closedBall x₀ δ_ball ×ˢ Metric.closedBall (0 : Euc 2) (1 + ε)))) K_avoid)
    (hBall_shell : Ψ '' (euc2ProdToEuc4 '' (Metric.closedBall x₀ δ_ball ×ˢ Metric.closedBall (0 : Euc 2) (1 + ε))) ⊆ U_shell)
    (D_base : C(ClosedD2, M))
    (hD_bdy : ∀ z : BoundaryS1, D_base (boundaryS1ToD2 z) = Ψ (euc2ProdToEuc4 (x₀, (1 + ε) • z.1)))
    (hD_avoid : Disjoint (Set.range D_base) (K_avoid ∪ Ψ '' (euc2ProdToEuc4 '' (A_ret ×ˢ ClosedD2))))
    (hD_shell : Set.range D_base ⊆ U_shell) :
    ∃ D_x : C(ClosedD2, M),
      (∀ z : BoundaryS1, D_x (boundaryS1ToD2 z) = Ψ (euc2ProdToEuc4 (x, (1 + ε) • z.1))) ∧
      Disjoint (Set.range D_x) (K_avoid ∪ Ψ '' (euc2ProdToEuc4 '' (A_ret ×ˢ ClosedD2))) ∧
      Set.range D_x ⊆ U_shell := by
  have hseg_in : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → t • x + (1 - t) • x₀ ∈ Metric.closedBall x₀ δ_ball := by
    intro t ht0 ht1
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : t • x + (1 - t) • x₀ - x₀ = t • (x - x₀) := by module
    rw [hsub, norm_smul, Real.norm_of_nonneg ht0]
    have hdx : ‖x - x₀‖ ≤ δ_ball := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    nlinarith [norm_nonneg (x - x₀)]
  let halfMap : ClosedD2 → ClosedD2 := fun w =>
    if h : ‖w.1‖ ≤ 1 / 2 then ⟨(2 : ℝ) • w.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith⟩
    else w
  let cylPt : ClosedD2 → Euc4 := fun w =>
    euc2ProdToEuc4 ((2 * ‖w.1‖ - 1) • x + (2 - 2 * ‖w.1‖) • x₀, (1 + ε) • (‖w.1‖⁻¹ • w.1))
  let raw : ClosedD2 → M := fun w => if ‖w.1‖ ≤ 1 / 2 then D_base (halfMap w) else Ψ (cylPt w)
  let S₁ : Set ClosedD2 := {w : ClosedD2 | ‖w.1‖ ≤ 1 / 2}
  let S₂ : Set ClosedD2 := {w : ClosedD2 | 1 / 2 ≤ ‖w.1‖}
  have hS1_cl : IsClosed S₁ := isClosed_le continuous_subtype_val.norm continuous_const
  have hS2_cl : IsClosed S₂ := isClosed_le continuous_const continuous_subtype_val.norm
  have hCyl_mem : ∀ w ∈ S₂, cylPt w ∈ euc2ProdToEuc4 '' (Metric.closedBall x₀ δ_ball ×ˢ Metric.closedBall (0 : Euc 2) (1 + ε)) := by
    intro w hw
    have hw_pos : 0 < ‖w.1‖ := lt_of_lt_of_le (by norm_num) hw
    have hw1 : ‖w.1‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
    refine ⟨((2 * ‖w.1‖ - 1) • x + (2 - 2 * ‖w.1‖) • x₀, (1 + ε) • (‖w.1‖⁻¹ • w.1)), ⟨?_, ?_⟩, rfl⟩
    · have h := hseg_in (t := 2 * ‖w.1‖ - 1) (by linarith) (by linarith)
      rwa [show 1 - (2 * ‖w.1‖ - 1) = 2 - 2 * ‖w.1‖ by ring] at h
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith),
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne', mul_one]
  have hOverlap : ∀ w : ClosedD2, ‖w.1‖ = 1 / 2 → D_base (halfMap w) = Ψ (cylPt w) := by
    intro w hw
    have h2n : ‖(2 : ℝ) • w.1‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num), hw]; norm_num
    let z : BoundaryS1 := ⟨(2 : ℝ) • w.1, mem_sphere_zero_iff_norm.mpr h2n⟩
    have hhm : halfMap w = boundaryS1ToD2 z := by
      apply Subtype.ext; simp [halfMap, hw.le, z, boundaryS1ToD2]
    rw [hhm, hD_bdy z]
    congr 1; dsimp only [cylPt, z]; congr 1
    apply Prod.ext
    · rw [hw]; module
    · rw [hw]; norm_num
  have hCont1 : ContinuousOn raw S₁ := by
    refine ContinuousOn.congr ?_ fun w hw => by simp only [raw, hw, ↓reduceIte]
    have hhm_c : ContinuousOn halfMap S₁ := by
      have h1 : Continuous (fun w : S₁ => (⟨(2 : ℝ) • w.1.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [w.2]⟩ : ClosedD2)) :=
        Continuous.subtype_mk ((continuous_subtype_val.comp continuous_subtype_val).const_smul (2 : ℝ)) _
      rw [continuousOn_iff_continuous_restrict]
      exact h1.congr fun w => (dif_pos w.2).symm
    exact D_base.continuous.comp_continuousOn hhm_c
  have hCont2 : ContinuousOn raw S₂ := by
    have hEq2 : Set.EqOn raw (fun w => Ψ (cylPt w)) S₂ := fun w hw => by
      by_cases hle : ‖w.1‖ ≤ 1 / 2
      · simp only [raw, hle, ↓reduceIte]; exact hOverlap w (le_antisymm hle hw)
      · simp only [raw, hle, ↓reduceIte]
    refine ContinuousOn.congr ?_ hEq2
    have hCyl_c : ContinuousOn cylPt S₂ := by
      have hn : ContinuousOn (fun w : ClosedD2 => ‖w.1‖) S₂ := continuous_subtype_val.norm.continuousOn
      refine euc2ProdToEuc4CLM.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
      · exact (((continuousOn_const.mul hn).sub continuousOn_const).smul continuousOn_const).add
          ((continuousOn_const.sub (continuousOn_const.mul hn)).smul continuousOn_const)
      · exact continuousOn_const.smul ((hn.inv₀ fun w hw => by linarith [show (1 / 2 : ℝ) ≤ ‖w.1‖ from hw]).smul
          continuous_subtype_val.continuousOn)
    exact hΨ_cd.continuousOn.comp hCyl_c fun w hw => hBall_UF (hCyl_mem w hw)
  have hRaw_c : Continuous raw := by
    rw [← continuousOn_univ, show (Set.univ : Set ClosedD2) = S₁ ∪ S₂ by ext w; exact le_total _ _]
    exact hCont1.union_of_isClosed hCont2 hS1_cl hS2_cl
  refine ⟨⟨raw, hRaw_c⟩, ?_, ?_, ?_⟩
  · intro z
    have hzn : ‖(boundaryS1ToD2 z).1‖ = 1 := norm_eq_one_of_boundaryS1 z
    have hnot : ¬ ‖(boundaryS1ToD2 z).1‖ ≤ 1 / 2 := by linarith
    change raw (boundaryS1ToD2 z) = _
    simp only [raw, hnot, ↓reduceIte, cylPt, hzn]
    congr 1; congr 1; apply Prod.ext
    · module
    · simp [boundaryS1ToD2]
  · rw [Set.disjoint_left]; rintro _ ⟨w, rfl⟩ hBad
    change raw w ∈ _ at hBad
    by_cases hle : ‖w.1‖ ≤ 1 / 2
    · simp only [raw, hle, ↓reduceIte] at hBad
      exact Set.disjoint_left.mp hD_avoid ⟨halfMap w, rfl⟩ hBad
    · simp only [raw, hle, ↓reduceIte] at hBad
      have hwS2 : w ∈ S₂ := le_of_not_ge hle
      rcases hBad with hK | ⟨_, ⟨⟨u', v'⟩, ⟨hu'R, hv'1⟩, rfl⟩, hEq⟩
      · exact Set.disjoint_left.mp hBall_avoid ⟨cylPt w, hCyl_mem w hwS2, rfl⟩ hK
      · have hw_pos : 0 < ‖w.1‖ := lt_of_lt_of_le (by norm_num) hwS2
        have hCyl_ret : cylPt w ∈ euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) (1 + ε)) := by
          rcases hCyl_mem w hwS2 with ⟨⟨u, v⟩, ⟨hu, hv⟩, hEq'⟩
          exact ⟨(u, v), ⟨hBall_ret hu, hv⟩, hEq'⟩
        have hzEq := hRet_inj
          ⟨(u', v'), ⟨hu'R, Metric.closedBall_subset_closedBall (by linarith) hv'1⟩, rfl⟩
          hCyl_ret hEq
        have hv'Eq := congrArg (fun z => (euc4ToEuc2Prod z).2) hzEq
        simp only [cylPt, euc4ToEuc2Prod_euc2ProdToEuc4] at hv'Eq
        have hnorm : ‖v'‖ = 1 + ε := by
          rw [hv'Eq, norm_smul, Real.norm_of_nonneg (by linarith), norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne', mul_one]
        linarith [mem_closedBall_zero_iff.mp hv'1]
  · rintro _ ⟨w, rfl⟩
    change raw w ∈ U_shell
    by_cases hle : ‖w.1‖ ≤ 1 / 2
    · simp only [raw, hle, ↓reduceIte]; exact hD_shell ⟨halfMap w, rfl⟩
    · simp only [raw, hle, ↓reduceIte]; exact hBall_shell ⟨cylPt w, hCyl_mem w (le_of_not_ge hle), rfl⟩

lemma sub24Neck_whitney_core_bdry_in_baseObs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ)
    (x : ClosedD2) (hx1 : ‖(x : Euc 2)‖ = 1) :
    (Qv.Q.S.whitney l).core x ∈ s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv) := by
  let u_col : ClosedD2 := ⟨(1 / 2 : ℝ) • x.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num), hx1]; norm_num⟩
  have hu_n : ‖(u_col : Euc 2)‖ = 1 / 2 := by
    change ‖(1 / 2 : ℝ) • x.1‖ = 1 / 2
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hx1]; norm_num
  let q : outerCollarAnnulus := ⟨(u_col, ⟨0, mem_closedBall_self zero_le_one⟩), by
    change (1 / 4 : ℝ) ≤ ‖(u_col : Euc 2)‖; linarith⟩
  have hq_le : ‖(q.1.1 : Euc 2)‖ ≤ 1 / 2 := by change ‖(u_col : Euc 2)‖ ≤ 1 / 2; linarith
  have hprep : preparedInnerHandle q hq_le = (x, ⟨0, mem_closedBall_self zero_le_one⟩) := by
    apply Prod.ext
    · apply Subtype.ext; change (2 : ℝ) • ((1 / 2 : ℝ) • x.1) = x.1; rw [smul_smul]; norm_num
    · rfl
  refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, q, ?_, ?_⟩)))))
  · change (1 / 2 : ℝ) ≤ ‖(u_col : Euc 2)‖; linarith
  · rw [Qv.Q.inner_match l q hq_le, hprep]; rfl

lemma sub24Neck_whitney_core_avoid_Kcur
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {Z_base : Set M} (env : Sub24NeckEnvelope Qv Z_base) (l : Qv.Q.S.κ)
    {R_cur : Sub24NeckDpSet Qv → ℝ} (hRcur0 : ∀ p, 0 < R_cur p) (hRcur_le : ∀ p, R_cur p ≤ 3 * env.dp.r_p p)
    {K_cur : Set M}
    (hKcur_core : K_cur ∩ Set.range (Qv.Q.S.whitney l).core ⊆
      s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv) ∪ ⋃ p, env.dp.dpBox p (R_cur p))
    {u : Euc 2} (hu : u ∈ OpenD2)
    (hu_dp : ∀ p : Sub24NeckDpSet Qv,
      (env.dp.k₁ p = l → u ∉ Metric.closedBall (env.dp.x₁ p).1 (R_cur p)) ∧
      (env.dp.l₁ p = l → u ∉ Metric.closedBall (env.dp.y₁ p).1 (R_cur p)))
    (hu_nar : discCoreMap4D (Qv.Q.S.whitney l) u ∉
      (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24NeckNarrowModelShell) :
    discCoreMap4D (Qv.Q.S.whitney l) u ∉ K_cur := by
  intro hK
  let x : ClosedD2 := ⟨u, Metric.ball_subset_closedBall hu⟩
  have hxEq : discCoreMap4D (Qv.Q.S.whitney l) u = (Qv.Q.S.whitney l).core x := discCoreMap4D_eq_core _ x
  rw [hxEq] at hK hu_nar
  rcases hKcur_core ⟨hK, x, rfl⟩ with ((((((hObs | hCol) | hBdy) | hNS) | hCr) | hNar) | hDp)
  · exact Set.disjoint_left.mp (Qv.Q.S.whitney l).disjoint_K ((Qv.Q.S.whitney l).range_core_subset ⟨x, rfl⟩) hObs
  · rcases Set.mem_iUnion.mp hCol with ⟨k, q, hqH, hqEq⟩
    by_cases hkl : k = l
    · subst hkl; exact Qv.Q.central_core_clear k x (mem_ball_zero_iff.mp hu) ⟨q, hqH, hqEq⟩
    · exact Set.disjoint_left.mp (Qv.Q.foreign_core_clear l k (Ne.symm hkl)) ⟨x, rfl⟩ ⟨q, hqEq⟩
  · rcases Set.mem_iUnion.mp hBdy with ⟨k, ⟨a, haEq⟩ | ⟨b, hbEq⟩⟩
    · exact Set.disjoint_left.mp (Qv.Q.final_cap_whitney_clear k (extra05_capAIdx Qv k))
        ⟨a.1, by rw [← Qv.capSmooth_eq, (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.agrees_boundary a]; exact haEq⟩
        (Set.mem_iUnion.mpr ⟨l, x, rfl⟩)
    · exact Set.disjoint_left.mp (Qv.Q.final_cap_whitney_clear k (extra05_capBIdx Qv k))
        ⟨b.1, by rw [← Qv.capSmooth_eq, (Qv.capSmooth k (extra05_capBIdx Qv k)).disc.agrees_boundary b]; exact hbEq⟩
        (Set.mem_iUnion.mpr ⟨l, x, rfl⟩)
  · by_cases hq : (Qv.Q.S.whitney l).core x = Qv.Q.q l
    · apply hu_nar; rw [hq, Qv.Q.clifford_q l]
      refine ⟨!₂[1, 0, 1, 0], ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
      · have h0 : cliffRhoSq !₂[(1 : ℝ), 0, 1, 0] = 0 := by simp [cliffRhoSq]
        rw [h0]; exact sq_nonneg cliffR0
      · simp
      · refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
        rw [(sub24NeckThetaNorm_eq_zero_iff ⟨by norm_num, by norm_num⟩).mpr ⟨by norm_num, rfl, by norm_num, rfl⟩]
        positivity
    · exact (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).2 l x hq hNS
  · exact Set.disjoint_left.mp (extra05E_crescentUnion_disj_whitney Qv hLift l) ⟨x, rfl⟩ hCr
  · rcases Set.mem_iUnion.mp hNar with ⟨k, z, hzN, hzEq⟩
    by_cases hkl : k = l
    · subst hkl; exact hu_nar ⟨z, hzN, hzEq⟩
    · exact env.hFor k l (Ne.symm hkl) x z (Metric.ball_subset_closedBall (sub24NeckNarrowModelShell_sub_ball2 hzN))
        (hzN.1.1.trans (by nlinarith [cliffR0_pos, env.hrgt k])) hzEq.symm
  · rcases Set.mem_iUnion.mp hDp with ⟨p, hyp⟩
    rcases (env.dp.hBox_preimage p l x (hRcur0 p) (hRcur_le p)).mp hyp with ⟨hk, hle⟩ | ⟨hl, hle⟩
    · exact (hu_dp p).1 hk.symm (by simpa [Metric.mem_closedBall, dist_eq_norm] using hle)
    · exact (hu_dp p).2 hl.symm (by simpa [Metric.mem_closedBall, dist_eq_norm] using hle)

/-- Packages the finite pairwise-disjoint `EmbeddedDisc2D` family of incident double-point balls on
label `l` for `02C.sub24Neck_exists_clean_path_openD2`. -/
lemma sub24Neck_dp_discs_for_label
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    {Z_base : Set M} (env : Sub24NeckEnvelope Qv Z_base) (l : Qv.Q.S.κ)
    {R_cur : Sub24NeckDpSet Qv → ℝ} (hRcur0 : ∀ p, 0 < R_cur p) (hRcur_le : ∀ p, R_cur p ≤ 2 * env.dp.r_p p) :
    ∃ (N_dp : ℕ) (D_dp : Fin N_dp → EmbeddedDisc2D),
      (∀ j, (D_dp j).disc ⊆ OpenD2) ∧
      Pairwise (fun j₁ j₂ => Disjoint (D_dp j₁).disc (D_dp j₂).disc) ∧
      (∀ j, Disjoint (D_dp j).disc (env.D_ext l).disc) ∧
      (∀ u : Euc 2, (∀ j, u ∉ (D_dp j).disc) ↔
        ∀ p : Sub24NeckDpSet Qv,
          (env.dp.k₁ p = l → u ∉ Metric.closedBall (env.dp.x₁ p).1 (R_cur p)) ∧
          (env.dp.l₁ p = l → u ∉ Metric.closedBall (env.dp.y₁ p).1 (R_cur p))) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let dp := env.dp
  let S_inc : Set (Sub24NeckDpSet Qv) := {p | dp.k₁ p = l ∨ dp.l₁ p = l}
  have hSinc_fin : S_inc.Finite := by
    have hFin := dp.hBox_lf.finite_nonempty_inter_compact (isCompact_range (Qv.Q.S.whitney l).core.continuous)
    refine hFin.subset fun p hp => ⟨p.1, ⟨0, ⟨(0, 0), ⟨mem_closedBall_self (by linarith [dp.hrp_pos p]),
      mem_closedBall_self (by linarith [dp.hrp_pos p])⟩, euc2ProdToEuc4CLM.map_zero⟩, dp.hΨ_0 p⟩, ?_⟩
    rcases hp with h | h
    · exact ⟨dp.x₁ p, by rw [← h]; exact dp.hcore₁ p⟩
    · exact ⟨dp.y₁ p, by rw [← h]; exact dp.hcore₂ p⟩
  let DpIdx : Type := {p : Sub24NeckDpSet Qv // dp.k₁ p = l} ⊕ {p : Sub24NeckDpSet Qv // dp.l₁ p = l}
  have hFin1 : Finite {p : Sub24NeckDpSet Qv // dp.k₁ p = l} := (hSinc_fin.subset fun _ h => Or.inl h).to_subtype
  have hFin2 : Finite {p : Sub24NeckDpSet Qv // dp.l₁ p = l} := (hSinc_fin.subset fun _ h => Or.inr h).to_subtype
  have : Finite DpIdx := @instFiniteSum _ _ hFin1 hFin2
  let eDp : Fin (Nat.card DpIdx) ≃ DpIdx := (Finite.equivFin DpIdx).symm
  let D_dp (j : Fin (Nat.card DpIdx)) : EmbeddedDisc2D := match eDp j with
    | Sum.inl p => EmbeddedDisc2D.ofRoundBall (dp.x₁ p.1).1 (hRcur0 p.1)
    | Sum.inr p => EmbeddedDisc2D.ofRoundBall (dp.y₁ p.1).1 (hRcur0 p.1)
  have hDdp_disc : ∀ j, (D_dp j).disc = match eDp j with
      | Sum.inl p => Metric.closedBall (dp.x₁ p.1).1 (R_cur p.1)
      | Sum.inr p => Metric.closedBall (dp.y₁ p.1).1 (R_cur p.1) := fun j => by
    dsimp only [D_dp]; cases eDp j with
    | inl p => exact sub24Neck_ofRoundBall_disc (dp.x₁ p.1).1 (hRcur0 p.1)
    | inr p => exact sub24Neck_ofRoundBall_disc (dp.y₁ p.1).1 (hRcur0 p.1)
  have h3 (p : Sub24NeckDpSet Qv) : R_cur p ≤ 3 * dp.r_p p := (hRcur_le p).trans (by linarith [dp.hrp_pos p])
  have hBoxDisj : ∀ {p₁ p₂ : Sub24NeckDpSet Qv} (hpne : p₁ ≠ p₂) {c₁ c₂ : Euc 2},
      (c₁ = (dp.x₁ p₁).1 ∧ dp.k₁ p₁ = l ∨ c₁ = (dp.y₁ p₁).1 ∧ dp.l₁ p₁ = l) →
      (c₂ = (dp.x₁ p₂).1 ∧ dp.k₁ p₂ = l ∨ c₂ = (dp.y₁ p₂).1 ∧ dp.l₁ p₂ = l) →
      Disjoint (Metric.closedBall c₁ (R_cur p₁)) (Metric.closedBall c₂ (R_cur p₂)) := by
    intro p₁ p₂ hpne c₁ c₂ h1 h2
    rw [Set.disjoint_left]; intro u hu₁ hu₂
    have hu_cl : u ∈ ClosedD2 := by
      rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
          ((dp.hBall_half p₁).1 (Metric.closedBall_subset_closedBall (h3 p₁) hu₁)))
      · exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
          ((dp.hBall_half p₁).2 (Metric.closedBall_subset_closedBall (h3 p₁) hu₁)))
    have hm1 : (Qv.Q.S.whitney l).core ⟨u, hu_cl⟩ ∈ dp.dpBox p₁ (3 * dp.r_p p₁) :=
      dp.dpBox_mono p₁ (h3 p₁) ((dp.hBox_preimage p₁ l ⟨u, hu_cl⟩ (hRcur0 p₁) (h3 p₁)).mpr (by
        rcases h1 with ⟨rfl, hk⟩ | ⟨rfl, hl⟩
        · exact Or.inl ⟨hk.symm, by simpa [Metric.mem_closedBall, dist_eq_norm] using hu₁⟩
        · exact Or.inr ⟨hl.symm, by simpa [Metric.mem_closedBall, dist_eq_norm] using hu₁⟩))
    have hm2 : (Qv.Q.S.whitney l).core ⟨u, hu_cl⟩ ∈ dp.dpBox p₂ (3 * dp.r_p p₂) :=
      dp.dpBox_mono p₂ (h3 p₂) ((dp.hBox_preimage p₂ l ⟨u, hu_cl⟩ (hRcur0 p₂) (h3 p₂)).mpr (by
        rcases h2 with ⟨rfl, hk⟩ | ⟨rfl, hl⟩
        · exact Or.inl ⟨hk.symm, by simpa [Metric.mem_closedBall, dist_eq_norm] using hu₂⟩
        · exact Or.inr ⟨hl.symm, by simpa [Metric.mem_closedBall, dist_eq_norm] using hu₂⟩))
    exact Set.disjoint_left.mp (dp.hBox_pw hpne) hm1 hm2
  refine ⟨Nat.card DpIdx, D_dp, fun j => ?_, fun j₁ j₂ hne => ?_, fun j => ?_, fun u => ?_⟩
  · rw [hDdp_disc j]; cases eDp j with
    | inl p => exact (Metric.closedBall_subset_closedBall (h3 p.1)).trans ((dp.hBall_half p.1).1.trans (Metric.ball_subset_ball (by norm_num)))
    | inr p => exact (Metric.closedBall_subset_closedBall (h3 p.1)).trans ((dp.hBall_half p.1).2.trans (Metric.ball_subset_ball (by norm_num)))
  · rw [hDdp_disc j₁, hDdp_disc j₂]
    have hne' : eDp j₁ ≠ eDp j₂ := fun h => hne (eDp.injective h)
    cases h1 : eDp j₁ with
    | inl p₁ => cases h2 : eDp j₂ with
      | inl p₂ => exact hBoxDisj (fun h => hne' (by rw [h1, h2]; exact congrArg Sum.inl (Subtype.ext h)))
          (Or.inl ⟨rfl, p₁.2⟩) (Or.inl ⟨rfl, p₂.2⟩)
      | inr p₂ => by_cases hpeq : p₁.1 = p₂.1
        · subst hpeq; exact (dp.hBall_self_disj p₁.1 (p₁.2.trans p₂.2.symm)).mono
            (Metric.closedBall_subset_closedBall (h3 p₁.1)) (Metric.closedBall_subset_closedBall (h3 p₁.1))
        · exact hBoxDisj hpeq (Or.inl ⟨rfl, p₁.2⟩) (Or.inr ⟨rfl, p₂.2⟩)
    | inr p₁ => cases h2 : eDp j₂ with
      | inl p₂ => by_cases hpeq : p₁.1 = p₂.1
        · subst hpeq; exact (dp.hBall_self_disj p₁.1 (p₂.2.trans p₁.2.symm)).symm.mono
            (Metric.closedBall_subset_closedBall (h3 p₁.1)) (Metric.closedBall_subset_closedBall (h3 p₁.1))
        · exact hBoxDisj hpeq (Or.inr ⟨rfl, p₁.2⟩) (Or.inl ⟨rfl, p₂.2⟩)
      | inr p₂ => exact hBoxDisj (fun h => hne' (by rw [h1, h2]; exact congrArg Sum.inr (Subtype.ext h)))
          (Or.inr ⟨rfl, p₁.2⟩) (Or.inr ⟨rfl, p₂.2⟩)
  · rw [hDdp_disc j]; cases eDp j with
    | inl p => have h := (dp.hBall_disj_extDisc p.1).1.mono_left (Metric.closedBall_subset_closedBall (h3 p.1)); rwa [p.2] at h
    | inr p => have h := (dp.hBall_disj_extDisc p.1).2.mono_left (Metric.closedBall_subset_closedBall (h3 p.1)); rwa [p.2] at h
  · constructor
    · intro h p; refine ⟨fun hk hu => ?_, fun hl hu => ?_⟩
      · exact h (eDp.symm (Sum.inl ⟨p, hk⟩)) (by rw [hDdp_disc, eDp.apply_symm_apply]; exact hu)
      · exact h (eDp.symm (Sum.inr ⟨p, hl⟩)) (by rw [hDdp_disc, eDp.apply_symm_apply]; exact hu)
    · intro h j hj; rw [hDdp_disc j] at hj
      cases eDp j with
      | inl p => exact (h p.1).1 p.2 hj
      | inr p => exact (h p.1).2 p.2 hj

end CorePushHelpers

#print axioms sub24Neck_meridian_cap_glue_segment
#print axioms sub24Neck_whitney_core_avoid_Kcur
#print axioms sub24Neck_dp_discs_for_label

end Poincare4DModern.Core
