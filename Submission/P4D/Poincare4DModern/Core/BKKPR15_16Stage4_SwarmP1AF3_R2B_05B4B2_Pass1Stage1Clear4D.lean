import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B4B1_SmoothCoverAndParPush4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_05_Stage1AndStage2TubedPushDown4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# CLI_F3_SUB3_2 — `R2B_05B4B2`: Pass-1 `b_B`-Free Stage-1 Clearing (Obstruction-14 Free)

Combines `R2B_05B4A` (Obstruction-14-free straightened Stage-1 base/torus meridian caps),
`R2B_05B3B` (`r2b_parTorus_clear_wall_bB_free` & `r2b_parTorus_punctured_cyl_path_to_seam`), and
`R2B_05B4B1` (finite global smooth disc covers & `r2b_parTorus_trimmed_pushdown_nobB`) into the
complete Pass-1 Stage-1 clearing theorem **`r2b_stepC_pass1_clear_stage1_nobB`**, producing a
continuous map `f₁` on `parabLens2D` agreeing with `Φ_col` on `parabLensBdry2D`, lying strictly
inside the `(1/4) * R` shell around `p₀`, and **100% disjoint from**:
`v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪ (⋃ l, (S1.T l).stage.toThickened.thickening) ∪ K_S2_far`!
-/

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff InnerProductSpace unitInterval Classical

section Pass1Helpers

variable {M : Type} [MetricSpace M]

private lemma r2b_parabLensBdry2D_sub : parabLensBdry2D ⊆ parabLens2D := by
  intro p ⟨hp0, hor⟩
  have hsq : p 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 0)]
  refine ⟨hp0, ?_, ?_⟩ <;> (rcases hor with h | h <;> linarith)

private lemma r2b_exists_pos_dist_compact_closed {C K : Set M}
    (hC : IsCompact C) (hK : IsClosed K) (hdisj : Disjoint C K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ C, ∀ y ∈ K, δ ≤ dist x y := by
  obtain ⟨δ, hδ0, hsub⟩ := hC.exists_thickening_subset_open hK.isOpen_compl
    (fun x hx hxk => Set.disjoint_left.mp hdisj hx hxk)
  refine ⟨δ, hδ0, fun x hx y hy => ?_⟩
  by_contra hlt; push Not at hlt
  exact hsub (Metric.mem_thickening_iff.mpr ⟨x, hx, by rwa [dist_comm]⟩) hy

private lemma r2b_norm_sub_e0_ge_quarter_of_absAlpha_lt_quarter {θ : BoundaryS1}
    (h : r2bThetaAbsAlphaClamped θ.1 < 1 / 4) : (1 / 4 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ := by
  by_contra hlt; push Not at hlt
  have hθn : ‖(θ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hsq : (θ.1 0) ^ 2 + (θ.1 1) ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq (θ : Euc 2); rw [Fin.sum_univ_two, hθn] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1.symm
  have hd2 : (θ.1 0 - 1) ^ 2 + (θ.1 1) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
    have h1 := EuclideanSpace.norm_sq_eq ((θ : Euc 2) - torusBaseE0)
    rw [Fin.sum_univ_two] at h1
    have h0 : ((θ : Euc 2) - torusBaseE0) 0 = θ.1 0 - 1 := by simp [torusBaseE0]
    have h2 : ((θ : Euc 2) - torusBaseE0) 1 = θ.1 1 := by simp [torusBaseE0]
    rw [h0, h2, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
    nlinarith [h1, norm_nonneg ((θ : Euc 2) - torusBaseE0)]
  have hθ0_pos : (0 : ℝ) < θ.1 0 := by nlinarith
  have hθ1_le : |θ.1 1| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (θ.1 0)]
  set t : ℝ := Real.arcsin (θ.1 1)
  have hsin_t : Real.sin t = θ.1 1 := Real.sin_arcsin (abs_le.mp hθ1_le).1 (abs_le.mp hθ1_le).2
  have hcos_t : Real.cos t = θ.1 0 := by
    have hnn : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc
      ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have hcs := Real.cos_sq_add_sin_sq t; rw [hsin_t] at hcs; nlinarith
  have hθ_eq : (θ : Euc 2) = rotAngle2D t torusBaseE0 := by
    ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0, hcos_t, hsin_t]
  have ht_abs : |t| ≤ 63 / 250 := by
    have h2sin : 2 * |Real.sin (t / 2)| ≤ 1 / 4 := by
      have hsq_half : (2 * Real.sin (t / 2)) ^ 2 = 2 - 2 * Real.cos t := by
        have h1 := Real.cos_two_mul' (t / 2)
        have hcs := Real.cos_sq_add_sin_sq (t / 2)
        rw [show 2 * (t / 2) = t by ring] at h1; nlinarith
      have : 2 - 2 * Real.cos t ≤ (1 / 4 : ℝ) ^ 2 := by rw [hcos_t]; nlinarith
      have hab : (2 * |Real.sin (t / 2)|) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [mul_pow, sq_abs, ← mul_pow]; linarith
      nlinarith [abs_nonneg (Real.sin (t / 2))]
    have hpi := Real.pi_gt_three
    have ht_half_le : |t / 2| ≤ Real.pi / 4 := by
      rw [abs_le]; constructor <;> linarith [Real.neg_pi_div_two_le_arcsin (θ.1 1), Real.arcsin_le_pi_div_two (θ.1 1)]
    by_contra hgt; push Not at hgt
    have hsin_lb : Real.sin (63 / 500) ≤ |Real.sin (t / 2)| := by
      have habs_eq : |Real.sin (t / 2)| = Real.sin |t / 2| := by
        rcases le_or_gt 0 (t / 2) with hnn | hneg
        · rw [abs_of_nonneg hnn, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [(abs_le.mp ht_half_le).2]))]
        · rw [abs_of_neg hneg, Real.sin_neg, abs_of_nonpos (by
            linarith [Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -(t / 2)) (by linarith [(abs_le.mp ht_half_le).1]), Real.sin_neg (t / 2)])]
      rw [habs_eq]
      have hgt2 : (63 / 500 : ℝ) ≤ |t / 2| := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith [abs_nonneg (t / 2)], by linarith⟩ hgt2
    have hcube := r2b_sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 63 / 500)
    linarith
  obtain ⟨hpd_eq, hcp_lt⟩ := swarmPuncDiskDiffeo2D_near_baseE0 ht_abs
  set a : ℝ := swarmParZeroAngle + circlePinchAngle (1 / 64) t
  have hpi := Real.pi_gt_three
  have hphi := swarmParZeroAngle_bounds
  have ha_lo : -(1 / 2 : ℝ) - 1 / 64 < a := by linarith [(abs_lt.mp hcp_lt).1]
  have ha_hi : a < -(2 / 5 : ℝ) + 1 / 64 := by linarith [(abs_lt.mp hcp_lt).2]
  have hrot_anti : swarmPuncDiskDiffeo2D.toEquiv θ.1 = rotAngle2D a torusAntiE0 := by
    rw [hθ_eq, hpd_eq, show swarmParBeta + circlePinchAngle (1 / 64) t = Real.pi + a by unfold swarmParBeta a; ring]
    ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0, Real.cos_add, Real.sin_add]
  have hcos_pos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hx0 : (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 ≤ 0 := by
    rw [hrot_anti]; simp [rotAngle2D_torusAntiE0]; linarith
  have hraw : r2bThetaRawAlpha θ.1 = a := by
    unfold r2bThetaRawAlpha; rw [hrot_anti]
    simp only [rotAngle2D_torusAntiE0, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, neg_neg]
    exact Real.arcsin_sin (by linarith) (by linarith)
  have hcl : r2bThetaAbsAlphaClamped θ.1 = min (1 / 2 : ℝ) |a| := by
    unfold r2bThetaAbsAlphaClamped; rw [ite_eq_left hx0, hraw]
  rw [hcl, abs_of_neg (by linarith)] at h
  rcases le_total (1 / 2 : ℝ) (-a) with hm | hm
  · rw [min_eq_left hm] at h; linarith
  · rw [min_eq_right hm] at h; linarith

private lemma r2b_absAlphaClamped_e0_ge {α₁ : ℝ} (hα₁_lt : α₁ < 1 / 4) :
    α₁ ≤ r2bThetaAbsAlphaClamped torusBaseE0 := by
  by_contra hlt; push Not at hlt
  let e₀ : BoundaryS1 := ⟨torusBaseE0, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [torusBaseE0]⟩
  have h1 := r2b_norm_sub_e0_ge_quarter_of_absAlpha_lt_quarter (θ := e₀) (hlt.trans hα₁_lt)
  change (1 / 4 : ℝ) ≤ ‖torusBaseE0 - torusBaseE0‖ at h1
  rw [sub_self, norm_zero] at h1; linarith

private lemma r2b_v6KbB_sub_v0AllCapBdy {r : M → HalfLine} {K : Set M} {ι : Type}
    {η : ControlRadius} [SecondCountableTopology M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) :
    v6StepDKbB Qv ⊆ v0AllCapBdy Qv := by
  rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨m, hm⟩
  exact Set.mem_iUnion.mpr ⟨m, Or.inr hm⟩

private lemma r2b_isClosed_v6KbB {r : M → HalfLine} {K : Set M} {ι : Type}
    {η : ControlRadius} [SecondCountableTopology M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) :
    IsClosed (v6StepDKbB Qv) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hcl_att : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
    isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
  have : CompactSpace StandardHandle :=
    @instCompactSpaceProd _ _ _ _
      (isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1))
      (isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1))
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp hcl_att.isCompact
  have hlf : LocallyFinite (fun k : Qv.Q.S.κ =>
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map) :=
    Qv.Q.transverse_lf.subset fun k =>
      ((Qv.Q.transverseSurface k).body.basisB_subset _).trans (Set.subset_union_left.trans Set.subset_union_left)
  exact hlf.isClosed_iUnion fun k =>
    (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).isEmbedding.continuous).isClosed

private lemma r2b_torus_strictQ_disj_retainedBase
    [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {θ φ : BoundaryS1} (hQ : (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2)
    (v : ClosedD2) :
    (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ S1.B.swarmRetainedBase S1.ρ l := by
  intro hret
  have hmod : torusThickMap θ.1 φ.1 v.1 ∈ modelPuncturedTorus4D :=
    ⟨((θ, φ), v), ⟨hQ.le, Set.mem_univ _⟩, rfl⟩
  have hinter : (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈
      (S1.B.base l).F (S1.ρ l) ''
        (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j}) := by
    rw [← (S1.t l).hbase_inter_torus j]; exact ⟨hret, _, hmod, rfl⟩
  rcases hinter with ⟨_, ⟨p, hpj, rfl⟩, hEq⟩
  have hδpos : 0 < (S1.δ l).1 j := (S1.C l).size_pos (S1.δ l) j
  let z : BoundaryS1 := ⟨((S1.δ l).1 j)⁻¹ • ((p.1 : Euc 2) - (S1.C l).u j), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδpos.le),
      hpj, inv_mul_cancel₀ hδpos.ne']⟩
  let p_att : attachingRegion := ⟨(boundaryS1ToD2 z, p.2), z.2⟩
  have hp_eq : (S1.C l).u j + (S1.δ l).1 j • z.1 = p.1.1 := by
    dsimp only [z]; rw [smul_smul, mul_inv_cancel₀ hδpos.ne', one_smul, add_sub_cancel]
  have hglue := (S1.t l).hseam_glue j p_att
  have hF_eq : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) =
      (S1.t l).torusMap j (torusThickMap ((S1.t l).seamParam j z).1.1.1
        ((S1.t l).seamParam j z).1.2.1 p.2.1) := by
    convert hglue using 2
    · ext i; fin_cases i <;> simp [handleToEuc4, p_att, boundaryS1ToD2, hp_eq]
    · rfl
  have hbd_mem : ((S1.t l).seamParam j z).1 ∈ torusPuncturedBdry := ((S1.t l).seamParam j z).2
  have hmod_s : torusThickMap ((S1.t l).seamParam j z).1.1.1 ((S1.t l).seamParam j z).1.2.1 p.2.1 ∈
      modelPuncturedTorus4D := ⟨(((S1.t l).seamParam j z).1, p.2), ⟨hbd_mem.ge, Set.mem_univ _⟩, rfl⟩
  have hz_eq := (S1.t l).htor_inj j hmod hmod_s (hEq.symm.trans hF_eq)
  have hv1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
  have hp2 : ‖p.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
  have hU1 := (r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (v := v.1)
    (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le v.1 0).trans hv1); linarith)
    (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le v.1 1).trans hv1); linarith)).2
  have hU2 := (r2bTorusUnpack_torusThickMap (θ := ((S1.t l).seamParam j z).1.1)
    (φ := ((S1.t l).seamParam j z).1.2) (v := p.2.1)
    (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le p.2.1 0).trans hp2); linarith)
    (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le p.2.1 1).trans hp2); linarith)).2
  have hθe : θ.1 = ((S1.t l).seamParam j z).1.1.1 := by
    have := congrArg r2bTorusUnpackTheta hz_eq; rwa [hU1.2.1, hU2.2.1] at this
  have hφe : φ.1 = ((S1.t l).seamParam j z).1.2.1 := by
    have := congrArg r2bTorusUnpackPhi hz_eq; rwa [hU1.2.2, hU2.2.2] at this
  have hQeq : ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 = 1 / 16 := by
    rw [hθe, hφe]; exact hbd_mem
  linarith

private lemma r2b_torus_seam_in_retainedBase
    [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {q : BoundaryS1 × BoundaryS1} (hq : q ∈ torusPuncturedBdry) (v : ClosedD2) :
    (S1.t l).torusMap j (torusThickMap q.1.1 q.2.1 v.1) ∈ S1.B.swarmRetainedBase S1.ρ l := by
  let z : BoundaryS1 := ((S1.t l).seamParam j).symm ⟨q, hq⟩
  let p_att : attachingRegion := ⟨(boundaryS1ToD2 z, v), z.2⟩
  have hglue := (S1.t l).hseam_glue j p_att
  have hqz : ((S1.t l).seamParam j z).1 = q := congrArg Subtype.val (((S1.t l).seamParam j).apply_symm_apply ⟨q, hq⟩)
  have hu_eq : ‖(S1.C l).u j + (S1.δ l).1 j • z.1‖ ≤ 1 := by
    have := norm_add_le ((S1.C l).u j) ((S1.δ l).1 j • z.1)
    rw [norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le, norm_eq_one_of_boundaryS1 z, mul_one] at this
    linarith [(S1.C l).size_in (S1.δ l) j]
  let p : StandardHandle := (⟨(S1.C l).u j + (S1.δ l).1 j • z.1, mem_closedBall_zero_iff.mpr hu_eq⟩, v)
  have hp_ret : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖ := fun m => by
    by_cases hmj : m = j
    · subst hmj; change (S1.δ l).1 m ≤ ‖((S1.C l).u m + (S1.δ l).1 m • z.1) - (S1.C l).u m‖
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) m).le,
        norm_eq_one_of_boundaryS1 z, mul_one]
    · have hgap := (S1.C l).size_gap (S1.δ l) hmj
      have htri := norm_sub_norm_le ((S1.C l).u m - (S1.C l).u j) ((S1.δ l).1 j • z.1)
      rw [show ((S1.C l).u m - (S1.C l).u j) - (S1.δ l).1 j • z.1 = (S1.C l).u m - p.1.1 by dsimp only [p]; abel,
        norm_sub_rev ((S1.C l).u m) p.1.1, norm_smul,
        Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le, norm_eq_one_of_boundaryS1 z, mul_one] at htri
      linarith
  have heq_tor : (S1.t l).torusMap j (torusThickMap q.1.1 q.2.1 v.1) = (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) := by
    have h1 : torusThickMap q.1.1 q.2.1 v.1 =
        torusThickMap ((S1.t l).seamParam j z).1.1.1 ((S1.t l).seamParam j z).1.2.1 v.1 := by rw [hqz]
    rw [h1]
    exact hglue.symm
  rw [heq_tor]; exact ⟨handleToEuc4 p, ⟨p, hp_ret, rfl⟩, rfl⟩

set_option maxHeartbeats 1200000 in
/-- **Gap-Free Trimmed Single-Chart Transverse Push-Down (`r2b_single_chart_trimmed_pushdown`)**:
Clears ALL of `Ψ '' (euc2ProdToEuc4 '' (A_full ×ˢ closedBall 0 1))` given a compact trimmed subset
`A ⊆ A_full` such that `f` misses the rim `(A_full \ A) ×ˢ closedBall 0 1` and `Ψ` is injective on
`(A_full ×ˢ closedBall 0 1) ∪ (cthickening δ_u A ×ˢ closedBall 0 (1 + 2 * ε))`! -/
private lemma r2b_single_chart_trimmed_pushdown
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {Ψ : Euc4 → M} {U_Ψ : Set Euc4}
    (hUΨ_open : IsOpen U_Ψ)
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_Ψ)
    (hΨ_bij : ∀ z ∈ U_Ψ, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ z) ∘ Ψ) z))
    {A A_full : Set (Euc 2)} (_hA_sub : A ⊆ A_full) (hA_cpt : IsCompact A)
    {δ_u ε : ℝ} (hδu0 : 0 < δ_u) (hε0 : 0 < ε)
    (hFull_sub : euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ U_Ψ)
    (hBig_inj : Set.InjOn Ψ (euc2ProdToEuc4 '' (A_full ×ˢ Metric.closedBall (0 : Euc 2) 1 ∪
      Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))))
    {f : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) (hLens_Uf : parabLens2D ⊆ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_f)
    {K_avoid U_shell : Set M}
    (hf_avoid : Disjoint (f '' parabLens2D) K_avoid)
    (hf_shell : f '' parabLens2D ⊆ U_shell)
    (hNfull_avoid : Disjoint (Ψ '' (euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))) K_avoid)
    (hNfull_shell : Ψ '' (euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆ U_shell)
    (hf_bdry_miss : Disjoint (f '' parabLensBdry2D)
      (Ψ '' (euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))))
    (hNoRim : ∀ p ∈ parabLens2D, ∀ u ∈ A_full, u ∉ A → ∀ v : Euc 2, ‖v‖ ≤ 1 →
      f p ≠ Ψ (euc2ProdToEuc4 (u, v)))
    (hHit_intA : ∀ p ∈ parabLens2D, ∀ x ∈ A, f p = Ψ (euc2ProdToEuc4 (x, 0)) → x ∈ interior A)
    (hHit_tr : ∀ p ∈ parabLens2D, ∀ x ∈ A, f p = Ψ (euc2ProdToEuc4 (x, 0)) →
      IsManifoldTransverseAt 4 (fun u : Euc 2 => Ψ (euc2ProdToEuc4 (u, 0))) f x p)
    (hCap : ∀ x ∈ interior A,
      ∃ D_mer : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_mer (boundaryS1ToD2 z) = Ψ (euc2ProdToEuc4 (x, (1 + ε) • z.1))) ∧
        Disjoint (Set.range D_mer) (K_avoid ∪ Ψ '' (euc2ProdToEuc4 '' (A_full ×ˢ Metric.closedBall (0 : Euc 2) 1))) ∧
        Set.range D_mer ⊆ U_shell) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = f p) ∧
      Disjoint (f' '' parabLens2D) (K_avoid ∪ Ψ '' (euc2ProdToEuc4 '' (A_full ×ˢ Metric.closedBall (0 : Euc 2) 1))) ∧
      f' '' parabLens2D ⊆ U_shell := by
  by_cases hA_ne : A.Nonempty
  · let N_full : Set Euc4 :=
      euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
    let K_Af : Set Euc4 := euc2ProdToEuc4 '' (A_full ×ˢ Metric.closedBall (0 : Euc 2) 1)
    have hFull_inj : Set.InjOn Ψ N_full := hBig_inj.mono (Set.image_mono Set.subset_union_right)
    have hmem_Nf : ∀ u ∈ A, ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε → euc2ProdToEuc4 (u, v) ∈ N_full :=
      fun u hu v hv => ⟨(u, v), ⟨Metric.self_subset_cthickening A hu, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩
    have hf_cont : ContinuousOn f parabLens2D := hf_cd.continuousOn.mono hLens_Uf
    let S_hit : Set (Euc 2) := {p ∈ parabLens2D | ∃ x ∈ A, f p = Ψ (euc2ProdToEuc4 (x, 0))}
    have hShit_int : S_hit ⊆ parabLensInt2D := by
      intro p ⟨hpL, x, hxA, hfp⟩
      by_cases hbd : p ∈ parabLensBdry2D
      · exfalso; exact Set.disjoint_left.mp hf_bdry_miss ⟨p, hbd, rfl⟩
          ⟨_, hmem_Nf x hxA 0 (by simp; linarith), hfp.symm⟩
      · refine ⟨lt_of_le_of_ne hpL.1 fun habs => hbd ⟨hpL.1, Or.inl (by
            have : p 0 ^ 2 = 1 := by have := congrArg (· ^ 2) habs; simpa [sq_abs] using this
            linarith [hpL.2.1, hpL.2.2])⟩,
          lt_of_le_of_ne hpL.2.1 fun h => hbd ⟨hpL.1, Or.inl h.symm⟩,
          lt_of_le_of_ne hpL.2.2 fun h => hbd ⟨hpL.1, Or.inr h⟩⟩
    have hShit_cpt : IsCompact S_hit := by
      have hA0_cpt : IsCompact (euc2ProdToEuc4 '' (A ×ˢ ({(0 : Euc 2)} : Set (Euc 2)))) :=
        (hA_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
      have hA0_sub : euc2ProdToEuc4 '' (A ×ˢ ({(0 : Euc 2)} : Set (Euc 2))) ⊆ N_full := by
        rintro _ ⟨⟨u, v⟩, ⟨hu, rfl⟩, rfl⟩; exact hmem_Nf u hu 0 (by simp; linarith)
      have hCore_cl : IsClosed (Ψ '' (euc2ProdToEuc4 '' (A ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))) :=
        (hA0_cpt.image_of_continuousOn (hΨ_cd.continuousOn.mono (hA0_sub.trans hFull_sub))).isClosed
      have hEq : S_hit = parabLens2D ∩ f ⁻¹' (Ψ '' (euc2ProdToEuc4 '' (A ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))) := by
        ext p; constructor
        · rintro ⟨hp, x, hx, hfp⟩; exact ⟨hp, _, ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩, hfp.symm⟩
        · rintro ⟨hp, _, ⟨⟨x, _⟩, ⟨hx, rfl⟩, rfl⟩, hfp⟩; exact ⟨hp, x, hx, hfp.symm⟩
      exact isCompact_parabLens2D.of_isClosed_subset
        (hEq ▸ hf_cont.preimage_isClosed_of_isClosed isCompact_parabLens2D.isClosed hCore_cl) fun _ h => h.1
    have hShit_fin : S_hit.Finite := s32c_finite_of_compact_isolated hShit_cpt fun p ⟨hpL, x, hxA, hfp⟩ => by
      obtain ⟨rU, hrU0, hrUsub⟩ := Metric.isOpen_iff.mp isOpen_parabLensInt2D p (hShit_int ⟨hpL, x, hxA, hfp⟩)
      obtain ⟨ρ, r₀, _, _, hρ0, _, _, hr₀1, _, _, _, huniq⟩ :=
        r2b_transverse_hit_to_meridian_circle hUΨ_open
          (hFull_sub (hmem_Nf x hxA 0 (by simp; linarith))) hΨ_cd
          (hΨ_bij _ (hFull_sub (hmem_Nf x hxA 0 (by simp; linarith))))
          hUf_open (hLens_Uf hpL) hf_cd hfp (hHit_tr p hpL x hxA hfp)
          isOpen_interior (hHit_intA p hpL x hxA hfp) (half_pos hrU0) zero_lt_one
          ((Metric.closedBall_subset_ball (half_lt_self hrU0)).trans (hrUsub.trans (parabLensInt2D_subset_parabLens2D.trans hLens_Uf)))
          (fun u hu v hv => hFull_sub (hmem_Nf u (interior_subset hu) v (by linarith)))
      refine ⟨ρ, hρ0, fun q ⟨hqB, hqS⟩ => ?_⟩
      by_contra hqp; rcases hqS with ⟨_, x', hx'A, hfq⟩
      obtain ⟨u, huI, v, hv0, hv1, hfquv⟩ := huniq q (Metric.ball_subset_closedBall hqB) hqp
      have hze := hFull_inj (hmem_Nf x' hx'A 0 (by simp; linarith))
        (hmem_Nf u (interior_subset huI) v (by linarith [hr₀1])) (hfq.symm.trans hfquv)
      have hvz : (0 : Euc 2) = v := by
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).2) hze
      rw [← hvz, norm_zero] at hv0; exact lt_irrefl 0 hv0
    let e := hShit_fin.equivFin
    let N := Nat.card S_hit
    let p_hit : Fin N → Euc 2 := fun a => (e.symm a).1
    have hp_mem : ∀ a, p_hit a ∈ S_hit := fun a => (e.symm a).2
    choose x_hit hx_hitA hfp_hit using fun a => (hp_mem a).2
    have hx_int : ∀ a, x_hit a ∈ interior A := fun a => hHit_intA (p_hit a) (hp_mem a).1 (x_hit a) (hx_hitA a) (hfp_hit a)
    obtain ⟨r_max, hrmax0, hrmax_int, hrmax_pw⟩ :=
      s32c_exists_disjoint_radii_in_open (fun a b h => e.symm.injective (Subtype.ext h))
        isOpen_parabLensInt2D (fun a => hShit_int (hp_mem a))
    have hLocal : ∀ a : Fin N, ∃ (ρ r₀ : ℝ) (sgn : Bool) (H : C(unitInterval × BoundaryS1, M)),
        0 < ρ ∧ ρ < r_max a ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
        (∀ z : BoundaryS1, H (0, z) = f (p_hit a + ρ • z.1)) ∧
        (∀ z : BoundaryS1, H (1, z) = Ψ (euc2ProdToEuc4 (x_hit a, r₀ • (if sgn then z else r2bReflS1 z).1))) ∧
        (∀ t z, ∃ u ∈ interior A, ∃ v : Euc 2, 0 < ‖v‖ ∧ ‖v‖ ≤ r₀ ∧ H (t, z) = Ψ (euc2ProdToEuc4 (u, v))) := fun a => by
      obtain ⟨ρ, r₀, sgn, H, hρ0, hρlt, hr₀0, hr₀1, hH0, hH1, hHimg, -⟩ :=
        r2b_transverse_hit_to_meridian_circle hUΨ_open
          (hFull_sub (hmem_Nf (x_hit a) (hx_hitA a) 0 (by simp; linarith))) hΨ_cd
          (hΨ_bij _ (hFull_sub (hmem_Nf (x_hit a) (hx_hitA a) 0 (by simp; linarith))))
          hUf_open (hLens_Uf (hp_mem a).1) hf_cd (hfp_hit a)
          (hHit_tr (p_hit a) (hp_mem a).1 (x_hit a) (hx_hitA a) (hfp_hit a))
          isOpen_interior (hx_int a) (hrmax0 a) zero_lt_one
          ((hrmax_int a).trans (parabLensInt2D_subset_parabLens2D.trans hLens_Uf))
          (fun u hu v hv => hFull_sub (hmem_Nf u (interior_subset hu) v (by linarith)))
      exact ⟨ρ, r₀, sgn, H, hρ0, hρlt, hr₀0, hr₀1, hH0, hH1, hHimg⟩
    choose ρ r₀ sgn H hρ0 hρlt hr₀0 hr₀1 hH0 hH1 hHimg using hLocal
    choose D_mer hDm_b hDm_d hDm_s using fun a => hCap (x_hit a) (hx_int a)
    let K_rem : Set (Euc 2) := parabLens2D \ ⋃ a : Fin N, Metric.ball (p_hit a) (ρ a)
    have hKrem_cpt : IsCompact K_rem := isCompact_parabLens2D.of_isClosed_subset
      (isCompact_parabLens2D.isClosed.inter (isOpen_iUnion fun a => Metric.isOpen_ball).isClosed_compl) sdiff_subset
    let K_tot : Set M := (f '' K_rem) ∪ ⋃ a : Fin N, Set.range (H a)
    have hKtot_cl : IsClosed K_tot := (hKrem_cpt.image_of_continuousOn (hf_cont.mono sdiff_subset)).isClosed.union
      (isClosed_iUnion_of_finite fun a => (isCompact_range (H a).continuous).isClosed)
    have hA0_disj : ∀ u ∈ A, Ψ (euc2ProdToEuc4 (u, 0)) ∉ K_tot := by
      rintro u hu (⟨p, hpK, hfp⟩ | hH)
      · have ha : p_hit (e ⟨p, hpK.1, u, hu, hfp⟩) = p := congrArg Subtype.val (e.symm_apply_apply _)
        exact hpK.2 (Set.mem_iUnion.mpr ⟨e ⟨p, hpK.1, u, hu, hfp⟩, by rw [ha]; exact Metric.mem_ball_self (hρ0 _)⟩)
      · rcases Set.mem_iUnion.mp hH with ⟨a, ⟨t, z⟩, hEq⟩
        obtain ⟨u', hu'I, v, hv0, hv1, hHuv⟩ := hHimg a t z
        have hze := hFull_inj (hmem_Nf u hu 0 (by simp; linarith))
          (hmem_Nf u' (interior_subset hu'I) v (by linarith [hr₀1 a])) (hEq.symm.trans hHuv)
        have hvz : (0 : Euc 2) = v := by
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).2) hze
        rw [← hvz, norm_zero] at hv0; exact lt_irrefl 0 hv0
    let r_cap : ℝ := if h : (Finset.univ : Finset (Fin N)).Nonempty then
      min 1 ((Finset.univ.image r₀).min' (h.image r₀)) else 1
    have hrcap0 : 0 < r_cap := by
      dsimp only [r_cap]; split_ifs with h
      · refine lt_min zero_lt_one ?_; rw [Finset.lt_min'_iff]
        rintro _ hm; rcases Finset.mem_image.mp hm with ⟨a, _, rfl⟩; exact hr₀0 a
      · exact zero_lt_one
    have hrcap_le1 : r_cap ≤ 1 := by dsimp only [r_cap]; split_ifs; exact min_le_left _ _; exact le_rfl
    have hrcap_le_r0 : ∀ a, r_cap ≤ r₀ a := fun a => by
      have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨a, Finset.mem_univ a⟩
      dsimp only [r_cap]; simp only [hne, ↓reduceDIte]
      exact (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem r₀ (Finset.mem_univ a)))
    obtain ⟨r_lo, hrlo0, hrlo_lt, hrlo_disj⟩ := s32c_exists_normal_clearance_radius hUΨ_open
      hΨ_cd.continuousOn hA_cpt hrcap0 (fun u hu v hv => hFull_sub (hmem_Nf u hu v (by linarith [hrcap_le1])))
      hKtot_cl hA0_disj
    have hrlo1 : r_lo < 1 := lt_of_lt_of_le hrlo_lt hrcap_le1
    let B_box : Set Euc4 :=
      euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})
    have hB_sub_Nf : B_box ⊆ N_full := by
      rintro _ ⟨⟨u, v⟩, ⟨hu, _, hv2⟩, rfl⟩; exact ⟨(u, v), ⟨hu, mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩
    obtain ⟨P, hP_out, hP_push, hP_box, hP_clear⟩ :=
      r2b_chart_radial_pushout_box hUΨ_open hΨ_cd hΨ_bij hA_cpt hA_ne hδu0 hrlo0 hrlo1 hε0 hFull_sub hFull_inj
    have hPatch : ∀ a : Fin N, ∃ D_p : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_p (boundaryS1ToD2 z) = P (f (p_hit a + ρ a • z.1))) ∧
        Disjoint (Set.range D_p) (K_avoid ∪ Ψ '' K_Af) ∧
        Set.range D_p ⊆ U_shell := fun a => by
      let PH : C(unitInterval × BoundaryS1, M) := P.comp (H a)
      obtain ⟨D_p, hDp_b, hDp_sub⟩ := r2b_transverse_hit_meridian_cap_glue
        (Ψ := Ψ) (x₀ := x_hit a) (r₀ := 1 + ε) (sgn := sgn a) (f := P ∘ f) PH
        (fun z => by change P (H a (0, z)) = P (f _); rw [hH0 a z])
        (fun z => by
          change P (H a (1, z)) = _
          rw [hH1 a z]
          let w : BoundaryS1 := if sgn a then z else r2bReflS1 z
          have hnv : ‖r₀ a • w.1‖ = r₀ a := by
            rw [norm_smul, Real.norm_of_nonneg (hr₀0 a).le, norm_eq_one_of_boundaryS1 w, mul_one]
          rw [hP_push (x_hit a) (hx_hitA a) _ (by rw [hnv]; exact hrlo_lt.le.trans (hrcap_le_r0 a))
              (by rw [hnv]; linarith [hr₀1 a]), hnv, smul_smul, div_mul_cancel₀ _ (hr₀0 a).ne'])
        (D_mer a) (hDm_b a)
      have hPH_r : ∀ t z, ∃ u ∈ A, ∃ v' : Euc 2, ‖v'‖ = 1 + ε ∧ PH (t, z) = Ψ (euc2ProdToEuc4 (u, v')) := by
        intro t z; obtain ⟨u, huI, v, hv0, hv1, hHuv⟩ := hHimg a t z
        have hge : r_lo ≤ ‖v‖ := by
          by_contra hlt; push Not at hlt
          exact hrlo_disj u (interior_subset huI) v hlt (Or.inr (Set.mem_iUnion.mpr ⟨a, ⟨(t, z), hHuv⟩⟩))
        refine ⟨u, interior_subset huI, ((1 + ε) / ‖v‖) • v,
          by rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hv0.le), div_mul_cancel₀ _ hv0.ne'],
          by change P (H a (t, z)) = _; rw [hHuv, hP_push u (interior_subset huI) v hge (by linarith [hr₀1 a])]⟩
      refine ⟨D_p, hDp_b, ?_, ?_⟩
      · rw [Set.disjoint_left]; rintro y hy hK
        rcases hDp_sub hy with hDm | ⟨⟨t, z⟩, rfl⟩
        · exact Set.disjoint_left.mp (hDm_d a) hDm hK
        · obtain ⟨u, huA, v', hv', hEq⟩ := hPH_r t z
          rcases hK with hKa | ⟨_, ⟨⟨u₂, v₂⟩, ⟨hu₂, hv₂⟩, rfl⟩, hE2⟩
          · exact Set.disjoint_left.mp hNfull_avoid ⟨_, hmem_Nf u huA v' (by linarith), hEq.symm⟩ hKa
          · have hze := hBig_inj
              ⟨(u, v'), Or.inr ⟨Metric.self_subset_cthickening A huA, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
              ⟨(u₂, v₂), Or.inl ⟨hu₂, hv₂⟩, rfl⟩ (hEq.symm.trans hE2.symm)
            have hv_eq : v' = v₂ := by
              simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).2) hze
            linarith [hv_eq ▸ mem_closedBall_zero_iff.mp hv₂]
      · rintro y hy; rcases hDp_sub hy with hDm | ⟨⟨t, z⟩, rfl⟩
        · exact hDm_s a hDm
        · obtain ⟨u, huA, v', hv', hEq⟩ := hPH_r t z
          exact hNfull_shell ⟨_, hmem_Nf u huA v' (by linarith), hEq.symm⟩
    choose D_p hDp_b hDp_d hDp_s using hPatch
    obtain ⟨f', hf'_c, _, hf'_b, hf'_sub⟩ := s32c_parabLens_cut_and_cap_many
      (P.continuous.comp_continuousOn hf_cont) hρ0
      (fun a => (Metric.closedBall_subset_closedBall (hρlt a).le).trans (hrmax_int a))
      (fun a b hab => (hrmax_pw hab).mono (Metric.closedBall_subset_closedBall (hρlt a).le)
        (Metric.closedBall_subset_closedBall (hρlt b).le))
      D_p hDp_b
    refine ⟨f', hf'_c, fun p hpB => by
        rw [hf'_b p hpB]
        exact hP_out (f p) fun hm => Set.disjoint_left.mp hf_bdry_miss ⟨p, hpB, rfl⟩ (Set.image_mono hB_sub_Nf hm),
      ?_, ?_⟩
    · rw [Set.disjoint_left]; rintro y hyf' hK
      rcases hf'_sub hyf' with ⟨p, hpK, rfl⟩ | hD
      · rcases hK with hKa | ⟨_, ⟨⟨u₂, v₂⟩, ⟨hu₂, hv₂⟩, rfl⟩, hE2⟩
        · by_cases hB : f p ∈ Ψ '' B_box
          · rcases hB with ⟨z, hzB, hzeq⟩; obtain ⟨t, _, htzB, hPeq⟩ := hP_box z hzB
            change P (f p) ∈ _ at hKa; rw [← hzeq, hPeq] at hKa
            exact Set.disjoint_left.mp hNfull_avoid ⟨_, hB_sub_Nf htzB, rfl⟩ hKa
          · change P (f p) ∈ _ at hKa; rw [hP_out _ hB] at hKa
            exact Set.disjoint_left.mp hf_avoid ⟨p, hpK.1, rfl⟩ hKa
        · by_cases hu₂A : u₂ ∈ A
          · exact hP_clear (f p) (by
              rintro ⟨_, ⟨⟨u, v⟩, ⟨huA, hvlt⟩, rfl⟩, hEq⟩
              exact hrlo_disj u huA v hvlt (Or.inl ⟨p, hpK, hEq.symm⟩))
              ⟨_, ⟨(u₂, v₂), ⟨hu₂A, hv₂⟩, rfl⟩, hE2⟩
          · by_cases hB : f p ∈ Ψ '' B_box
            · rcases hB with ⟨_, ⟨⟨u, v⟩, ⟨hu_c, hv1, hv2⟩, rfl⟩, hzeq⟩
              obtain ⟨t, ht1, htzB, hPeq⟩ := hP_box _ ⟨(u, v), ⟨hu_c, hv1, hv2⟩, rfl⟩
              rw [euc4ToEuc2Prod_euc2ProdToEuc4] at htzB hPeq
              have hPfp : P (f p) = Ψ (euc2ProdToEuc4 (u, t • v)) := by rw [← hzeq, hPeq]
              have htz_Nf := hB_sub_Nf htzB
              rcases htz_Nf with ⟨⟨u', v'⟩, hmem', heq'⟩
              have hze := hBig_inj ⟨(u', v'), Or.inr hmem', heq'⟩ ⟨(u₂, v₂), Or.inl ⟨hu₂, hv₂⟩, rfl⟩
                (hPfp.symm.trans hE2.symm)
              have hu_eq : u = u₂ := by
                simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).1) hze
              have hv_eq : t • v = v₂ := by
                simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).2) hze
              have hv_le1 : ‖v‖ ≤ 1 := by
                have hnv2 : t * ‖v‖ ≤ 1 := by
                  have := mem_closedBall_zero_iff.mp hv₂
                  rwa [← hv_eq, norm_smul, Real.norm_of_nonneg (by linarith)] at this
                nlinarith [norm_nonneg v]
              exact hNoRim p hpK.1 u₂ hu₂ hu₂A v hv_le1 (by rw [← hu_eq]; exact hzeq.symm)
            · rw [Function.comp_apply, hP_out _ hB] at hE2
              exact hNoRim p hpK.1 u₂ hu₂ hu₂A v₂ (mem_closedBall_zero_iff.mp hv₂) hE2.symm
      · rcases Set.mem_iUnion.mp hD with ⟨a, ha⟩; exact Set.disjoint_left.mp (hDp_d a) ha hK
    · rintro y hyf'; rcases hf'_sub hyf' with ⟨p, hpK, rfl⟩ | hD
      · by_cases hB : f p ∈ Ψ '' B_box
        · rcases hB with ⟨z, hzB, hzeq⟩; obtain ⟨_, _, htzB, hPeq⟩ := hP_box z hzB
          change P (f p) ∈ _; rw [← hzeq, hPeq]; exact hNfull_shell ⟨_, hB_sub_Nf htzB, rfl⟩
        · change P (f p) ∈ _; rw [hP_out _ hB]; exact hf_shell ⟨p, hpK.1, rfl⟩
      · rcases Set.mem_iUnion.mp hD with ⟨a, ha⟩; exact hDp_s a ha
  · refine ⟨f, hf_cd.continuousOn.mono hLens_Uf, fun _ _ => rfl, ?_, hf_shell⟩
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ (hKa | ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, hE⟩)
    · exact Set.disjoint_left.mp hf_avoid ⟨p, hp, rfl⟩ hKa
    · exact hNoRim p hp u hu (fun hA => hA_ne ⟨u, hA⟩) v (mem_closedBall_zero_iff.mp hv) hE.symm

end Pass1Helpers

section Pass1Stage1Clear

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1200000 in
/-- **Pass-1 Single Stage-1 Clear (`r2b_stepC_pass1_clear_one_stage1_nobB`)**:
Clears ALL of `(S1.T l).stage.toThickened.thickening` (retained base + every `.localFill` and
`.parallelTorus` torus) while keeping `f'` 100% disjoint from **`K_acc_nobB ∪ v6StepDKbB Qv`** and
strictly inside the `(1/4) * extra05_r2WhitRadius η_fill (r p₀)` shell! -/
theorem r2b_stepC_pass1_clear_one_stage1_nobB
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamily η_fill Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (p₀ : M)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀))
    (hS1_shell : ∀ y ∈ (S1.T l).stage.toThickened.thickening,
      dist (r p₀) (r y) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀))
    (hSph_shell : ∀ y ∈ Set.range (S'.sphere l).core,
      dist (r p₀) (r y) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀))
    {K_acc_nobB : Set M} (hKacc_cl : IsClosed K_acc_nobB)
    (hObs_sub : v0Stage4Obs_noCapBdy Qv ⊆ K_acc_nobB)
    (hSph_disj : Disjoint (Set.range (S'.sphere l).core) (K_acc_nobB ∪ v6StepDKbB Qv))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (K_acc_nobB ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening))
    (hKacc_base : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖u - (S1.C l).u m‖) → ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ K_acc_nobB →
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)
    (hKacc_tor : ∀ j : Fin (S1.C l).g,
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_acc_nobB)
    {f : Euc 2 → M}
    (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f '' parabLens2D) (K_acc_nobB ∪ v6StepDKbB Qv))
    (hf_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f p)) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f' '' parabLens2D)
        (K_acc_nobB ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f' p)) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) := by
  let R : ℝ := extra05_r2WhitRadius η_fill (r p₀)
  let U_shell : Set M := {y : M | dist (r p₀) (r y) < (1 / 4 : ℝ) * R}
  have hUshell_open : IsOpen U_shell :=
    isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  have hcL : (2 : ℝ) * (1 / 4) + (1 / 4) * (1 / 12) ≤ 1 := by norm_num
  have hKbB_cl : IsClosed (v6StepDKbB Qv) := r2b_isClosed_v6KbB Qv
  let K_acc : Set M := K_acc_nobB ∪ v6StepDKbB Qv
  have hKacc_all_cl : IsClosed K_acc := hKacc_cl.union hKbB_cl
  have hRet_sub_S1 : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]; exact Set.subset_union_left
  have hTor_sub_S1 : ∀ j : Fin (S1.C l).g,
      (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ (S1.T l).stage.toThickened.thickening := fun j => by
    rw [S1.stage1_thickening_eq l]
    exact (Set.subset_iUnion (fun i => (S1.t l).torusMap i '' modelPuncturedTorus4D) j).trans Set.subset_union_right
  have hΦ_disj_Kacc : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K_acc :=
    hΦ_disj.mono_right Set.subset_union_left
  have hΦ_disj_S1 : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (S1.T l).stage.toThickened.thickening := hΦ_disj.mono_right Set.subset_union_right
  have hBdry_col : ∀ p ∈ parabLensBdry2D,
      (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ_c parabLensBdry4D := fun p hp =>
    Metric.self_subset_thickening hρc0 parabLensBdry4D (by
      rcases hp.2 with hlo | hhi
      · exact ⟨rfl, rfl, hp.1, Or.inl hlo⟩
      · exact ⟨rfl, rfl, hp.1, Or.inr hhi⟩)
  -- Helper: open base avoids `K_acc` except own `exactNeckAndSlab Qv l`:
  have hBase_avoid_noOwn : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖u - (S1.C l).u m‖) → ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ K_acc →
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l := fun u hu hret v hmem => by
    rcases hmem with hnob | hbB
    · exact hKacc_base u hu hret v hnob
    · exfalso
      exact (r2b_stage1_base_lt1_avoid_obs_noOwnNeck Qv hLift S1 S2_r1 W l hu hret v).2.2.2
        (r2b_v6KbB_sub_v0AllCapBdy Qv hbB)
  -- ===== STEP A: Clear `S1.B.swarmRetainedBase S1.ρ l` using straightened chart `F_str` =====
  obtain ⟨Φ, ε_max, hεmax0, _, hΦ_snd, hΦ_out, hΦ_iff, hBall_in, hpres_A, hpres_lt1, hpres_ret,
    _, hUF_open, hFstr_cd, hFstr_bij, hKret_sub, hKret_inj, hImg_eq⟩ :=
    r2b_stage1_str_baseChart Qv hLift ownProbe S1 hS1_own l
  let A_ret : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖}
  let F_str : Euc4 → M := (S1.B.base l).F (S1.ρ l) ∘ Φ.toEquiv
  let UF_str : Set Euc4 := Φ.toEquiv ⁻¹' (S1.B.base l).UF (S1.ρ l)
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hAret_cpt : IsCompact A_ret := r2b_stage1_Aret_isCompact Qv hLift S1 l
  have hKret_cpt : IsCompact K_ret :=
    (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hRet_cl : IsClosed (S1.B.swarmRetainedBase S1.ρ l) := by
    rw [← hImg_eq]; exact (hKret_cpt.image_of_continuousOn (hFstr_cd.continuousOn.mono hKret_sub)).isClosed
  have hStepA : ∃ fb : Euc 2 → M,
      ContinuousOn fb parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, fb p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (fb '' parabLens2D) (K_acc ∪ S1.B.swarmRetainedBase S1.ρ l) ∧
      fb '' parabLens2D ⊆ U_shell := by
    -- Outer boundary `‖u‖ = 1` and straightened probe `u = x₀ l` both lie in `v0Stage4Obs_noCapBdy ⊆ K_acc`:
    have hBad_in_Kacc : ∀ u ∈ A_ret, ∀ v : Euc 2, ‖v‖ ≤ 1 →
        (‖u‖ = 1 ∨ u = (ownProbe.x₀ l).1) → F_str (euc2ProdToEuc4 (u, v)) ∈ K_acc := by
      intro u _ v hv hbad; left; apply hObs_sub
      rcases hbad with hu1 | hux
      · have hout : ¬ (u ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) ∧ ‖v‖ < 7 / 4) := fun h =>
          ne_of_lt (hBall_in u h.1).1 hu1
        change (S1.B.base l).F (S1.ρ l) (Φ.toEquiv (euc2ProdToEuc4 (u, v))) ∈ _
        rw [hΦ_out u v hout]
        let p_col : outerCollarAnnulus :=
          ⟨(⟨(1 / 2 : ℝ) • u, by rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num), hu1]; norm_num⟩,
            ⟨v, mem_closedBall_zero_iff.mpr hv⟩),
           by change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • u‖; rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1]; norm_num⟩
        have hhalf : ‖(p_col.1.1 : Euc 2)‖ = 1 / 2 := by
          change ‖(1 / 2 : ℝ) • u‖ = 1 / 2; rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1]; norm_num
        have hm := (S1.B.base l).closed_inward_match (S1.ρ l) (S1.B.a_room l).2 p_col hhalf.le
        have h2u : (2 : ℝ) • (1 / 2 : ℝ) • u = u := by rw [smul_smul]; norm_num
        have hEq_c : (Qv.Q.S.outerCollar l).collarMap p_col = (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v)) := by
          rw [hm]; congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4, p_col]
        left; right; exact Set.mem_iUnion.mpr ⟨l, p_col, hhalf.ge, hEq_c⟩
      · right; refine Set.mem_iUnion.mpr ⟨l, ?_⟩
        exact (hΦ_iff u v (by rw [hux]; exact mem_closedBall_zero_iff.mp (ownProbe.x₀ l).2)
          (by linarith)).mpr hux
    -- Compactness yields single rim margin `η_r > 0`:
    have hf_cpt : IsCompact (f '' parabLens2D) := isCompact_parabLens2D.image_of_continuousOn hf_cont
    let S_u : Set (Euc 2) := euc4FstCLM '' (K_ret ∩ F_str ⁻¹' (f '' parabLens2D))
    have hSu_cpt : IsCompact S_u :=
      (hKret_cpt.of_isClosed_subset
        ((hFstr_cd.continuousOn.mono hKret_sub).preimage_isClosed_of_isClosed hKret_cpt.isClosed hf_cpt.isClosed)
        (fun _ h => h.1)).image euc4FstCLM.continuous
    let g_rim : Euc 2 → ℝ := fun u => min (1 - ‖u‖) ‖u - (ownProbe.x₀ l).1‖
    have hg_cont : Continuous g_rim :=
      (continuous_const.sub continuous_norm).min (continuous_id.sub continuous_const).norm
    have hSu_pos : ∀ u ∈ S_u, 0 < g_rim u := by
      rintro _ ⟨_, ⟨⟨⟨u, v⟩, ⟨huA, hv⟩, rfl⟩, hfv⟩, rfl⟩
      rw [show euc4FstCLM (euc2ProdToEuc4 (u, v)) = u from by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]]
      refine lt_min ?_ ?_
      · have hne : ‖u‖ ≠ 1 := fun h1 =>
          Set.disjoint_left.mp hf_disj hfv (hBad_in_Kacc u huA v (mem_closedBall_zero_iff.mp hv) (Or.inl h1))
        linarith [lt_of_le_of_ne huA.1 hne]
      · exact norm_pos_iff.mpr (sub_ne_zero.mpr fun hx =>
          Set.disjoint_left.mp hf_disj hfv (hBad_in_Kacc u huA v (mem_closedBall_zero_iff.mp hv) (Or.inr hx)))
    obtain ⟨η_r, hηr0, hηr_lt_rim⟩ : ∃ η_r : ℝ, 0 < η_r ∧ ∀ u ∈ S_u, 2 * η_r < g_rim u := by
      by_cases hne : S_u.Nonempty
      · obtain ⟨u₀, hu₀, hmin⟩ := hSu_cpt.exists_isMinOn hne hg_cont.continuousOn
        exact ⟨g_rim u₀ / 3, by linarith [hSu_pos u₀ hu₀], fun u hu => by
          have hm : g_rim u₀ ≤ g_rim u := hmin hu; linarith [hSu_pos u₀ hu₀]⟩
      · exact ⟨1 / 8, by norm_num, fun u hu => (hne ⟨u, hu⟩).elim⟩
    let A_rim : Set (Euc 2) := {u ∈ A_ret | 1 - 2 * η_r ≤ ‖u‖ ∨ ‖u - (ownProbe.x₀ l).1‖ ≤ 2 * η_r}
    have hArim_cpt : IsCompact A_rim := hAret_cpt.of_isClosed_subset
      (hAret_cpt.isClosed.inter ((isClosed_le continuous_const continuous_norm).union
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))) fun _ h => h.1
    let K_rim : Set M := F_str '' (euc2ProdToEuc4 '' (A_rim ×ˢ Metric.closedBall (0 : Euc 2) 1))
    have hKrim_cl : IsClosed K_rim :=
      (((hArim_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
        (hFstr_cd.continuousOn.mono ((Set.image_mono (Set.prod_mono (by exact fun _ h => h.1) subset_rfl)).trans hKret_sub))).isClosed
    have hf_disj_rim : Disjoint (f '' parabLens2D) K_rim := by
      rw [Set.disjoint_left]; rintro y hyf ⟨_, ⟨⟨u, v⟩, ⟨⟨huA, hbad⟩, hv⟩, rfl⟩, hEq⟩
      have huS : u ∈ S_u := ⟨euc2ProdToEuc4 (u, v), ⟨⟨(u, v), ⟨huA, hv⟩, rfl⟩, by show F_str (euc2ProdToEuc4 (u, v)) ∈ f '' parabLens2D; rwa [hEq]⟩, by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]⟩
      have hgt := hηr_lt_rim u huS
      rcases hbad with h1 | h2
      · linarith [min_le_left (1 - ‖u‖) ‖u - (ownProbe.x₀ l).1‖]
      · linarith [min_le_right (1 - ‖u‖) ‖u - (ownProbe.x₀ l).1‖]
    -- Trimmed base `A_trim`:
    let A_trim : Set (Euc 2) := {u ∈ A_ret | ‖u‖ ≤ 1 - η_r ∧ η_r ≤ ‖u - (ownProbe.x₀ l).1‖}
    have hAtrim_cpt : IsCompact A_trim := hAret_cpt.of_isClosed_subset
      (hAret_cpt.isClosed.inter ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))) fun _ h => h.1
    -- Base clearance on `A_trim ×ˢ ClosedD2` and product thickening `(δ_u, ε)`:
    have hFstr_good : ∀ u ∈ A_ret, ‖u‖ < 1 → u ≠ (ownProbe.x₀ l).1 → ∀ v : ClosedD2,
        F_str (euc2ProdToEuc4 (u, v.1)) ∉ K_acc := fun u huA hu1 hune v hmem => by
      have hv1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
      have hΦ_eq : Φ.toEquiv (euc2ProdToEuc4 (u, v.1)) =
          euc2ProdToEuc4 (euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v.1))), v.1) := by
        have hs := hΦ_snd (euc2ProdToEuc4 (u, v.1))
        have hsv : euc4SndCLM (euc2ProdToEuc4 (u, v.1)) = v.1 := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v.1))).2 = v.1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Φ.toEquiv (euc2ProdToEuc4 (u, v.1)))]
        congr 1; exact Prod.ext rfl (hs.trans hsv)
      have hmem' : (S1.B.base l).F (S1.ρ l)
          (euc2ProdToEuc4 (euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v.1))), v.1)) ∈ K_acc := by
        rwa [← hΦ_eq]
      have hown := hBase_avoid_noOwn _ ((hpres_lt1 u v.1 hv1).mp hu1) ((hpres_A u v.1 hv1).mp huA).2 v hmem'
      rw [← hΦ_eq] at hown
      exact hune ((hΦ_iff u v.1 huA.1 (by linarith)).mp hown)
    obtain ⟨r_inj, hr_inj0, hr_inj_sub, hr_inj⟩ :=
      r2b_injOn_open_nhds_of_compact hUF_open hKret_cpt hKret_sub hFstr_cd hFstr_bij hKret_inj
    have hBdry_cl : IsClosed (f '' parabLensBdry2D) :=
      (swarmW04G_isCompact_parabLensBdry2D.image_of_continuousOn (hf_cont.mono r2b_parabLensBdry2D_sub)).isClosed
    let U_good : Set Euc4 := Metric.thickening r_inj K_ret ∩
      F_str ⁻¹' (U_shell ∩ (K_acc ∪ f '' parabLensBdry2D)ᶜ)
    have hUgood_open : IsOpen U_good :=
      (hFstr_cd.continuousOn.mono hr_inj_sub).isOpen_inter_preimage Metric.isOpen_thickening
        (hUshell_open.inter (hKacc_all_cl.union hBdry_cl).isOpen_compl)
    have hAtrim_sub_Ugood : euc2ProdToEuc4 '' (A_trim ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ U_good := by
      rintro _ ⟨⟨u, v⟩, ⟨⟨huA, hu1, hux⟩, hv⟩, rfl⟩
      have hzk : euc2ProdToEuc4 (u, v) ∈ K_ret := ⟨(u, v), ⟨huA, hv⟩, rfl⟩
      have hy_ret : F_str (euc2ProdToEuc4 (u, v)) ∈ S1.B.swarmRetainedBase S1.ρ l := by
        rw [← hImg_eq]; exact ⟨_, hzk, rfl⟩
      refine ⟨Metric.self_subset_thickening hr_inj0 K_ret hzk, hS1_shell _ (hRet_sub_S1 hy_ret),
        fun hbad => hbad.elim
          (hFstr_good u huA (by linarith) (fun h => by rw [h, sub_self, norm_zero] at hux; linarith) ⟨v, hv⟩)
          (fun ⟨p, hpB, hfp⟩ => Set.disjoint_left.mp hΦ_disj_S1
            ⟨_, hBdry_col p hpB, (hf_bdry p hpB).symm.trans hfp⟩ (hRet_sub_S1 hy_ret))⟩
    obtain ⟨δ_u, ε, hδu0, hε0, hProd_sub⟩ :=
      s24c_exists_prod_thick_in_open hAtrim_cpt hUgood_open hAtrim_sub_Ugood
    -- Finite smooth disc cover of `A_trim` + `g` seam circles:
    let U_g : Set (Euc 2) := (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) ⁻¹' UF_str
    have hUg_open : IsOpen U_g := hUF_open.preimage (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
    have hg_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun u : Euc 2 => F_str (euc2ProdToEuc4 (u, 0))) U_g :=
      hFstr_cd.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffOn
        fun _ h => h
    obtain ⟨B_pr, surf, hsurf_sm, hsurf_tr⟩ := r2b_chart_local_transv_cover hUg_open hAtrim_cpt
      (fun u hu => hKret_sub ⟨(u, 0), ⟨hu.1, mem_closedBall_self zero_le_one⟩, rfl⟩) hg_cd
    let seamCurve : Fin (S1.C l).g → Euc 1 → M := fun j s =>
      F_str (euc2ProdToEuc4 ((S1.C l).u j + (S1.δ l).1 j • (r2bUnitCircle (s 0)).1, 0))
    have hseam_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (seamCurve j) := fun j => by
      have hcirc : ContDiff ℝ ∞ (fun s : Euc 1 => (r2bUnitCircle (s 0)).1) :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
          have hs0 : ContDiff ℝ ∞ (fun s : Euc 1 => s 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
          fin_cases i
          · exact ((Real.contDiff_cos.comp hs0).mul contDiff_const).sub ((Real.contDiff_sin.comp hs0).mul contDiff_const)
          · exact ((Real.contDiff_sin.comp hs0).mul contDiff_const).add ((Real.contDiff_cos.comp hs0).mul contDiff_const))
      have hin : ContDiff ℝ ∞ (fun s : Euc 1 => (S1.C l).u j + (S1.δ l).1 j • (r2bUnitCircle (s 0)).1) :=
        contDiff_const.add (hcirc.const_smul ((S1.δ l).1 j))
      refine hg_cd.comp_contMDiff hin.contMDiff fun s => hKret_sub ⟨(_, 0), ⟨⟨?_, fun m => ?_⟩, mem_closedBall_self zero_le_one⟩, rfl⟩
      · have := norm_add_le ((S1.C l).u j) ((S1.δ l).1 j • (r2bUnitCircle (s 0)).1)
        rw [norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le, norm_eq_one_of_boundaryS1, mul_one] at this
        linarith [(S1.C l).size_in (S1.δ l) j]
      · by_cases hmj : m = j
        · subst hmj; rw [add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) m).le, norm_eq_one_of_boundaryS1, mul_one]
        · have hgap := (S1.C l).size_gap (S1.δ l) hmj
          have htri := norm_sub_norm_le ((S1.C l).u m - (S1.C l).u j) ((S1.δ l).1 j • (r2bUnitCircle (s 0)).1)
          have hdiff : ((S1.C l).u m - (S1.C l).u j) - (S1.δ l).1 j • (r2bUnitCircle (s 0)).1 =
              -((S1.C l).u j + (S1.δ l).1 j • (r2bUnitCircle (s 0)).1 - (S1.C l).u m) := by abel
          rw [hdiff, norm_neg, norm_smul,
              Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le, norm_eq_one_of_boundaryS1, mul_one] at htri
          exact le_of_lt (by linarith)
    -- `C⁰`-close band-margin resmooth preserving `K_rim` clearance:
    obtain ⟨δ_C0, hδC0, hδ_rim⟩ := r2b_exists_pos_dist_compact_closed hf_cpt hKrim_cl hf_disj_rim
    obtain ⟨W_sm, τ, hW_sh, _, _, _, _, hW_surf, _, hW_curve, hW_band, hW_out, hW_c0⟩ :=
      v6attack_resmooth_tubed_whitney_band_margin_shell_c0 P.continuous_r
        (c := 1 / 4) (L := 1 / 12) (by norm_num) (by norm_num) hcL (s32c_r2Whit_lipschitz η_fill)
        hKacc_all_cl hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj_Kacc hΦ_shell
        hf_cont hf_bdry hf_disj hf_shell hδC0 hRet_cl
        (fun p _ hth hQ => Set.disjoint_left.mp hΦ_disj_S1 ⟨_, hth, rfl⟩ (hRet_sub_S1 hQ))
        hsurf_sm Set.finite_empty (K_c := fun _ => Metric.closedBall (0 : Euc 1) 8)
        (fun _ => isCompact_closedBall _ _) hseam_sm
    obtain ⟨hUf_open, hLens_Uf, hf_sm_cd⟩ := r2b_wCore_contMDiffOn W_sm
    have hMem_th : ∀ p ∈ parabLens2D,
        (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening W_sm.r_W parabLens4D :=
      fun p hp => hLens_Uf hp
    have hW_disj_rim : Disjoint (W_sm.wCore '' parabLens2D) K_rim := by
      rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hy
      linarith [hW_c0 p hp, hδ_rim (f p) ⟨p, hp, rfl⟩ (W_sm.wCore p) hy, dist_comm (W_sm.wCore p) (f p)]
    have hW_in_tau : ∀ p ∈ parabLens2D, W_sm.wCore p ∈ S1.B.swarmRetainedBase S1.ρ l →
        p ∈ lensInnerMap W_sm.ε '' Metric.closedBall (0 : Euc 2) τ := by
      intro p hp hQ
      by_contra hnot
      by_cases hball : p ∈ lensInnerMap W_sm.ε '' Metric.ball (0 : Euc 2) (1 - W_sm.ε ^ 2 / 8)
      · exact hW_band p hball hnot hQ
      · have hct := W_sm.core_outer_eq_collarTwist p hp hball
        change W_sm.Ψ_W _ ∈ _ at hQ; rw [hct] at hQ
        exact Set.disjoint_left.mp hΦ_disj_S1 ⟨_, hW_out p hp hball, rfl⟩ (hRet_sub_S1 hQ)
    have hBig_inj : Set.InjOn F_str (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1 ∪
        Metric.cthickening δ_u A_trim ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) := by
      refine hr_inj.mono ?_
      rintro z ⟨p, hp | hp, rfl⟩
      · exact Metric.self_subset_thickening hr_inj0 K_ret ⟨p, hp, rfl⟩
      · exact (hProd_sub ⟨p, hp, rfl⟩).1
    obtain ⟨fb, hfb_c, hfb_b, hfb_d, hfb_s⟩ := r2b_single_chart_trimmed_pushdown
      hUF_open hFstr_cd hFstr_bij (by exact fun _ h => h.1) hAtrim_cpt hδu0 hε0
      (fun z hz => hr_inj_sub (hProd_sub hz).1) hBig_inj hUf_open hLens_Uf hf_sm_cd
      (by rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hK; exact Set.disjoint_left.mp W_sm.disj_K ⟨_, hMem_th p hp, rfl⟩ hK)
      (by rintro _ ⟨p, hp, rfl⟩; exact hW_sh _ ⟨_, hMem_th p hp, rfl⟩ : W_sm.wCore '' parabLens2D ⊆ U_shell)
      (by rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hK; exact (hProd_sub hz).2.2 (Or.inl hK))
      (by rintro _ ⟨z, hz, rfl⟩; exact (hProd_sub hz).2.1)
      (by rw [Set.disjoint_left]; rintro _ ⟨p, hpB, rfl⟩ ⟨z, hz, hEq⟩
          exact (hProd_sub hz).2.2 (Or.inr ⟨p, hpB, (hf_bdry p hpB).trans ((r2b_wCore_bdry_eq W_sm hpB).symm.trans hEq.symm)⟩))
      (fun p hp u huA hnot v hv hEq => by
        have hbad : 1 - 2 * η_r ≤ ‖u‖ ∨ ‖u - (ownProbe.x₀ l).1‖ ≤ 2 * η_r := by
          by_contra hno; push Not at hno; exact hnot ⟨huA, by linarith, by linarith⟩
        exact Set.disjoint_left.mp hW_disj_rim ⟨p, hp, rfl⟩
          ⟨_, ⟨(u, v), ⟨⟨huA, hbad⟩, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩, hEq.symm⟩)
      (fun p hp x hxA hEq => by
        have hnotrim : ¬ (1 - 2 * η_r ≤ ‖x‖ ∨ ‖x - (ownProbe.x₀ l).1‖ ≤ 2 * η_r) := fun hbad =>
          Set.disjoint_left.mp hW_disj_rim ⟨p, hp, rfl⟩
            ⟨_, ⟨(x, 0), ⟨⟨hxA.1, hbad⟩, mem_closedBall_self zero_le_one⟩, rfl⟩, hEq.symm⟩
        push Not at hnotrim
        have hptau := hW_in_tau p hp (by rw [hEq, ← hImg_eq]; exact ⟨_, ⟨(x, 0), ⟨hxA.1, mem_closedBall_self zero_le_one⟩, rfl⟩, rfl⟩)
        have hstrict_j : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖x - (S1.C l).u j‖ := fun j => by
          refine lt_of_le_of_ne (hxA.1.2 j) fun heq => ?_
          have hδpos := (S1.C l).size_pos (S1.δ l) j
          let w : BoundaryS1 := ⟨((S1.δ l).1 j)⁻¹ • (x - (S1.C l).u j), by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδpos.le),
              ← heq, inv_mul_cancel₀ hδpos.ne']⟩
          obtain ⟨t, htlo, hthi, hteq⟩ := s32c_exists_angle_boundaryS1 w
          have hs4 : (WithLp.toLp 2 ![t] : Euc 1) ∈ Metric.closedBall (0 : Euc 1) 8 := by
            rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_one]
            simp only [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
            have := Real.pi_lt_four
            change |t| ≤ 8
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hxw : (S1.C l).u j + (S1.δ l).1 j • (r2bUnitCircle t).1 = x := by
            rw [hteq]; dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hδpos.ne', one_smul, add_sub_cancel]
          exact hW_curve j p hptau (WithLp.toLp 2 ![t]) hs4 (by
            change W_sm.wCore p = F_str (euc2ProdToEuc4 ((S1.C l).u j + (S1.δ l).1 j • (r2bUnitCircle t).1, 0))
            rw [hxw]; exact hEq)
        let V : Set (Euc 2) := {u | ‖u‖ < 1 - η_r ∧ η_r < ‖u - (ownProbe.x₀ l).1‖ ∧
          ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖}
        have hOpenInter : IsOpen {u : Euc 2 | ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖} := by
          have hEqI : {u : Euc 2 | ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖} =
              ⋂ j : Fin (S1.C l).g, {u : Euc 2 | (S1.δ l).1 j < ‖u - (S1.C l).u j‖} := by ext u; simp
          exact hEqI ▸ isOpen_iInter_of_finite fun j =>
            isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
        have hVo : IsOpen V := (isOpen_lt continuous_norm continuous_const).inter
          ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter hOpenInter)
        have hVsub : V ⊆ A_trim := fun u hu =>
          ⟨⟨by linarith [hu.1, hηr0], fun j => (hu.2.2 j).le⟩, hu.1.le, hu.2.1.le⟩
        exact interior_maximal hVsub hVo ⟨by linarith [hnotrim.1, hηr0], by linarith [hnotrim.2, hηr0], hstrict_j⟩)
      (fun p hp x hxA hEq => by
        have hptau := hW_in_tau p hp (by rw [hEq, ← hImg_eq]; exact ⟨_, ⟨(x, 0), ⟨hxA.1, mem_closedBall_self zero_le_one⟩, rfl⟩, rfl⟩)
        exact hsurf_tr W_sm.wCore p (fun b u hu => hW_surf b p hptau u hu) x hxA)
      (fun x hxI => by
        have hxA : x ∈ A_trim := interior_subset hxI
        have hx_ret_str : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖x - (S1.C l).u j‖ := fun j => by
          obtain ⟨δ, hδ0, hδsub⟩ := Metric.isOpen_iff.mp isOpen_interior x hxI
          by_contra hle; push Not at hle
          have heq : ‖x - (S1.C l).u j‖ = (S1.δ l).1 j := le_antisymm hle (hxA.1.2 j)
          have hδpos := (S1.C l).size_pos (S1.δ l) j
          let t : ℝ := min (δ / 2) ((S1.δ l).1 j / 2)
          let y : Euc 2 := (S1.C l).u j + (1 - t / (S1.δ l).1 j) • (x - (S1.C l).u j)
          have hy_dist : dist y x < δ := by
            rw [dist_eq_norm, show y - x = -(t / (S1.δ l).1 j) • (x - (S1.C l).u j) by dsimp only [y]; module,
              norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg (le_min (by positivity) (by positivity)) hδpos.le),
              heq, div_mul_cancel₀ _ hδpos.ne']
            linarith [min_le_left (δ / 2) ((S1.δ l).1 j / 2)]
          have hy_ge := (interior_subset (hδsub hy_dist)).1.2 j
          have hy_lt : ‖y - (S1.C l).u j‖ < (S1.δ l).1 j := by
            rw [show y - (S1.C l).u j = (1 - t / (S1.δ l).1 j) • (x - (S1.C l).u j) by dsimp only [y]; abel,
              norm_smul, heq, Real.norm_of_nonneg (by
                have : t / (S1.δ l).1 j ≤ 1 / 2 := (div_le_iff₀ hδpos).mpr (by linarith [min_le_right (δ / 2) ((S1.δ l).1 j / 2)])
                linarith)]
            have htpos : 0 < t := lt_min (by positivity) (by positivity)
            nlinarith [div_pos htpos hδpos]
          linarith
        obtain ⟨ε₀, hε₀0, hDsmall⟩ := r2b_stage1_str_base_cap_uncond Qv hLift ownProbe S1 S2_r1 S' l
          Φ ε_max hεmax0 hΦ_snd hΦ_out hΦ_iff hBall_in hpres_A hpres_lt1 hpres_ret
          hUF_open hFstr_cd hFstr_bij hKret_sub hKret_inj hImg_eq
          hKacc_all_cl hUshell_open hSph_disj hSph_shell
          (fun u hu1 hune hret v => hFstr_good u ⟨hu1.le, fun j => (hret j).le⟩ hu1 hune v)
          (fun u hu1 hret v => hS1_shell _ (hRet_sub_S1 (by
            rw [← hImg_eq]; exact ⟨_, ⟨(u, v.1), ⟨⟨hu1.le, fun j => (hret j).le⟩, v.2⟩, rfl⟩, rfl⟩)))
          (by linarith [hxA.2.1, hηr0]) (fun h => by have := hxA.2.2; rw [h, sub_self, norm_zero] at this; linarith) hx_ret_str
        let ε₁ : ℝ := min ε₀ ε
        have hε₁0 : 0 < ε₁ := lt_min hε₀0 hε0
        have hε₁_le : ε₁ ≤ ε := min_le_right _ _
        obtain ⟨D₁, hD1_b, hD1_d, hD1_s⟩ := hDsmall ε₁ hε₁0 (min_le_left _ _)
        let rad : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * (1 + ε) + (t : ℝ) * (1 + ε₁)
        have hrad_c : Continuous rad :=
          ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)
        have hrad_b : ∀ t : unitInterval, 1 < rad t ∧ rad t ≤ 1 + ε := fun t => by
          dsimp only [rad]; constructor <;> nlinarith [t.2.1, t.2.2]
        have hrad_mem : ∀ (t : unitInterval) (w : BoundaryS1),
            euc2ProdToEuc4 (x, rad t • w.1) ∈
              euc2ProdToEuc4 '' (Metric.cthickening δ_u A_trim ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) :=
          fun t w => ⟨(x, rad t • w.1), ⟨Metric.self_subset_cthickening _ hxA, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [(hrad_b t).1]),
              norm_eq_one_of_boundaryS1 w, mul_one]; linarith [(hrad_b t).2]⟩, rfl⟩
        let H_rad : C(unitInterval × BoundaryS1, M) :=
          ⟨fun p => F_str (euc2ProdToEuc4 (x, rad p.1 • p.2.1)),
            hFstr_cd.continuousOn.comp_continuous
              (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk
                ((hrad_c.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))))
              fun p => hr_inj_sub (hProd_sub (hrad_mem p.1 p.2)).1⟩
        let γ_b : C(BoundaryS1, M) := ⟨fun w => F_str (euc2ProdToEuc4 (x, (1 + ε) • w.1)),
          (H_rad.continuous.comp (continuous_const.prodMk continuous_id)).congr fun w => by
            change F_str (euc2ProdToEuc4 (x, rad 0 • w.1)) = _; simp [rad]⟩
        obtain ⟨D, hDb, hDsub⟩ := swarm_glue_disc_and_boundary_homotopy D₁ γ_b H_rad
          (fun w => by change F_str (euc2ProdToEuc4 (x, rad 0 • w.1)) = _; simp [rad]; rfl)
          (fun w => by change F_str (euc2ProdToEuc4 (x, rad 1 • w.1)) = _; rw [hD1_b]; simp [rad]; rfl)
        refine ⟨D, hDb, ?_, ?_⟩
        · rw [Set.disjoint_left]; rintro y ⟨w0, rfl⟩ hbad
          rcases hDsub w0 with ⟨w1, hw1⟩ | ⟨⟨t, w⟩, htw⟩
          · exact Set.disjoint_left.mp hD1_d ⟨w1, hw1⟩ (hbad.imp id fun hr => hRet_sub_S1 (hImg_eq ▸ hr))
          · rw [← htw] at hbad
            rcases hbad with hK | ⟨_, ⟨⟨u₂, v₂⟩, ⟨hu₂, hv₂⟩, rfl⟩, hE2⟩
            · exact (hProd_sub (hrad_mem t w)).2.2 (Or.inl hK)
            · have hze := hBig_inj
                ⟨(x, rad t • w.1), Or.inr ⟨Metric.self_subset_cthickening _ hxA, by
                  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [(hrad_b t).1]),
                    norm_eq_one_of_boundaryS1 w, mul_one]; linarith [(hrad_b t).2]⟩, rfl⟩
                ⟨(u₂, v₂), Or.inl ⟨hu₂, hv₂⟩, rfl⟩ hE2.symm
              have hveq : rad t • w.1 = v₂ := by
                simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).2) hze
              have := mem_closedBall_zero_iff.mp hv₂
              rw [← hveq, norm_smul, Real.norm_of_nonneg (by linarith [(hrad_b t).1]),
                norm_eq_one_of_boundaryS1 w, mul_one] at this
              linarith [(hrad_b t).1]
        · rintro _ ⟨w0, rfl⟩
          rcases hDsub w0 with ⟨w1, hw1⟩ | ⟨⟨t, w⟩, htw⟩
          · exact hD1_s ⟨w1, hw1⟩
          · rw [← htw]; exact (hProd_sub (hrad_mem t w)).2.1)
    exact ⟨fb, hfb_c, fun p hp => (hfb_b p hp).trans (r2b_wCore_bdry_eq W_sm hp),
      by rwa [hImg_eq] at hfb_d, hfb_s⟩
  obtain ⟨fb, hfb_c, hfb_b, hfb_d, hfb_s⟩ := hStepA
  -- ===== STEP B: Clear all `j : Fin (S1.C l).g` Stage-1 tori by `Nat` induction =====
  have hTor_cl : ∀ j : Fin (S1.C l).g, IsClosed ((S1.t l).torusMap j '' modelPuncturedTorus4D) := fun j =>
    (v0_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t l).htor_cd j).continuousOn.mono ((S1.t l).htor_dom j))).isClosed
  let K_pref (n : ℕ) : Set M :=
    K_acc_nobB ∪ S1.B.swarmRetainedBase S1.ρ l ∪
      ⋃ j : {j : Fin (S1.C l).g // j.1 < n}, (S1.t l).torusMap j.1 '' modelPuncturedTorus4D
  have hKpref_cl : ∀ n, IsClosed (K_pref n) := fun n =>
    (hKacc_cl.union hRet_cl).union (isClosed_iUnion_of_finite fun j => hTor_cl j.1)
  have hInd : ∀ n : ℕ, n ≤ (S1.C l).g →
      ∃ ft : Euc 2 → M,
        ContinuousOn ft parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, ft p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (ft '' parabLens2D) (K_pref n ∪ v6StepDKbB Qv) ∧
        ft '' parabLens2D ⊆ U_shell := by
    intro n; induction n with
    | zero =>
      intro _; refine ⟨fb, hfb_c, hfb_b, ?_, hfb_s⟩
      refine hfb_d.mono_right ?_
      rintro y (((h1 | h2) | h3) | h4)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h2
      · rcases Set.mem_iUnion.mp h3 with ⟨⟨j, hj⟩, _⟩; omega
      · exact Or.inl (Or.inr h4)
    | succ n ih =>
      intro hn_le
      obtain ⟨fn, hfn_c, hfn_b, hfn_d, hfn_s⟩ := ih (Nat.le_of_succ_le hn_le)
      let j : Fin (S1.C l).g := ⟨n, hn_le⟩
      let G := (S1.t l).torusMap j
      let UG := (S1.t l).torusOpenDom j
      have hG_strictQ_disj : ∀ θ φ : BoundaryS1,
          (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 → ∀ v : ClosedD2,
          G (torusThickMap θ.1 φ.1 v.1) ∉ K_pref n := fun θ φ hQ v hmem => by
        have hmod : torusThickMap θ.1 φ.1 v.1 ∈ modelPuncturedTorus4D :=
          ⟨((θ, φ), v), ⟨hQ.le, Set.mem_univ _⟩, rfl⟩
        rcases hmem with (hk | hret) | hprev
        · exact Set.disjoint_left.mp (hKacc_tor j) ⟨_, hmod, rfl⟩ hk
        · exact r2b_torus_strictQ_disj_retainedBase Qv hLift S1 l j hQ v hret
        · rcases Set.mem_iUnion.mp hprev with ⟨⟨j', hj'⟩, hmj'⟩
          have hne : j ≠ j' := fun h => by subst h; simp [j] at hj'
          exact Set.disjoint_left.mp ((S1.t l).htor_pw hne) ⟨_, hmod, rfl⟩ hmj'
      have hPhi_disj_Kn : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (K_pref n ∪ v6StepDKbB Qv) := by
        rw [Set.disjoint_left]; rintro y hy (((h1 | h2) | h3) | h4)
        · exact Set.disjoint_left.mp hΦ_disj_Kacc hy (Or.inl h1)
        · exact Set.disjoint_left.mp hΦ_disj_S1 hy (hRet_sub_S1 h2)
        · rcases Set.mem_iUnion.mp h3 with ⟨j', hj'⟩
          exact Set.disjoint_left.mp hΦ_disj_S1 hy (hTor_sub_S1 j'.1 hj')
        · exact Set.disjoint_left.mp hΦ_disj_Kacc hy (Or.inr h4)
      have hSph_disj_Kn_noBase : Disjoint (Set.range (S'.sphere l).core)
          (K_acc_nobB ∪ v6StepDKbB Qv ∪
            ⋃ j' : {j' : Fin (S1.C l).g // j'.1 < n}, (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D) := by
        refine Disjoint.union_right hSph_disj (Set.disjoint_iUnion_right.mpr fun j' => S'.hDisj_tor l l j'.1)
      have hK_ext_cl : IsClosed (K_acc_nobB ∪ v6StepDKbB Qv ∪
          ⋃ j' : {j' : Fin (S1.C l).g // j'.1 < n}, (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D) :=
        hKacc_all_cl.union (isClosed_iUnion_of_finite fun j' => hTor_cl j'.1)
      have hK_ext_base : ∀ u : Euc 2, ‖u‖ < 1 →
          (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) → ∀ v : ClosedD2,
          (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈
            (K_acc_nobB ∪ v6StepDKbB Qv ∪
              ⋃ j' : {j' : Fin (S1.C l).g // j'.1 < n}, (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D) →
          (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈
            SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l := fun u hu hret v hmem => by
        rcases hmem with hka | hprev
        · exact hBase_avoid_noOwn u hu (fun m => (hret m).le) v hka
        · rcases Set.mem_iUnion.mp hprev with ⟨j', hj'⟩
          exact (s32c_baseOpen_disj_torus Qv hLift S1 l hu hret v j'.1 hj').elim
      -- Helper: extract seam clearance `η_Q > 0` for any continuous `g` avoiding `K_pref n`:
      have hSeamMargin : ∀ (g : Euc 2 → M), ContinuousOn g parabLens2D →
          Disjoint (g '' parabLens2D) (S1.B.swarmRetainedBase S1.ρ l) →
          ∃ η_Q : ℝ, 0 < η_Q ∧ Disjoint (g '' parabLens2D)
            (G '' ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
              ({q ∈ torusPunctured2D | ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + 2 * η_Q} ×ˢ
                Metric.closedBall (0 : Euc 2) 1))) := fun g hg_c hg_d => by
        have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
        let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
        have hmkT_c : Continuous mkT := s32c_torusThickMap_continuous.comp
          ((((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
        let dom : Set ((BoundaryS1 × BoundaryS1) × Euc 2) :=
          torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) 1
        have hdom_cpt : IsCompact dom := v0_isCompact_torusPunctured2D.prod (isCompact_closedBall _ 1)
        have hdom_sub : mkT '' dom ⊆ UG := by
          rintro _ ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
          exact (S1.t l).htor_dom j ⟨(q, ⟨v, hv⟩), ⟨hq, Set.mem_univ _⟩, rfl⟩
        have hGmk_c : ContinuousOn (G ∘ mkT) dom :=
          (((S1.t l).htor_cd j).continuousOn.mono hdom_sub).comp hmkT_c.continuousOn (Set.mapsTo_image _ _)
        have hgc_cl : IsClosed (g '' parabLens2D) := (isCompact_parabLens2D.image_of_continuousOn hg_c).isClosed
        let S_q : Set (BoundaryS1 × BoundaryS1) := Prod.fst '' (dom ∩ (G ∘ mkT) ⁻¹' (g '' parabLens2D))
        have hSq_cpt : IsCompact S_q :=
          (hdom_cpt.of_isClosed_subset
            (hGmk_c.preimage_isClosed_of_isClosed hdom_cpt.isClosed hgc_cl) (fun _ h => h.1)).image continuous_fst
        let qFun : BoundaryS1 × BoundaryS1 → ℝ :=
          fun q => ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 - 1 / 16
        have hqf_c : Continuous qFun :=
          ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
            (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)).sub continuous_const
        have hSq_pos : ∀ q ∈ S_q, 0 < qFun q := by
          rintro _ ⟨⟨q, v⟩, ⟨⟨hq, hv⟩, hgv⟩, rfl⟩
          refine sub_pos.mpr (lt_of_le_of_ne hq fun heq => ?_)
          exact Set.disjoint_left.mp hg_d hgv
            (r2b_torus_seam_in_retainedBase Qv hLift S1 l j heq.symm ⟨v, hv⟩)
        obtain ⟨η_Q, hηQ0, hηQ⟩ : ∃ η_Q : ℝ, 0 < η_Q ∧ ∀ q ∈ S_q, 2 * η_Q < qFun q := by
          by_cases hne : S_q.Nonempty
          · obtain ⟨q₀, hq₀, hmin⟩ := hSq_cpt.exists_isMinOn hne hqf_c.continuousOn
            exact ⟨qFun q₀ / 3, by linarith [hSq_pos q₀ hq₀], fun q hq => by
              have hm : qFun q₀ ≤ qFun q := hmin hq; linarith [hSq_pos q₀ hq₀]⟩
          · exact ⟨1 / 32, by norm_num, fun q hq => (hne ⟨q, hq⟩).elim⟩
        refine ⟨η_Q, hηQ0, ?_⟩
        rw [Set.disjoint_left]
        rintro y hyg ⟨_, ⟨⟨q, v⟩, ⟨⟨hq, hqle⟩, hv⟩, rfl⟩, hEq⟩
        have hgt := hηQ q ⟨(q, v), ⟨⟨hq, hv⟩, by show G (mkT (q, v)) ∈ g '' parabLens2D; rwa [hEq]⟩, rfl⟩
        dsimp only [qFun] at hgt; linarith
      -- Helper: lift small-radius torus cap at `(θ, φ)` to target `ε > 0`:
      have hLiftTor : ∀ (θ φ : BoundaryS1) (ε : ℝ), 0 < ε → ε < 1 / 2 →
          (θ, φ) ∈ torusPunctured2D →
          (∀ s : ℝ, 1 ≤ s → s ≤ 1 + ε → ∀ w : BoundaryS1,
            torusThickMap θ.1 φ.1 (s • w.1) ∈ UG) →
          Set.InjOn G ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
            (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) →
          (∀ s : ℝ, 1 < s → s ≤ 1 + ε → ∀ w : BoundaryS1,
            G (torusThickMap θ.1 φ.1 (s • w.1)) ∉ K_pref n ∪ v6StepDKbB Qv ∧
            G (torusThickMap θ.1 φ.1 (s • w.1)) ∈ U_shell) →
          (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε₀ →
            ∃ D : C(ClosedD2, M),
              (∀ w : BoundaryS1, D (boundaryS1ToD2 w) = G (torusThickMap θ.1 φ.1 ((1 + ε') • w.1))) ∧
              Disjoint (Set.range D) (K_pref n ∪ v6StepDKbB Qv ∪ G '' modelPuncturedTorus4D) ∧
              Set.range D ⊆ U_shell) →
          ∃ D : C(ClosedD2, M),
            (∀ w : BoundaryS1, D (boundaryS1ToD2 w) = G (torusThickMap θ.1 φ.1 ((1 + ε) • w.1))) ∧
            Disjoint (Set.range D) (K_pref n ∪ v6StepDKbB Qv ∪ G '' modelPuncturedTorus4D) ∧
            Set.range D ⊆ U_shell := fun θ φ ε hε0 hε1 hq hdom hinj hcol ⟨ε₀, hε₀0, hD⟩ => by
        let ε₁ := min ε₀ ε
        have hε₁0 : 0 < ε₁ := lt_min hε₀0 hε0
        have hε₁_le : ε₁ ≤ ε := min_le_right _ _
        obtain ⟨D₁, hD1_b, hD1_d, hD1_s⟩ := hD ε₁ hε₁0 (min_le_left _ _)
        let rad : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * (1 + ε) + (t : ℝ) * (1 + ε₁)
        have hrad_c : Continuous rad :=
          ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)
        have hrad_b : ∀ t : unitInterval, 1 < rad t ∧ rad t ≤ 1 + ε := fun t => by
          dsimp only [rad]; constructor <;> nlinarith [t.2.1, t.2.2]
        let H_rad : C(unitInterval × BoundaryS1, M) :=
          ⟨fun p => G (torusThickMap θ.1 φ.1 (rad p.1 • p.2.1)),
            ((S1.t l).htor_cd j).continuousOn.comp_continuous
              (s32c_torusThickMap_continuous.comp
                ((continuous_const (y := (θ.1, φ.1))).prodMk
                  ((hrad_c.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))))
              fun p => hdom (rad p.1) (hrad_b p.1).1.le (hrad_b p.1).2 p.2⟩
        let γ_b : C(BoundaryS1, M) := ⟨fun w => G (torusThickMap θ.1 φ.1 ((1 + ε) • w.1)),
          (H_rad.continuous.comp (continuous_const.prodMk continuous_id)).congr fun w => by
            change G (torusThickMap θ.1 φ.1 (rad 0 • w.1)) = _; simp [rad]⟩
        obtain ⟨D, hDb, hDsub⟩ := swarm_glue_disc_and_boundary_homotopy D₁ γ_b H_rad
          (fun w => by change G (torusThickMap θ.1 φ.1 (rad 0 • w.1)) = _; simp [rad]; rfl)
          (fun w => by change G (torusThickMap θ.1 φ.1 (rad 1 • w.1)) = _; rw [hD1_b]; simp [rad])
        refine ⟨D, hDb, ?_, ?_⟩
        · rw [Set.disjoint_left]; rintro y ⟨w0, rfl⟩ hbad
          rcases hDsub w0 with ⟨w1, hw1⟩ | ⟨⟨t, w⟩, htw⟩
          · exact Set.disjoint_left.mp hD1_d ⟨w1, hw1⟩ hbad
          · rw [← htw] at hbad
            rcases hbad with hkp | ⟨_, ⟨⟨⟨θ₂, φ₂⟩, v₂⟩, ⟨hq₂, _⟩, rfl⟩, hE2⟩
            · exact (hcol (rad t) (hrad_b t).1 (hrad_b t).2 w).1 hkp
            · have hns : ‖rad t • w.1‖ = rad t := by
                rw [norm_smul, Real.norm_of_nonneg (by linarith [(hrad_b t).1]), norm_eq_one_of_boundaryS1 w, mul_one]
              have hv2 : ‖v₂.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v₂.2
              have hze := hinj
                ⟨((θ, φ), rad t • w.1), ⟨hq, mem_closedBall_zero_iff.mpr (by rw [hns]; linarith [(hrad_b t).2])⟩, rfl⟩
                ⟨((θ₂, φ₂), v₂.1), ⟨hq₂, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩ hE2.symm
              have hU1 := (r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (v := rad t • w.1)
                (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le _ 0).trans (show ‖rad t • w.1‖ ≤ 1 + 2 * ε by rw [hns]; linarith [(hrad_b t).2])); linarith)
                (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le _ 1).trans (show ‖rad t • w.1‖ ≤ 1 + 2 * ε by rw [hns]; linarith [(hrad_b t).2])); linarith)).2.1
              have hU2 := (r2bTorusUnpack_torusThickMap (θ := θ₂) (φ := φ₂) (v := v₂.1)
                (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le _ 0).trans hv2); linarith)
                (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le _ 1).trans hv2); linarith)).2.1
              have hveq : rad t • w.1 = v₂.1 := by
                have := congrArg r2bTorusUnpackV hze; rwa [hU1, hU2] at this
              linarith [(hrad_b t).1, hns ▸ hveq ▸ hv2]
        · rintro _ ⟨w0, rfl⟩
          rcases hDsub w0 with ⟨w1, hw1⟩ | ⟨⟨t, w⟩, htw⟩
          · exact hD1_s ⟨w1, hw1⟩
          · rw [← htw]; exact (hcol (rad t) (hrad_b t).1 (hrad_b t).2 w).2
      have hStepTor : ∃ f' : Euc 2 → M,
          ContinuousOn f' parabLens2D ∧
          (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
          Disjoint (f' '' parabLens2D) (K_pref n ∪ v6StepDKbB Qv ∪ G '' modelPuncturedTorus4D) ∧
          f' '' parabLens2D ⊆ U_shell := by
        have hKpref_in_ext_S1 : K_pref n ∪ v6StepDKbB Qv ∪ G '' modelPuncturedTorus4D ⊆
            (K_acc_nobB ∪ v6StepDKbB Qv ∪
              ⋃ j' : {j' : Fin (S1.C l).g // j'.1 < n}, (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D) ∪
            (S1.T l).stage.toThickened.thickening := by
          rintro y ((((h1 | h2) | h3) | h4) | h5)
          · exact Or.inl (Or.inl (Or.inl h1))
          · exact Or.inr (hRet_sub_S1 h2)
          · exact Or.inl (Or.inr h3)
          · exact Or.inl (Or.inl (Or.inr h4))
          · exact Or.inr (hTor_sub_S1 j h5)
        have hBdry_miss_G : Disjoint (fn '' parabLensBdry2D) (G '' modelPuncturedTorus4D) := by
          rw [Set.disjoint_left]; rintro _ ⟨p, hpB, rfl⟩ hm
          exact Set.disjoint_left.mp hΦ_disj_S1 ⟨_, hBdry_col p hpB, (hfn_b p hpB).symm⟩ (hTor_sub_S1 j hm)
        have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
        let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
        have hmkT_c : Continuous mkT := s32c_torusThickMap_continuous.comp
          ((((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
        have hTrimEps : ∀ (η_Q : ℝ) (hηQ0 : 0 < η_Q) (K_bad : Set M) (hKb_cl : IsClosed K_bad),
            (∀ θ φ : BoundaryS1, 1 / 16 + η_Q / 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
              ∀ v : ClosedD2, G (torusThickMap θ.1 φ.1 v.1) ∉ K_bad) →
            ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧
              mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ UG ∧
              Set.InjOn G (mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ∧
              Disjoint (G '' (mkT '' ({q : BoundaryS1 × BoundaryS1 |
                  1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
                  Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))) K_bad ∧
              G '' (mkT '' ({q : BoundaryS1 × BoundaryS1 |
                  1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
                  Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆ U_shell := by
          intro η_Q hηQ0 K_bad hKb_cl hKb_disj
          obtain ⟨ε₁, hε₁0, hε₁_le, hcol1⟩ :=
            v0_torus_collar_clear_open Qv hLift S1 l j hUshell_open (fun y hy => hS1_shell y (hTor_sub_S1 j hy))
          let Q_tr : Set (BoundaryS1 × BoundaryS1) :=
            {q | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2}
          have hQtr_cpt : IsCompact Q_tr := (isClosed_le continuous_const
            ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
              (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))).isCompact
          let K_tr : Set Euc4 := mkT '' (Q_tr ×ˢ Metric.closedBall (0 : Euc 2) 1)
          have hKtr_cpt : IsCompact K_tr := (hQtr_cpt.prod (isCompact_closedBall _ 1)).image hmkT_c
          let U_kb : Set Euc4 := UG ∩ G ⁻¹' K_badᶜ
          have hUkb_open : IsOpen U_kb := ((S1.t l).htor_cd j).continuousOn.isOpen_inter_preimage
            ((S1.t l).htor_open j) hKb_cl.isOpen_compl
          obtain ⟨r_kb, hrkb0, hrkb_sub⟩ := hKtr_cpt.exists_thickening_subset_open hUkb_open (by
            rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩
            exact ⟨(S1.t l).htor_dom j ⟨((θ, φ), ⟨v, hv⟩), ⟨by show (1 / 16 : ℝ) ≤ _; linarith [show 1 / 16 + η_Q / 2 ≤ _ from hq], Set.mem_univ _⟩, rfl⟩,
              hKb_disj θ φ hq ⟨v, hv⟩⟩)
          let ε := min ε₁ (r_kb / 4)
          have hε0 : 0 < ε := lt_min hε₁0 (by positivity)
          obtain ⟨hd, hi, hs⟩ := hcol1 ε hε0 (min_le_left _ _)
          refine ⟨ε, hε0, (min_le_left _ _).trans hε₁_le, hd, hi, ?_, ?_⟩
          · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩, rfl⟩ hkb
            have hv2 : ‖v‖ ≤ 1 + 2 * ε := mem_closedBall_zero_iff.mp hv
            let v₀ : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
            have hv₀_le : ‖v₀‖ ≤ 1 := by
              dsimp only [v₀]; split_ifs with h1
              · exact h1
              · push Not at h1; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
            have hdv : ‖v - v₀‖ ≤ 2 * ε := by
              dsimp only [v₀]; split_ifs with h1
              · rw [sub_self, norm_zero]; positivity
              · push Not at h1
                rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
                  Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1.le)),
                  sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]; linarith
            have hdz : dist (torusThickMap θ.1 φ.1 v) (torusThickMap θ.1 φ.1 v₀) < r_kb := by
              have hsq := s24c_euc2Prod_dist_le
                ((1 + (1 / 4 : ℝ) * v 0) • θ.1 - (1 + (1 / 4 : ℝ) * v₀ 0) • θ.1)
                ((1 + (1 / 4 : ℝ) * v 1) • φ.1 - (1 + (1 / 4 : ℝ) * v₀ 1) • φ.1) 0 0
              have hz0 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = (0 : Euc4) := by
                ext i; fin_cases i <;> rfl
              rw [hz0, dist_zero_right, dist_zero_right, dist_zero_right] at hsq
              have h0 : ‖(1 + (1 / 4 : ℝ) * v 0) • θ.1 - (1 + (1 / 4 : ℝ) * v₀ 0) • θ.1‖ ≤ (1 / 4 : ℝ) * ‖v - v₀‖ := by
                rw [← sub_smul, norm_smul, norm_eq_one_of_boundaryS1 θ, mul_one,
                  show 1 + (1 / 4 : ℝ) * v 0 - (1 + (1 / 4 : ℝ) * v₀ 0) = (1 / 4 : ℝ) * (v - v₀) 0 by simp; ring,
                  Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
                exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - v₀) 0) (by norm_num)
              have h1 : ‖(1 + (1 / 4 : ℝ) * v 1) • φ.1 - (1 + (1 / 4 : ℝ) * v₀ 1) • φ.1‖ ≤ (1 / 4 : ℝ) * ‖v - v₀‖ := by
                rw [← sub_smul, norm_smul, norm_eq_one_of_boundaryS1 φ, mul_one,
                  show 1 + (1 / 4 : ℝ) * v 1 - (1 + (1 / 4 : ℝ) * v₀ 1) = (1 / 4 : ℝ) * (v - v₀) 1 by simp; ring,
                  Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
                exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - v₀) 1) (by norm_num)
              have hsub_eq : torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 v₀ =
                  euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * v 0) • θ.1 - (1 + (1 / 4 : ℝ) * v₀ 0) • θ.1,
                    (1 + (1 / 4 : ℝ) * v 1) • φ.1 - (1 + (1 / 4 : ℝ) * v₀ 1) • φ.1) := by
                ext i; fin_cases i <;> simp [torusThickMap, euc2ProdToEuc4]
              rw [dist_eq_norm, hsub_eq]
              linarith [min_le_right ε₁ (r_kb / 4)]
            exact (hrkb_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨((θ, φ), v₀), ⟨hq, mem_closedBall_zero_iff.mpr hv₀_le⟩, rfl⟩, hdz⟩)).2 hkb
          · refine Set.Subset.trans (Set.image_mono (Set.image_mono (Set.prod_mono ?_ subset_rfl))) hs
            intro q hq; show (1 / 16 : ℝ) ≤ _; linarith [show 1 / 16 + η_Q / 2 ≤ _ from hq]
        -- Case split on `S1.kind l j`:
        cases hkind_eq : S1.kind l j with
        | localFill V fill htor_eq hlr hlot hloc hfor hsm =>
          obtain ⟨ε_lf, hεlf0, _, hlf_col⟩ :=
            v0_stage1_localFill_collar_clear_capBdy Qv hLift S1 hKind l j V fill htor_eq hlr hlot hloc hfor hsm hkind_eq
          obtain ⟨η_Q, hηQ0, hfn_seam⟩ := hSeamMargin fn hfn_c
            (hfn_d.mono_right (fun y hy => Or.inl (Or.inl (Or.inr hy))))
          have hBdry_cl : IsClosed (fn '' parabLensBdry2D) :=
            (swarmW04G_isCompact_parabLensBdry2D.image_of_continuousOn (hfn_c.mono r2b_parabLensBdry2D_sub)).isClosed
          obtain ⟨ε, hε0, hεle, hd, hi, hNt_avoid, hNt_sh⟩ := hTrimEps η_Q hηQ0
            (K_pref n ∪ v6StepDKbB Qv ∪ fn '' parabLensBdry2D) (((hKpref_cl n).union hKbB_cl).union hBdry_cl)
            (fun θ φ hQ v hbad => by
              have hmod : torusThickMap θ.1 φ.1 v.1 ∈ modelPuncturedTorus4D :=
                ⟨((θ, φ), v), ⟨by show (1 / 16 : ℝ) ≤ _; linarith, Set.mem_univ _⟩, rfl⟩
              rcases hbad with (hkp | hbB) | hbd
              · exact hG_strictQ_disj θ φ (by linarith) v hkp
              · exact Set.disjoint_left.mp (hlf_col ε_lf hεlf0 le_rfl).2.2
                  ⟨_, ⟨((θ, φ), v.1), ⟨by show (1 / 16 : ℝ) ≤ _; linarith,
                    mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp v.2])⟩, rfl⟩, rfl⟩
                  (r2b_v6KbB_sub_v0AllCapBdy Qv hbB)
              · exact Set.disjoint_left.mp hBdry_miss_G hbd ⟨_, hmod, rfl⟩)
          let K_seam : Set M := G '' (mkT '' ({q ∈ torusPunctured2D |
              ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + 2 * η_Q} ×ˢ
              Metric.closedBall (0 : Euc 2) 1))
          have hKseam_cl : IsClosed K_seam :=
            (((v0_isCompact_torusPunctured2D.of_isClosed_subset
              (v0_isCompact_torusPunctured2D.isClosed.inter (isClosed_le
                ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
                  (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
                continuous_const)) fun _ h => h.1).prod (isCompact_closedBall _ 1) |>.image hmkT_c).image_of_continuousOn
              (((S1.t l).htor_cd j).continuousOn.mono (by
                rintro _ ⟨⟨q, v⟩, ⟨⟨hq, _⟩, hv⟩, rfl⟩; exact hd ⟨(q, v), ⟨hq, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv])⟩, rfl⟩))).isClosed
          obtain ⟨δ_C0, hδC0, hδ_seam⟩ := r2b_exists_pos_dist_compact_closed
            (isCompact_parabLens2D.image_of_continuousOn hfn_c) hKseam_cl hfn_seam
          obtain ⟨B_pr, surf, hsurf_sm, hsurf_tr⟩ := r2b_torus_local_transv_cover
            ((S1.t l).htor_open j) ((S1.t l).htor_cd j) v0_isCompact_torusPunctured2D
            (fun q hq => hd ⟨(q, 0), ⟨hq, mem_closedBall_zero_iff.mpr (by simp; linarith)⟩, rfl⟩)
          obtain ⟨W_sm, τ, hW_sh, _, _, _, _, hW_surf, _, _, hW_band, hW_out, hW_c0⟩ :=
            v6attack_resmooth_tubed_whitney_band_margin_shell_c0 P.continuous_r
              (c := 1 / 4) (L := 1 / 12) (by norm_num) (by norm_num) hcL (s32c_r2Whit_lipschitz η_fill)
              ((hKpref_cl n).union hKbB_cl) hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hPhi_disj_Kn hΦ_shell
              hfn_c hfn_b hfn_d (fun p hp => hfn_s ⟨p, hp, rfl⟩) hδC0 (hTor_cl j)
              (fun p _ hth hQ => Set.disjoint_left.mp hΦ_disj_S1 ⟨_, hth, rfl⟩ (hTor_sub_S1 j hQ))
              hsurf_sm Set.finite_empty (C_pr := 0) (K_c := Fin.elim0) (curve := Fin.elim0)
              (fun i => i.elim0) (fun i => i.elim0)
          obtain ⟨hUf_open, hLens_Uf, hf_sm_cd⟩ := r2b_wCore_contMDiffOn W_sm
          have hW_disj_seam : Disjoint (W_sm.wCore '' parabLens2D) K_seam := by
            rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hy
            linarith [hW_c0 p hp, hδ_seam (fn p) ⟨p, hp, rfl⟩ (W_sm.wCore p) hy, dist_comm (W_sm.wCore p) (fn p)]
          obtain ⟨f', hf'_c, hf'_b, hf'_d, hf'_s, -⟩ := s32c_trimmed_torus_transverse_pushdown_cap
            ((S1.t l).htor_open j) ((S1.t l).htor_cd j) ((S1.t l).htor_bij j)
            hηQ0 hε0 (by linarith) hd hi hUf_open hLens_Uf hf_sm_cd
            (by rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hK; exact Set.disjoint_left.mp W_sm.disj_K ⟨_, hLens_Uf hp, rfl⟩ hK)
            (by rintro _ ⟨p, hp, rfl⟩; exact hW_sh _ ⟨_, hLens_Uf hp, rfl⟩ : W_sm.wCore '' parabLens2D ⊆ U_shell)
            (hNt_avoid.mono_right Set.subset_union_left) hNt_sh
            (by rw [Set.disjoint_left]; rintro _ ⟨p, hpB, rfl⟩ hy
                exact Set.disjoint_left.mp hNt_avoid hy (Or.inr ⟨p, hpB, (hfn_b p hpB).trans (r2b_wCore_bdry_eq W_sm hpB).symm⟩))
            (fun p hp θ φ v hq hQlt hEq => Set.disjoint_left.mp hW_disj_seam ⟨p, hp, rfl⟩
              ⟨_, ⟨((θ, φ), v.1), ⟨⟨hq, by linarith⟩, v.2⟩, rfl⟩, hEq.symm⟩)
            (fun p hp θ φ hq hEq => by
              by_contra hle; push Not at hle
              exact Set.disjoint_left.mp hW_disj_seam ⟨p, hp, rfl⟩
                ⟨_, ⟨((θ, φ), 0), ⟨⟨hq, by linarith⟩, mem_closedBall_self zero_le_one⟩, rfl⟩, hEq.symm⟩)
            (fun p hp θ φ hq hEq => by
              have hptau : p ∈ lensInnerMap W_sm.ε '' Metric.closedBall (0 : Euc 2) τ := by
                by_contra hnot
                have hQ : W_sm.wCore p ∈ G '' modelPuncturedTorus4D :=
                  ⟨_, ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, Set.mem_univ _⟩, rfl⟩, hEq.symm⟩
                by_cases hball : p ∈ lensInnerMap W_sm.ε '' Metric.ball (0 : Euc 2) (1 - W_sm.ε ^ 2 / 8)
                · exact hW_band p hball hnot hQ
                · have hct := W_sm.core_outer_eq_collarTwist p hp hball
                  change W_sm.Ψ_W _ ∈ _ at hQ; rw [hct] at hQ
                  exact Set.disjoint_left.mp hΦ_disj_S1 ⟨_, hW_out p hp hball, rfl⟩ (hTor_sub_S1 j hQ)
              exact hsurf_tr W_sm.wCore p (fun b u hu => hW_surf b p hptau u hu) θ φ hq)
            (fun θ φ hQ => by
              have hqm : (θ, φ) ∈ torusPunctured2D := by show (1 / 16 : ℝ) ≤ _; linarith
              obtain ⟨_, _, _, γ, _, _, _, _, _, _, _, _, _, hγ0, hγ1, hγ_mem⟩ :=
                s32c_puncturedTorus_path_to_seam θ φ hqm
              obtain ⟨ε₀, hε₀0, hD⟩ := r2b_stage1_str_torus_cap_path_uncond Qv hLift ownProbe S1 hS1_own S2_r1 S' l j
                γ hγ_mem hγ1 hK_ext_cl hUshell_open hSph_disj_Kn_noBase hSph_shell hK_ext_base hS1_shell
                (fun s v hmem => by
                  have hmod : torusThickMap (γ s).1.1 (γ s).2.1 v.1 ∈ modelPuncturedTorus4D :=
                    ⟨(γ s, v), ⟨hγ_mem s, Set.mem_univ _⟩, rfl⟩
                  rcases hmem with (hk | hbB) | hprev
                  · exact Set.disjoint_left.mp (hKacc_tor j) ⟨_, hmod, rfl⟩ hk
                  · exact Set.disjoint_left.mp (hlf_col ε_lf hεlf0 le_rfl).2.2
                      ⟨_, ⟨(γ s, v.1), ⟨hγ_mem s, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp v.2])⟩, rfl⟩, rfl⟩
                      (r2b_v6KbB_sub_v0AllCapBdy Qv hbB)
                  · rcases Set.mem_iUnion.mp hprev with ⟨⟨j', hj'⟩, hmj'⟩
                    exact Set.disjoint_left.mp ((S1.t l).htor_pw (fun h => by subst h; simp [j] at hj')) ⟨_, hmod, rfl⟩ hmj')
              refine hLiftTor θ φ ε hε0 (by linarith) hqm
                (fun s hs1 hsle w => hd ⟨((θ, φ), s • w.1), ⟨hqm, by
                  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith),
                    norm_eq_one_of_boundaryS1 w, mul_one]; linarith⟩, rfl⟩) hi
                (fun s hs1 hsle w => by
                  have hmem : G (torusThickMap θ.1 φ.1 (s • w.1)) ∈ G '' (mkT '' ({q : BoundaryS1 × BoundaryS1 |
                      1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
                      Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) :=
                    ⟨_, ⟨((θ, φ), s • w.1), ⟨show 1 / 16 + η_Q / 2 ≤ _ by linarith, by
                      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith),
                        norm_eq_one_of_boundaryS1 w, mul_one]; linarith⟩, rfl⟩, rfl⟩
                  exact ⟨fun hbad => Set.disjoint_left.mp hNt_avoid hmem (Or.inl hbad), hNt_sh hmem⟩)
                ⟨ε₀, hε₀0, fun ε' hε'0 hε'le => by
                  obtain ⟨D, hDb, hDd, hDs⟩ := hD ε' hε'0 hε'le
                  exact ⟨D, fun w => by rw [hDb w, hγ0], hDd.mono_right hKpref_in_ext_S1, hDs⟩⟩)
          exact ⟨f', hf'_c, fun p hp => (hf'_b p hp).trans (r2b_wCore_bdry_eq W_sm hp), hf'_d, hf'_s⟩
        | parallelTorus m sgn α_par ρ hα hρ0 hρ hA hB =>
          -- Step B1: `b_B`-free wall push via `R2B_05B3B.r2b_parTorus_clear_wall_bB_free`!
          obtain ⟨α₁, α_s, ε_w, hα₁0, hα₁lt, hαs_lt, hεw0, hεw_le, hWallFree,
              fw, hfw_c, hfw_b, hfw_d, hfw_s, hfw_noWall, -⟩ :=
            r2b_parTorus_clear_wall_bB_free Qv hLift hCorner_pw S1 hKind hExt l j m sgn α_par ρ
              hα hρ0 hρ hA hB hkind_eq (hKpref_cl n) hUshell_open hfn_c hfn_d hfn_s
              (fun θ φ v h7 => by
                have hQ : (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
                  nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖]
                exact ⟨hG_strictQ_disj θ φ hQ v,
                  hS1_shell _ (hTor_sub_S1 j ⟨_, ⟨((θ, φ), v), ⟨hQ.le, Set.mem_univ _⟩, rfl⟩, rfl⟩)⟩)
              hBdry_miss_G
          have hfw_b' : ∀ p ∈ parabLensBdry2D, fw p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) :=
            fun p hp => (hfw_b p hp).trans (hfn_b p hp)
          -- Step B2: Seam clearance `η_Q`, wall midpoint `α_mid`, normal radius `ε ≤ ε_w / 2`!
          obtain ⟨η_Q, hηQ0, hfw_seam⟩ := hSeamMargin fw hfw_c
            (hfw_d.mono_right (fun y hy => Or.inl (Or.inl (Or.inr hy))))
          have hBdry_cl : IsClosed (fw '' parabLensBdry2D) :=
            (swarmW04G_isCompact_parabLensBdry2D.image_of_continuousOn (hfw_c.mono r2b_parabLensBdry2D_sub)).isClosed
          obtain ⟨ε_tr, hεtr0, hεtr_le, hd_tr, hi_tr, hNt_avoid_tr, hNt_sh_tr⟩ := hTrimEps η_Q hηQ0
            (K_pref n ∪ fw '' parabLensBdry2D) ((hKpref_cl n).union hBdry_cl)
            (fun θ φ hQ v hbad => hbad.elim (hG_strictQ_disj θ φ (by linarith) v) fun ⟨p, hpB, hfp⟩ =>
              Set.disjoint_left.mp hΦ_disj_S1 ⟨_, hBdry_col p hpB, (hfw_b' p hpB).symm.trans hfp⟩
                (hTor_sub_S1 j ⟨_, ⟨((θ, φ), v), ⟨by show (1 / 16 : ℝ) ≤ _; linarith, Set.mem_univ _⟩, rfl⟩, rfl⟩))
          let ε : ℝ := min ε_tr (ε_w / 2)
          have hε0 : 0 < ε := lt_min hεtr0 (by positivity)
          have hε_le_tr : ε ≤ ε_tr := min_le_left _ _
          have h2ε_le_ew : 2 * ε ≤ ε_w := by linarith [min_le_right ε_tr (ε_w / 2)]
          have hsub_col : mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆
              mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_tr)) :=
            Set.image_mono (Set.prod_mono subset_rfl (Metric.closedBall_subset_closedBall (by linarith)))
          have hsub_trim : mkT '' ({q : BoundaryS1 × BoundaryS1 |
              1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
              Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆
              mkT '' ({q : BoundaryS1 × BoundaryS1 |
              1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
              Metric.closedBall (0 : Euc 2) (1 + 2 * ε_tr)) :=
            Set.image_mono (Set.prod_mono subset_rfl (Metric.closedBall_subset_closedBall (by linarith)))
          have hd := hsub_col.trans hd_tr
          have hi := hi_tr.mono hsub_col
          have hNt_avoid := hNt_avoid_tr.mono_left (Set.image_mono hsub_trim)
          have hNt_sh := (Set.image_mono hsub_trim).trans hNt_sh_tr
          let α_mid : ℝ := (α₁ + α_s) / 2
          let K_seam : Set M := G '' (mkT '' ({q ∈ torusPunctured2D |
              ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + 2 * η_Q} ×ˢ
              Metric.closedBall (0 : Euc 2) 1))
          let Q_wall : Set (BoundaryS1 × BoundaryS1) := {q | r2bThetaAbsAlphaClamped q.1.1 ≤ α_mid}
          have hQwall_cpt : IsCompact Q_wall :=
            (isClosed_le (continuousOn_r2bThetaAbsAlphaClamped.comp_continuous
              (continuous_subtype_val.comp continuous_fst) fun q => q.1.2) continuous_const).isCompact
          have hQwall_sub_punc : Q_wall ⊆ torusPunctured2D := fun q hq => by
            have h14 := r2b_norm_sub_e0_ge_quarter_of_absAlpha_lt_quarter (θ := q.1)
              (lt_of_le_of_lt hq (by dsimp only [α_mid]; linarith))
            show (1 / 16 : ℝ) ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2
            nlinarith [sq_nonneg ‖q.2.1 - torusBaseE0‖]
          let K_wall : Set M := G '' (mkT '' (Q_wall ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))
          have hKwall_cl : IsClosed K_wall :=
            ((hQwall_cpt.prod (isCompact_closedBall _ (1 + 2 * ε)) |>.image hmkT_c).image_of_continuousOn
              (((S1.t l).htor_cd j).continuousOn.mono
                ((Set.image_mono (Set.prod_mono hQwall_sub_punc subset_rfl)).trans hd))).isClosed
          have hKseam_cl : IsClosed K_seam :=
            (((v0_isCompact_torusPunctured2D.of_isClosed_subset
              (v0_isCompact_torusPunctured2D.isClosed.inter (isClosed_le
                ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
                  (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
                continuous_const)) fun _ h => h.1).prod (isCompact_closedBall _ 1) |>.image hmkT_c).image_of_continuousOn
              (((S1.t l).htor_cd j).continuousOn.mono (by
                rintro _ ⟨⟨q, v⟩, ⟨⟨hq, _⟩, hv⟩, rfl⟩
                exact hd ⟨(q, v), ⟨hq, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv])⟩, rfl⟩))).isClosed
          have hfw_disj_wall : Disjoint (fw '' parabLens2D) K_wall := by
            rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hqw, hv⟩, rfl⟩, hEq⟩
            exact hfw_noWall p hp θ φ v (by dsimp only [α_mid] at hqw; linarith [show r2bThetaAbsAlphaClamped θ.1 ≤ (α₁ + α_s) / 2 from hqw])
              (by linarith [mem_closedBall_zero_iff.mp hv]) hEq.symm
          obtain ⟨δ_C0, hδC0, hδ_both⟩ := r2b_exists_pos_dist_compact_closed
            (isCompact_parabLens2D.image_of_continuousOn hfw_c) (hKseam_cl.union hKwall_cl)
            (hfw_seam.union_right hfw_disj_wall)
          obtain ⟨B_pr, surf, hsurf_sm, hsurf_tr⟩ := r2b_torus_local_transv_cover
            ((S1.t l).htor_open j) ((S1.t l).htor_cd j) v0_isCompact_torusPunctured2D
            (fun q hq => hd ⟨(q, 0), ⟨hq, mem_closedBall_zero_iff.mpr (by simp; linarith)⟩, rfl⟩)
          obtain ⟨W_sm, τ, hW_sh, _, _, _, _, hW_surf, _, _, hW_band, hW_out, hW_c0⟩ :=
            v6attack_resmooth_tubed_whitney_band_margin_shell_c0 P.continuous_r
              (c := 1 / 4) (L := 1 / 12) (by norm_num) (by norm_num) hcL (s32c_r2Whit_lipschitz η_fill)
              ((hKpref_cl n).union hKbB_cl) hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hPhi_disj_Kn hΦ_shell
              hfw_c hfw_b' hfw_d (fun p hp => hfw_s ⟨p, hp, rfl⟩) hδC0 (hTor_cl j)
              (fun p _ hth hQ => Set.disjoint_left.mp hΦ_disj_S1 ⟨_, hth, rfl⟩ (hTor_sub_S1 j hQ))
              hsurf_sm Set.finite_empty (C_pr := 0) (K_c := Fin.elim0) (curve := Fin.elim0)
              (fun i => i.elim0) (fun i => i.elim0)
          obtain ⟨hUf_open, hLens_Uf, hf_sm_cd⟩ := r2b_wCore_contMDiffOn W_sm
          have hW_disj_both : Disjoint (W_sm.wCore '' parabLens2D) (K_seam ∪ K_wall) := by
            rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hy
            linarith [hW_c0 p hp, hδ_both (fw p) ⟨p, hp, rfl⟩ (W_sm.wCore p) hy, dist_comm (W_sm.wCore p) (fw p)]
          obtain ⟨f', hf'_c, hf'_b, hf'_d, hf'_s⟩ := r2b_parTorus_trimmed_pushdown_nobB
            ((S1.t l).htor_open j) ((S1.t l).htor_cd j) ((S1.t l).htor_bij j)
            hηQ0 hε0 (by linarith) (by dsimp only [α_mid]; linarith) hd hi hUf_open hLens_Uf hf_sm_cd
            (by rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hK; exact Set.disjoint_left.mp W_sm.disj_K ⟨_, hLens_Uf hp, rfl⟩ hK)
            (by rintro _ ⟨p, hp, rfl⟩; exact hW_sh _ ⟨_, hLens_Uf hp, rfl⟩ : W_sm.wCore '' parabLens2D ⊆ U_shell)
            (hNt_avoid.mono_right Set.subset_union_left) hNt_sh
            (fun θ φ hα hq v hv => (hWallFree θ hα φ v hq (by linarith)).2)
            (fun p hp θ φ v hα hv hEq => Set.disjoint_left.mp hW_disj_both ⟨p, hp, rfl⟩
              (Or.inr ⟨_, ⟨((θ, φ), v), ⟨hα, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩, hEq.symm⟩))
            (by rw [Set.disjoint_left]; rintro _ ⟨p, hpB, rfl⟩ hy
                exact Set.disjoint_left.mp hNt_avoid hy (Or.inr ⟨p, hpB, (hfw_b' p hpB).trans (r2b_wCore_bdry_eq W_sm hpB).symm⟩))
            (fun p hp θ φ v hq hQlt hEq => Set.disjoint_left.mp hW_disj_both ⟨p, hp, rfl⟩
              (Or.inl ⟨_, ⟨((θ, φ), v.1), ⟨⟨hq, by linarith⟩, v.2⟩, rfl⟩, hEq.symm⟩))
            (fun p hp θ φ hq hEq => by
              by_contra hle; push Not at hle
              exact Set.disjoint_left.mp hW_disj_both ⟨p, hp, rfl⟩
                (Or.inl ⟨_, ⟨((θ, φ), 0), ⟨⟨hq, by linarith⟩, mem_closedBall_self zero_le_one⟩, rfl⟩, hEq.symm⟩))
            (fun p hp θ φ hq hEq => by
              have hptau : p ∈ lensInnerMap W_sm.ε '' Metric.closedBall (0 : Euc 2) τ := by
                by_contra hnot
                have hQ : W_sm.wCore p ∈ G '' modelPuncturedTorus4D :=
                  ⟨_, ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, Set.mem_univ _⟩, rfl⟩, hEq.symm⟩
                by_cases hball : p ∈ lensInnerMap W_sm.ε '' Metric.ball (0 : Euc 2) (1 - W_sm.ε ^ 2 / 8)
                · exact hW_band p hball hnot hQ
                · have hct := W_sm.core_outer_eq_collarTwist p hp hball
                  change W_sm.Ψ_W _ ∈ _ at hQ; rw [hct] at hQ
                  exact Set.disjoint_left.mp hΦ_disj_S1 ⟨_, hW_out p hp hball, rfl⟩ (hTor_sub_S1 j hQ)
              exact hsurf_tr W_sm.wCore p (fun b u hu => hW_surf b p hptau u hu) θ φ hq)
            (fun θ φ hQ hα_gt => by
              have hqm : (θ, φ) ∈ torusPunctured2D := by show (1 / 16 : ℝ) ≤ _; linarith
              obtain ⟨γ, hγ0, hγ1, hγ_props⟩ := r2b_parTorus_punctured_cyl_path_to_seam hα₁0
                (by linarith) (r2b_absAlphaClamped_e0_ge (by linarith)) θ φ hqm hα_gt.le
              obtain ⟨ε₀, hε₀0, hD⟩ := r2b_stage1_str_torus_cap_path_uncond Qv hLift ownProbe S1 hS1_own S2_r1 S' l j
                γ (fun s => (hγ_props s).1) hγ1 hK_ext_cl hUshell_open hSph_disj_Kn_noBase hSph_shell hK_ext_base hS1_shell
                (fun s v hmem => by
                  have hmod : torusThickMap (γ s).1.1 (γ s).2.1 v.1 ∈ modelPuncturedTorus4D :=
                    ⟨(γ s, v), ⟨(hγ_props s).1, Set.mem_univ _⟩, rfl⟩
                  rcases hmem with (hk | hbB) | hprev
                  · exact Set.disjoint_left.mp (hKacc_tor j) ⟨_, hmod, rfl⟩ hk
                  · exact (hWallFree (γ s).1 (hγ_props s).2 (γ s).2 v.1 (hγ_props s).1
                      (by linarith [mem_closedBall_zero_iff.mp v.2])).2 hbB
                  · rcases Set.mem_iUnion.mp hprev with ⟨⟨j', hj'⟩, hmj'⟩
                    exact Set.disjoint_left.mp ((S1.t l).htor_pw (fun h => by subst h; simp [j] at hj')) ⟨_, hmod, rfl⟩ hmj')
              refine hLiftTor θ φ ε hε0 (by linarith) hqm
                (fun s hs1 hsle w => hd ⟨((θ, φ), s • w.1), ⟨hqm, by
                  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith),
                    norm_eq_one_of_boundaryS1 w, mul_one]; linarith⟩, rfl⟩) hi
                (fun s hs1 hsle w => by
                  have hns : ‖s • w.1‖ = s := by
                    rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w, mul_one]
                  have hmem : G (torusThickMap θ.1 φ.1 (s • w.1)) ∈ G '' (mkT '' ({q : BoundaryS1 × BoundaryS1 |
                      1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
                      Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) :=
                    ⟨_, ⟨((θ, φ), s • w.1), ⟨show 1 / 16 + η_Q / 2 ≤ _ by linarith,
                      mem_closedBall_zero_iff.mpr (by rw [hns]; linarith)⟩, rfl⟩, rfl⟩
                  exact ⟨fun hbad => hbad.elim
                    (fun hkp => Set.disjoint_left.mp hNt_avoid hmem (Or.inl hkp))
                    (fun hbB => (hWallFree θ hα_gt.le φ (s • w.1) hqm (by rw [hns]; linarith)).2 hbB),
                    hNt_sh hmem⟩)
                ⟨ε₀, hε₀0, fun ε' hε'0 hε'le => by
                  obtain ⟨D, hDb, hDd, hDs⟩ := hD ε' hε'0 hε'le
                  exact ⟨D, fun w => by rw [hDb w, hγ0], hDd.mono_right hKpref_in_ext_S1, hDs⟩⟩)
          exact ⟨f', hf'_c, fun p hp => (hf'_b p hp).trans (r2b_wCore_bdry_eq W_sm hp), hf'_d, hf'_s⟩
      obtain ⟨f', hf'_c, hf'_b, hf'_d, hf'_s⟩ := hStepTor
      refine ⟨f', hf'_c, hf'_b, hf'_d.mono_right ?_, hf'_s⟩
      rintro y ((((h1 | h2) | h3) | h4))
      · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
      · rcases Set.mem_iUnion.mp h3 with ⟨⟨j', hj'⟩, hmj'⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | heq
        · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨j', hlt⟩, hmj'⟩)))
        · have : j' = j := Fin.ext heq; subst this; exact Or.inr hmj'
      · exact Or.inl (Or.inr h4)
  obtain ⟨f', hf'_c, hf'_b, hf'_d, hf'_s⟩ := hInd (S1.C l).g le_rfl
  refine ⟨f', hf'_c, hf'_b, hf'_d.mono_right ?_, fun p hp => hf'_s ⟨p, hp, rfl⟩⟩
  rintro y ((hka | hbB) | hS1)
  · exact Or.inl (Or.inl (Or.inl hka))
  · exact Or.inr hbB
  · rw [S1.stage1_thickening_eq l] at hS1
    rcases hS1 with hret | htor
    · exact Or.inl (Or.inl (Or.inr hret))
    · rcases Set.mem_iUnion.mp htor with ⟨j, hj⟩
      exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, j.2⟩, hj⟩))

set_option maxHeartbeats 1200000 in
/-- **Pass-1 Complete `b_B`-Free Stage-1 Clearing (`r2b_stepC_pass1_clear_stage1_nobB`)**:
Given a raw continuous Whitney core `f₀` in the `(1/10) * R` shell around `p₀` avoiding
`v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv`, clears **EVERY** Stage-1 thickening
`(S1.T l).stage.toThickened.thickening` (globally over ALL `l : Qv.Q.S.κ`!) AND keeps the result
disjoint from **`v6StepDKbB Qv`** AND from every far Stage-2 body missing `{dist < (11/100) * R}`,
staying strictly inside the `(1/4) * R` shell! -/
theorem r2b_stepC_pass1_clear_stage1_nobB
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hTorNS : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W.M_B)
    (hSph_capBdy : ∀ m k : Qv.Q.S.κ,
      Disjoint (Set.range (S'.sphere m).core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map))
    (p₀ : M)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj_obs : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (v0Stage4Obs Qv ∪ s32cStage1Obstacle Qv hLift S1 S2_r1))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r p₀))
    {f₀ : Euc 2 → M}
    (hf₀_cont : ContinuousOn f₀ parabLens2D)
    (hf₀_bdry : ∀ p ∈ parabLensBdry2D, f₀ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf₀_disj : Disjoint (f₀ '' parabLens2D) (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv))
    (hf₀_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f₀ p)) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) :
    let R : ℝ := extra05_r2WhitRadius η_fill (r p₀)
    let K_S2_far : Set M :=
      ⋃ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (isB : Bool),
        let B_s2 := if isB then (S2_r1.GB l j).bodyCarrier else (S2_r1.GA l j).bodyCarrier
        if (B_s2 ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty then ∅ else B_s2
    ∃ f₁ : Euc 2 → M,
      ContinuousOn f₁ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₁ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₁ '' parabLens2D)
        (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪
          (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪ K_S2_far) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f₁ p)) < (1 / 4 : ℝ) * R) := by
  intro R K_S2_far
  have hRpos : 0 < R := (extra05_r2WhitRadius η_fill).pos (r p₀)
  let S1_near_set : Set Qv.Q.S.κ :=
    {l | ((S1.T l).stage.toThickened.thickening ∩ {y : M | dist (r p₀) (r y) < (1 / 10 : ℝ) * R}).Nonempty}
  have hS1_near_fin : S1_near_set.Finite :=
    (s32c_finite_stage1_stage2_in_shell Qv hLift S1 S2_r1 p₀).subset fun l ⟨y, hy1, hy2⟩ =>
      ⟨y, Or.inl (Or.inl hy1), by
        have hlt : dist (r p₀) (r y) < (1 / 10 : ℝ) * R := hy2
        show dist (r p₀) (r y) ≤ (9 / 20 : ℝ) * R; linarith⟩
  let S1_near : Finset Qv.Q.S.κ := hS1_near_fin.toFinset
  let K_S1_far : Set M :=
    ⋃ l : Qv.Q.S.κ, if l ∈ S1_near then ∅ else (S1.T l).stage.toThickened.thickening
  have hlf := s32c_stage1_and_s2_body_lf Qv hLift S1 S2_r1
  have hT_cl : ∀ l : Qv.Q.S.κ, IsClosed (S1.T l).stage.toThickened.thickening := fun l =>
    (S1.T l).stage.toThickened.isCompact_thickening.isClosed
  have hKS1_far_cl : IsClosed K_S1_far := by
    refine (hlf.subset fun l => ?_).isClosed_iUnion fun l => ?_
    · split_ifs; exact empty_subset _; exact subset_union_left.trans subset_union_left
    · split_ifs; exact isClosed_empty; exact hT_cl l
  have hKS2_far_cl : IsClosed K_S2_far := by
    have hEq : K_S2_far = ⋃ l : Qv.Q.S.κ,
        (⋃ (j : Fin (S1.T l).stage.toThickened.genus) (isB : Bool),
          let B_s2 := if isB then (S2_r1.GB l j).bodyCarrier else (S2_r1.GA l j).bodyCarrier
          if (B_s2 ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty then ∅ else B_s2) := rfl
    rw [hEq]
    refine (hlf.subset fun l => ?_).isClosed_iUnion fun l =>
      isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun isB => ?_
    · rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨j, hj⟩; rcases Set.mem_iUnion.mp hj with ⟨isB, hb⟩
      cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte] at hb
        split_ifs at hb with h
        · exact hb.elim
        · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, hb⟩))
      · simp only [↓reduceIte] at hb
        split_ifs at hb with h
        · exact hb.elim
        · exact Or.inr (Set.mem_iUnion.mpr ⟨j, hb⟩)
    · cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs
        · exact isClosed_empty
        · exact (S2_r1.GA l j).isCompact_bodyCarrier.isClosed
      · simp only [↓reduceIte]; split_ifs
        · exact isClosed_empty
        · exact (S2_r1.GB l j).isCompact_bodyCarrier.isClosed
  let K₀ : Set M := v0Stage4Obs_noCapBdy Qv ∪ K_S1_far ∪ K_S2_far
  have hK₀_cl : IsClosed K₀ := ((v0Stage4Obs_noCapBdy_isClosed Qv hLift).union hKS1_far_cl).union hKS2_far_cl
  have hInd : ∀ done : Finset Qv.Q.S.κ, done ⊆ S1_near →
      ∃ f : Euc 2 → M,
        ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f '' parabLens2D)
          (K₀ ∪ (⋃ m ∈ done, (S1.T m).stage.toThickened.thickening) ∪ v6StepDKbB Qv) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < (1 / 4 : ℝ) * R) := by
    intro done; induction done using Finset.induction_on with
    | empty =>
      intro _; refine ⟨f₀, hf₀_cont, hf₀_bdry, ?_, fun p hp => (hf₀_shell p hp).trans (by linarith)⟩
      rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ((((hobs | hs1) | hs2) | hdone) | hbB)
      · exact Set.disjoint_left.mp hf₀_disj ⟨p, hp, rfl⟩ (Or.inl hobs)
      · rcases Set.mem_iUnion.mp hs1 with ⟨m, hm⟩
        split_ifs at hm with hmn
        · exact hm.elim
        · exact hmn (hS1_near_fin.mem_toFinset.mpr ⟨f₀ p, hm, hf₀_shell p hp⟩)
      · rcases Set.mem_iUnion.mp hs2 with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
        rcases Set.mem_iUnion.mp hj with ⟨isB, hb⟩
        cases isB
        · simp only [Bool.false_eq_true, ↓reduceIte] at hb; split_ifs at hb with hne
          · exact hb.elim
          · exact hne ⟨f₀ p, hb, (hf₀_shell p hp).trans (by linarith)⟩
        · simp only [↓reduceIte] at hb; split_ifs at hb with hne
          · exact hb.elim
          · exact hne ⟨f₀ p, hb, (hf₀_shell p hp).trans (by linarith)⟩
      · simp at hdone
      · exact Set.disjoint_left.mp hf₀_disj ⟨p, hp, rfl⟩ (Or.inr hbB)
    | @insert l s hl_not ih =>
      intro hsub
      have hl_near : l ∈ S1_near := hsub (Finset.mem_insert_self l s)
      obtain ⟨y₁, hy₁_S1, hy₁_sh⟩ := hS1_near_fin.mem_toFinset.mp hl_near
      obtain ⟨hS1_101, hSph_23⟩ :=
        s32c_stage1_and_sphere_in_quarter_shell Qv hLift S1 S2_r1 S'.toV0SecondSphereFamilyGen l hy₁_S1 hy₁_sh
      obtain ⟨f, hf_c, hf_b, hf_d, hf_s⟩ := ih (fun m hm => hsub (Finset.mem_insert_of_mem hm))
      let K_cur : Set M := K₀ ∪ ⋃ m ∈ s, (S1.T m).stage.toThickened.thickening
      have hKcur_cl : IsClosed K_cur := hK₀_cl.union (s.finite_toSet.isClosed_biUnion fun m _ => hT_cl m)
      have hS1_disj_far : Disjoint (S1.T l).stage.toThickened.thickening (K_S1_far ∪ K_S2_far) := by
        rw [Set.disjoint_left]; rintro y hy (hs1 | hs2)
        · rcases Set.mem_iUnion.mp hs1 with ⟨m, hm⟩
          split_ifs at hm with hmn
          · exact hm.elim
          · exact Set.disjoint_left.mp (S1.stage1_pw (fun h => by subst h; exact hmn hl_near)) hy hm
        · rcases Set.mem_iUnion.mp hs2 with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
          rcases Set.mem_iUnion.mp hj with ⟨isB, hb⟩
          cases isB
          · simp only [Bool.false_eq_true, ↓reduceIte] at hb; split_ifs at hb with hne
            · exact hb.elim
            · exact hne ⟨y, hb, (hS1_101 y hy).trans (by linarith)⟩
          · simp only [↓reduceIte] at hb; split_ifs at hb with hne
            · exact hb.elim
            · exact hne ⟨y, hb, (hS1_101 y hy).trans (by linarith)⟩
      have hS1_disj_s : Disjoint (S1.T l).stage.toThickened.thickening
          (⋃ m ∈ s, (S1.T m).stage.toThickened.thickening) := by
        rw [Set.disjoint_left]; rintro y hy hm
        rcases Set.mem_iUnion₂.mp hm with ⟨m, hms, hym⟩
        exact Set.disjoint_left.mp (S1.stage1_pw (fun h => by subst h; exact hl_not hms)) hy hym
      obtain ⟨f', hf'_c, hf'_b, hf'_d, hf'_s⟩ := r2b_stepC_pass1_clear_one_stage1_nobB
        Qv hLift hCorner_pw ownProbe S1 hS1_own hKind hExt S2_r1 W S'.toV0SecondSphereFamilyGen l p₀
        hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij
        (fun y hy => (hΦ_shell y hy).trans (by linarith))
        (fun y hy => (hS1_101 y hy).trans (by linarith))
        (fun y hy => (hSph_23 y hy).trans (by linarith))
        hKcur_cl (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left))
        (by
          rw [Set.disjoint_left]; rintro y hy ((hk0 | hms) | hbB)
          · rcases hk0 with (hobs | hs1) | hs2
            · rcases hobs with (hw | hcol) | hns
              · exact Set.disjoint_left.mp (S'.sphere l).disjoint_K ((S'.sphere l).range_core_subset hy) hw
              · rcases Set.mem_iUnion.mp hcol with ⟨m, hm⟩
                exact Set.disjoint_left.mp (S'.hDisj_collar l m) hy (Set.image_subset_range _ _ hm)
              · rcases Set.mem_iUnion.mp hns with ⟨m, hm⟩
                exact Set.disjoint_left.mp (S'.hDisj_neckSlab l m) hy hm
            · rcases Set.mem_iUnion.mp hs1 with ⟨m, hm⟩
              split_ifs at hm with hmn
              · exact hm.elim
              · have hlm : l ≠ m := fun h => by subst h; exact hmn hl_near
                rw [S1.stage1_thickening_eq m] at hm
                rcases hm with hret | htor
                · exact Set.disjoint_left.mp (S'.hDisj_foreignBase l m hlm) hy hret
                · rcases Set.mem_iUnion.mp htor with ⟨j, hj⟩
                  exact Set.disjoint_left.mp (S'.hDisj_tor l m j) hy hj
            · rcases Set.mem_iUnion.mp hs2 with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
              rcases Set.mem_iUnion.mp hj with ⟨isB, hb⟩
              cases isB
              · simp only [Bool.false_eq_true, ↓reduceIte] at hb; split_ifs at hb
                · exact hb.elim
                · exact Set.disjoint_left.mp (S'.hDisj_s2Body l m j) hy (Or.inl hb)
              · simp only [↓reduceIte] at hb; split_ifs at hb
                · exact hb.elim
                · exact Set.disjoint_left.mp (S'.hDisj_s2Body l m j) hy (Or.inr hb)
          · rcases Set.mem_iUnion₂.mp hms with ⟨m, hms', hym⟩
            have hlm : l ≠ m := fun h => by subst h; exact hl_not hms'
            rw [S1.stage1_thickening_eq m] at hym
            rcases hym with hret | htor
            · exact Set.disjoint_left.mp (S'.hDisj_foreignBase l m hlm) hy hret
            · rcases Set.mem_iUnion.mp htor with ⟨j, hj⟩
              exact Set.disjoint_left.mp (S'.hDisj_tor l m j) hy hj
          · rcases Set.mem_iUnion.mp hbB with ⟨m, hm⟩
            exact Set.disjoint_left.mp (hSph_capBdy l m) hy (Or.inr hm))
        (by
          refine hΦ_disj_obs.mono_right ?_
          rintro y (((((hobs | hs1) | hs2) | hms) | hbB) | hS1)
          · exact Or.inr (Or.inl (Or.inl hobs))
          · rcases Set.mem_iUnion.mp hs1 with ⟨m, hm⟩
            split_ifs at hm; exact hm.elim
            exact Or.inr (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩)))
          · rcases Set.mem_iUnion.mp hs2 with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
            rcases Set.mem_iUnion.mp hj with ⟨isB, hb⟩
            cases isB
            · simp only [Bool.false_eq_true, ↓reduceIte] at hb; split_ifs at hb
              · exact hb.elim
              · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inl (Set.mem_iUnion.mpr ⟨j, hb⟩)⟩))
            · simp only [↓reduceIte] at hb; split_ifs at hb
              · exact hb.elim
              · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inr (Set.mem_iUnion.mpr ⟨j, hb⟩)⟩))
          · rcases Set.mem_iUnion₂.mp hms with ⟨m, _, hym⟩
            exact Or.inr (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hym⟩)))
          · exact Or.inl (Or.inl (Or.inr (r2b_v6KbB_sub_v0AllCapBdy Qv hbB)))
          · exact Or.inr (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hS1⟩))))
        (fun u hu hret v hmem => by
          have hy_S1 : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈
              (S1.T l).stage.toThickened.thickening := by
            rw [S1.stage1_thickening_eq l]; left
            exact ⟨handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v),
              ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v), hret, rfl⟩, rfl⟩
          have hno := r2b_stage1_base_lt1_avoid_obs_noOwnNeck Qv hLift S1 S2_r1 W l hu hret v
          rcases hmem with ((hobs | hs1) | hs2) | hms
          · rcases hobs with (hw | hcol) | hns
            · exact (hno.1 hw).elim
            · rcases Set.mem_iUnion.mp hcol with ⟨m, hm⟩; exact (hno.2.1 m hm).elim
            · rcases Set.mem_iUnion.mp hns with ⟨m, hm⟩
              by_cases hml : m = l; · subst hml; exact hm
              · exact (hno.2.2.1 m hml hm).elim
          · exact (Set.disjoint_left.mp hS1_disj_far hy_S1 (Or.inl hs1)).elim
          · exact (Set.disjoint_left.mp hS1_disj_far hy_S1 (Or.inr hs2)).elim
          · exact (Set.disjoint_left.mp hS1_disj_s hy_S1 hms).elim)
        (fun j => by
          rw [Set.disjoint_left]; rintro y hy (((hobs | hs1) | hs2) | hms)
          · rcases hobs with (hw | hcol) | hns
            · exact Set.disjoint_left.mp ((S1.t l).htor_K j) hy hw
            · rcases Set.mem_iUnion.mp hcol with ⟨m, hm⟩
              by_cases hml : m = l
              · rw [hml] at hm; exact Set.disjoint_left.mp (S1.torus_own_collar l j) hy hm
              · exact Set.disjoint_left.mp (S1.torus_foreign_collar l m (Ne.symm hml) j) hy (Set.image_subset_range _ _ hm)
            · rcases Set.mem_iUnion.mp hns with ⟨m, hm⟩
              exact Set.disjoint_left.mp (hTorNS m l j) hy hm
          · exact Set.disjoint_left.mp hS1_disj_far (by rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)) (Or.inl hs1)
          · exact Set.disjoint_left.mp hS1_disj_far (by rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)) (Or.inr hs2)
          · exact Set.disjoint_left.mp hS1_disj_s (by rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)) hms)
        hf_c hf_b hf_d hf_s
      refine ⟨f', hf'_c, hf'_b, hf'_d.mono_right ?_, hf'_s⟩
      rintro y ((hk0 | hm) | hbB)
      · exact Or.inl (Or.inl (Or.inl hk0))
      · rcases Set.mem_iUnion₂.mp hm with ⟨m, hmi, hym⟩
        rcases Finset.mem_insert.mp hmi with rfl | hms
        · exact Or.inr hym
        · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hms, hym⟩)))
      · exact Or.inl (Or.inr hbB)
  obtain ⟨f₁, hf₁_c, hf₁_b, hf₁_d, hf₁_s⟩ := hInd S1_near subset_rfl
  refine ⟨f₁, hf₁_c, hf₁_b, hf₁_d.mono_right ?_, hf₁_s⟩
  rintro y (((hobs | hbB) | hs1) | hs2)
  · exact Or.inl (Or.inl (Or.inl (Or.inl hobs)))
  · exact Or.inr hbB
  · rcases Set.mem_iUnion.mp hs1 with ⟨l, hl⟩
    by_cases hln : l ∈ S1_near
    · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨l, hln, hl⟩))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, by rw [ite_eq_right hln]; exact hl⟩))))
  · exact Or.inl (Or.inl (Or.inr hs2))

end Pass1Stage1Clear

#print axioms r2b_stepC_pass1_clear_one_stage1_nobB
#print axioms r2b_stepC_pass1_clear_stage1_nobB

end Poincare4DModern.Core
