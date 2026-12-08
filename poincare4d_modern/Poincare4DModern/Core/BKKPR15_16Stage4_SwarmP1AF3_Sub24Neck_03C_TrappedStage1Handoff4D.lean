import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_03B5_BuildEnvelope4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_02B_Sub24StepCNoUFAndClosedLoc4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_35_BodyClearNeckReduction4D

/-!
# Frontier #3 `Sub2.4` Parallel-Neck Repair — Module 03C: Trapped Stage-1 Handoff & Sphere Family
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_03C_TrappedStage1Handoff4D`)

Instantiates `SwarmV5.v0d_exists_stage1_exactDual_clear_extSplit_closedLoc` against the pre-Stage-1
envelope `env : Sub24NeckEnvelope Qv Z_base` (`03B5`), obtaining a Stage-1 handoff `S1` satisfying:
1. Full `V0Stage1ClearV3_ClosedLoc` + `P1AStage4Stage1Clear ε Z_base S1`,
2. Exact residual trapping:
   `cdx24BodyClearResidual S1 ⊆ (⋃ p, dpBox p (r_p p)) ∪ (⋃ l, P_box l) ∪ (⋃ l, T_out l)`,
3. Global Round-1 contraction sphere family `sph : ∀ m, S24CRound1SphereOne Qv hLift S1 m (env.sphZExtra m)`
   avoiding all `dpBox p (2 * r_p p)` and all foreign `P_big k ∪ T_out k` (`k ≠ m`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section TrappedStage1Helpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Authoritative closed Whitney/collar-clear base obstacle for the pre-Stage-1 envelope. -/
def sub24NeckZBase
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift) : Set M :=
  outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
    extra05E_crescentUnion Qv ∪ s24cSub24ZExtra Qv hLift ownProbe

lemma sub24NeckZBase_props
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift) :
    IsClosed (sub24NeckZBase Qv hLift outCaps probe ownProbe) ∧
    (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core)
      (sub24NeckZBase Qv hLift outCaps probe ownProbe)) ∧
    (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap)
      (sub24NeckZBase Qv hLift outCaps probe ownProbe)) ∧
    extra05E_crescentUnion Qv ⊆ sub24NeckZBase Qv hLift outCaps probe ownProbe := by
  have hSub := s24cSub24ZExtra_props Qv hLift hFull ownProbe
  refine ⟨(((outCaps.toF3S2.carrierUnion_closed.union probe.hClosed).union
    (extra05E_crescentUnion_isClosed Qv hLift hFull)).union hSub.1),
    fun k => (((disjoint_iUnion_right.mpr fun m =>
      Disjoint.union_right (outCaps.toF3S2.clean.capA_disj_whitney m k).symm
        (outCaps.toF3S2.clean.capB_disj_whitney m k).symm).union_right
      (probe.hDisj_whitney k)).union_right
      (extra05E_crescentUnion_disj_whitney Qv hLift k)).union_right (hSub.2.1 k),
    fun k => (((disjoint_iUnion_right.mpr fun m =>
      Disjoint.union_right (outCaps.toF3S2.clean.capA_disj_collar m k).symm
        (outCaps.toF3S2.clean.capB_disj_collar m k).symm).union_right
      (probe.hDisj_collar k)).union_right
      (extra05E_crescentUnion_disj_collar Qv hLift k)).union_right (hSub.2.2 k),
    Set.subset_union_right.trans Set.subset_union_left⟩

/-- Per-label extra avoidance set for Round-1 contraction spheres: all `2 * r_p` double-point
4-boxes plus all foreign `P_big k ∪ T_out k` (`k ≠ m`). -/
def Sub24NeckEnvelope.sphZExtra
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {Z_base : Set M}
    (env : Sub24NeckEnvelope Qv Z_base) (m : Qv.Q.S.κ) : Set M :=
  (⋃ p : Sub24NeckDpSet Qv, env.dp.dpBox p (2 * env.dp.r_p p)) ∪
  (⋃ k : Qv.Q.S.κ, ⋃ (_ : k ≠ m),
    sub24NeckPolarBoxAt Qv k (cliffR0 ^ 2 + 2 * env.δ_box k) (2 * env.θ_box k) ∪
    sub24NeckTout Qv k (env.r_W k) (env.a_band k) (sub24NeckAOut Qv env.dp env.δ_box k))

lemma Sub24NeckEnvelope.isCompact_tout
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {Z_base : Set M}
    (env : Sub24NeckEnvelope Qv Z_base) (k : Qv.Q.S.κ) :
    IsCompact (sub24NeckTout Qv k (env.r_W k) (env.a_band k) (sub24NeckAOut Qv env.dp env.δ_box k)) := by
  have hr0 : ∀ l, 0 < env.r_ext l := fun l => cliffR0_pos.trans (env.hrgt l)
  have hA_cpt := sub24Neck_isCompact_AOut Qv env.dp hr0 env.h2δ_le env.hδ0 k
  have hProd_cpt : IsCompact (euc2ProdToEuc4 '' (sub24NeckAOut Qv env.dp env.δ_box k ×ˢ ClosedD2)) :=
    (hA_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hCont : Continuous (sub24NeckTubeMap Qv k (env.r_W k) (env.a_band k)) :=
    (Qv.Q.S.whitney k).contMDiff_extMap.continuous.comp
      ((contDiff_affDisc4DInv 0 2).continuous.comp
        ((contDiff_thinNormalMap4D (by linarith [(env.ha_bounds k).1]) (by linarith [(env.ha_bounds k).2.2])).continuous.comp
          (contDiff_affDisc4D 0 2).continuous))
  exact hProd_cpt.image hCont

lemma Sub24NeckEnvelope.tout_sub_whitney
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {Z_base : Set M}
    (env : Sub24NeckEnvelope Qv Z_base) (k : Qv.Q.S.κ) :
    sub24NeckTout Qv k (env.r_W k) (env.a_band k) (sub24NeckAOut Qv env.dp env.δ_box k) ⊆
      Set.range (Qv.Q.S.whitney k).framing := by
  rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
  have hbd := thinNormalScale_bounds (r₀ := 2 * env.a_band k) (env.hrW_le1 k) (2 * ‖u‖)
  let q : StandardHandle := (⟨u, hu.1⟩,
    ⟨thinNormalScale (env.r_W k) (2 * env.a_band k) (2 * ‖u‖) • v, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ((env.hrW_pos k).le.trans hbd.1)]
      nlinarith [mem_closedBall_zero_iff.mp hv, norm_nonneg v]⟩)
  refine ⟨q, ?_⟩
  change (Qv.Q.S.whitney k).framing q =
    (Qv.Q.S.whitney k).extMap (preparedThinMap (env.r_W k) (env.a_band k) (euc2ProdToEuc4 (u, v)))
  rw [preparedThinMap_product_eq_v3, ← (Qv.Q.S.whitney k).extMap_eq q]; rfl

lemma Sub24NeckEnvelope.sphZExtra_props
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (env : Sub24NeckEnvelope Qv (sub24NeckZBase Qv hLift outCaps probe ownProbe))
    (m : Qv.Q.S.κ) :
    IsClosed (env.sphZExtra m) ∧
    Disjoint (Set.range (outCaps.toF3S2.clean.capB m).disc.core) (env.sphZExtra m) ∧
    Disjoint (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) (env.sphZExtra m) ∧
    Disjoint ((Qv.Q.cornerChart m).chart.scaledEmbed '' s24cModelAngZone) (env.sphZExtra m) := by
  have hDp_cl : IsClosed (⋃ p : Sub24NeckDpSet Qv, env.dp.dpBox p (2 * env.dp.r_p p)) :=
    (env.dp.hBox_lf.subset fun p => env.dp.dpBox_mono p (by linarith [env.dp.hrp_pos p])).isClosed_iUnion
      fun p => (env.dp.isCompact_dpBox p (by linarith [env.dp.hrp_pos p])).isClosed
  have hFor_lf : LocallyFinite fun k : Qv.Q.S.κ =>
      sub24NeckPolarBoxAt Qv k (cliffR0 ^ 2 + 2 * env.δ_box k) (2 * env.θ_box k) ∪
      sub24NeckTout Qv k (env.r_W k) (env.a_band k) (sub24NeckAOut Qv env.dp env.δ_box k) := fun x => by
    obtain ⟨U₁, hU₁, hfin₁⟩ := hFull.cornerChart_lf x
    obtain ⟨U₂, hU₂, hfin₂⟩ := Qv.Q.S.whitney_lf x
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, (hfin₁.union hfin₂).subset fun k ⟨y, hyPT, hy1, hy2⟩ => ?_⟩
    rcases hyPT with hyP | hyT
    · exact Or.inl ⟨y, env.hPbig_img k hyP, hy1⟩
    · exact Or.inr ⟨y, env.tout_sub_whitney k hyT, hy2⟩
  have hFor_cl : IsClosed (⋃ k : Qv.Q.S.κ, ⋃ (_ : k ≠ m),
      sub24NeckPolarBoxAt Qv k (cliffR0 ^ 2 + 2 * env.δ_box k) (2 * env.θ_box k) ∪
      sub24NeckTout Qv k (env.r_W k) (env.a_band k) (sub24NeckAOut Qv env.dp env.δ_box k)) := by
    refine (hFor_lf.subset fun k => by rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨_, hy'⟩; exact hy').isClosed_iUnion fun k =>
      isClosed_iUnion_of_finite fun _ => ?_
    have h2δ_14 : cliffR0 ^ 2 + 2 * env.δ_box k ≤ (1 / 4 : ℝ) ^ 2 :=
      (env.h2δ_le k).trans (by nlinarith [env.hrle k, cliffR0_pos.trans (env.hrgt k)])
    exact (sub24Neck_isCompact_polarBoxAt Qv k (by nlinarith [env.hδ0 k, sq_nonneg cliffR0]) h2δ_14
      (env.h2θ_lt k)).isClosed.union (env.isCompact_tout k).isClosed
  have hDisj_Zbase : Disjoint (env.sphZExtra m) (sub24NeckZBase Qv hLift outCaps probe ownProbe) := by
    refine Disjoint.union_left
      (disjoint_iUnion_left.mpr fun p => (env.dp.hBox_disj_Z p).mono_left
        (env.dp.dpBox_mono p (by linarith [env.dp.hrp_pos p])))
      (disjoint_iUnion_left.mpr fun k => disjoint_iUnion_left.mpr fun _ =>
        Disjoint.union_left (env.hPbig_disj_Z k) (env.hTout_disj_Z k))
  have hCapB_sub : Set.range (outCaps.toF3S2.clean.capB m).disc.core ⊆
      sub24NeckZBase Qv hLift outCaps probe ownProbe := fun y hy =>
    Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨m, Or.inr ((outCaps.toF3S2.clean.capB m).disc.range_core_subset hy)⟩)))
  have hAng_sub : (Qv.Q.cornerChart m).chart.scaledEmbed '' s24cModelAngZone ⊆
      sub24NeckZBase Qv hLift outCaps probe ownProbe := fun y hy =>
    Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨m, hy⟩))
  refine ⟨hDp_cl.union hFor_cl, hDisj_Zbase.symm.mono_left hCapB_sub, ?_, hDisj_Zbase.symm.mono_left hAng_sub⟩
  refine Disjoint.union_right
    (disjoint_iUnion_right.mpr fun p => (env.dp.hBox_disj_baseObs p).symm.mono
      (fun y hy => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hy⟩))))
      (env.dp.dpBox_mono p (by linarith [env.dp.hrp_pos p])))
    (disjoint_iUnion_right.mpr fun k => disjoint_iUnion_right.mpr fun hkm =>
      Disjoint.union_right (env.hPbig_disj_forNS k m (Ne.symm hkm)).symm
        (env.hTout_disj_forNS k m (Ne.symm hkm)).symm)

private lemma sub24Neck_exists_eps_ext_of_extEq
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ_par : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ_par} {hρ : ρ_par ≤ 1 / 32}
    {dom : Set Euc4} {tmap : Euc4 → M}
    (hExtEq : ∀ z ∈ torusThickOpenDom ∩ (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusOpenDom,
      (7 / 16 : ℝ) ^ 2 < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 →
      z ∈ dom ∧ tmap z = (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap z) :
    ∃ ε_ext : ℝ, 0 < ε_ext ∧
      ∀ (θ φ : BoundaryS1) (v : Euc 2),
        ((7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2) →
        ‖v‖ < 1 + ε_ext →
        torusThickMap θ.1 φ.1 v ∈ dom ∧
        tmap (torusThickMap θ.1 φ.1 v) =
          (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap
            (torusThickMap θ.1 φ.1 v) := by
  let T := SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ
  let g : Euc 2 × Euc 2 × Euc 2 → Euc4 := fun p => torusThickMap p.1 p.2.1 p.2.2
  have hg_cont : Continuous g := by
    unfold g torusThickMap
    refine euc2ProdToEuc4CLM.continuous.comp (Continuous.prodMk ?_ ?_)
    · exact (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_snd.comp continuous_snd)))).smul continuous_fst
    · exact (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_snd.comp continuous_snd)))).smul
        (continuous_fst.comp continuous_snd)
  let K_full : Set (Euc 2 × Euc 2 × Euc 2) :=
    Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.closedBall (0 : Euc 2) 1
  obtain ⟨r_th, hrth_pos, hrth_sub⟩ :=
    ((isCompact_sphere (0 : Euc 2) 1).prod ((isCompact_sphere (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) 1))).exists_thickening_subset_open
      (T.htor_open.preimage hg_cont) fun ⟨θ, φ, v⟩ ⟨hθ, hφ, hv⟩ =>
        T.htor_dom_full ⟨θ, φ, v, mem_sphere_zero_iff_norm.mp hθ, mem_sphere_zero_iff_norm.mp hφ,
          mem_closedBall_zero_iff.mp hv, rfl⟩
  refine ⟨min (r_th / 2) (1 / 8), lt_min (half_pos hrth_pos) (by norm_num), fun θ φ v hgt hv => ?_⟩
  have hv_lt_2 : ‖v‖ < 2 := by linarith [min_le_right (r_th / 2) (1 / 8 : ℝ)]
  have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv_lt_2
  have hv1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv_lt_2
  obtain ⟨h1, h2, _, hdom_thick⟩ := torusThickInv_leftInverse_open
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1
  have hmem_T : torusThickMap θ.1 φ.1 v ∈ T.torusOpenDom := by
    change (θ.1, φ.1, v) ∈ g ⁻¹' T.torusOpenDom
    apply hrth_sub
    by_cases hv1le : ‖v‖ ≤ 1
    · exact Metric.self_subset_thickening hrth_pos K_full ⟨θ.2, φ.2, mem_closedBall_zero_iff.mpr hv1le⟩
    · push Not at hv1le
      have hv_pos : 0 < ‖v‖ := by linarith
      let v₀ : Euc 2 := ‖v‖⁻¹ • v
      have hv₀_norm : ‖v₀‖ = 1 := by
        dsimp only [v₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
      refine Metric.mem_thickening_iff.mpr ⟨(θ.1, φ.1, v₀), ⟨θ.2, φ.2, mem_closedBall_zero_iff.mpr hv₀_norm.le⟩, ?_⟩
      have hdist : dist (θ.1, φ.1, v) (θ.1, φ.1, v₀) = dist v v₀ := by simp [Prod.dist_eq, dist_nonneg]
      rw [hdist, dist_eq_norm, show v - v₀ = (1 - ‖v‖⁻¹) • v by dsimp only [v₀]; rw [sub_smul, one_smul],
        norm_smul, Real.norm_of_nonneg (by linarith [(inv_le_one₀ hv_pos).mpr hv1le.le]),
        show (1 - ‖v‖⁻¹) * ‖v‖ = ‖v‖ - 1 by rw [sub_mul, one_mul, inv_mul_cancel₀ hv_pos.ne']]
      linarith [min_le_left (r_th / 2) (1 / 8 : ℝ)]
  exact hExtEq (torusThickMap θ.1 φ.1 v) ⟨hdom_thick, hmem_T⟩ (by rwa [h1, h2])

private lemma sub24Neck_exists_band_and_thin_avoids_closed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ)
    {Z : Set M} (hZ_cl : IsClosed Z)
    (hZ_whit : Disjoint (Set.range (Qv.Q.S.whitney k).core) Z)
    (hZ_col : Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z) :
    ∃ (a_min ρ_cap : ℝ), a_min < 1 / 2 ∧ 0 < ρ_cap ∧
      ∀ (a ρ : ℝ), a_min ≤ a → a < 1 / 2 → 0 < ρ → ρ ≤ ρ_cap → ρ ≤ 1 →
        Disjoint (((Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ a) '' (handleToEuc4 '' Set.univ)) Z := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have hHalf_disj : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → (Qv.Q.S.whitney k).framing p ∉ Z :=
    fun p hp => Set.disjoint_left.mp hZ_col (Qv.Q.protected_band_subset_collar k ⟨p, hp, rfl⟩)
  let S_pre : Set StandardHandle := (Qv.Q.S.whitney k).framing ⁻¹' Z
  have hSpre_cpt : IsCompact S_pre := (hZ_cl.preimage (Qv.Q.S.whitney k).framing.continuous).isCompact
  have ha_ex : ∃ a_min : ℝ, a_min < 1 / 2 ∧
      ∀ p : StandardHandle, a_min ≤ ‖(p.1 : Euc 2)‖ → (Qv.Q.S.whitney k).framing p ∉ Z := by
    by_cases hne : S_pre.Nonempty
    · obtain ⟨pm, hpm, hmax⟩ := hSpre_cpt.exists_isMaxOn hne ((continuous_subtype_val.comp continuous_fst).norm).continuousOn
      have hpm_lt : ‖(pm.1 : Euc 2)‖ < 1 / 2 := lt_of_not_ge fun hge => hHalf_disj pm hge hpm
      refine ⟨max (1 / 4) ((‖(pm.1 : Euc 2)‖ + 1 / 2) / 2), max_lt (by norm_num) (by linarith), fun p hp hZ => ?_⟩
      have h1 : ‖(p.1 : Euc 2)‖ ≤ ‖(pm.1 : Euc 2)‖ := hmax hZ
      linarith [le_max_right (1 / 4 : ℝ) ((‖(pm.1 : Euc 2)‖ + 1 / 2) / 2)]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1 / 4, by norm_num, fun p _ hZ => by have : p ∈ S_pre := hZ; rw [hne] at this; exact this⟩
  obtain ⟨a_min, ha_lt, ha_disj⟩ := ha_ex
  have hρ_ex : ∃ ρ_cap : ℝ, 0 < ρ_cap ∧
      ∀ p : StandardHandle, ‖(p.2 : Euc 2)‖ ≤ ρ_cap → (Qv.Q.S.whitney k).framing p ∉ Z := by
    by_cases hne : S_pre.Nonempty
    · obtain ⟨pv, hpv, hmin⟩ := hSpre_cpt.exists_isMinOn hne ((continuous_subtype_val.comp continuous_snd).norm).continuousOn
      have hpv_pos : 0 < ‖(pv.2 : Euc 2)‖ := lt_of_le_of_ne (norm_nonneg _) fun h0 => by
        have hv0 : (pv.2 : Euc 2) = 0 := norm_eq_zero.mp h0.symm
        have hp_eq : (pv.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) = pv :=
          Prod.ext rfl (Subtype.ext hv0.symm)
        exact Set.disjoint_left.mp hZ_whit ⟨pv.1, congrArg (Qv.Q.S.whitney k).framing hp_eq⟩ hpv
      refine ⟨min 1 (‖(pv.2 : Euc 2)‖ / 2), lt_min one_pos (half_pos hpv_pos), fun p hp hZ => ?_⟩
      have h1 : ‖(pv.2 : Euc 2)‖ ≤ ‖(p.2 : Euc 2)‖ := hmin hZ
      linarith [min_le_right (1 : ℝ) (‖(pv.2 : Euc 2)‖ / 2)]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, fun p _ hZ => by have : p ∈ S_pre := hZ; rw [hne] at this; exact this⟩
  obtain ⟨ρ_cap, hρ_pos, hρ_disj⟩ := hρ_ex
  refine ⟨a_min, ρ_cap, ha_lt, hρ_pos, fun a ρ ha_ge ha1 hρ0 hρ_le hρ1 => ?_⟩
  rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩ hZ
  change (Qv.Q.S.whitney k).extMap (preparedThinMap ρ a (handleToEuc4 p)) ∈ Z at hZ
  let s := thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖)
  have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds (r₀ := 2 * a) hρ1 _).1
  have hs1 : s ≤ 1 := (thinNormalScale_bounds (r₀ := 2 * a) hρ1 _).2
  let q : StandardHandle := (p.1, ⟨s • (p.2 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]; nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
  have hprep_eq : preparedThinMap ρ a (handleToEuc4 p) = handleToEuc4 q :=
    preparedThinMap_product_eq_v3 ρ a p.1.1 p.2.1
  rw [hprep_eq, (Qv.Q.S.whitney k).extMap_eq q] at hZ
  by_cases hpa : a ≤ ‖(p.1 : Euc 2)‖
  · exact ha_disj q (ha_ge.trans hpa) hZ
  · push Not at hpa
    have hs_eq : s = ρ := thinNormalScale_eq_rho (by linarith : 2 * a < 1) (by linarith)
    exact hρ_disj q (by
      change ‖s • (p.2 : Euc 2)‖ ≤ ρ_cap; rw [hs_eq, norm_smul, Real.norm_of_nonneg hρ0.le]
      exact (mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp p.2.2)).trans hρ_le) hZ

end TrappedStage1Helpers

section TrappedStage1Main

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Generic `ControlRadius`-parameterized trapped Stage-1 handoff (opaque `η`, avoiding
`stage4TwoRoundEta_v4` unfolding inside the `structure` header). -/
structure Sub24NeckTrappedStage1Gen
    {η : ControlRadius} (η_sph : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (Z_base : Set M)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
    (CL : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift → Prop) : Type where
  env : Sub24NeckEnvelope Qv Z_base
  S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift
  hClear_Zbase : P1AStage4Stage1Clear ε Z_base S1
  hClearV3_CL : CL S1
  hResidual_sub : cdx24BodyClearResidual S1 ⊆
    (⋃ p : Sub24NeckDpSet Qv, env.dp.dpBox p (env.dp.r_p p)) ∪
    (⋃ l : Qv.Q.S.κ, sub24NeckPolarBoxAt Qv l (cliffR0 ^ 2 + env.δ_box l) (env.θ_box l)) ∪
    (⋃ l : Qv.Q.S.κ, sub24NeckTout Qv l (env.r_W l) (env.a_band l) (sub24NeckAOut Qv env.dp env.δ_box l))
  sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOneGen η_sph Qv hLift S1 m (env.sphZExtra m)

/-- Packaged trapped Stage-1 handoff at native `stage4TwoRoundEta_v4 η_fill`. -/
abbrev Sub24NeckTrappedStage1
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) : Type :=
  Sub24NeckTrappedStage1Gen (chainControlRadius (extra05_r1PreSlabRadius η_fill) 2 (by omega))
    Qv hLift (sub24NeckZBase Qv hLift outCaps probe ownProbe) ε
    (V0Stage1ClearV3_ClosedLoc ε (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv))

set_option maxHeartbeats 1200000 in
/-- **Unconditional Trapped Stage-1 Handoff & Envelope-Clearing Sphere Family**. -/
theorem sub24Neck_exists_trapped_stage1
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hExt : Sub24NeckStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i) :
    Nonempty (Sub24NeckTrappedStage1 η_fill Qv hLift outCaps probe ownProbe ε) := by
  classical
  let hFull := hExt.toFull
  let Z_base := sub24NeckZBase Qv hLift outCaps probe ownProbe
  obtain ⟨hZb_cl, hZb_whit, hZb_col, hCr_sub_Zb⟩ :=
    sub24NeckZBase_props Qv hLift hFull outCaps probe ownProbe
  obtain ⟨env⟩ := sub24Neck_exists_envelope Qv hLift hExt hZb_cl hZb_whit hZb_col hCr_sub_Zb
  have hBT (k : Qv.Q.S.κ) := sub24Neck_exists_band_and_thin_avoids_closed Qv k hZb_cl (hZb_whit k) (hZb_col k)
  choose a_base ρ_base hab_lt hρb_pos hAvoid_base using hBT
  let a_min (k : Qv.Q.S.κ) : ℝ := max (a_base k) (env.a_band k)
  let ρ_min_cap (k : Qv.Q.S.κ) : ℝ := min (ρ_base k) (env.ρ_trap k)
  let α_cap (l : Qv.Q.S.κ) : ℝ :=
    min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
        (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) / 16
  let Z_stage1 : Set M := Z_base ∪ env.U_innerᶜ
  obtain ⟨S1, ha_ge, hρ_le, hkind, hBaseCaps, hClosedLoc⟩ :=
    SwarmV5.v0d_exists_stage1_exactDual_clear_extSplit_closedLoc Qv hLift
      α_cap (fun _ => 1 / 32)
      (fun l => div_pos (lt_min (hε _) (hε _)) (by norm_num)) (fun _ => by norm_num)
      a_min (fun k => max_lt (hab_lt k) (env.ha_bounds k).2.2)
      ρ_min_cap (fun k => lt_min (hρb_pos k) (env.hρtrap_pos k))
      (hZb_cl.union env.hUinner_open.isClosed_compl)
      (fun l x hx _ hmem => hmem.elim (Set.disjoint_left.mp (hZb_whit l) ⟨x, rfl⟩)
        fun hnot => hnot (env.hUinner_covers l x hx))
  let Z_exact : Set M := ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m
  let Z_caps : Set M := ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
    Set.range (Qv.capSmooth m c).disc.framing
  have hClear_Zbase : P1AStage4Stage1Clear ε Z_base S1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hBaseCaps⟩
    · intro x
      have hk := hkind x.1 x.2.1
      cases h : S1.kind x.1 x.2.1 with
      | localFill => have hx := x.2.2; simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, h] at hx
      | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
        rw [h] at hk; obtain ⟨hα0, hαle, hα200, _, hρ8, _, _, _, _⟩ := hk
        obtain ⟨hl, _, hαe, hρe⟩ := S1.parTorus_eq_of_kind x.1 x.2.1 h x.2.2
        have h_cap_eq : ∀ {l₁ l₂ : Qv.Q.S.κ} (_ : l₁ = l₂)
            (hg1 : 1 = (Qv.Q.transverseSurface l₁).body.genus)
            (hg2 : 1 = (Qv.Q.transverseSurface l₂).body.genus),
            (⟨l₁, Sum.inl ((0 : Fin 1).cast hg1)⟩ : SwarmV5.SwarmV4CapLabel Qv) =
              ⟨l₂, Sum.inl ((0 : Fin 1).cast hg2)⟩ ∧
            (⟨l₁, Sum.inr ((0 : Fin 1).cast hg1)⟩ : SwarmV5.SwarmV4CapLabel Qv) =
              ⟨l₂, Sum.inr ((0 : Fin 1).cast hg2)⟩ := by
          rintro l₁ _ rfl hg1 hg2; exact ⟨rfl, rfl⟩
        obtain ⟨hcapA, hcapB⟩ := h_cap_eq hl (Qv.Q.genus_one _).symm (Qv.Q.genus_one l).symm
        dsimp only; rw [hαe, hρe, hcapA, hcapB]
        have h8 : 8 * α < min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
            (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) := by
          dsimp only [α_cap] at hαle; linarith [lt_min (hε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
            (hε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)]
        exact ⟨hα0, hα200, hρ8, by rw [abs_of_pos (by linarith)]; exact h8.trans_le (min_le_left _ _),
          by rw [abs_neg, abs_of_pos (by linarith)]; exact h8.trans_le (min_le_right _ _)⟩
    · intro k l j
      have hk := hkind l j
      cases h : S1.kind l j with
      | localFill => rw [h] at hk; exact hk.2.mono_right (((subset_iUnion _ k).trans subset_union_right).trans subset_union_left)
      | parallelTorus => rw [h] at hk; exact hk.2.2.2.2.2.2.1.mono_right (subset_iUnion _ k)
    · intro k j
      have hk := hkind k j
      have hsub_u : Z_exact ∪ Z_caps ⊆ Z_stage1 ∪ Z_exact ∪ Z_caps :=
        union_subset (subset_union_right.trans subset_union_left) subset_union_right
      cases h : S1.kind k j with
      | localFill => rw [h] at hk; exact ⟨hk.1.mono_right hsub_u, hk.2.mono_right hsub_u⟩
      | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
        rw [h] at hk; obtain ⟨hα0, _, hα200, _, hρ8, ⟨K_n, hKn_cpt, hsub, hKn_disj, _⟩, _, hFor, _⟩ := hk
        exact ⟨hα0, hα200, hρ8, ⟨K_n, hKn_cpt, hsub, hKn_disj.mono_right hsub_u⟩, hFor⟩
    · intro k j
      have hk := hkind k j
      have hsub : Z_base ∪ Z_exact ∪ Z_caps ⊆ Z_stage1 ∪ Z_exact ∪ Z_caps :=
        Set.union_subset_union_left _ (Set.union_subset_union_left _ Set.subset_union_left)
      cases h : S1.kind k j with
      | localFill => rw [h] at hk; exact ⟨hk.1.mono_right hsub, hk.2.mono_right hsub⟩
      | parallelTorus =>
        rw [h] at hk; obtain ⟨_, _, _, _, _, ⟨K_n, hKn_cpt, hsub_t, hKn_disj, _⟩, _, _, _⟩ := hk
        exact ⟨K_n, hKn_cpt, hsub_t, hKn_disj.mono_right hsub⟩
    · intro k
      have hbase_sub : S1.B.swarmRetainedBase S1.ρ k ⊆
          ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (S1.ρ k).1 (S1.B.a k)) '' (handleToEuc4 '' Set.univ) := by
        rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, trivial, rfl⟩, rfl⟩
      exact (hAvoid_base k (S1.B.a k) (S1.ρ k).1 ((le_max_left _ _).trans (ha_ge k)) (S1.B.a_room k).2
        (S1.ρ k).2.1 ((hρ_le k).trans (min_le_left _ _)) ((S1.ρ k).2.2.trans (S1.B.base k).ρmax_le)).mono_left hbase_sub
  have hExt_clear : V0Stage1ExtClear S1 := fun k j => by
    have hk := hkind k j
    cases h : S1.kind k j with
    | localFill => trivial
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [h] at hk; exact sub24Neck_exists_eps_ext_of_extEq hk.2.2.2.2.2.2.2.2
  have hSplit_Zbase : V0Stage1NeckSplit516 Z_base S1 := fun k j => by
    have hk := hkind k j
    cases h : S1.kind k j with
    | localFill => trivial
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [h] at hk; obtain ⟨_, _, _, _, _, ⟨K_n, hKn_cpt, _, hKn_disj, hKn_split⟩, _, _, _⟩ := hk
      exact ⟨K_n, hKn_cpt, hKn_disj.mono_right
        (Set.union_subset_union_left _ (Set.union_subset_union_left _ Set.subset_union_left)), hKn_split⟩
  have hClearV3_CL : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 :=
    ⟨⟨extra05E_stage1Clear_mono_Z Set.subset_union_left hClear_Zbase,
      hExt_clear, v0Stage1NeckSplit516_mono_Z Set.subset_union_left hSplit_Zbase,
      ownProbe, fun m => (hClear_Zbase.2.2.2.2.1 m).mono_right (Set.subset_union_right.trans Set.subset_union_right)⟩,
      hClosedLoc⟩
  have hResidual_sub : cdx24BodyClearResidual S1 ⊆
      (⋃ p : Sub24NeckDpSet Qv, env.dp.dpBox p (env.dp.r_p p)) ∪
      (⋃ l : Qv.Q.S.κ, sub24NeckPolarBoxAt Qv l (cliffR0 ^ 2 + env.δ_box l) (env.θ_box l)) ∪
      (⋃ l : Qv.Q.S.κ, sub24NeckTout Qv l (env.r_W l) (env.a_band l) (sub24NeckAOut Qv env.dp env.δ_box l)) := by
    rintro y ((hLoc | hRet) | hNeck)
    · rcases Set.mem_iUnion.mp hLoc with ⟨k, hk⟩
      rcases Set.mem_iUnion.mp hk with ⟨j, hj⟩
      have hkj := hkind k j
      cases h : S1.kind k j with
      | parallelTorus => simp [h] at hj
      | localFill =>
        simp only [h] at hj hkj
        have hyU : y ∈ env.U_inner := by
          by_contra hnot
          exact Set.disjoint_left.mp hkj.1 hj (Or.inl (Or.inl (Or.inr hnot)))
        exact env.hUinner_sub hyU
    · rcases Set.mem_iUnion.mp hRet with ⟨l, _, ⟨p, _, rfl⟩, rfl⟩
      change (Qv.Q.S.whitney l).extMap (preparedThinMap (S1.ρ l).1 (S1.B.a l) (euc2ProdToEuc4 (p.1.1, p.2.1))) ∈ _
      have ha_le : env.a_band l ≤ S1.B.a l := (le_max_right _ _).trans (ha_ge l)
      have hρ_le_trap : (S1.ρ l).1 ≤ env.ρ_trap l := (hρ_le l).trans (min_le_right _ _)
      have hρ_le_rW : (S1.ρ l).1 ≤ env.r_W l := hρ_le_trap.trans (env.hρtrap_le l)
      by_cases huA : p.1.1 ∈ sub24NeckAOut Qv env.dp env.δ_box l
      · obtain ⟨v', hEq⟩ := sub24Neck_preparedThinMap_mem_tube
          (S1.ρ l).2.1 hρ_le_rW (env.hrW_le1 l) ha_le (S1.B.a_room l).2 p
        right; refine Set.mem_iUnion.mpr ⟨l, euc2ProdToEuc4 (p.1.1, v'.1), ⟨(p.1.1, v'.1), ⟨huA, v'.2⟩, rfl⟩, ?_⟩
        change (Qv.Q.S.whitney l).extMap (preparedThinMap (env.r_W l) (env.a_band l) (handleToEuc4 (p.1, v'))) = _
        rw [← hEq]; rfl
      · have hu_lt_a : ‖p.1.1‖ < env.a_band l := by
          have hbad : p.1.1 ∈ (⋃ q : Sub24NeckDpSet Qv,
              (if env.dp.k₁ q = l then Metric.ball (env.dp.x₁ q).1 ((7 / 8 : ℝ) * env.dp.r_p q) else ∅) ∪
              (if env.dp.l₁ q = l then Metric.ball (env.dp.y₁ q).1 ((7 / 8 : ℝ) * env.dp.r_p q) else ∅)) ∪
            (env.D_ext l).φ '' Metric.ball (0 : Euc 2) (Real.sqrt (cliffR0 ^ 2 + (3 / 4 : ℝ) * env.δ_box l) / env.r_ext l) := by
            by_contra hnot; exact huA ⟨p.1.2, hnot⟩
          rcases hbad with hDp | ⟨w, hw, hwEq⟩
          · rcases Set.mem_iUnion.mp hDp with ⟨q, h1 | h2⟩
            · split_ifs at h1 with hk
              · have h := mem_ball_zero_iff.mp ((env.ha_dpBall q).1 (Metric.ball_subset_closedBall
                  (Metric.ball_subset_ball (by linarith [env.dp.hrp_pos q]) h1)))
                rwa [hk] at h
              · exact h1.elim
            · split_ifs at h2 with hl
              · have h := mem_ball_zero_iff.mp ((env.ha_dpBall q).2 (Metric.ball_subset_closedBall
                  (Metric.ball_subset_ball (by linarith [env.dp.hrp_pos q]) h2)))
                rwa [hl] at h
              · exact h2.elim
          · have hr0 : 0 < env.r_ext l := cliffR0_pos.trans (env.hrgt l)
            have hρ1 : Real.sqrt (cliffR0 ^ 2 + (3 / 4 : ℝ) * env.δ_box l) / env.r_ext l ≤ 1 :=
              (div_le_one hr0).mpr (by rw [← Real.sqrt_sq hr0.le]; exact Real.sqrt_le_sqrt (by linarith [env.h2δ_le l, env.hδ0 l]))
            have hw1 : w ∈ Metric.closedBall (0 : Euc 2) 1 := Metric.ball_subset_closedBall (Metric.ball_subset_ball hρ1 hw)
            linarith [mem_ball_zero_iff.mp (env.hD_sub l ⟨w, hw1, hwEq⟩), (env.ha_bounds l).1]
        rw [preparedThinMap_product_eq_v3,
          thinNormalScale_eq_rho (by linarith [(S1.B.a_room l).2]) (by linarith)]
        let v' : Euc 2 := ((S1.ρ l).1 / env.ρ_trap l) • p.2.1
        have hv' : v' ∈ ClosedD2 := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg (S1.ρ l).2.1.le (env.hρtrap_pos l).le)]
          have hdiv : (S1.ρ l).1 / env.ρ_trap l ≤ 1 := (div_le_one (env.hρtrap_pos l)).mpr hρ_le_trap
          nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]
        have hsm : env.ρ_trap l • v' = (S1.ρ l).1 • p.2.1 := by
          dsimp only [v']; rw [smul_smul, mul_div_cancel₀ _ (env.hρtrap_pos l).ne']
        rw [← hsm]
        rcases env.hTrap_inner l p.1 huA v' hv' with hDp | hPol
        · left; left; rcases Set.mem_iUnion.mp hDp with ⟨q, z, ⟨⟨u', w'⟩, ⟨hu', hw'⟩, rfl⟩, hzEq⟩
          exact Set.mem_iUnion.mpr ⟨q, _, ⟨(u', w'), ⟨Metric.ball_subset_closedBall hu', Metric.ball_subset_closedBall hw'⟩, rfl⟩, hzEq⟩
        · left; right; rcases hPol with ⟨z, hz, hzEq⟩
          exact Set.mem_iUnion.mpr ⟨l, z, ⟨hz.1, hz.2.1.le, hz.2.2.le⟩, hzEq⟩
    · rcases Set.mem_iUnion.mp hNeck with ⟨⟨k, ⟨j, hp⟩⟩, z, hz, rfl⟩
      have hkj := hkind k j
      cases h : S1.kind k j with
      | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, h] at hp
      | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
        rw [h] at hkj; obtain ⟨_, _, _, _, _, ⟨K_n, _, _, hKn_disj, hKn_split⟩, _, _, _⟩ := hkj
        have hyKn : (S1.t k).torusMap j z ∈ K_n := (hKn_split z hz.1).1 hz.2
        have hyU : (S1.t k).torusMap j z ∈ env.U_inner := by
          by_contra hnot
          exact Set.disjoint_left.mp hKn_disj hyKn (Or.inl (Or.inl (Or.inr hnot)))
        exact env.hUinner_sub hyU
  have hClr_oc := extra05E_stage1Clear_mono_Z (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)) hClear_Zbase
  have hClr_pr := extra05E_stage1Clear_mono_Z (Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left)) hClear_Zbase
  have hClr_ang := extra05E_stage1Clear_mono_Z (Set.subset_union_left.trans Set.subset_union_right) hClear_Zbase
  have hS1 : F3S2Stage1ClearHyp outCaps.toF3S2.clean ε S1 := {
    par_bounds := hClr_oc.1, tor_exact_clear := hClr_oc.2.1, kind_clear := hClr_oc.2.2.1
    extra_clear := hClr_oc.2.2.2.1, retained_disj_outCaps := hClr_oc.2.2.2.2.1
    retained_disj_origCaps := hClr_oc.2.2.2.2.2
  }
  have hSph_props (m : Qv.Q.S.κ) := env.sphZExtra_props hFull outCaps probe ownProbe m
  obtain ⟨sph⟩ := s24c_exists_round1Spheres_all Qv hLift hFull outCaps probe S1 hS1
    hClr_pr.2.2.2.2.1 hClr_ang.2.2.2.1 env.sphZExtra
    (fun m => (hSph_props m).1) (fun m => (hSph_props m).2.1)
    (fun m => (hSph_props m).2.2.1) (fun m => (hSph_props m).2.2.2)
  exact ⟨{
    env := env
    S1 := S1
    hClear_Zbase := hClear_Zbase
    hClearV3_CL := hClearV3_CL
    hResidual_sub := hResidual_sub
    sph := sph
  }⟩

end TrappedStage1Main

#print axioms sub24NeckZBase_props
#print axioms Sub24NeckEnvelope.sphZExtra_props
#print axioms sub24Neck_exists_trapped_stage1

end Poincare4DModern.Core
