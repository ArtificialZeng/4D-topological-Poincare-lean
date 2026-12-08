import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_40_NativeSeamBox4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_49B2_JointChildAChildBBody4D

/-! Pointwise clearance and injectivity-domain helpers (`Cdx25B2_53B2A_ClearanceHelpers4D`)
extracted from `53B2` to keep every file strictly `< 600` lines:
1. `cdx25B2_not_mem_modelPuncturedTorus_of_gt1`
2. `cdx25B2_gt1_clear_stage1_of_fixed`
3. `cdx25B2_Kex_isClosed`
4. `cdx25B2_seamFixedObs_clear_direct_and_exact`
5. `cdx25B2_widePinchedA_exit_Vinj_margin` -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Any meridian-chart point with `1 < ‖v‖ < 2` lies outside `modelPuncturedTorus4D`. -/
lemma cdx25B2_not_mem_modelPuncturedTorus_of_gt1
    {α ψ : ℝ} {v : Euc 2} (h1 : 1 < ‖v‖) (h2 : ‖v‖ < 2) :
    s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∉ modelPuncturedTorus4D := by
  rintro ⟨⟨⟨θ₂, φ₂⟩, v₂⟩, _, hEq⟩
  have hvc (i : Fin 2) : |v i| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt h2
  have hI1 := (torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0])
    (by rw [norm_rotAngle2D, norm_torusBaseE0]) (hvc 0) (hvc 1)).2.2.1
  have hI2 := (torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 θ₂)
    (norm_eq_one_of_boundaryS1 φ₂) (mem_closedBall_zero_iff.mp v₂.2)).2.2
  simp only [s31cMerTubeChart4D_apply, s31cMerTubeTorusPt, Bool.false_eq_true, ↓reduceIte] at hEq
  change torusThickMap θ₂.1 φ₂.1 v₂.1 = torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v at hEq
  have hvEq : v = v₂.1 := by rw [← hI1, ← hEq]; exact hI2
  have := mem_closedBall_zero_iff.mp v₂.2; rw [← hvEq] at this; linarith

section Helpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

/-- Any point `z0 ∈ V.V_inj t \ modelPuncturedTorus4D` whose image clears `cdxUltra25_fixedShellObs`
automatically clears ALL Stage-1 thickened surfaces. -/
lemma cdx25B2_gt1_clear_stage1_of_fixed
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1)
    {z0 : Euc4} (hzV : z0 ∈ V.V_inj t) (hNotMod : z0 ∉ modelPuncturedTorus4D)
    (hNoFix : (S1.t t.1).torusMap t.2.1 z0 ∉ cdxUltra25_fixedShellObs sep t.1 t.2.1) :
    (S1.t t.1).torusMap t.2.1 z0 ∉ ⋃ l, (S1.T l).stage.toThickened.thickening := by
  intro hM; obtain ⟨l, hl⟩ := mem_iUnion.mp hM
  by_cases hlt : l = t.1
  · subst l; rw [S1.stage1_thickening_eq t.1] at hl
    rcases hl with hRet | hTors
    · exact hNoFix (Or.inl (Or.inl (Or.inl (Or.inr hRet))))
    · obtain ⟨i, w, hw, hEq⟩ := mem_iUnion.mp hTors
      by_cases hi : i = t.2.1
      · subst i; exact hNotMod (V.hVinj_inj t hzV (V.hMod_Vinj t hw) hEq.symm ▸ hw)
      · exact hNoFix (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, w, hw, hEq⟩))))))
  · exact hNoFix (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hlt⟩, hl⟩))))))))

/-- Closedness of `stage3WhitneyObstacle ∪ ⋃ m, swarmRound2ExactDualCore`. -/
lemma cdx25B2_Kex_isClosed (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) :
    IsClosed (stage3WhitneyObstacle P Qv.Q.S.F' ∪
      ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
  apply Qv.Q.S.isClosed_obstacleW.union
  simp_rw [cdx25B2_exactDualCore_eq (sep := sep)]
  rw [Set.iUnion_union_distrib]
  exact (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1.union
    (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
      fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)

/-- Upgrades `cdx25B2_seamFixedObs` + Stage-1 clearance to full `cdxUltra25_directChildCarrierObs`
and Whitney/exact-dual-core clearance. -/
lemma cdx25B2_seamFixedObs_clear_direct_and_exact
    (B : CdxUltra25WideBodyData GN) (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {S : Set M}
    (hSeamFix : Disjoint S (cdx25B2_seamFixedObs B k Sph))
    (hStage1 : Disjoint S (⋃ l, (S1.T l).stage.toThickened.thickening)) :
    Disjoint S (cdxUltra25_directChildCarrierObs B x ∪
      (stage3WhitneyObstacle P Qv.Q.S.F' ∪
        ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) := by
  have hCar : Disjoint S (cdxUltra25_directChildCarrierObs B x) := by
    unfold cdxUltra25_directChildCarrierObs
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      (hSeamFix.mono_right fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
      hStage1)
      (hSeamFix.mono_right fun _ h => Or.inl (Or.inl (Or.inr (Or.inl h)))))
      (hSeamFix.mono_right fun _ h => Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨x.1, Set.image_subset_range _ _ h⟩))))))
      (disjoint_iUnion_right.mpr fun l => hSeamFix.mono_right fun _ h =>
        Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨l.1, h⟩)))))
  have hK : Disjoint S (stage3WhitneyObstacle P Qv.Q.S.F' ∪
      ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
    refine Disjoint.union_right
      (hSeamFix.mono_right fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))
      (disjoint_iUnion_right.mpr fun m => ?_)
    rw [cdx25B2_exactDualCore_eq (sep := sep)]
    refine Disjoint.union_right ?_
      (hSeamFix.mono_right fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, Or.inr h⟩))))))
    by_cases hm : m = k
    · subst hm; exact hSeamFix.mono_right fun _ h => Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact hSeamFix.mono_right fun _ h =>
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨m, hm⟩, h⟩))))))
  exact hCar.union_right hK

/-- Compactness margin `a_vi > 0` ensuring every `w_ex ∈ swarmParTorusOpenDom` with
`‖torusThickInvV w_ex‖ ≤ 1 + d'` (`0 < d' ≤ a_vi`) maps under `cdxUltra25_widePinchedA` into `V_inj`. -/
lemma cdx25B2_widePinchedA_exit_Vinj_margin
    {τ φ s ε_s ε_t0 ε_t1 : ℝ} (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    {V_inj : Set Euc4} (hV_open : IsOpen V_inj)
    (hWideV : cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D ⊆ V_inj) :
    ∃ a_vi : ℝ, 0 < a_vi ∧
      ∀ {d' : ℝ}, 0 < d' → d' ≤ a_vi →
        ∀ w_ex ∈ swarmParTorusOpenDom, ‖torusThickInvV w_ex‖ ≤ 1 + d' →
          cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn w_ex ∈ V_inj := by
  let U_vi : Set Euc4 := swarmParTorusOpenDom ∩ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn ⁻¹' V_inj
  have hUvi_open : IsOpen U_vi :=
    (cdxUltra25_widePinchedA_smooth hp sgn).continuousOn.isOpen_inter_preimage
      isOpen_swarmParTorusOpenDom hV_open
  have hFull_Uvi : swarmFullThickTorus4D ⊆ U_vi :=
    fun z hz => ⟨swarmFullThickTorus4D_subset_openDom hz, hWideV ⟨z, hz, rfl⟩⟩
  obtain ⟨a_vi, havi0, havi_sub⟩ :=
    SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.exists_thickening_subset_open
      hUvi_open hFull_Uvi
  refine ⟨a_vi, havi0, fun {d'} hd'0 hd'_vi w_ex hw_dom hw_v => ?_⟩
  have hw_open : w_ex ∈ torusThickOpenDom := swarmParTorusOpenDom_subset_torusThickOpenDom hw_dom
  have hw_θn : ‖torusThickInvTheta w_ex‖ = 1 := by
    have hn1 : 0 < ‖(euc4ToEuc2Prod w_ex).1‖ := by linarith [hw_open.1]
    unfold torusThickInvTheta; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn1.le), inv_mul_cancel₀ hn1.ne']
  have hw_φn : ‖torusThickInvPhi w_ex‖ = 1 := by
    have hn2 : 0 < ‖(euc4ToEuc2Prod w_ex).2‖ := by linarith [hw_open.2.2.1]
    unfold torusThickInvPhi; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn2.le), inv_mul_cancel₀ hn2.ne']
  let Θ_w : BoundaryS1 := ⟨torusThickInvTheta w_ex, mem_sphere_zero_iff_norm.mpr hw_θn⟩
  let Φ_w : BoundaryS1 := ⟨torusThickInvPhi w_ex, mem_sphere_zero_iff_norm.mpr hw_φn⟩
  obtain ⟨v₀, hv₀, hDist⟩ := r2b_torusThickMap_dist_v_proj (θ := Θ_w) (φ := Φ_w) (e := d' / 2)
    (by linarith) (by linarith : ‖torusThickInvV w_ex‖ ≤ 1 + 2 * (d' / 2))
  have hw_eq : w_ex = torusThickMap Θ_w.1 Φ_w.1 (torusThickInvV w_ex) := (torusThickMap_torusThickInv hw_open).symm
  have hV0_full : torusThickMap Θ_w.1 Φ_w.1 v₀ ∈ swarmFullThickTorus4D :=
    ⟨((Θ_w, Φ_w), ⟨v₀, mem_closedBall_zero_iff.mpr hv₀⟩), trivial, rfl⟩
  exact (havi_sub (Metric.mem_thickening_iff.mpr ⟨_, hV0_full, by rw [hw_eq]; exact hDist.trans_lt (by linarith)⟩)).2

/-- Any point of `S1.B.swarmRetainedBase S1.ρ k` lies in `F_base '' (U_nat ∩ {‖p.2‖ ≤ 1 ∧ δ_j ≤ ‖p.1 - u_j‖})`. -/
lemma cdx25B2_retBase_elim_Unat
    {k : Qv.Q.S.κ} {U_nat : Set Euc4} {R_U : ℝ} (hRU : 1 ≤ R_U)
    (hUnat_sub : cdx25B_nativeRetProduct (S1 := S1) k R_U ⊆ U_nat)
    {pt : M} (hpt : pt ∈ S1.B.swarmRetainedBase S1.ρ k) :
    ∃ p ∈ U_nat, (S1.B.base k).F (S1.ρ k) p = pt ∧
      ‖(euc4ToEuc2Prod p).2‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖euc4FstCLM p - (S1.C k).u j‖ := by
  rcases hpt with ⟨_, ⟨ph, hphRet, rfl⟩, rfl⟩
  refine ⟨handleToEuc4 ph, hUnat_sub ⟨(ph.1.1, ph.2.1), ⟨⟨mem_closedBall_zero_iff.mp ph.1.2, hphRet⟩,
    mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp ph.2.2).trans hRU)⟩, rfl⟩, rfl, ?_, ?_⟩
  · simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp ph.2.2
  · intro j; simpa [handleToEuc4, euc4FstCLM_euc2ProdToEuc4] using hphRet j

end Helpers

#print axioms cdx25B2_not_mem_modelPuncturedTorus_of_gt1
#print axioms cdx25B2_gt1_clear_stage1_of_fixed
#print axioms cdx25B2_Kex_isClosed
#print axioms cdx25B2_seamFixedObs_clear_direct_and_exact
#print axioms cdx25B2_widePinchedA_exit_Vinj_margin
#print axioms cdx25B2_retBase_elim_Unat

end Poincare4DModern.Core
