import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_76_WideNativeRadialExit4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Fixed obstacles at the full closed seam disk. The only excluded
carrier is the own Stage-1 thickening, which meets the seam itself. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private r2b_exactNeckAndSlab_isCompact from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_08B_ChildATubeClearAndEnv4D
section Pointwise
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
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



def cdx25B2_seamFixedObs
    (B : CdxUltra25WideBodyData GN) (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k) :
    Set M :=
  (cdx25B_carrierFixedObs (sep := sep) (⋃ y, (B.branch y).bodyEnv) k ∪
    SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) ∪
    cdx25B_carrierLocalAndCollar S1 k ∪
    (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, (S1.T l.1).stage.toThickened.thickening) ∪
    Set.range Sph.D_sph.disc.framing

theorem cdx25B2_seamFixedObs_closed
    (B : CdxUltra25WideBodyData GN) (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    IsClosed (cdx25B2_seamFixedObs B k Sph) := by
  unfold cdx25B2_seamFixedObs
  exact (((((cdx25B_carrierFixedObs_closed (⋃ y, (B.branch y).bodyEnv) k
    B.hBody_union_cl hFull).union (r2b_exactNeckAndSlab_isCompact Qv k).isClosed).union
    (cdx25B_carrierLocalAndCollar_closed S1 k)).union
    (((s2b_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion
      fun l => (S1.T l.1).stage.toThickened.isCompact_thickening.isClosed)).union
    (isCompact_range Sph.D_sph.disc.framing.continuous).isClosed)

theorem cdx25B2_native_seam_disk_clear
    (B : CdxUltra25WideBodyData GN) (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (j : Fin (S1.C k).g) (z : BoundaryS1) :
    let a := (S1.C k).u j+(S1.δ k).1 j • z.1
    ∀ v : Euc 2, ‖v‖ ≤ 1 →
      (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (a,v)) ∉ cdx25B2_seamFixedObs B k Sph := by
  intro a v hv
  let F := (S1.B.base k).F (S1.ρ k)
  have hδ := (S1.C k).size_pos (S1.δ k)
  have hz := norm_eq_one_of_boundaryS1 z
  have ha_dist : ‖a-(S1.C k).u j‖ = (S1.δ k).1 j := by
    dsimp [a]
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (hδ j).le,hz,mul_one]
  have ha1 : ‖a‖ < 1 := by
    calc
      ‖a‖ ≤ ‖(S1.C k).u j‖ + ‖(S1.δ k).1 j • z.1‖ := norm_add_le _ _
      _ = ‖(S1.C k).u j‖+(S1.δ k).1 j := by
        rw [norm_smul,Real.norm_of_nonneg (hδ j).le,hz,mul_one]
      _ < 1 := by linarith [(S1.C k).size_half (S1.δ k) j]
  have haRet (l : Fin (S1.C k).g) : (S1.δ k).1 l ≤ ‖a-(S1.C k).u l‖ := by
    by_cases hl : l = j
    · subst l; exact ha_dist.ge
    · have hh := norm_add_le ((S1.C k).u j-a) (a-(S1.C k).u l)
      rw [sub_add_sub_cancel,show ‖(S1.C k).u j-a‖ = (S1.δ k).1 j by
        rw [norm_sub_rev,ha_dist]] at hh
      linarith [(S1.C k).size_gap (S1.δ k) (Ne.symm hl)]
  let p : StandardHandle := (⟨a,mem_closedBall_zero_iff.mpr ha1.le⟩,⟨v,mem_closedBall_zero_iff.mpr hv⟩)
  have hRet : F (euc2ProdToEuc4 (a,v)) ∈ S1.B.swarmRetainedBase S1.ρ k :=
    ⟨handleToEuc4 p,⟨p,haRet,rfl⟩,rfl⟩
  have hStage : F (euc2ProdToEuc4 (a,v)) ∈ (S1.T k).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq]
    exact Or.inl hRet
  have hNS (m : Qv.Q.S.κ) (hm : m ≠ k) :
      Disjoint (S1.B.swarmRetainedBase S1.ρ k) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
    sub25Seal_retBase_clear_foreignNeckSlab_of_clearV3 probe hClear m k hm
  have hFixed := cdx25B_carrierFixedObs_clear (sep := sep) _ k
    (cdx25B_wide_body_clear_retained B k).symm hNS
  have hNotStrict : a ∉ cdx25B_strictBase S1 k := by
    intro h
    have hh := h.2 j
    rw [ha_dist] at hh
    exact lt_irrefl _ hh
  obtain ⟨own,hOwn⟩ := hClear.2.2.2
  obtain ⟨Φ,e,he,_,_,hΦout,hΦneck⟩ := own.exists_straightened_baseChart S1 hOwn k
  have hBox : Metric.closedBall (own.x₀ k).1 (3*own.δ₀ k) ⊆ cdx25B_strictBase S1 k := by
    intro u hu
    have hu' : ‖u-(own.x₀ k).1‖ ≤ 3*own.δ₀ k := by
      simpa [Metric.mem_closedBall,dist_eq_norm] using hu
    have hnorm : ‖u‖ ≤ ‖u-(own.x₀ k).1‖+‖(own.x₀ k).1‖ := by
      simpa using norm_add_le (u-(own.x₀ k).1) (own.x₀ k).1
    refine ⟨by linarith [own.hx₀_band k,Qv.Q.bandStart_lt_half k,own.hδ₀_pos k],fun l => ?_⟩
    have htri : ‖(own.x₀ k).1-(S1.C k).u l‖ ≤
        ‖(own.x₀ k).1-u‖+‖u-(S1.C k).u l‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le ((own.x₀ k).1-u) (u-(S1.C k).u l)
    rw [norm_sub_rev (own.x₀ k).1 u] at htri
    linarith [own.hx₀_punc k l,((S1.δ k).2 l).2,own.hδ₀_pos k]
  have hFix : Φ.toEquiv (euc2ProdToEuc4 (a,v)) = euc2ProdToEuc4 (a,v) :=
    hΦout a v (fun h => hNotStrict (hBox (Metric.ball_subset_closedBall h.1)))
  have hOwnNeck : F (euc2ProdToEuc4 (a,v)) ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k := by
    intro h
    have hEq := (hΦneck a v ha1.le (by linarith)).mp (by rwa [hFix])
    exact hNotStrict (hEq ▸ hBox (mem_closedBall_self (by positivity [own.hδ₀_pos k])))
  unfold cdx25B2_seamFixedObs
  rintro (((((h|h)|h)|h)|h))
  · exact Set.disjoint_left.mp hFixed hRet h
  · exact hOwnNeck h
  · rcases h with hLoc|hCol
    · exact Set.disjoint_left.mp (cdx25B_retained_clear_local_carriers (S1 := S1) k) hRet hLoc
    · rcases hCol with hOwnC|hForeign
      · exact (((S1.B.base k).collarOK (S1.ρ k).1 (S1.ρ k).2.1 (S1.ρ k).2.2).1 p ha1) hOwnC
      · obtain ⟨l,hl⟩ := mem_iUnion.mp hForeign
        exact (((S1.B.base k).collarOK (S1.ρ k).1 (S1.ρ k).2.1 (S1.ρ k).2.2).2 l.1 (Ne.symm l.2) p) hl
  · obtain ⟨l,hl⟩ := mem_iUnion.mp h
    exact Set.disjoint_left.mp (S1.stage1_pw (Ne.symm l.2)) hStage hl
  · exact Set.disjoint_left.mp (Sph.hFraming_disj_stage1 k) h hStage

#print axioms cdx25B2_seamFixedObs_closed
#print axioms cdx25B2_native_seam_disk_clear
end Pointwise
end Poincare4DModern.Core
