import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_JointCoreEntryClosure4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_44_CarrierBaseAnnulus4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The actual wide body clears the retained base without any literal-body
conversion. Strict patches also avoid the actual local-fill grope carriers
using only the open local-fill data in the original Stage-1 handoff. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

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


theorem cdx25B_wide_body_clear_retained
    (B : CdxUltra25WideBodyData GN) (l : Qv.Q.S.κ) :
    Disjoint (⋃ x, (B.branch x).bodyEnv) (S1.B.swarmRetainedBase S1.ρ l) := by
  refine disjoint_iUnion_left.mpr fun x => ?_
  have hret_sub : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq]; exact subset_union_left
  by_cases hl : l = x.1
  · subst l
    let E := B.branch x
    rw [E.hBody_eq]
    refine Disjoint.union_left ?_ (disjoint_iUnion_left.mpr fun j => (E.htor_lower j).mono_right hret_sub)
    rw [Set.disjoint_left]
    rintro _ ⟨p,hp,rfl⟩ hr
    by_cases hopen : (p.1 : Euc 2) ∈ OpenD2
    · exact Set.disjoint_left.mp E.hC_open_lower ⟨p,⟨hopen,hp⟩,rfl⟩ (hret_sub hr)
    · have hn1 : ‖(p.1 : Euc 2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
          (le_of_not_gt fun h => hopen (mem_ball_zero_iff.mpr h))
      let q : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr hn1⟩
      have hbdy : E.C'.disc.framing p = (s2bParBdry x).map q := E.C'.disc.agrees_boundary q
      rw [hbdy] at hr
      exact Set.disjoint_left.mp (cdx25B_parBdry_disj_retBase (sep := sep) x) ⟨q,rfl⟩ hr
  · exact ((B.branch x).hBody_clear_foreign_stage1 l hl).mono_right hret_sub

end Pointwise

section External
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

def cdx25B_carrierLocalAndCollar (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) : Set M :=
  s2bLocalFillGropeUnion S1 ∪
    ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf ∪
      ⋃ l : {l : Qv.Q.S.κ // l ≠ k}, Set.range (Qv.Q.S.outerCollar l.1).collarMap)

lemma cdx25B_carrierLocalAndCollar_closed (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) : IsClosed (cdx25B_carrierLocalAndCollar S1 k) := by
  have : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  exact (s2bLocalFillGropeUnion_isClosed S1).union
    ((isCompact_outerCollarClosedHalf.image (Qv.Q.S.outerCollar k).isEmbedding.continuous).isClosed.union
      ((Qv.Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
        (isCompact_range (Qv.Q.S.outerCollar l.1).isEmbedding.continuous).isClosed))

theorem cdx25B_retained_clear_local_carriers
    (k : Qv.Q.S.κ) :
    Disjoint (S1.B.swarmRetainedBase S1.ρ k) (s2bLocalFillGropeUnion S1) := by
  rw [Set.disjoint_left]
  intro y hy hLocal
  obtain ⟨⟨l,j⟩,hj⟩ := mem_iUnion.mp hLocal
  cases hk : S1.kind l j with
  | parallelTorus => simp [hk] at hj
  | localFill _ fill _ hret _ _ _ _ =>
    simp only [hk] at hj
    have hsub := (union_subset fill.hGA_sub fill.hGB_sub) hj
    by_cases hl : l = k
    · subst k
      exact Set.disjoint_left.mp hret hsub hy
    · have hf := S1.localFill_disj_foreign_stage1 l k hl j
      rw [hk] at hf
      exact Set.disjoint_left.mp hf hsub (Or.inl hy)

theorem cdx25B_strict_carrier_patch_clear
    (k : Qv.Q.S.κ) (u v : Euc 2)
    (hu : u ∈ cdx25B_strictBase S1 k) (hv : ‖v‖ ≤ 1) :
    (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u,v)) ∉ cdx25B_carrierLocalAndCollar S1 k := by
  let p : StandardHandle := (⟨u,mem_closedBall_zero_iff.mpr hu.1.le⟩,⟨v,mem_closedBall_zero_iff.mpr hv⟩)
  let F := (S1.B.base k).F (S1.ρ k)
  have hRet : F (euc2ProdToEuc4 (u,v)) ∈ S1.B.swarmRetainedBase S1.ρ k :=
    ⟨handleToEuc4 p,⟨p,fun j => (hu.2 j).le,rfl⟩,rfl⟩
  intro h
  rcases h with hLoc | hCol
  · exact Set.disjoint_left.mp (cdx25B_retained_clear_local_carriers (S1 := S1) k) hRet hLoc
  · rcases hCol with hOwn | hForeign
    · exact (((S1.B.base k).collarOK (S1.ρ k).1 (S1.ρ k).2.1 (S1.ρ k).2.2).1 p hu.1) hOwn
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hForeign
      exact (((S1.B.base k).collarOK (S1.ρ k).1 (S1.ρ k).2.1 (S1.ρ k).2.2).2 l.1 (Ne.symm l.2) p) hl

theorem cdx25B_straight_carrier_patch_clear
    {Z : Set M} {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphere Qv hLift S1 sep Z k)
    (u v : Euc 2) (hu : u ∈ cdx25B_strictBase S1 k) (hv : ‖v‖ ≤ 1) :
    ((S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv)
      (euc2ProdToEuc4 (u,v)) ∉ cdx25B_carrierLocalAndCollar S1 k := by
  have hu' := cdx25B_straightening_strict Sph hu.1 hu.2 (v := v)
  change (S1.B.base k).F (S1.ρ k) (Sph.Φ_str.toEquiv (euc2ProdToEuc4 (u,v))) ∉ _
  rw [cdx25B_normal_preserving_apply Sph.Φ_str Sph.hΦ_snd]
  exact cdx25B_strict_carrier_patch_clear k _ v hu' hv

end External
#print axioms cdx25B_wide_body_clear_retained
#print axioms cdx25B_carrierLocalAndCollar_closed
#print axioms cdx25B_retained_clear_local_carriers
#print axioms cdx25B_strict_carrier_patch_clear
#print axioms cdx25B_straight_carrier_patch_clear
end Poincare4DModern.Core
