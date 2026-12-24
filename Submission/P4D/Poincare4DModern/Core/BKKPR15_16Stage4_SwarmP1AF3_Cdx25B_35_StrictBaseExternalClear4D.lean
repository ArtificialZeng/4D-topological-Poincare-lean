import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_33_RelativeBaseAnnulus4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_02B_FirstSphereFactory4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_02A_Stage1ClosedLocalFillRaw4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Closed local-fill disks and the required collar pieces can touch the boundary
of the retained base. They are nevertheless absent from strict base
patches for the ClosedLoc handoff. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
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

def cdx25B_allLocalAndCollar (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) : Set M :=
  (⋃ l : Qv.Q.S.κ, ⋃ j : {j : Fin (S1.C l).g // ¬ S1.isParTorus l j},
    (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
      ‖(p.1 : Euc 2) - (S1.C l).u j.1‖ ≤ (S1.δ l).1 j.1})) ∪
    ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf ∪
      ⋃ l : {l : Qv.Q.S.κ // l ≠ k}, Set.range (Qv.Q.S.outerCollar l.1).collarMap)

lemma cdx25B_allLocalAndCollar_closed (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) :
    IsClosed (cdx25B_allLocalAndCollar S1 k) := by
  have : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  exact (sub24_isClosed_allLocalFillClosed S1).union
    ((isCompact_outerCollarClosedHalf.image (Qv.Q.S.outerCollar k).isEmbedding.continuous).isClosed.union
      ((Qv.Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
        (isCompact_range (Qv.Q.S.outerCollar l.1).isEmbedding.continuous).isClosed))

set_option maxHeartbeats 1200000 in
/-- Every strict-retained product patch, including its closed normal
boundary, avoids all local-fill closed disks, foreign collars and the own closed half-collar under ClosedLoc. -/
theorem cdx25B_strict_base_clear_localAndCollar
    (hCL : V0Stage1ClosedLocalFillClear S1) (k : Qv.Q.S.κ)
    (u v : Euc 2) (hu : u ∈ cdx25B_strictBase S1 k) (hv : ‖v‖ ≤ 1) :
    (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u,v)) ∉ cdx25B_allLocalAndCollar S1 k := by
  let p : StandardHandle := (⟨u,mem_closedBall_zero_iff.mpr hu.1.le⟩,⟨v,mem_closedBall_zero_iff.mpr hv⟩)
  let F := (S1.B.base k).F (S1.ρ k)
  have hRet : F (euc2ProdToEuc4 (u,v)) ∈ S1.B.swarmRetainedBase S1.ρ k :=
    ⟨handleToEuc4 p,⟨p,fun j => (hu.2 j).le,rfl⟩,rfl⟩
  have hT : F (euc2ProdToEuc4 (u,v)) ∈ (S1.T k).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq]; exact Or.inl hRet
  intro h
  rcases h with h | h
  · obtain ⟨l,hl'⟩ := mem_iUnion.mp h
    obtain ⟨⟨j,hlj⟩,hz⟩ := mem_iUnion.mp hl'
    by_cases hl : l = k
    · subst l
      rcases hz with ⟨_,⟨q,hq,rfl⟩,he⟩
      by_cases ht : ‖(q.1 : Euc 2)-(S1.C k).u j‖ < (S1.δ k).1 j
      · exact Set.disjoint_left.mp (hCL.hLoc_disj_ret k j hlj)
          ⟨handleToEuc4 q,⟨q,ht,rfl⟩,he⟩ hRet
      · have heq : ‖(q.1 : Euc 2)-(S1.C k).u j‖ = (S1.δ k).1 j :=
          le_antisymm hq (not_lt.mp ht)
        have hqret : ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖(q.1 : Euc 2)-(S1.C k).u m‖ := by
          intro m
          by_cases hm : m = j
          · rw [hm,heq]
          · have hg := (S1.C k).size_gap (S1.δ k) (Ne.symm hm)
            have htri := norm_add_le ((S1.C k).u j-q.1.1) (q.1.1-(S1.C k).u m)
            rw [sub_add_sub_cancel,norm_sub_rev ((S1.C k).u j) q.1.1,heq] at htri
            linarith
        have hpq := ((S1.B.base k).chartOK (S1.ρ k)).2.2.2.2.1
          ⟨q,hqret,rfl⟩ ⟨p,fun m => (hu.2 m).le,rfl⟩ he
        have he' := congrArg (fun z => (euc4ToEuc2Prod z).1) hpq
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1,q.2.1))).1 =
          (euc4ToEuc2Prod (euc2ProdToEuc4 (u,v))).1 at he'
        rw [euc4ToEuc2Prod_euc2ProdToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4] at he'
        have he'' : (q.1 : Euc 2) = u := he'
        rw [he''] at heq
        exact (ne_of_gt (hu.2 j)) heq
    · exact Set.disjoint_left.mp (hCL.hLoc_disj_foreign_stage1 l j k hlj (Ne.symm hl)) hz hT
  · rcases h with hOwn | hForeign
    · exact (((S1.B.base k).collarOK (S1.ρ k).1 (S1.ρ k).2.1 (S1.ρ k).2.2).1 p hu.1) hOwn
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hForeign
      exact (((S1.B.base k).collarOK (S1.ρ k).1 (S1.ρ k).2.1 (S1.ρ k).2.2).2 l.1 (Ne.symm l.2) p) hl

/-- Same strict patch clearance after the actual sphere straightening. -/
lemma cdx25B_straightened_strict_clear_localAndCollar
    (hCL : V0Stage1ClosedLocalFillClear S1) {Z : Set M} {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphere Qv hLift S1 sep Z k)
    (u v : Euc 2) (hu : u ∈ cdx25B_strictBase S1 k) (hv : ‖v‖ ≤ 1) :
    ((S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv)
      (euc2ProdToEuc4 (u,v)) ∉ cdx25B_allLocalAndCollar S1 k := by
  have hu' := cdx25B_straightening_strict Sph hu.1 hu.2 (v := v)
  change (S1.B.base k).F (S1.ρ k) (Sph.Φ_str.toEquiv (euc2ProdToEuc4 (u,v))) ∉ _
  rw [cdx25B_normal_preserving_apply Sph.Φ_str Sph.hΦ_snd]
  exact cdx25B_strict_base_clear_localAndCollar hCL k _ v hu' hv


/-- The inner half of the own outer collar actually lies in the
retained base: its overlap coordinates have base norm at least one
half, beyond every puncture, and the normal taper is saturated there.
Thus avoiding the Stage-1 thickening upgrades the half-collar
clearance to full own-collar clearance. -/
lemma cdx25B_ownCollar_sub_half_union_retained
    (k : Qv.Q.S.κ) :
    Set.range (Qv.Q.S.outerCollar k).collarMap ⊆
      (Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf ∪
        S1.B.swarmRetainedBase S1.ρ k := by
  rintro _ ⟨p,rfl⟩
  by_cases hp : (1/2:ℝ) ≤ ‖(p.1.1 : Euc 2)‖
  · exact Or.inl ⟨p,hp,rfl⟩
  · let q : StandardHandle := preparedInnerHandle p (le_of_not_ge hp)
    have hq : (1/2:ℝ) ≤ ‖(q.1 : Euc 2)‖ := by
      change (1/2 : ℝ) ≤ ‖(2 : ℝ) • (p.1.1 : Euc 2)‖
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      have h := p.2
      change (1/4:ℝ) ≤ ‖(p.1.1 : Euc 2)‖ at h
      linarith
    have hret (j : Fin (S1.C k).g) : (S1.δ k).1 j ≤ ‖(q.1 : Euc 2)-(S1.C k).u j‖ := by
      have htri := norm_add_le ((q.1 : Euc 2)-(S1.C k).u j) ((S1.C k).u j)
      rw [sub_add_cancel] at htri
      linarith [(S1.C k).size_half (S1.δ k) j]
    right
    refine ⟨handleToEuc4 q,⟨q,hret,rfl⟩,?_⟩
    rw [Qv.Q.inner_match k p (le_of_not_ge hp)]
    change (Qv.Q.S.whitney k).extMap (preparedThinMap (S1.ρ k).1 (S1.B.a k)
      (euc2ProdToEuc4 (q.1.1,q.2.1))) = (Qv.Q.S.whitney k).framing q
    rw [preparedThinMap_product_eq_v3,thinNormalScale_eq_one
      (by linarith [(S1.B.a_room k).2] : 2*S1.B.a k < 1)
      (by linarith [(S1.B.a_room k).2] :
        (1+2*S1.B.a k)/2 ≤ 2*‖(q.1 : Euc 2)‖),one_smul]
    exact (Qv.Q.S.whitney k).extMap_eq q

/-- All full outer collars are avoided once the whole Stage-1 family
and the strict-patch collar obstacles are avoided. -/
theorem cdx25B_clear_all_collars_of_stage1
    {A : Set M} (k : Qv.Q.S.κ)
    (hStage : Disjoint A (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening))
    (hLocal : Disjoint A (cdx25B_allLocalAndCollar S1 k)) :
    Disjoint A (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) := by
  refine disjoint_iUnion_right.mpr fun l => ?_
  by_cases he : l = k
  · subst l
    have hRet : Disjoint A (S1.B.swarmRetainedBase S1.ρ k) :=
      (hStage.mono_right (Set.subset_iUnion (fun l : Qv.Q.S.κ => (S1.T l).stage.toThickened.thickening) k)).mono_right
        (by rw [S1.stage1_thickening_eq]; exact subset_union_left)
    exact (Disjoint.union_right (hLocal.mono_right (subset_union_left.trans subset_union_right)) hRet).mono_right
      (cdx25B_ownCollar_sub_half_union_retained (S1 := S1) k)
  · exact hLocal.mono_right ((Set.subset_iUnion (fun m : {l : Qv.Q.S.κ // l ≠ k} =>
      Set.range (Qv.Q.S.outerCollar m.1).collarMap) ⟨l,he⟩).trans
      (subset_union_right.trans subset_union_right))

end
#print axioms cdx25B_ownCollar_sub_half_union_retained
#print axioms cdx25B_clear_all_collars_of_stage1
#print axioms cdx25B_allLocalAndCollar_closed
#print axioms cdx25B_strict_base_clear_localAndCollar
#print axioms cdx25B_straightened_strict_clear_localAndCollar
end Poincare4DModern.Core
