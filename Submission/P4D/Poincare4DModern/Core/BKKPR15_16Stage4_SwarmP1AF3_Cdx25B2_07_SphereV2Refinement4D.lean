import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_06_UniformSphereCapThin4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_17_StraightenedBaseExterior4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_20_StrictBaseCollar4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Upgrade an actual localized punctured cap to the V2 interface by
uniform normal thinning. A clear compact center fiber suffices for
the entire V2 arrival cylinder. No pairing/sign reconstruction is needed
after thinning, since the global core function is fixed. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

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

def cdx25B2_sphereArrivalObs
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (Z_body : Set M) (k : Qv.Q.S.κ) : Set M :=
    (stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_body ∪
      ((⋃ l : {l : Qv.Q.S.κ // l ≠ k}, (S1.T l.1).stage.toThickened.thickening) ∪
        ⋃ j : Fin (S1.C k).g, (S1.t k).torusMap j '' modelPuncturedTorus4D) ∪
      (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) ∪
      s2bLocalFillGropeUnion S1 ∪
      (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))

lemma cdx25B2_exactDualCore_eq (m : Qv.Q.S.κ) :
    SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) =
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Set.range (sep.M_B1 m).disc.core := by
  apply subset_antisymm
  · rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)]
    exact union_subset_union_right _ (image_subset_range _ _)
  · refine union_subset ?_ ?_
    · rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)]
      exact subset_union_left
    · rintro _ ⟨u,rfl⟩
      exact Or.inr ⟨u,rfl⟩

lemma cdx25B2_sphereArrivalObs_closed
    {Z_body : Set M} (hBody : IsClosed Z_body) (k : Qv.Q.S.κ) :
    IsClosed (cdx25B2_sphereArrivalObs sep Z_body k) := by
  have : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hT : IsClosed ((⋃ l : {l : Qv.Q.S.κ // l ≠ k}, (S1.T l.1).stage.toThickened.thickening) ∪
      ⋃ j : Fin (S1.C k).g, (S1.t k).torusMap j '' modelPuncturedTorus4D) :=
    (((extra05E_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion
      (fun l => (S1.T l.1).stage.toThickened.isCompact_thickening.isClosed)).union
    (isClosed_iUnion_of_finite fun j =>
      (v0_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t k).htor_cd j).continuousOn.mono ((S1.t k).htor_dom j))).isClosed)
  have hCol : IsClosed (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) :=
    Qv.Q.S.outerCollar_lf.isClosed_iUnion
      (fun l => (isCompact_range (Qv.Q.S.outerCollar l).isEmbedding.continuous).isClosed)
  have hE : IsClosed (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
    simp_rw [cdx25B2_exactDualCore_eq (sep := sep)]
    rw [Set.iUnion_union_distrib]
    exact (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1.union
      (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
        (fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed))
  exact ((((Qv.Q.S.isClosed_obstacleW.union hBody).union hT).union hCol).union
    (s2bLocalFillGropeUnion_isClosed S1)).union hE

set_option maxHeartbeats 1800000 in
theorem cdx25B2_sphereV2_of_centerline
    {Z_body : Set M} (hBody : IsClosed Z_body) {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphere Qv hLift S1 sep Z_body k)
    (hHalfInj : InjOn Sph.D_sph.disc.core {u : ClosedD2 | 1/2 ≤ ‖(u : Euc 2)‖})
    (hHalfDisj : Disjoint
      (Sph.D_sph.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1/2})
      (Sph.D_sph.disc.core '' {u : ClosedD2 | 1/2 ≤ ‖(u : Euc 2)‖}))
    (hCenter : ∀ v : Euc 2, ‖v‖ ≤ 1+Sph.ε_punc →
      let y := ((S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv) (euc2ProdToEuc4 (Sph.x_hit.1,v))
      y ∈ (Qv.Q.cornerChart k).chart.imgOpenBall ∧ y ∉ cdx25B2_sphereArrivalObs sep Z_body k) :
    Nonempty (S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k) := by
  let F := (S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv
  let Z := cdx25B2_sphereArrivalObs sep Z_body k
  let W := (Qv.Q.cornerChart k).chart.imgOpenBall ∩ Zᶜ
  have hW : IsOpen W := (Qv.Q.cornerChart k).chart.isOpen_imgOpenBall.inter
    (cdx25B2_sphereArrivalObs_closed (sep := sep) hBody k).isOpen_compl
  obtain ⟨U,hU,hUsub,hFcd,hFbij,hFinj⟩ := Sph.hFstr_open_dom
  have hLine (v : Euc 2) (hv : ‖v‖ ≤ 1+Sph.ε_punc) :
      euc2ProdToEuc4 (Sph.x_hit.1,v) ∈ U ∧ F (euc2ProdToEuc4 (Sph.x_hit.1,v)) ∈ W := by
    refine ⟨hUsub ⟨(_, _),⟨⟨by linarith [Sph.hx_inner],fun j => (Sph.hx_ret j).le⟩,
      mem_closedBall_zero_iff.mpr (by linarith [Sph.hε_pos])⟩,rfl⟩,hCenter v hv⟩
  obtain ⟨ρ,hρ,hρbox,_,hCY⟩ :=
    cdx25B2_arrival_room hU hW hFcd.continuousOn Sph.x_hit.1 (1+Sph.ε_punc) hLine Sph.hr_str_pos
  obtain ⟨μ,hμ,hμ1,hμinj⟩ := cdx25B2_exists_thin_half_inj Sph.D_sph hHalfInj
  let c := min μ (ρ/Sph.ρ_punc)
  have hc : 0 < c := lt_min hμ (div_pos hρ Sph.hρ_pos)
  have hcμ : c ≤ μ := min_le_left _ _
  have hc1 : c ≤ 1 := hcμ.trans hμ1
  have hcρ : c*Sph.ρ_punc ≤ ρ :=
    (le_div_iff₀ Sph.hρ_pos).mp (min_le_right _ _)
  obtain ⟨b,D,hext,hb,hCore,hCoreMap,hRange,hOpen⟩ := cdx25B2_thin_sphere_cap Sph.D_sph hc hc1
  have hbEq (q : attachingRegion) : b.map q =
      F (euc2ProdToEuc4 (Sph.x_hit.1+(c*Sph.ρ_punc) • q.1.2.1,
        (1+Sph.ε_punc) • q.1.1.1)) := by
    rw [hb,Sph.hb_punc_eq]
    change F (euc2ProdToEuc4 (Sph.x_hit.1+Sph.ρ_punc • (c • q.1.2.1),
      (1+Sph.ε_punc) • q.1.1.1)) = _
    rw [smul_smul,mul_comm Sph.ρ_punc c]
  have hFin : D.disc.doublePoints.Finite := by
    unfold CInfFramedDisc.doublePoints
    rw [hCore]
    exact Sph.hFin
  let S : S31CSub25PuncturedDualSphere Qv hLift S1 sep Z_body k := {
    Sph with
    ρ_punc := c*Sph.ρ_punc
    hρ_pos := mul_pos hc Sph.hρ_pos
    hρ_lt_box := by linarith
    b_punc := b
    hb_punc_eq := hbEq
    D_sph := D
    hOpen_disj_innerShell := Sph.hOpen_disj_innerShell.mono_left hOpen
    hFin := hFin
    hFraming_sub := hRange.trans Sph.hFraming_sub
    hFraming_disj_stage1 := fun l => (Sph.hFraming_disj_stage1 l).mono_left hRange
    hFraming_disj_body := Sph.hFraming_disj_body.mono_left hRange
    hFraming_disj_localFill := fun l j h => (Sph.hFraming_disj_localFill l j h).mono_left hRange
    hFraming_disj_collar := fun l => (Sph.hFraming_disj_collar l).mono_left hRange
    hCore_clear_capBdy := fun m => by rw [hCore]; exact Sph.hCore_clear_capBdy m
    hCore_clear_neckSlab := fun m => by rw [hCore]; exact Sph.hCore_clear_neckSlab m
    hHit_inner := by rw [hCore]; exact Sph.hHit_inner
    hHit_transv := by rw [hCore,hCoreMap]; exact Sph.hHit_transv
    hPair := by rw [hCore,hCoreMap]; exact Sph.hPair }
  have hCyl (u v : Euc 2) (hu : u ∈ Metric.closedBall Sph.x_hit.1 (c*Sph.ρ_punc))
      (hv : ‖v‖ ≤ 1+Sph.ε_punc) : F (euc2ProdToEuc4 (u,v)) ∈ W :=
    hCY ⟨_,⟨(u,v),⟨Metric.closedBall_subset_closedBall hcρ hu,mem_closedBall_zero_iff.mpr hv⟩,rfl⟩,rfl⟩
  refine ⟨{
    toS31CSub25PuncturedDualSphere := S
    hCollar_inj := ?_
    hCore_half_disj := by change Disjoint (D.disc.core '' _) (D.disc.core '' _); rw [hCore]; exact hHalfDisj
    hArr_sub_cball := ?_
    hArr_disj_obs := ?_
    hNeck_avoid_x_hit := ?_ }⟩
  · intro z hz w hw hEq
    let J : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,c • (euc4ToEuc2Prod z).2)
    have hJ (p : Euc4) (hp : p ∈ {z : Euc4 | 1/2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) :
        J p ∈ {z : Euc4 | 1/2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
          ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ μ} := by
      simp only [J,mem_ofPred_eq,euc4ToEuc2Prod_euc2ProdToEuc4]
      refine ⟨hp.1,hp.2.1,?_⟩
      rw [norm_smul,Real.norm_of_nonneg hc.le]
      exact (mul_le_of_le_one_right hc.le hp.2.2).trans hcμ
    have he : Sph.D_sph.disc.extMap (J z) = Sph.D_sph.disc.extMap (J w) := by
      change D.disc.extMap z = D.disc.extMap w at hEq
      rw [hext,hext] at hEq
      exact hEq
    have h := congrArg euc4ToEuc2Prod (hμinj (hJ z hz) (hJ w hw) he)
    simp only [J,euc4ToEuc2Prod_euc2ProdToEuc4] at h
    have hfst := congrArg Prod.fst h
    change (euc4ToEuc2Prod z).1 = (euc4ToEuc2Prod w).1 at hfst
    have hsnd : (euc4ToEuc2Prod z).2 = (euc4ToEuc2Prod w).2 := smul_right_injective (Euc 2) hc.ne' (congrArg Prod.snd h)
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z,← euc2ProdToEuc4_euc4ToEuc2Prod w,Prod.ext hfst hsnd]
  · change F '' (euc2ProdToEuc4 '' _) ⊆ _
    rintro _ ⟨_,⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩,rfl⟩
    exact (Qv.Q.cornerChart k).chart.imgOpenBall_subset_imgBall (hCyl u v hu hv.2).1
  · rw [Set.disjoint_left]
    rintro _ ⟨_,⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩,rfl⟩ hs
    have h := (hCyl u v hu hv.2).2
    rcases hs with (((((hw|hb')|ht)|hc')|hl)|he)
    · exact h (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hw)))))
    · exact h (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hb')))))
    · obtain ⟨l,hl⟩ := mem_iUnion.mp ht
      by_cases hkl : l = k
      · subst l
        rw [S1.stage1_thickening_eq] at hl
        rcases hl with hRet | ht
        · have hu' := Sph.hBox_ret u (Metric.closedBall_subset_closedBall (by linarith) hu)
          exact cdx25B_straightened_normal_outside_retained Sph
            ⟨hu'.1.le,fun j => (hu'.2 j).le⟩ hv.1 (by linarith [hv.2,Sph.hε_pos]) hRet
        · exact h (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ht)))))
      · exact h (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (mem_iUnion.mpr ⟨⟨l,hkl⟩,hl⟩))))))
    · exact h (Or.inl (Or.inl (Or.inr hc')))
    · exact h (Or.inl (Or.inr hl))
    · exact h (Or.inr he)
  · intro v hv h
    exact (hCenter v hv).2 (Or.inr (mem_iUnion.mpr ⟨k,
      (cdx25B2_exactDualCore_eq (sep := sep) k).symm ▸ Or.inl h⟩))

#print axioms cdx25B2_exactDualCore_eq
#print axioms cdx25B2_sphereArrivalObs_closed
#print axioms cdx25B2_sphereV2_of_centerline
end Poincare4DModern.Core
