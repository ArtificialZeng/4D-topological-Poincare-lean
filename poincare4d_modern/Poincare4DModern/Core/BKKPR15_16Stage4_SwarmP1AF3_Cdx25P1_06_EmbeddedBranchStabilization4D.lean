import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_05_ChildCoreRoomObstructions4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusLocalFill4D_V5

/-!
# Local stabilization of an abstract embedded branch

The unrestricted Body quantifier allows inserting a local genus-one model
entirely inside an already admissible embedded cap, with the branch itself
as target. No double-point selection or finger-push geometry is required.
This tests the literal factory interface, not the intended chosen-body proof.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Stabilize

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
  {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}

private lemma cdx25p1_handle_mem_box (p : StandardHandle) :
    ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ 1 ∧
    ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
  rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  exact ⟨mem_closedBall_zero_iff.mp p.1.2, mem_closedBall_zero_iff.mp p.2.2⟩

/-- An embedded branch can be replaced by a genus-one branch entirely
contained in its previous carrier. Its A-attaching region lies in the
prescribed closed puncture block; the branch's own index is its target.
In particular the star-union budget needs no new positive diameter bound. -/
theorem cdx25p1_stabilizeEmbedded
    (E : Extra05ESub25EmbeddedBody G x)
    (u : Euc 2) (δ : ℝ) (hδ : 0 < δ) (hu : ‖u‖ + δ < 1) :
    ∃ Q : Extra05ESub25PuncturedBody G x,
      (Extra05ESub25BodyBranch.punctured Q).bodyEnv ⊆ Set.range E.C.disc.framing ∧
      ∀ j : Fin Q.g, Q.target j = x ∧
        Set.range (Q.bA j).map ⊆
          E.C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2) - u‖ ≤ δ} := by
  classical
  let F := E.C.disc.extMap
  have hF_cd := E.C.disc.contMDiff_extMap
  obtain ⟨U, hUo, hUbox, hUbij⟩ := E.C.exists_open_bij_fderiv
  have hHU : Set.range handleToEuc4 ⊆ U := by
    rintro _ ⟨p, rfl⟩
    exact hUbox (cdx25p1_handle_mem_box p)
  have hinj : Set.InjOn F (Set.range handleToEuc4) := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
    change E.C.disc.extMap (handleToEuc4 p) = E.C.disc.extMap (handleToEuc4 q) at h
    rw [E.C.disc.extMap_eq, E.C.disc.extMap_eq] at h
    rw [E.hInj h]
  obtain ⟨V, _, hVo, hHV, hVU, hVinj, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn hUo
      (isCompact_range isEmbedding_handleToEuc4.continuous) hHU
      hF_cd.contMDiffOn hUbij hinj
  have hVcd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F V := hF_cd.contMDiffOn
  have hVbij : ∀ z ∈ V, Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) :=
    fun z hz => hUbij z (hVU hz)
  have hBallV : handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - u‖ ≤ δ} ⊆ V :=
    (Set.image_subset_range _ _).trans hHV
  have hBallK : Disjoint (F '' (handleToEuc4 '' {p : StandardHandle |
      ‖(p.1 : Euc 2) - u‖ ≤ δ})) (stage3WhitneyObstacle P Qv.Q.S.F') := by
    apply E.C.disc.disjoint_K.mono_left
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
    exact ⟨p, (E.C.disc.extMap_eq p).symm⟩
  obtain ⟨L⟩ := SwarmV5.exists_swarm_local_puncture_fill hVo hVcd hVbij hVinj hδ hu hBallV hBallK
  have hBlockOpen : ∀ p : StandardHandle, ‖(p.1 : Euc 2) - u‖ ≤ δ →
      (p.1 : Euc 2) ∈ OpenD2 := by
    intro p hp
    apply mem_ball_zero_iff.mpr
    have hh := norm_add_le u ((p.1 : Euc 2) - u)
    rw [add_sub_cancel] at hh
    linarith
  have hTorBlock : L.torusMap '' modelPuncturedTorus4D ⊆
      E.C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2) - u‖ ≤ δ} := by
    intro y hy
    obtain ⟨_, ⟨p, hp, rfl⟩, heq⟩ := L.htor_sub hy
    exact ⟨p, hp, (E.C.disc.extMap_eq p).symm.trans heq⟩
  have hTorOpen : L.torusMap '' modelPuncturedTorus4D ⊆
      E.C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} :=
    hTorBlock.trans (Set.image_mono fun p hp => hBlockOpen p hp)
  have hWhole : E.C.disc.framing '' {p : StandardHandle | δ ≤ ‖(p.1 : Euc 2) - u‖} ∪
      L.torusMap '' modelPuncturedTorus4D ⊆ Set.range E.C.disc.framing :=
    Set.union_subset (Set.image_subset_range _ _) (hTorBlock.trans (Set.image_subset_range _ _))
  let q₀ : StandardHandle := (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  let a := E.C.disc.framing q₀
  have ha : a ∈ Set.range (G.C x).disc.framing := E.hSub_G ⟨q₀, rfl⟩
  let Q : Extra05ESub25PuncturedBody G x := {
    C := E.C
    hSub_G := E.hSub_G
    g := 1
    hg := le_rfl
    u := fun _ => u
    δ := fun _ => δ
    hδ0 := fun _ => hδ
    hu_in := fun _ => hu
    hu_disj := fun i j hne => (hne (Subsingleton.elim i j)).elim
    hC_inj := hinj.mono (Set.image_subset_range _ _)
    torusMap := fun _ => L.torusMap
    torusOpenDom := fun _ => L.torusOpenDom
    htor_open := fun _ => L.htor_open
    htor_cd := fun _ => L.htor_cd
    htor_bij := fun _ => L.htor_bij
    htor_dom := fun _ => L.htor_dom
    htor_inj := fun _ => L.htor_inj
    htor_pw := fun i j hne => (hne (Subsingleton.elim i j)).elim
    htor_K := fun _ => L.htor_K
    seamParam := fun _ => L.seamParam
    hseam_glue := fun _ p => L.hseam_glue p
    hbase_inter_torus := fun j => by
      refine Set.Subset.antisymm ?_ ?_
      · rintro y ⟨⟨z, ⟨p, hp, rfl⟩, rfl⟩, ht⟩
        apply (Set.Subset.antisymm_iff.mp L.hinter_local).1
        refine ⟨⟨handleToEuc4 p, ⟨hHV ⟨p, rfl⟩, ?_⟩, rfl⟩, ht⟩
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp j
      · rintro y hy
        have ht := (Set.Subset.antisymm_iff.mp L.hinter_local).2 hy
        refine ⟨?_, ht.2⟩
        obtain ⟨z, ⟨p, hp, rfl⟩, rfl⟩ := hy
        exact ⟨handleToEuc4 p, ⟨p, fun _ => hp.ge, rfl⟩, rfl⟩
    hseam_open := fun j p hp hpv => by
      obtain ⟨W, hWo, hpW, hWsub⟩ := L.hseam_open_local p hp hpv
      let Ugood : Set Euc4 :=
        V ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
      have hUgood_open : IsOpen Ugood :=
        hVo.inter ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
          (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
      have hpGood : handleToEuc4 p ∈ Ugood := by
        refine ⟨hHV ⟨p, rfl⟩, ?_, ?_⟩
        · rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
          exact mem_ball_zero_iff.mp (hBlockOpen p hp.le)
        · rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
          exact mem_ball_zero_iff.mp hpv
      have himgo : IsOpen (F '' Ugood) :=
        isOpen_image_of_contMDiffOn_bijective_fderiv hVo hVcd hVbij hUgood_open inter_subset_left
      refine ⟨W ∩ (F '' Ugood), hWo.inter himgo, ⟨hpW, ⟨_, hpGood, rfl⟩⟩, ?_⟩
      rintro y ⟨hyW, ⟨z, hzGood, rfl⟩⟩
      rcases hWsub hyW with (⟨z', ⟨hz'V, hz'gt, _⟩, heq⟩ | hyTor) | hySeam
      · have hzz : z' = z := hVinj hz'V hzGood.1 heq
        subst z'
        left; left
        let q : StandardHandle :=
          (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hzGood.2.1.le⟩,
           ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hzGood.2.2.le⟩)
        exact ⟨handleToEuc4 q, ⟨q, ⟨⟨mem_ball_zero_iff.mpr hzGood.2.1,
          mem_ball_zero_iff.mpr hzGood.2.2⟩, fun _ => hz'gt⟩, rfl⟩,
          congrArg F (euc2ProdToEuc4_euc4ToEuc2Prod z)⟩
      · exact Or.inl (Or.inr hyTor)
      · exact Or.inr hySeam
    bA := fun _ => L.bA
    bB := fun _ => L.bB
    hbA_eq := fun _ => L.hbA_map
    hbB_eq := fun _ => L.hbB_map
    hC_punc_lower := E.hOpen_lower.mono_left (Set.image_mono fun _ hp => hp.1)
    htor_lower := fun _ => E.hOpen_lower.mono_left hTorOpen
    target := fun _ => x
    T_arm := fun _ => Set.range (G.C x).disc.framing
    S_shell := fun _ => {a}
    hT_sub := fun _ => Subset.rfl
    hS_small := fun _ => by
      intro y hy z hz
      have hy' : y = a := Set.mem_singleton_iff.mp hy
      have hz' : z = a := Set.mem_singleton_iff.mp hz
      subst y; subst z
      rw [dist_self]
      exact η.pos _
    hCT := fun _ => ⟨a, ha, ha⟩
    hTS := fun _ => ⟨a, ha, rfl⟩
    htor_sub_armShell := fun _ => (hTorBlock.trans ((Set.image_subset_range _ _).trans E.hSub_G)).trans subset_union_left
    hBody_clear_exact := fun m => (E.hRange_clear_exact m).mono_left (by
      rintro y (⟨p, hp, rfl⟩ | ht)
      · exact ⟨p, rfl⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp ht
        exact hWhole (Or.inr hj))
    hBody_clear_MA1 := fun m => (E.hRange_clear_MA1 m).mono_left (by
      rintro y (⟨p, hp, rfl⟩ | ht)
      · exact ⟨p, rfl⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp ht
        exact hWhole (Or.inr hj))
    hBody_clear_crescent := fun m => (E.hRange_clear_crescent m).mono_left (by
      rintro y (⟨p, hp, rfl⟩ | ht)
      · exact ⟨p, rfl⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp ht
        exact hWhole (Or.inr hj))
    hBody_clear_ext := E.hRange_clear_ext.mono_left (by
      rintro y (⟨p, hp, rfl⟩ | ht)
      · exact ⟨p, rfl⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp ht
        exact hWhole (Or.inr hj))
    hOpenBody_clear_bB := fun m => E.hOpen_obs.mono (by
      rintro y (⟨p, hp, rfl⟩ | ht)
      · exact ⟨p, hp.1, rfl⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp ht
        exact hTorOpen hj) (by
      intro y hy
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨m, Or.inr hy⟩)))
  }
  refine ⟨Q, ?_, ?_⟩
  · rintro y (⟨p, hp, rfl⟩ | ht)
    · exact ⟨p, rfl⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp ht
      exact hWhole (Or.inr hj)
  · intro j
    refine ⟨rfl, ?_⟩
    rintro _ ⟨p, rfl⟩
    change L.bA.map p ∈ _
    rw [L.hbA_map]
    exact hTorBlock ⟨torusBasisAMap p, (torusBasis_mem_and_not_bdry.1 p).1, rfl⟩

end Stabilize

#print axioms cdx25p1_stabilizeEmbedded

end Poincare4DModern.Core
