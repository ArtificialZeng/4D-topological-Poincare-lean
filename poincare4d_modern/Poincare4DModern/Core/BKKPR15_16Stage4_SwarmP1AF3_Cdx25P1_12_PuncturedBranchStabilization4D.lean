import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_10_EmbeddedAFactoryNoGo4D

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section AddPuncture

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

/-- A new small puncture on the retained base, disjoint from all the old
holes, can be filled inside the old body carrier. -/
theorem cdx25p1_addPuncture
    (Q : Extra05ESub25PuncturedBody G x)
    (u : Euc 2) (δ : ℝ) (hδ : 0 < δ) (hu : ‖u‖ + δ < 1)
    (hsep : ∀ j, δ + Q.δ j < ‖u - Q.u j‖) :
    ∃ R : Extra05ESub25PuncturedBody G x,
      (Extra05ESub25BodyBranch.punctured R).bodyEnv ⊆
        (Extra05ESub25BodyBranch.punctured Q).bodyEnv ∧
      ∃ j : Fin R.g, R.target j = x ∧
        Set.range (R.bA j).map ⊆
          Q.C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2) - u‖ ≤ δ} := by
  classical
  let F := Q.C.disc.extMap
  let A : Set StandardHandle := {p | ∀ j, Q.δ j ≤ ‖(p.1 : Euc 2) - Q.u j‖}
  let H : Set StandardHandle := {p | ‖(p.1 : Euc 2) - u‖ ≤ δ}
  have hHstrict : ∀ p ∈ H, ∀ j, Q.δ j < ‖(p.1 : Euc 2) - Q.u j‖ := by
    intro p hp j
    have ha := norm_add_le (u - (p.1 : Euc 2)) ((p.1 : Euc 2) - Q.u j)
    rw [sub_add_sub_cancel, norm_sub_rev u (p.1 : Euc 2)] at ha
    have hb := hsep j
    change ‖(p.1 : Euc 2) - u‖ ≤ δ at hp
    linarith
  have hHA : H ⊆ A := fun p hp j => (hHstrict p hp j).le
  have hHopen : ∀ p ∈ H, (p.1 : Euc 2) ∈ OpenD2 := by
    intro p hp
    apply mem_ball_zero_iff.mpr
    have hh := norm_add_le u ((p.1 : Euc 2) - u)
    rw [add_sub_cancel] at hh
    change ‖(p.1 : Euc 2) - u‖ ≤ δ at hp
    linarith
  have hAcpt : IsCompact A := by
    apply IsClosed.isCompact
    rw [show A = ⋂ j : Fin Q.g, {p : StandardHandle | Q.δ j ≤ ‖(p.1 : Euc 2) - Q.u j‖} by ext p; simp [A]]
    exact isClosed_iInter fun j => isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
  have hHcpt : IsCompact H := (isClosed_le ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm continuous_const).isCompact
  have hBlockClosed : IsClosed (Q.C.disc.framing '' H) := (hHcpt.image Q.C.disc.framing.continuous).isClosed
  have hF_cd := Q.C.disc.contMDiff_extMap
  obtain ⟨U, hUo, hUbox, hUbij⟩ := Q.C.exists_open_bij_fderiv
  have hAU : handleToEuc4 '' A ⊆ U := by
    rintro _ ⟨p, _, rfl⟩
    apply hUbox
    change ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1
    rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨mem_closedBall_zero_iff.mp p.1.2, mem_closedBall_zero_iff.mp p.2.2⟩
  obtain ⟨V, _, hVo, hAV, hVU, hVinj, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn hUo
      (hAcpt.image isEmbedding_handleToEuc4.continuous) hAU
      hF_cd.contMDiffOn hUbij Q.hC_inj
  have hVcd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F V :=
    hF_cd.contMDiffOn
  have hVbij : ∀ z ∈ V, Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) :=
    fun z hz => hUbij z (hVU hz)
  have hBallV : handleToEuc4 '' H ⊆ V := (Set.image_mono hHA).trans hAV
  have hBallK : Disjoint (F '' (handleToEuc4 '' H)) (stage3WhitneyObstacle P Qv.Q.S.F') := by
    apply Q.C.disc.disjoint_K.mono_left
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
    exact ⟨p, (Q.C.disc.extMap_eq p).symm⟩
  obtain ⟨L⟩ := SwarmV5.exists_swarm_local_puncture_fill hVo hVcd hVbij hVinj hδ hu hBallV hBallK
  have hEqImage (B : Set StandardHandle) :
      F '' (handleToEuc4 '' B) = Q.C.disc.framing '' B := by
    rw [Set.image_image]
    exact Set.image_congr fun p _ => Q.C.disc.extMap_eq p
  have hTorBlock : L.torusMap '' modelPuncturedTorus4D ⊆ Q.C.disc.framing '' H :=
    L.htor_sub.trans (le_of_eq (hEqImage H))
  have hBlockTor : ∀ j, Disjoint (Q.C.disc.framing '' H) (Q.torusMap j '' modelPuncturedTorus4D) := by
    intro j
    rw [Set.disjoint_left]
    rintro y ⟨p, hp, rfl⟩ ht
    have hmem : Q.C.disc.framing p ∈ (F '' (handleToEuc4 '' A)) ∩ (Q.torusMap j '' modelPuncturedTorus4D) :=
      ⟨⟨handleToEuc4 p, ⟨p, hHA hp, rfl⟩, Q.C.disc.extMap_eq p⟩, ht⟩
    rw [Q.hbase_inter_torus j] at hmem
    obtain ⟨_, ⟨q, hq, rfl⟩, heq⟩ := hmem
    have hqA : q ∈ A := by
      intro l
      by_cases hl : l = j
      · subst l; exact hq.ge
      · have hh := Q.hu_disj hl
        have htri := norm_add_le (Q.u l - (q.1 : Euc 2)) ((q.1 : Euc 2) - Q.u j)
        rw [sub_add_sub_cancel, norm_sub_rev (Q.u l) (q.1 : Euc 2), hq] at htri
        linarith
    have hpq := Q.hC_inj ⟨q, hqA, rfl⟩ ⟨p, hHA hp, rfl⟩ (heq.trans (Q.C.disc.extMap_eq p).symm)
    have hqp := isEmbedding_handleToEuc4.injective hpq
    exact (ne_of_gt (hHstrict p hp j)) (hqp ▸ hq)
  have hTorOld : L.torusMap '' modelPuncturedTorus4D ⊆ (Extra05ESub25BodyBranch.punctured Q).bodyEnv :=
    hTorBlock.trans (fun y hy => Or.inl ((Set.image_mono hHA) hy))
  let unew : Fin (Q.g+1) → Euc 2 := Fin.cons u Q.u
  let dnew : Fin (Q.g+1) → ℝ := Fin.cons δ Q.δ
  have hKeep (p : StandardHandle) :
      (∀ j, dnew j ≤ ‖(p.1 : Euc 2) - unew j‖) ↔
      δ ≤ ‖(p.1 : Euc 2) - u‖ ∧ p ∈ A := by
    constructor
    · intro h; exact ⟨h 0, fun j => h j.succ⟩
    · rintro ⟨h0, ho⟩ j
      exact Fin.cases h0 ho j
  have hKeepStrict (p : StandardHandle) :
      (∀ j, dnew j < ‖(p.1 : Euc 2) - unew j‖) ↔
      δ < ‖(p.1 : Euc 2) - u‖ ∧ ∀ j, Q.δ j < ‖(p.1 : Euc 2) - Q.u j‖ := by
    constructor
    · intro h; exact ⟨h 0, fun j => h j.succ⟩
    · rintro ⟨h0, ho⟩ j
      exact Fin.cases h0 ho j
  have hOldSeam (j : Fin Q.g) (p : StandardHandle)
      (hp : ‖(p.1 : Euc 2) - Q.u j‖ = Q.δ j) :
      δ < ‖(p.1 : Euc 2) - u‖ := by
    by_contra! hn
    exact (ne_of_gt (hHstrict p hn j)) hp
  let tnew : Fin (Q.g+1) → Euc4 → M := Fin.cons L.torusMap Q.torusMap
  let Dnew : Fin (Q.g+1) → Set Euc4 := Fin.cons L.torusOpenDom Q.torusOpenDom
  have hWholeSub : Q.C.disc.framing '' {p : StandardHandle | ∀ j, dnew j ≤ ‖(p.1 : Euc 2) - unew j‖} ∪
        ⋃ j, tnew j '' modelPuncturedTorus4D ⊆ (Extra05ESub25BodyBranch.punctured Q).bodyEnv := by
    rintro y (⟨p, hp, rfl⟩ | hy)
    · exact Or.inl ⟨p, ((hKeep p).mp hp).2, rfl⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hy
      cases j using Fin.cases
      · exact hTorOld hj
      · exact Or.inr (mem_iUnion.mpr ⟨_, hj⟩)
  have hOpenSub : Q.C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j, dnew j ≤ ‖(p.1 : Euc 2) - unew j‖} ∪
        ⋃ j, tnew j '' modelPuncturedTorus4D ⊆
        Q.C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ p ∈ A} ∪
        ⋃ j, Q.torusMap j '' modelPuncturedTorus4D := by
    rintro y (⟨p, hp, rfl⟩ | hy)
    · exact Or.inl ⟨p, ⟨hp.1, ((hKeep p).mp hp.2).2⟩, rfl⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hy
      cases j using Fin.cases
      · obtain ⟨p, hp, heq⟩ := hTorBlock hj
        exact Or.inl ⟨p, ⟨hHopen p hp, hHA hp⟩, heq⟩
      · exact Or.inr (mem_iUnion.mpr ⟨_, hj⟩)
  let a := Q.C.disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  have ha : a ∈ Set.range (G.C x).disc.framing := Q.hSub_G ⟨_, rfl⟩
  let R : Extra05ESub25PuncturedBody G x := {
    C := Q.C
    hSub_G := Q.hSub_G
    g := Q.g+1
    hg := by omega
    u := unew
    δ := dnew
    hδ0 := fun j => Fin.cases hδ Q.hδ0 j
    hu_in := fun j => Fin.cases hu Q.hu_in j
    hu_disj := by
      intro i j hne
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (hne rfl).elim
      · exact hsep _
      · rename_i i
        change Q.δ i + δ < ‖Q.u i - u‖
        rw [add_comm, norm_sub_rev]
        exact hsep i
      · exact Q.hu_disj (fun h => hne (congrArg Fin.succ h))
    hC_inj := Q.hC_inj.mono (Set.image_mono fun p hp => ((hKeep p).mp hp).2)
    torusMap := tnew
    torusOpenDom := Dnew
    htor_open := fun j => Fin.cases L.htor_open Q.htor_open j
    htor_cd := fun j => Fin.cases L.htor_cd Q.htor_cd j
    htor_bij := fun j => Fin.cases L.htor_bij Q.htor_bij j
    htor_dom := fun j => Fin.cases L.htor_dom Q.htor_dom j
    htor_inj := fun j => Fin.cases L.htor_inj Q.htor_inj j
    htor_pw := by
      intro i j hne
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (hne rfl).elim
      · exact (hBlockTor _).mono_left hTorBlock
      · exact ((hBlockTor _).mono_left hTorBlock).symm
      · exact Q.htor_pw (fun h => hne (congrArg Fin.succ h))
    htor_K := fun j => Fin.cases L.htor_K Q.htor_K j
    seamParam := Fin.cons L.seamParam Q.seamParam
    hseam_glue := by
      intro j
      cases j using Fin.cases
      · exact L.hseam_glue
      · exact Q.hseam_glue _
    hbase_inter_torus := by
      intro j
      cases j using Fin.cases with
      | zero =>
        refine Set.Subset.antisymm ?_ ?_
        · rintro y ⟨⟨z, ⟨p, hp, rfl⟩, rfl⟩, ht⟩
          apply (Set.Subset.antisymm_iff.mp L.hinter_local).1
          refine ⟨⟨handleToEuc4 p, ⟨hAV ⟨p, ((hKeep p).mp hp).2, rfl⟩, ?_⟩, rfl⟩, ht⟩
          simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using ((hKeep p).mp hp).1
        · intro y hy
          have ht := (Set.Subset.antisymm_iff.mp L.hinter_local).2 hy
          refine ⟨?_, ht.2⟩
          obtain ⟨z, ⟨p, hp, rfl⟩, rfl⟩ := hy
          exact ⟨handleToEuc4 p, ⟨p, (hKeep p).mpr ⟨hp.ge, hHA hp.le⟩, rfl⟩, rfl⟩
      | succ j =>
        refine Set.Subset.antisymm ?_ ?_
        · intro y hy
          apply (Set.Subset.antisymm_iff.mp (Q.hbase_inter_torus j)).1
          exact ⟨(Set.image_mono (Set.image_mono fun p hp => ((hKeep p).mp hp).2)) hy.1, hy.2⟩
        · intro y hy
          have ht := (Set.Subset.antisymm_iff.mp (Q.hbase_inter_torus j)).2 hy
          refine ⟨?_, ht.2⟩
          obtain ⟨z, ⟨p, hp, rfl⟩, rfl⟩ := hy
          change ‖(p.1 : Euc 2) - Q.u j‖ = Q.δ j at hp
          have hpA : p ∈ A := by
            intro l
            by_cases hl : l = j
            · subst l; exact hp.ge
            · have hh := Q.hu_disj hl
              have htri := norm_add_le (Q.u l - (p.1 : Euc 2)) ((p.1 : Euc 2) - Q.u j)
              rw [sub_add_sub_cancel, norm_sub_rev (Q.u l) (p.1 : Euc 2), hp] at htri
              linarith
          exact ⟨handleToEuc4 p, ⟨p, (hKeep p).mpr ⟨(hOldSeam j p hp).le, hpA⟩, rfl⟩, rfl⟩
    hseam_open := by
      intro j p hp hpv
      cases j using Fin.cases with
      | zero =>
        obtain ⟨W, hWo, hpW, hWsub⟩ := L.hseam_open_local p hp hpv
        let Ugood : Set Euc4 :=
          V ∩ {z | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 ∧
              ∀ l, Q.δ l < ‖(euc4ToEuc2Prod z).1 - Q.u l‖}
        have hUgood_open : IsOpen Ugood := by
          apply hVo.inter
          have hOld : IsOpen {z : Euc4 | ∀ l, Q.δ l < ‖(euc4ToEuc2Prod z).1 - Q.u l‖} := by
            rw [show {z : Euc4 | ∀ l, Q.δ l < ‖(euc4ToEuc2Prod z).1 - Q.u l‖} =
              ⋂ l : Fin Q.g, {z : Euc4 | Q.δ l < ‖(euc4ToEuc2Prod z).1 - Q.u l‖} by ext z; simp]
            exact isOpen_iInter_of_finite fun l => isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm
          exact (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
            ((isOpen_lt euc4SndCLM.continuous.norm continuous_const).inter hOld)
        have hpGood : handleToEuc4 p ∈ Ugood := by
          refine ⟨hBallV ⟨p, hp.le, rfl⟩, ?_⟩
          change ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ < 1 ∧ ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ < 1 ∧
            ∀ l, Q.δ l < ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - Q.u l‖
          rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
          exact ⟨mem_ball_zero_iff.mp (hHopen p hp.le), mem_ball_zero_iff.mp hpv, hHstrict p hp.le⟩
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
             ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hzGood.2.2.1.le⟩)
          exact ⟨handleToEuc4 q, ⟨q, ⟨⟨mem_ball_zero_iff.mpr hzGood.2.1,
            mem_ball_zero_iff.mpr hzGood.2.2.1⟩, (hKeepStrict q).mpr ⟨hz'gt, hzGood.2.2.2⟩⟩, rfl⟩,
            congrArg F (euc2ProdToEuc4_euc4ToEuc2Prod z)⟩
        · exact Or.inl (Or.inr hyTor)
        · exact Or.inr hySeam
      | succ j =>
        obtain ⟨W, hWo, hpW, hWsub⟩ := Q.hseam_open j p hp hpv
        have hpNot : F (handleToEuc4 p) ∉ Q.C.disc.framing '' H := by
          have hpTor : F (handleToEuc4 p) ∈ Q.torusMap j '' modelPuncturedTorus4D :=
            ((Set.Subset.antisymm_iff.mp (Q.hbase_inter_torus j)).2 ⟨_, ⟨p, hp, rfl⟩, rfl⟩).2
          exact fun h => Set.disjoint_left.mp (hBlockTor j) h hpTor
        refine ⟨W ∩ (Q.C.disc.framing '' H)ᶜ, hWo.inter hBlockClosed.isOpen_compl, ⟨hpW, hpNot⟩, ?_⟩
        rintro y ⟨hyW, hyNot⟩
        rcases hWsub hyW with (⟨z, ⟨q, hq, rfl⟩, rfl⟩ | ht) | hs
        · left; left
          have hδq : δ < ‖(q.1 : Euc 2) - u‖ := by
            by_contra! hn
            exact hyNot ⟨q, hn, (Q.C.disc.extMap_eq q).symm⟩
          exact ⟨handleToEuc4 q, ⟨q, ⟨hq.1, (hKeepStrict q).mpr ⟨hδq, hq.2⟩⟩, rfl⟩, rfl⟩
        · exact Or.inl (Or.inr ht)
        · exact Or.inr hs
    bA := Fin.cons L.bA Q.bA
    bB := Fin.cons L.bB Q.bB
    hbA_eq := fun j => Fin.cases L.hbA_map Q.hbA_eq j
    hbB_eq := fun j => Fin.cases L.hbB_map Q.hbB_eq j
    hC_punc_lower := Q.hC_punc_lower.mono_left (Set.image_mono (show {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
      ∀ j, dnew j ≤ ‖(p.1 : Euc 2) - unew j‖} ⊆ {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ p ∈ A} from
      fun p hp => ⟨hp.1, ((hKeep p).mp hp.2).2⟩))
    htor_lower := by
      intro j
      cases j using Fin.cases
      · exact Q.hC_punc_lower.mono_left (hTorBlock.trans (Set.image_mono (show H ⊆ {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ p ∈ A} from
          fun p hp => ⟨hHopen p hp, hHA hp⟩)))
      · exact Q.htor_lower _
    target := Fin.cons x Q.target
    T_arm := Fin.cons (Set.range (G.C x).disc.framing) Q.T_arm
    S_shell := Fin.cons {a} Q.S_shell
    hT_sub := fun j => Fin.cases Subset.rfl Q.hT_sub j
    hS_small := by
      intro j
      cases j using Fin.cases
      · intro y hy z hz
        have hy' : y = a := Set.mem_singleton_iff.mp hy
        have hz' : z = a := Set.mem_singleton_iff.mp hz
        subst y; subst z
        rw [dist_self]
        exact η.pos _
      · exact Q.hS_small _
    hCT := fun j => Fin.cases ⟨a, ha, ha⟩ Q.hCT j
    hTS := fun j => Fin.cases ⟨a, ha, rfl⟩ Q.hTS j
    htor_sub_armShell := by
      intro j
      cases j using Fin.cases
      · exact (hTorBlock.trans ((Set.image_subset_range _ _).trans Q.hSub_G)).trans subset_union_left
      · exact Q.htor_sub_armShell _
    hBody_clear_exact := fun m => (Q.hBody_clear_exact m).mono_left hWholeSub
    hBody_clear_MA1 := fun m => (Q.hBody_clear_MA1 m).mono_left hWholeSub
    hBody_clear_crescent := fun m => (Q.hBody_clear_crescent m).mono_left hWholeSub
    hBody_clear_ext := Q.hBody_clear_ext.mono_left hWholeSub
    hOpenBody_clear_bB := fun m => (Q.hOpenBody_clear_bB m).mono_left hOpenSub
  }
  refine ⟨R, hWholeSub, 0, rfl, ?_⟩
  rintro y ⟨p, rfl⟩
  exact hTorBlock ⟨torusBasisAMap p, (torusBasis_mem_and_not_bdry.1 p).1, (L.hbA_map p).symm⟩

end AddPuncture
#print axioms cdx25p1_addPuncture
end Poincare4DModern.Core
