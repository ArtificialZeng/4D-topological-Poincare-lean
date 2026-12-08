import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_87_SelectedPass2AOneLabel4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_89_PersistentGuardMargin4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_03A_Pass2AGuardAndBox4D

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical unitInterval

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- A finite sweep through precisely the retained labels which can be
hit in the control shell. Only the retained guard union persists; no
auxiliary entire radial box is imposed on later contraction spheres. -/
theorem cdx24P2_pass2A_selected_sweep
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z S1)
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z) (hCr : extra05E_crescentUnion Qv ⊆ Z)
    (A : Qv.Q.S.κ → Set (Euc 2)) (hA : ∀ k, IsCompact (A k))
    (hAne : ∀ k, (A k).Nonempty) (hAopenD : ∀ k, A k ⊆ OpenD2)
    (hPart : ∀ k j, Metric.closedBall ((S1.C k).u j) ((S1.δ k).1 j) ⊆ A k ∨
      Disjoint (Metric.closedBall ((S1.C k).u j) ((S1.δ k).1 j)) (A k))
    (sph : ∀ k : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 k ∅)
    (hHit : ∀ k, (sph k).x_hit.1 ∉ A k)
    (hPaths : ∀ k (u : Euc 2), ‖u‖ < 1 →
      (∀ j, (S1.δ k).1 j < ‖u-(S1.C k).u j‖) → u ∉ A k →
      ∃ γ : C(unitInterval,Euc 2), γ 0 = u ∧ γ 1 = (sph k).x_hit.1 ∧
        ∀ t : unitInterval, ‖γ t‖ < 1 ∧
          (∀ j, (S1.δ k).1 j < ‖γ t-(S1.C k).u j‖) ∧ γ t ∉ A k)
    (hOutside : ∀ k (u : Euc 2), ‖u‖ < 1 →
      (∀ j, (S1.δ k).1 j ≤ ‖u-(S1.C k).u j‖) → u ∉ A k →
      ∀ v : ClosedD2, (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u,v.1)) ∉
        (sub24NarrowClosedShellUnion Qv ∪ ⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (hGuardSph : ∀ k, Disjoint (⋃ m, cdx24P2RetainedGuardAt S1 m (A m)) (Set.range (sph k).sphere.core))
    (p₀ : M) {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))
    {f₁ : Euc 2 → M}
    (hf₁_cont : ContinuousOn f₁ parabLens2D)
    (hf₁_bdry : ∀ p ∈ parabLensBdry2D, f₁ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf₁_disj : Disjoint (f₁ '' parabLens2D)
      (s24cBaseObs Qv (sub24NarrowClosedShellUnion Qv) ∪ s24cLocalFillUnion S1 ∪
        ⋃ m, cdx24P2RetainedGuardAt S1 m (A m)))
    (hf₁_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f₁ p)) < (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    ∃ f₂ : Euc 2 → M,
      ContinuousOn f₂ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₂ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₂ '' parabLens2D)
        (s24cBaseObs Qv (sub24NarrowClosedShellUnion Qv) ∪ s24cLocalFillUnion S1 ∪
          ⋃ l : Qv.Q.S.κ, S1.B.swarmRetainedBase S1.ρ l) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f₂ p)) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) := by
  classical
  let R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  let G := ⋃ m, cdx24P2RetainedGuardAt S1 m (A m)
  let K₀ := s24cBaseObs Qv (sub24NarrowClosedShellUnion Qv) ∪ s24cLocalFillUnion S1 ∪ G
  have hK₀_cl : IsClosed K₀ :=
    (((s24cBaseObs_isClosed Qv hLift hFull (sub24_narrowClosedShellUnion_isClosed Qv hFull.cornerChart_lf)).union
      (s24cLocalFillUnion_isClosed S1)).union (cdx24P2_retainedGuardUnion_closed S1 A (fun m => (hA m).isClosed)))
  have hRet_sub_T (m : Qv.Q.S.κ) : S1.B.swarmRetainedBase S1.ρ m ⊆ (S1.T m).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq m]; exact Set.subset_union_left
  have hRet_cl (m : Qv.Q.S.κ) : IsClosed (S1.B.swarmRetainedBase S1.ρ m) :=
    (s31c_retainedBase_isCompact Qv hLift S1 m).isClosed
  have hK₀_sub : K₀ ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) := by
    rintro y ((hB|hL)|hG)
    · rcases hB with hV|hN
      · exact Or.inl (Or.inl (Or.inl hV))
      · exact Or.inl (Or.inl (Or.inr (sub24_narrowClosedShellUnion_sub_shell Qv hN)))
    · exact Or.inr hL
    · obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hG
      exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m,hRet_sub_T m (cdx24P2_retainedGuard_sub_retained S1 m (A m) hm)⟩))
  have hK₀_sph (l : Qv.Q.S.κ) : Disjoint K₀ (Set.range (sph l).sphere.core) := by
    rw [Set.disjoint_right]
    rintro y hy ((((hV|hCr')|hP)|hL)|hG)
    · exact Set.disjoint_left.mp ((sph l).clear_stage4Obs) hy hV
    · obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hCr'
      exact Set.disjoint_left.mp ((sph l).clear_crescent m) hy hm
    · obtain ⟨m,hm⟩ := Set.mem_iUnion.mp (sub24_narrowClosedShellUnion_sub_shell Qv hP)
      exact Set.disjoint_left.mp ((sph l).clear_parTorusShell m) hy hm
    · obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hL
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hm
      cases hk : S1.kind m j with
      | parallelTorus => simp [hk] at hj
      | localFill =>
        simp only [hk] at hj
        exact Set.disjoint_left.mp ((sph l).clear_allLocalFill m j
          (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hk])) hy hj
    · exact Set.disjoint_right.mp (hGuardSph l) hy hG
  let L_fin : Finset Qv.Q.S.κ := (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (7 / 20)).toFinset
  let Ret (s : Finset Qv.Q.S.κ) : Set M := ⋃ m ∈ s, S1.B.swarmRetainedBase S1.ρ m
  have hRet_closed (s : Finset Qv.Q.S.κ) : IsClosed (Ret s) :=
    s.finite_toSet.isClosed_biUnion fun m _ => hRet_cl m
  let Fare (s : Finset Qv.Q.S.κ) : Set M := Ret (L_fin \ s) ∩
    {y : M | (3 / 10 : ℝ) * R ≤ dist (r p₀) (r y)}
  have hInd : ∀ done : Finset Qv.Q.S.κ, done ⊆ L_fin →
      ∃ f : Euc 2 → M, ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f '' parabLens2D) (K₀ ∪ Ret done ∪ Fare done) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < (7 / 20 : ℝ) * R) := by
    intro done
    induction done using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f₁,hf₁_cont,hf₁_bdry,?_,fun p hp => (hf₁_shell p hp).trans (by linarith)⟩
      rw [Set.disjoint_left]
      rintro y hy ((hK|hD)|hF)
      · exact Set.disjoint_left.mp hf₁_disj hy hK
      · simp [Ret] at hD
      · obtain ⟨p,hp,rfl⟩ := hy
        exact (not_le_of_gt (hf₁_shell p hp)) hF.2
    | @insert l s hl_not ih =>
      intro hsub
      have hlL := hsub (Finset.mem_insert_self l s)
      obtain ⟨f,hf_c,hf_b,hf_d,hf_s⟩ := ih (fun m hm => hsub (Finset.mem_insert_of_mem hm))
      have hFare_sub : Fare (insert l s) ⊆ Fare s := by
        rintro y ⟨hy,hshell⟩
        obtain ⟨m,hm,hym⟩ := Set.mem_iUnion₂.mp hy
        have hmem := Finset.mem_sdiff.mp hm
        exact ⟨Set.mem_iUnion₂.mpr ⟨m,Finset.mem_sdiff.mpr ⟨hmem.1,fun h => hmem.2 (Finset.mem_insert_of_mem h)⟩,hym⟩,hshell⟩
      have hRet_insert : Ret (insert l s) = Ret s ∪ S1.B.swarmRetainedBase S1.ρ l := by
        ext y; simp only [Ret,Set.mem_iUnion,Finset.mem_insert,Set.mem_union]
        constructor
        · rintro ⟨m,hm,hy⟩
          rcases hm with rfl|hm
          · exact Or.inr hy
          · exact Or.inl ⟨m,hm,hy⟩
        · rintro (⟨m,hm,hy⟩|hy)
          · exact ⟨m,Or.inr hm,hy⟩
          · exact ⟨l,Or.inl rfl,hy⟩
      by_cases hAlready : Disjoint (f '' parabLens2D) (S1.B.swarmRetainedBase S1.ρ l)
      · refine ⟨f,hf_c,hf_b,?_,hf_s⟩
        rw [hRet_insert]
        rw [Set.disjoint_left]
        rintro y hy ((hK|hD|hL)|hF)
        · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inl hK))
        · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inr hD))
        · exact Set.disjoint_left.mp hAlready hy hL
        · exact Set.disjoint_left.mp hf_d hy (Or.inr (hFare_sub hF))
      obtain ⟨y,hyf,hyR⟩ := Set.not_disjoint_iff.mp hAlready
      have hy_sh : dist (r p₀) (r y) < (3/10:ℝ) * R := by
        by_contra hh
        exact Set.disjoint_left.mp hf_d hyf (Or.inr ⟨Set.mem_iUnion₂.mpr
          ⟨l,Finset.mem_sdiff.mpr ⟨hlL,hl_not⟩,hyR⟩,le_of_not_gt hh⟩)
      have hSh := sub24Trim_pass2A_shell_30_to_35 Qv hLift S1 sph l hyR hy_sh
      let K_cur := K₀ ∪ Ret s ∪ Fare (insert l s)
      have hKcur_cl : IsClosed K_cur :=
        (hK₀_cl.union (hRet_closed s)).union ((hRet_closed _).inter
          (isClosed_le continuous_const (continuous_const.dist P.continuous_r)))
      have hKcur_sub : K_cur ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) := by
        rintro z ((hK|hD)|hF)
        · exact hK₀_sub hK
        · obtain ⟨m,_,hm⟩ := Set.mem_iUnion₂.mp hD
          exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m,hRet_sub_T m hm⟩))
        · obtain ⟨m,_,hm⟩ := Set.mem_iUnion₂.mp hF.1
          exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m,hRet_sub_T m hm⟩))
      have hCur_sph : Disjoint K_cur (Set.range (sph l).sphere.core) := by
        rw [Set.disjoint_right]
        rintro z hz ((hK|hD)|hF)
        · exact Set.disjoint_right.mp (hK₀_sph l) hz hK
        · obtain ⟨m,hm,hym⟩ := Set.mem_iUnion₂.mp hD
          exact Set.disjoint_left.mp ((sph l).clear_foreignRetBase m (fun h => hl_not (h.symm ▸ hm))) hz hym
        · obtain ⟨m,hm,hym⟩ := Set.mem_iUnion₂.mp hF.1
          exact Set.disjoint_left.mp ((sph l).clear_foreignRetBase m
            (fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s))) hz hym
      have hF_clear (u : Euc 2) (hu : ‖u‖ < 1)
          (hr : ∀ j, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖) (hn : u ∉ A l)
          (hloc : ∀ j, ¬ S1.isParTorus l j → (S1.δ l).1 j < ‖u - (S1.C l).u j‖)
          (v : ClosedD2) : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u,v.1)) ∉ K_cur := by
        let p : StandardHandle := (⟨u,mem_closedBall_zero_iff.mpr hu.le⟩,v)
        have hRmem : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u,v.1)) ∈ S1.B.swarmRetainedBase S1.ρ l :=
          ⟨handleToEuc4 p,⟨p,hr,rfl⟩,rfl⟩
        rintro ((((hB|hL)|hG)|hD)|hF)
        · exact cdx24P2_retainedFibre_clear_narrowStatic oc S1 hClear.1.1 hCar hCr l hu hr v (hOutside l u hu hr hn v) hB
        · exact cdx24P2_retainedFibre_clear_localFill_of_local_strict S1 hClear.2 l hu hr hloc v hL
        · exact cdx24P2_retainedGuard_fibre_avoid S1 A l p hr hn hG
        · obtain ⟨m,hm,hym⟩ := Set.mem_iUnion₂.mp hD
          have hne : m ≠ l := fun h => hl_not (h ▸ hm)
          exact Set.disjoint_left.mp (S1.stage1_pw hne) (hRet_sub_T m hym) (hRet_sub_T l hRmem)
        · obtain ⟨m,hm,hym⟩ := Set.mem_iUnion₂.mp hF.1
          have hne : m ≠ l := fun h => (Finset.mem_sdiff.mp hm).2 (h.symm ▸ Finset.mem_insert_self l s)
          exact Set.disjoint_left.mp (S1.stage1_pw hne) (hRet_sub_T m hym) (hRet_sub_T l hRmem)
      have hf_cur : Disjoint (f '' parabLens2D) K_cur := by
        refine hf_d.mono_right ?_
        rintro z (h|h)
        · exact Or.inl h
        · exact Or.inr (hFare_sub h)
      have hGuardCap : Disjoint
          ((S1.B.base l).F (S1.ρ l) '' (euc2ProdToEuc4 ''
            (({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} ∩ A l) ×ˢ
              Metric.closedBall (0 : Euc 2) 1))) (Set.range (sph l).sphere.core) := by
        refine (hGuardSph l).mono_left ?_
        rintro _ ⟨_,⟨⟨u,v⟩,⟨⟨hu,ha⟩,hv⟩,rfl⟩,rfl⟩
        exact Set.mem_iUnion.mpr ⟨l,⟨_,⟨(⟨u,mem_closedBall_zero_iff.mpr hu.1⟩,⟨v,hv⟩),⟨ha,hu.2⟩,rfl⟩,rfl⟩⟩
      have hMargin := cdx24P2_retained_guard_contact_margin S1 l (hA l) hf_c
        (hf_d.mono_right ((Set.subset_iUnion (fun m => cdx24P2RetainedGuardAt S1 m (A m)) l).trans
          (Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left))))
      obtain ⟨f',hf'_c,hf'_b,hf'_d,hf'_s⟩ :=
        cdx24P2_pass2A_selected_one_label Qv hLift S1 (1/256) l (sph l) (A l) (hA l) (hAne l)
          (hAopenD l) (hPart l) (hHit l) hGuardCap (hPaths l) p₀ hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij
          hΦ_shell hSh.1 hSh.2.1 hKcur_cl
          (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left))
          (hΦ_disj.mono_right (Set.union_subset hKcur_sub (fun _ hy => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l,hy⟩)))))
          hCur_sph hF_clear hf_c hf_b hf_cur hMargin hf_s
      refine ⟨f',hf'_c,hf'_b,?_,hf'_s⟩
      rw [hRet_insert]
      rw [Set.disjoint_left]
      rintro z hz ((hK|hD|hL)|hF)
      · exact Set.disjoint_left.mp hf'_d hz (Or.inl (Or.inl (Or.inl hK)))
      · exact Set.disjoint_left.mp hf'_d hz (Or.inl (Or.inl (Or.inr hD)))
      · exact Set.disjoint_left.mp hf'_d hz (Or.inr hL)
      · exact Set.disjoint_left.mp hf'_d hz (Or.inl (Or.inr hF))
  obtain ⟨f₂,hf₂_c,hf₂_b,hf₂_d,hf₂_s⟩ := hInd L_fin (Finset.Subset.refl _)
  refine ⟨f₂,hf₂_c,hf₂_b,?_,hf₂_s⟩
  rw [Set.disjoint_left]
  rintro y hy ((hB|hL)|hRet)
  · exact Set.disjoint_left.mp hf₂_d hy (Or.inl (Or.inl (Or.inl (Or.inl hB))))
  · exact Set.disjoint_left.mp hf₂_d hy (Or.inl (Or.inl (Or.inl (Or.inr hL))))
  · obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hRet
    obtain ⟨p,hp,rfl⟩ := hy
    have hlL : l ∈ L_fin := (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (7/20)).mem_toFinset.mpr
      ⟨f₂ p,Or.inl (hRet_sub_T l hl),le_of_lt (hf₂_s p hp)⟩
    exact Set.disjoint_left.mp hf₂_d ⟨p,hp,rfl⟩ (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨l,hlL,hl⟩)))
end
#print axioms cdx24P2_pass2A_selected_sweep
end Poincare4DModern.Core
