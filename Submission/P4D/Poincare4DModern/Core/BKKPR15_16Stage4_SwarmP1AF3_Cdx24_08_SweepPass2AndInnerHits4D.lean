import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_07_SweepOraclePass1_4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Obstruction-17A-free Pass 2: clears ALL Stage-1 thickenings inside `< (2/5) * R`. -/
theorem cdx24_stepC_pass2_clear_stage1_sweep
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅}
    {K_par : Set M}
    (hOr : Cdx24StepCOracleSweep η_fill Qv hLift S1 sph K_par)
    {p₀ : M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))
    {f₁ : Euc 2 → M}
    (hf₁_cont : ContinuousOn f₁ parabLens2D)
    (hf₁_bdry : ∀ p ∈ parabLensBdry2D, f₁ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf₁_disj : Disjoint (f₁ '' parabLens2D) (s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1))
    (hf₁_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f₁ p)) < (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    ∃ f₂ : Euc 2 → M,
      ContinuousOn f₂ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₂ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₂ '' parabLens2D) (s24cStage1Obs Qv hLift S1 K_par) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f₂ p)) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) := by
  let R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  let L_fin : Finset Qv.Q.S.κ := (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (2 / 5)).toFinset
  have hK0_cl : IsClosed (s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1) :=
    (s24cBaseObs_isClosed Qv hLift hFull hOr.hKpar_cl).union (s24cLocalFillUnion_isClosed S1)
  have hK0_sub_big : s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1 ⊆
      s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) := by
    rintro y (hb | hl)
    · exact Or.inl (Or.inl (hb.imp_right fun hp => hOr.hKpar_sub hp))
    · exact Or.inr hl
  have hK0_sub_small : s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1 ⊆
      s24cStage1Obs Qv hLift S1 K_par := by
    rintro y (hb | hl)
    · exact Or.inl (Or.inl hb)
    · exact Or.inr hl
  have hSph_disj_K0 : ∀ l : Qv.Q.S.κ,
      Disjoint (s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1) (Set.range (sph l).sphere.core) := fun l => by
    rw [Set.disjoint_right]; rintro y hy (((hV | hCr) | hP) | hloc)
    · exact Set.disjoint_left.mp (sph l).clear_stage4Obs hy hV
    · rcases Set.mem_iUnion.mp hCr with ⟨m, hm⟩
      exact Set.disjoint_left.mp ((sph l).clear_crescent m) hy hm
    · rcases Set.mem_iUnion.mp (hOr.hKpar_sub hP) with ⟨m, hm⟩
      exact Set.disjoint_left.mp ((sph l).clear_parTorusShell m) hy hm
    · rcases Set.mem_iUnion.mp hloc with ⟨m, hm⟩
      rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
      cases hk : S1.kind m j with
      | parallelTorus => simp [hk] at hj
      | localFill =>
        simp only [hk] at hj
        exact Set.disjoint_left.mp ((sph l).clear_allLocalFill m j
          (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk])) hy hj
  have hSph_disj_T : ∀ l m : Qv.Q.S.κ, m ≠ l →
      Disjoint (S1.T m).stage.toThickened.thickening (Set.range (sph l).sphere.core) := fun l m hne => by
    rw [S1.stage1_thickening_eq m, Set.disjoint_right]; rintro y hy (hret | htor)
    · exact Set.disjoint_left.mp ((sph l).clear_foreignRetBase m hne.symm) hy hret
    · rcases Set.mem_iUnion.mp htor with ⟨j, hj⟩
      exact Set.disjoint_left.mp ((sph l).clear_stage1Tor m j) hy hj
  have hT_cl : ∀ m : Qv.Q.S.κ, IsClosed (S1.T m).stage.toThickened.thickening := fun m =>
    (S1.T m).stage.toThickened.isCompact_thickening.isClosed
  have hTor_cl : ∀ l (j : Fin (S1.C l).g), IsClosed ((S1.t l).torusMap j '' modelPuncturedTorus4D) :=
    fun l j => (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t l).htor_cd j).continuousOn.mono ((S1.t l).htor_dom j))).isClosed
  have hInd : ∀ done : Finset Qv.Q.S.κ, done ⊆ L_fin →
      ∃ f : Euc 2 → M,
        ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f '' parabLens2D)
          (s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1 ∪
            ⋃ m ∈ done, (S1.T m).stage.toThickened.thickening) ∧
        (∀ m ∈ L_fin \ done, ∀ y ∈ f '' parabLens2D ∩ (S1.T m).stage.toThickened.thickening,
          dist (r p₀) (r y) < (7 / 20 : ℝ) * R) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < (2 / 5 : ℝ) * R) := by
    intro done
    induction done using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f₁, hf₁_cont, hf₁_bdry, by simpa using hf₁_disj, fun m _ y hy => ?_, fun p hp => ?_⟩
      · rcases hy.1 with ⟨p, hp, rfl⟩
        exact (hf₁_shell p hp).trans (by dsimp only [R]; linarith)
      · exact (hf₁_shell p hp).trans (by dsimp only [R]; linarith)
    | @insert l s hl_not ih =>
      intro hsub
      have hlL : l ∈ L_fin := hsub (Finset.mem_insert_self l s)
      have hsL : s ⊆ L_fin := fun m hm => hsub (Finset.mem_insert_of_mem hm)
      obtain ⟨f, hf_c, hf_b, hf_d, hf_far, hf_s⟩ := ih hsL
      by_cases hAlready : Disjoint (f '' parabLens2D) (S1.T l).stage.toThickened.thickening
      · refine ⟨f, hf_c, hf_b, ?_, fun m hm => hf_far m (by
            have := Finset.mem_sdiff.mp hm
            exact Finset.mem_sdiff.mpr ⟨this.1, fun h => this.2 (Finset.mem_insert_of_mem h)⟩), hf_s⟩
        rw [Set.disjoint_left]; rintro y hy (h0 | hu)
        · exact Set.disjoint_left.mp hf_d hy (Or.inl h0)
        · rcases Set.mem_iUnion₂.mp hu with ⟨m, hm, hym⟩
          rcases Finset.mem_insert.mp hm with rfl | hms
          · exact Set.disjoint_left.mp hAlready hy hym
          · exact Set.disjoint_left.mp hf_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hms, hym⟩))
      · obtain ⟨y₁, hy₁_f, hy₁_T⟩ := Set.not_disjoint_iff.mp hAlready
        have hSh := s24c_stage1_localFill_and_sphere_in_shell Qv hLift S1 sph l
          ⟨y₁, Or.inl hy₁_T, hf_far l (Finset.mem_sdiff.mpr ⟨hlL, hl_not⟩) y₁ ⟨hy₁_f, hy₁_T⟩⟩
        let K_far : Set M :=
          (⋃ m ∈ L_fin \ insert l s, (S1.T m).stage.toThickened.thickening) ∩
            {y : M | (7 / 20 : ℝ) * R ≤ dist (r p₀) (r y)}
        let K_cur : Set M :=
          (s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1 ∪
            ⋃ m ∈ s, (S1.T m).stage.toThickened.thickening) ∪ K_far
        have hKcur_cl : IsClosed K_cur :=
          (hK0_cl.union (s.finite_toSet.isClosed_biUnion fun m _ => hT_cl m)).union
            (((L_fin \ insert l s).finite_toSet.isClosed_biUnion fun m _ => hT_cl m).inter
              (isClosed_le continuous_const (continuous_const.dist P.continuous_r)))
        have hKcur_sub_big : K_cur ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) := by
          rintro y ((h0 | hs') | hfar')
          · exact hK0_sub_big h0
          · rcases Set.mem_iUnion₂.mp hs' with ⟨m, _, hm⟩
            exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩))
          · rcases Set.mem_iUnion₂.mp hfar'.1 with ⟨m, _, hm⟩
            exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩))
        have hKcur_sub_small : K_cur ⊆ s24cStage1Obs Qv hLift S1 K_par := by
          rintro y ((h0 | hs') | hfar')
          · exact hK0_sub_small h0
          · rcases Set.mem_iUnion₂.mp hs' with ⟨m, _, hm⟩
            exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩))
          · rcases Set.mem_iUnion₂.mp hfar'.1 with ⟨m, _, hm⟩
            exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩))
        have hKcur_sph : Disjoint K_cur (Set.range (sph l).sphere.core) := by
          refine Disjoint.union_left (Disjoint.union_left (hSph_disj_K0 l) ?_) ?_
          · exact disjoint_iUnion₂_left.mpr fun m hm => hSph_disj_T l m (fun h => hl_not (h ▸ hm))
          · exact (disjoint_iUnion₂_left.mpr fun m hm =>
              hSph_disj_T l m (fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s))).mono_left
              Set.inter_subset_left
        have hKcur_ret : K_cur ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
            s24cBaseObs Qv K_par ∪ s24cLocalFillAt S1 l := by
          have hRet_T : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
            rw [S1.stage1_thickening_eq l]; exact Set.subset_union_left
          rintro y ⟨((hb | hloc) | hs') | hfar', hyR⟩
          · exact Or.inl hb
          · rcases Set.mem_iUnion.mp hloc with ⟨m, hm⟩
            by_cases hml : m = l
            · subst hml; exact Or.inr hm
            · rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
              cases hk : S1.kind m j with
              | parallelTorus => simp [hk] at hj
              | localFill =>
                simp only [hk] at hj
                have hnp : ¬ S1.isParTorus m j := by
                  simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
                exact False.elim (Set.disjoint_left.mp
                  (hOr.hLoc_disj_foreign_stage1 m j l hnp (Ne.symm hml)) hj (hRet_T hyR))
          · rcases Set.mem_iUnion₂.mp hs' with ⟨m, hm, hym⟩
            have hne : m ≠ l := fun h => hl_not (h ▸ hm)
            exact False.elim (Set.disjoint_left.mp (S1.stage1_pw hne) hym (hRet_T hyR))
          · rcases Set.mem_iUnion₂.mp hfar'.1 with ⟨m, hm, hym⟩
            have hne : m ≠ l := fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s)
            exact False.elim (Set.disjoint_left.mp (S1.stage1_pw hne) hym (hRet_T hyR))
        have hf_kcur : Disjoint (f '' parabLens2D) K_cur := by
          refine Disjoint.union_right hf_d ?_
          rw [Set.disjoint_left]; rintro y hy ⟨hmu, hge⟩
          rcases Set.mem_iUnion₂.mp hmu with ⟨m, hm, hym⟩
          have hmsd := Finset.mem_sdiff.mp hm
          have hlt := hf_far m (Finset.mem_sdiff.mpr ⟨hmsd.1, fun h => hmsd.2 (Finset.mem_insert_of_mem h)⟩)
            y ⟨hy, hym⟩
          change (7 / 20 : ℝ) * R ≤ dist (r p₀) (r y) at hge
          linarith
        obtain ⟨fb, hfb_c, hfb_b, hfb_d, hfb_s⟩ :=
          hOr.hBase_step l p₀ hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
            hSh.1 hSh.2.2 hKcur_cl (Set.subset_union_left.trans Set.subset_union_left)
            hKcur_sub_big hKcur_sph hKcur_ret hf_c hf_b hf_kcur hf_s
        have hTor_ind : ∀ n : ℕ, n ≤ (S1.C l).g →
            ∃ ft : Euc 2 → M,
              ContinuousOn ft parabLens2D ∧
              (∀ p ∈ parabLensBdry2D, ft p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
              Disjoint (ft '' parabLens2D)
                (K_cur ∪ S1.B.swarmRetainedBase S1.ρ l ∪
                  ⋃ (j : Fin (S1.C l).g) (_ : j.1 < n), (S1.t l).torusMap j '' modelPuncturedTorus4D) ∧
              (∀ p ∈ parabLens2D, dist (r p₀) (r (ft p)) < (2 / 5 : ℝ) * R) := by
          intro n
          induction n with
          | zero =>
            intro _; exact ⟨fb, hfb_c, hfb_b, by simpa using hfb_d, hfb_s⟩
          | succ n ihn =>
            intro hn
            obtain ⟨ft, hft_c, hft_b, hft_d, hft_s⟩ := ihn (Nat.le_of_succ_le hn)
            let j : Fin (S1.C l).g := ⟨n, hn⟩
            let K_ext_j : Set M := K_cur ∪
              ⋃ (j' : Fin (S1.C l).g) (_ : j'.1 < n), (S1.t l).torusMap j' '' modelPuncturedTorus4D
            by_cases hpar : S1.isParTorus l j
            · have hKej_cl : IsClosed K_ext_j :=
                hKcur_cl.union
                  (isClosed_iUnion_of_finite fun j' => isClosed_iUnion_of_finite fun _ => hTor_cl l j')
              have hKej_sub_small : K_ext_j ⊆ s24cStage1Obs Qv hLift S1 K_par := by
                rintro y (hk | ht)
                · exact hKcur_sub_small hk
                · rcases Set.mem_iUnion₂.mp ht with ⟨j', _, hj'⟩
                  exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, by
                    rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j', hj'⟩)⟩))
              have hKej_sph : Disjoint K_ext_j (Set.range (sph l).sphere.core) :=
                Disjoint.union_left hKcur_sph
                  (disjoint_iUnion₂_left.mpr fun j' _ => ((sph l).clear_stage1Tor l j').symm)
              have hKej_ret : K_ext_j ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
                  s24cBaseObs Qv K_par ∪ s24cLocalFillAt S1 l ∪
                    ⋃ j' : {j' : Fin (S1.C l).g // j' ≠ j},
                      (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D := by
                rintro y ⟨hk | ht, hyR⟩
                · exact Or.inl (hKcur_ret ⟨hk, hyR⟩)
                · rcases Set.mem_iUnion₂.mp ht with ⟨j', hj'lt, hj'⟩
                  exact Or.inr (Set.mem_iUnion.mpr
                    ⟨⟨j', fun h => by subst h; exact Nat.lt_irrefl _ hj'lt⟩, hj'⟩)
              have hTor_T : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆
                  (S1.T l).stage.toThickened.thickening := by
                rw [S1.stage1_thickening_eq l]
                exact fun y hy => Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
              have hKej_tor : K_ext_j ∩ ((S1.t l).torusMap j '' modelPuncturedTorus4D) ⊆
                  s24cBaseObs Qv K_par := by
                rintro y ⟨(((hb | hloc) | hs') | hfar') | ht, hyJ⟩
                · exact hb
                · rcases Set.mem_iUnion.mp hloc with ⟨m, hm⟩
                  rcases Set.mem_iUnion.mp hm with ⟨j', hj'⟩
                  cases hk : S1.kind m j' with
                  | parallelTorus => simp [hk] at hj'
                  | localFill =>
                    simp only [hk] at hj'
                    have hnp : ¬ S1.isParTorus m j' := by
                      simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
                    by_cases hml : m = l
                    · subst hml
                      exact False.elim (Set.disjoint_left.mp
                        (hOr.hLoc_disj_own_parTor m j' j hnp hpar) hj' hyJ)
                    · exact False.elim (Set.disjoint_left.mp
                        (hOr.hLoc_disj_foreign_stage1 m j' l hnp (Ne.symm hml)) hj' (hTor_T hyJ))
                · rcases Set.mem_iUnion₂.mp hs' with ⟨m, hm, hym⟩
                  have hne : m ≠ l := fun h => hl_not (h ▸ hm)
                  exact False.elim (Set.disjoint_left.mp (S1.stage1_pw hne) hym (hTor_T hyJ))
                · rcases Set.mem_iUnion₂.mp hfar'.1 with ⟨m, hm, hym⟩
                  have hne : m ≠ l := fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s)
                  exact False.elim (Set.disjoint_left.mp (S1.stage1_pw hne) hym (hTor_T hyJ))
                · rcases Set.mem_iUnion₂.mp ht with ⟨j', hj'lt, hyj'⟩
                  have hne : j' ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hj'lt
                  exact False.elim (Set.disjoint_left.mp ((S1.t l).htor_pw hne) hyj' hyJ)
              have hft_d' : Disjoint (ft '' parabLens2D) (K_ext_j ∪ S1.B.swarmRetainedBase S1.ρ l) := by
                refine hft_d.mono_right ?_
                rintro y ((hk | ht) | hr)
                · exact Or.inl (Or.inl hk)
                · exact Or.inr ht
                · exact Or.inl (Or.inr hr)
              obtain ⟨ft', hft'_c, hft'_b, hft'_d, hft'_s⟩ :=
                hOr.hParTor_step l j hpar p₀ hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
                  hSh.1 hSh.2.2 hKej_cl
                  ((Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left)
                  hKej_sub_small hKej_sph hKej_ret hKej_tor hft_c hft_b hft_d' hft_s
              refine ⟨ft', hft'_c, hft'_b, ?_, hft'_s⟩
              rw [Set.disjoint_left]; rintro y hy ((hk | hr) | ht)
              · exact Set.disjoint_left.mp hft'_d hy (Or.inl (Or.inl (Or.inl hk)))
              · exact Set.disjoint_left.mp hft'_d hy (Or.inl (Or.inr hr))
              · rcases Set.mem_iUnion₂.mp ht with ⟨j', hj'lt, hyj'⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj'lt with hlt | heq
                · exact Set.disjoint_left.mp hft'_d hy
                    (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨j', hlt, hyj'⟩))))
                · have hjeq : j' = j := Fin.ext heq; subst hjeq
                  exact Set.disjoint_left.mp hft'_d hy (Or.inr hyj')
            · have hsub_loc : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ s24cLocalFillUnion S1 := by
                cases hk : S1.kind l j with
                | parallelTorus =>
                  exact False.elim (hpar (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
                | localFill _ fill hteq _ _ _ _ _ =>
                  intro y hy; rw [hteq] at hy
                  refine Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
                  simp only [hk]; exact fill.htor_sub hy
              refine ⟨ft, hft_c, hft_b, ?_, hft_s⟩
              rw [Set.disjoint_left]; rintro y hy (h0 | ht)
              · exact Set.disjoint_left.mp hft_d hy (Or.inl h0)
              · rcases Set.mem_iUnion₂.mp ht with ⟨j', hj'lt, hyj'⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj'lt with hlt | heq
                · exact Set.disjoint_left.mp hft_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨j', hlt, hyj'⟩))
                · have hjeq : j' = j := Fin.ext heq; subst hjeq
                  exact Set.disjoint_left.mp hft_d hy
                    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hsub_loc hyj'))))))
        obtain ⟨f', hf'_c, hf'_b, hf'_d, hf'_s⟩ := hTor_ind (S1.C l).g le_rfl
        refine ⟨f', hf'_c, hf'_b, ?_, ?_, hf'_s⟩
        · rw [Set.disjoint_left]; rintro y hy (h0 | hu)
          · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inl h0))))
          · rcases Set.mem_iUnion₂.mp hu with ⟨m, hm, hym⟩
            rcases Finset.mem_insert.mp hm with rfl | hms
            · rw [S1.stage1_thickening_eq m] at hym
              rcases hym with hr | ht
              · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inr hr))
              · rcases Set.mem_iUnion.mp ht with ⟨j, hj⟩
                exact Set.disjoint_left.mp hf'_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨j, j.2, hj⟩))
            · exact Set.disjoint_left.mp hf'_d hy
                (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hms, hym⟩)))))
        · intro m hm y ⟨hyf, hym⟩
          by_contra hge; push Not at hge
          exact Set.disjoint_left.mp hf'_d hyf
            (Or.inl (Or.inl (Or.inr ⟨Set.mem_iUnion₂.mpr ⟨m, hm, hym⟩, hge⟩)))
  obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_d, _, hf₂_s⟩ := hInd L_fin (Finset.Subset.refl _)
  refine ⟨f₂, hf₂_c, hf₂_b, ?_, hf₂_s⟩
  rw [Set.disjoint_left]; rintro y hy ((hb | hT) | hloc)
  · exact Set.disjoint_left.mp hf₂_d hy (Or.inl (Or.inl hb))
  · rcases Set.mem_iUnion.mp hT with ⟨l, hl⟩
    have hlL : l ∈ L_fin := (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (2 / 5)).mem_toFinset.mpr
      ⟨y, Or.inl hl, (by rcases hy with ⟨p, hp, rfl⟩; exact (hf₂_s p hp).le)⟩
    exact Set.disjoint_left.mp hf₂_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨l, hlL, hl⟩))
  · exact Set.disjoint_left.mp hf₂_d hy (Or.inl (Or.inr hloc))

/-- **Obstruction-17A-Free Global Round-1 Step-C Driver (`cdx24_stepC_clear_all_sweep`)**:
Outputs literal `S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B K_par`! -/
theorem cdx24_stepC_clear_all_sweep
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    {sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅}
    {K_par : Set M}
    (hOr : Cdx24StepCOracleSweep η_fill Qv hLift S1 sph K_par) :
    Nonempty (S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B K_par) := by
  have hEach : ∀ i : B.Idx, ∃ f : Euc 2 → M,
      ContinuousOn f parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f '' parabLens2D) (s24cStage1Obs Qv hLift S1 K_par) ∧
      (∀ p ∈ parabLens2D,
        dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f p)) <
          (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := fun i => by
    have hth_sub : Metric.thickening (B.ρ_c i) parabLensBdry4D ⊆
        Metric.thickening (B.ρ_hi i) parabLensBdry4D :=
      Metric.thickening_mono (B.hρc_lt_hi i).le _
    have hρc1 : B.ρ_c i < 1 / 4 := (B.hρc_lt_hi i).trans (B.hρhi_lt i)
    have hR : 0 < extra05_r1SlabClearRadius η_fill
        (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) :=
      (extra05_r1SlabClearRadius η_fill).pos _
    obtain ⟨f₁, hf₁_c, hf₁_b, hf₁_d, hf₁_s⟩ :=
      cdx24_stepC_pass1_clear_localFill_sweep Qv hLift hFull S1 hOr
        (B.hρc0 i) hρc1 ((B.hΦ_sm i).mono hth_sub) ((B.hΦ_inj i).mono hth_sub)
        (fun z hz => B.hΦ_bij i z (hth_sub hz))
        ((B.hCol_disj_stage1Obs i).mono_left (Set.image_mono hth_sub))
        (fun y hy => B.hCol_shell i y (Set.image_mono hth_sub hy))
        (B.hf_raw_cont i) (B.hf_raw_bdry i)
        ((B.hf_raw_disj_bodyNeckSlab i).mono_right
          (s24cBaseObs_subset_bodyAndNeckSlab Qv hLift hOr.hKpar_sub))
        (B.hf_raw_shell i)
    obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_d, hf₂_s⟩ :=
      cdx24_stepC_pass2_clear_stage1_sweep Qv hLift hFull S1 hOr
        (B.hρc0 i) hρc1 ((B.hΦ_sm i).mono hth_sub) ((B.hΦ_inj i).mono hth_sub)
        (fun z hz => B.hΦ_bij i z (hth_sub hz))
        ((B.hCol_disj_stage1Obs i).mono_left (Set.image_mono hth_sub))
        (fun y hy => (B.hCol_shell i y (Set.image_mono hth_sub hy)).trans (by linarith))
        hf₁_c hf₁_b hf₁_d hf₁_s
    exact ⟨f₂, hf₂_c, hf₂_b, hf₂_d, hf₂_s⟩
  choose f_core hf_c hf_b hf_d hf_s using hEach
  exact ⟨{ f_core := f_core, hf_cont := hf_c, hf_bdry := hf_b, hf_disj := hf_d, hf_shell := hf_s }⟩

def Cdx24ParTorSweepStepEmpty
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅) : Prop :=
  ∀ (l : Qv.Q.S.κ) (j : Fin (S1.C l).g), S1.isParTorus l j →
    ∀ (p₀ : M) {ρ_c : ℝ} {Φ_col : Euc4 → M},
    0 < ρ_c → ρ_c < 1 / 4 →
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
    Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
    (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) →
    Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)) →
    (∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) →
    (S1.T l).stage.toThickened.thickening ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} →
    Set.range (sph l).sphere.core ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} →
    ∀ {K_ext : Set M}, IsClosed K_ext →
      s24cBaseObs Qv ∅ ∪ s24cLocalFillUnion S1 ⊆ K_ext →
      K_ext ⊆ s24cStage1Obs Qv hLift S1 ∅ →
      Disjoint K_ext (Set.range (sph l).sphere.core) →
      K_ext ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
        s24cBaseObs Qv ∅ ∪ s24cLocalFillAt S1 l ∪
          ⋃ j' : {j' : Fin (S1.C l).g // j' ≠ j}, (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D →
      K_ext ∩ ((S1.t l).torusMap j '' modelPuncturedTorus4D) ⊆ s24cBaseObs Qv ∅ →
      ∀ {f : Euc 2 → M}, ContinuousOn f parabLens2D →
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) →
        Disjoint (f '' parabLens2D) (K_ext ∪ S1.B.swarmRetainedBase S1.ρ l) →
        (∀ p ∈ parabLens2D,
          dist (r p₀) (r (f p)) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) →
        ∃ f' : Euc 2 → M,
          ContinuousOn f' parabLens2D ∧
          (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
          Disjoint (f' '' parabLens2D)
            (K_ext ∪ S1.B.swarmRetainedBase S1.ρ l ∪ (S1.t l).torusMap j '' modelPuncturedTorus4D) ∧
          (∀ p ∈ parabLens2D,
            dist (r p₀) (r (f' p)) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))

/-- **Assembles ALL 8/9 clauses of `Cdx24StepCOracleSweep ... ∅` unconditionally** from
`V0Stage1ClearV3_ClosedLoc` + `Sub24_05C1` (`hLoc_disj_baseObs_empty` + `hBase_step_empty`),
leaving ONLY `Cdx24ParTorSweepStepEmpty`! -/
theorem cdx24_stepC_oracle_empty_of_parTorSweepStep
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClearV3 : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (hParTor : Cdx24ParTorSweepStepEmpty η_fill Qv hLift S1 sph) :
    Cdx24StepCOracleSweep η_fill Qv hLift S1 sph ∅ := by
  obtain ⟨ownProbe, hS1_own⟩ := hClearV3.1.2.2.2
  have hCL := hClearV3.2
  exact {
    hKpar_cl := isClosed_empty
    hKpar_sub := Set.empty_subset _
    hLoc_chart := hCL.hLoc_chart
    hLoc_pw := hCL.hLoc_pw
    hLoc_disj_baseObs := fun l j hnot =>
      sub24_stepC_hLoc_disj_baseObs_empty Qv hLift hCresc_sub S1 hClearV3.1.1 l j hnot
    hLoc_disj_foreign_stage1 := hCL.hLoc_disj_foreign_stage1
    hLoc_disj_own_parTor := hCL.hLoc_disj_own_parTor
    hBase_step := fun l p₀ _ _ hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell hS1_sh hSph_sh
        _ hK_cl hBase_K hK_obs hSph_av hK_ret _ hf_c hf_b hf_d hf_s =>
      sub24_stepC_hBase_step_empty Qv hLift outCaps probe ownProbe
        hCar_sub hProbe_sub hCresc_sub S1 hClearV3.1.1 hS1_own sph l
        (hCL.hLoc_disj_ret l) p₀ hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
        hS1_sh hSph_sh hK_cl hBase_K hK_obs hSph_av hK_ret hf_c hf_b hf_d hf_s
    hParTor_step := hParTor
  }

/-- **Full Step C (`K_par = ∅`) from `Cdx24ParTorSweepStepEmpty` alone**! -/
theorem cdx24_stepC_clear_all_empty_of_parTorSweepStep
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClearV3 : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (hParTor : Cdx24ParTorSweepStepEmpty η_fill Qv hLift S1 sph) :
    Nonempty (S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B ∅) :=
  cdx24_stepC_clear_all_sweep Qv hLift hFull outCaps S1 C0 B
    (cdx24_stepC_oracle_empty_of_parTorSweepStep Qv hLift outCaps probe
      hCar_sub hProbe_sub hCresc_sub S1 hClearV3 sph hParTor)

/-- **Full Steps C + D + E.1 (`K_par = ∅`) from `Cdx24ParTorSweepStepEmpty` alone**:
Executes `cdx24_stepC_clear_all_empty_of_parTorSweepStep` → `S24C_04B2.s24c_stepD_finWhitney_sweep` →
`Sub24_05A.sub24_pullIn_outerAnnulus_hits` to produce literal
`Sub24InnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B ∅`! -/
theorem cdx24_stepE1_innerHits_empty_of_parTorSweepStep
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClearV3 : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (hParTor : Cdx24ParTorSweepStepEmpty η_fill Qv hLift S1 sph) :
    Nonempty (Sub24InnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B ∅) := by
  obtain ⟨SC⟩ := cdx24_stepC_clear_all_empty_of_parTorSweepStep Qv hLift hFull outCaps probe
    hCar_sub hProbe_sub hCresc_sub S1 hClearV3 C0 B sph hParTor
  obtain ⟨SD⟩ := s24c_stepD_finWhitney_sweep Qv hLift hFull outCaps S1 C0 B isClosed_empty SC
  exact sub24_pullIn_outerAnnulus_hits Qv hLift hFull outCaps S1
    (extra05E_stage1Clear_mono_Z hCar_sub hClearV3.1.1) C0 B isClosed_empty (Set.empty_subset _) SD


end
#print axioms cdx24_stepC_pass2_clear_stage1_sweep
#print axioms cdx24_stepC_clear_all_sweep
#print axioms cdx24_stepC_oracle_empty_of_parTorSweepStep
#print axioms cdx24_stepC_clear_all_empty_of_parTorSweepStep
#print axioms cdx24_stepE1_innerHits_empty_of_parTorSweepStep
end Poincare4DModern.Core
