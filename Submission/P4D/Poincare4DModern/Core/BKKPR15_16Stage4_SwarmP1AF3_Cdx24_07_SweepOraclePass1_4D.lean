import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_06_ExactSweepSplit4D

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

/-! The single-torus guard uses the actual accumulated obstacle (including K_par), rather
than the larger full shell. The original oracle and all frozen targets remain unchanged. -/

structure Cdx24StepCOracleSweepGen
    {η : ControlRadius} (η_r1W η_sph : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOneGen η_sph Qv hLift S1 m ∅)
    (K_par : Set M) : Prop where
  hKpar_cl : IsClosed K_par
  hKpar_sub : K_par ⊆ s24cParTorusShellUnion Qv
  hLoc_chart : ∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
    ∃ U_loc : Set Euc4,
      IsOpen U_loc ∧
      euc2ProdToEuc4 ''
        (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ U_loc ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.B.base l).F (S1.ρ l)) U_loc ∧
      (∀ z ∈ U_loc, Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((S1.B.base l).F (S1.ρ l) z) ∘ (S1.B.base l).F (S1.ρ l)) z)) ∧
      Set.InjOn ((S1.B.base l).F (S1.ρ l)) U_loc
  hLoc_pw : ∀ l₁ (j₁ : Fin (S1.C l₁).g) l₂ (j₂ : Fin (S1.C l₂).g),
    ¬ S1.isParTorus l₁ j₁ → ¬ S1.isParTorus l₂ j₂ →
    (⟨l₁, j₁⟩ : Σ l : Qv.Q.S.κ, Fin (S1.C l).g) ≠ ⟨l₂, j₂⟩ →
    Disjoint (s24cPunctureClosedBall S1 l₁ j₁) (s24cPunctureClosedBall S1 l₂ j₂)
  hLoc_disj_baseObs : ∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
    Disjoint (s24cPunctureClosedBall S1 l j) (s24cBaseObs Qv K_par)
  hLoc_disj_foreign_stage1 : ∀ l (j : Fin (S1.C l).g) (m : Qv.Q.S.κ),
    ¬ S1.isParTorus l j → m ≠ l →
    Disjoint (s24cPunctureClosedBall S1 l j) (S1.T m).stage.toThickened.thickening
  hLoc_disj_own_parTor : ∀ l (j j' : Fin (S1.C l).g),
    ¬ S1.isParTorus l j → S1.isParTorus l j' →
    Disjoint (s24cPunctureClosedBall S1 l j) ((S1.t l).torusMap j' '' modelPuncturedTorus4D)
  hBase_step : ∀ (l : Qv.Q.S.κ) (p₀ : M) {ρ_c : ℝ} {Φ_col : Euc4 → M},
    0 < ρ_c → ρ_c < 1 / 4 →
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
    Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
    (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) →
    Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)) →
    (∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (2 / 5 : ℝ) * η_r1W (r p₀)) →
    (S1.T l).stage.toThickened.thickening ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * η_r1W (r p₀)} →
    Set.range (sph l).sphere.core ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * η_r1W (r p₀)} →
    ∀ {K_cur : Set M}, IsClosed K_cur →
      s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1 ⊆ K_cur →
      K_cur ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) →
      Disjoint K_cur (Set.range (sph l).sphere.core) →
      K_cur ∩ S1.B.swarmRetainedBase S1.ρ l ⊆ s24cBaseObs Qv K_par ∪ s24cLocalFillAt S1 l →
      ∀ {f : Euc 2 → M}, ContinuousOn f parabLens2D →
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) →
        Disjoint (f '' parabLens2D) K_cur →
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < (2 / 5 : ℝ) * η_r1W (r p₀)) →
        ∃ f' : Euc 2 → M,
          ContinuousOn f' parabLens2D ∧
          (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
          Disjoint (f' '' parabLens2D) (K_cur ∪ S1.B.swarmRetainedBase S1.ρ l) ∧
          (∀ p ∈ parabLens2D, dist (r p₀) (r (f' p)) < (2 / 5 : ℝ) * η_r1W (r p₀))
  hParTor_step : ∀ (l : Qv.Q.S.κ) (j : Fin (S1.C l).g), S1.isParTorus l j →
    ∀ (p₀ : M) {ρ_c : ℝ} {Φ_col : Euc4 → M},
    0 < ρ_c → ρ_c < 1 / 4 →
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
    Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
    (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) →
    Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)) →
    (∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (2 / 5 : ℝ) * η_r1W (r p₀)) →
    (S1.T l).stage.toThickened.thickening ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * η_r1W (r p₀)} →
    Set.range (sph l).sphere.core ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * η_r1W (r p₀)} →
    ∀ {K_ext : Set M}, IsClosed K_ext →
      s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1 ⊆ K_ext →
      K_ext ⊆ s24cStage1Obs Qv hLift S1 K_par →
      Disjoint K_ext (Set.range (sph l).sphere.core) →
      K_ext ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
        s24cBaseObs Qv K_par ∪ s24cLocalFillAt S1 l ∪
          ⋃ j' : {j' : Fin (S1.C l).g // j' ≠ j}, (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D →
      K_ext ∩ ((S1.t l).torusMap j '' modelPuncturedTorus4D) ⊆ s24cBaseObs Qv K_par →
      ∀ {f : Euc 2 → M}, ContinuousOn f parabLens2D →
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) →
        Disjoint (f '' parabLens2D) (K_ext ∪ S1.B.swarmRetainedBase S1.ρ l) →
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < (2 / 5 : ℝ) * η_r1W (r p₀)) →
        ∃ f' : Euc 2 → M,
          ContinuousOn f' parabLens2D ∧
          (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
          Disjoint (f' '' parabLens2D)
            (K_ext ∪ S1.B.swarmRetainedBase S1.ρ l ∪ (S1.t l).torusMap j '' modelPuncturedTorus4D) ∧
          (∀ p ∈ parabLens2D, dist (r p₀) (r (f' p)) < (2 / 5 : ℝ) * η_r1W (r p₀))

/-- Canonical-radius specialization of `Cdx24StepCOracleSweepGen`. -/
abbrev Cdx24StepCOracleSweep
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (K_par : Set M) : Prop :=
  Cdx24StepCOracleSweepGen (extra05_r1SlabClearRadius η_fill)
    (chainControlRadius (extra05_r1PreSlabRadius η_fill) 2 (by omega))
    Qv hLift S1 sph K_par

private lemma cdx24_localFillBall_in_3_10
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {p₀ y₁ : M} {l : Qv.Q.S.κ} {j : Fin (S1.C l).g}
    (hy₁ : y₁ ∈ s24cPunctureClosedBall S1 l j)
    (hy₁_sh : dist (r p₀) (r y₁) < (26 / 100 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    s24cPunctureClosedBall S1 l j ⊆
      {y : M | dist (r p₀) (r y) < (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} := by
  intro y hy
  set R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  have hη₁ := s24c_r1SlabClear_le_of_shell hy₁_sh
  have hd : dist (r y₁) (r y) < extra05_r1SlabClearRadius η_fill (r y₁) / 144 := by
    have h := (s24c_punctureClosedBall_small Qv hLift S1 l j y₁ hy₁ y hy).trans_le
      (sub24_twoRoundEta_le_preSlab2 η_fill (r y₁))
    rwa [s24c_r1PreSlab2_eq_div] at h
  have htri := dist_triangle (r p₀) (r y₁) (r y)
  change dist (r p₀) (r y) < (3 / 10 : ℝ) * R
  linarith

/-- Obstruction-17A-free Pass 1: clears ALL closed `.localFill` puncture balls inside `< (3/10) * R`. -/
theorem cdx24_stepC_pass1_clear_localFill_sweep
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
      dist (r p₀) (r y) < (1 / 4 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))
    {f_raw : Euc 2 → M}
    (hf_cont : ContinuousOn f_raw parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f_raw p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f_raw '' parabLens2D) (s24cBaseObs Qv K_par))
    (hf_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f_raw p)) < (1 / 4 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    ∃ f₁ : Euc 2 → M,
      ContinuousOn f₁ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₁ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₁ '' parabLens2D) (s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f₁ p)) < (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) := by
  let R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  let L_fin : Finset Qv.Q.S.κ := (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (3 / 10)).toFinset
  let LocIdx := Σ l : Qv.Q.S.κ, Fin (S1.C l).g
  let S_loc : Finset LocIdx :=
    (L_fin.sigma fun l => (Finset.univ : Finset (Fin (S1.C l).g))).filter
      fun x => ¬ S1.isParTorus x.1 x.2
  have hSloc_notPar : ∀ x ∈ S_loc, ¬ S1.isParTorus x.1 x.2 := fun x hx =>
    (Finset.mem_filter.mp hx).2
  let ctr : LocIdx → M := fun x =>
    (S1.B.base x.1).F (S1.ρ x.1) (euc2ProdToEuc4 ((S1.C x.1).u x.2, 0))
  have hctr_in_ball : ∀ x : LocIdx, ctr x ∈ s24cPunctureClosedBall S1 x.1 x.2 := fun x =>
    ⟨euc2ProdToEuc4 ((S1.C x.1).u x.2, 0),
     ⟨(⟨(S1.C x.1).u x.2, mem_closedBall_zero_iff.mpr
         (by linarith [(S1.C x.1).size_pos (S1.δ x.1) x.2, (S1.C x.1).size_in (S1.δ x.1) x.2])⟩,
       ⟨0, mem_closedBall_self zero_le_one⟩),
      by simpa using ((S1.C x.1).size_pos (S1.δ x.1) x.2).le, rfl⟩, rfl⟩
  have hBall_in_union : ∀ x ∈ S_loc, s24cPunctureClosedBall S1 x.1 x.2 ⊆ s24cLocalFillUnion S1 := by
    intro x hx y hy
    refine Set.mem_iUnion.mpr ⟨x.1, Set.mem_iUnion.mpr ⟨x.2, ?_⟩⟩
    cases hk : S1.kind x.1 x.2 with
    | localFill => exact hy
    | parallelTorus =>
      exact False.elim (hSloc_notPar x hx (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
  let P_pts : Set M := (S_loc.image ctr : Set M)
  have hBase_sub_big : s24cBaseObs Qv K_par ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) :=
    fun y hy => Or.inl (Or.inl (hy.imp_right fun hp => hOr.hKpar_sub hp))
  have hΦ_disj_P : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) P_pts := by
    refine hΦ_disj.mono_right ?_
    rintro _ hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨x, hxS, rfl⟩
    exact Or.inr (hBall_in_union x hxS (hctr_in_ball x))
  obtain ⟨f₀, hf₀_c, hf₀_b, hf₀_d, hf₀_s⟩ :=
    s24c_resmooth_miss_finite_pts P.continuous_r
      (by norm_num : (0 : ℝ) < 26 / 100) (by norm_num : (0 : ℝ) ≤ 1 / 12)
      (by norm_num : 2 * (26 / 100 : ℝ) + (26 / 100) * (1 / 12) ≤ 1)
      (s24c_r1SlabClear_lipschitz η_fill)
      (s24cBaseObs_isClosed Qv hLift hFull hOr.hKpar_cl) (Finset.finite_toSet _)
      hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij
      (hΦ_disj.mono_right hBase_sub_big) hΦ_disj_P
      (fun y hy => (hΦ_shell y hy).trans (by linarith [(extra05_r1SlabClearRadius η_fill).pos (r p₀)]))
      hf_cont hf_bdry hf_disj
      (fun p hp => (hf_shell p hp).trans (by linarith [(extra05_r1SlabClearRadius η_fill).pos (r p₀)]))
  have hBall_cl : ∀ x : LocIdx, IsClosed (s24cPunctureClosedBall S1 x.1 x.2) := fun x => by
    have hK_cpt : IsCompact (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C x.1).u x.2‖ ≤ (S1.δ x.1).1 x.2}) := by
      have : CompactSpace StandardHandle :=
        @instCompactSpaceProd _ _ _ _
          (isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1))
          (isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1))
      exact (isClosed_le ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
        continuous_const).isCompact.image
        (euc2ProdToEuc4CLM.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd)))
    exact (hK_cpt.image (s24c_baseF_continuous S1 x.1)).isClosed
  let U₃ : Set M := {y : M | dist (r p₀) (r y) < (3 / 10 : ℝ) * R}
  have hU₃_open : IsOpen U₃ := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  have hInd : ∀ done : Finset LocIdx, done ⊆ S_loc →
      ∃ f : Euc 2 → M,
        ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f '' parabLens2D)
          (s24cBaseObs Qv K_par ∪ ⋃ x ∈ done, s24cPunctureClosedBall S1 x.1 x.2) ∧
        (∀ x ∈ S_loc \ done, ctr x ∉ f '' parabLens2D) ∧
        (∀ x ∈ S_loc \ done, ∀ y ∈ f '' parabLens2D ∩ s24cPunctureClosedBall S1 x.1 x.2,
          dist (r p₀) (r y) < (26 / 100 : ℝ) * R) ∧
        f '' parabLens2D ⊆ U₃ := by
    intro done
    induction done using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f₀, hf₀_c, hf₀_b, ?_, fun x hx hmem => ?_, fun x _ y hy => ?_, ?_⟩
      · simpa using hf₀_d.mono_right Set.subset_union_left
      · exact Set.disjoint_left.mp hf₀_d hmem
          (Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem ctr (Finset.mem_sdiff.mp hx).1)))
      · rcases hy.1 with ⟨p, hp, rfl⟩; exact hf₀_s p hp
      · rintro _ ⟨p, hp, rfl⟩; exact (hf₀_s p hp).trans (by dsimp only [R]; linarith)
    | @insert a s ha_not ih =>
      intro hsub
      have haS : a ∈ S_loc := hsub (Finset.mem_insert_self a s)
      have hsS : s ⊆ S_loc := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      obtain ⟨f, hf_c, hf_b, hf_d, hf_ctr, hf_far, hf_u⟩ := ih hsS
      by_cases hAlready : Disjoint (f '' parabLens2D) (s24cPunctureClosedBall S1 a.1 a.2)
      · refine ⟨f, hf_c, hf_b, ?_, fun x hx => hf_ctr x (by
            have := Finset.mem_sdiff.mp hx
            exact Finset.mem_sdiff.mpr ⟨this.1, fun h => this.2 (Finset.mem_insert_of_mem h)⟩),
          fun x hx => hf_far x (by
            have := Finset.mem_sdiff.mp hx
            exact Finset.mem_sdiff.mpr ⟨this.1, fun h => this.2 (Finset.mem_insert_of_mem h)⟩), hf_u⟩
        rw [Set.disjoint_left]; rintro y hy (hb | hu)
        · exact Set.disjoint_left.mp hf_d hy (Or.inl hb)
        · rcases Set.mem_iUnion₂.mp hu with ⟨x, hx, hyx⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact Set.disjoint_left.mp hAlready hy hyx
          · exact Set.disjoint_left.mp hf_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxs, hyx⟩))
      · obtain ⟨y₁, hy₁_f, hy₁_a⟩ := Set.not_disjoint_iff.mp hAlready
        have ha_sd : a ∈ S_loc \ s := Finset.mem_sdiff.mpr ⟨haS, ha_not⟩
        have hBa_sub_U : s24cPunctureClosedBall S1 a.1 a.2 ⊆ U₃ :=
          cdx24_localFillBall_in_3_10 Qv hLift S1 hy₁_a (hf_far a ha_sd y₁ ⟨hy₁_f, hy₁_a⟩)
        let K_rem_ctr : Set M := ((S_loc \ insert a s).image ctr : Set M)
        let K_rem_far : Set M :=
          (⋃ x ∈ S_loc \ insert a s, s24cPunctureClosedBall S1 x.1 x.2) ∩
            {y : M | (26 / 100 : ℝ) * R ≤ dist (r p₀) (r y)}
        let K_av : Set M :=
          (s24cBaseObs Qv K_par ∪ ⋃ x ∈ s, s24cPunctureClosedBall S1 x.1 x.2) ∪
            (K_rem_ctr ∪ K_rem_far)
        have hKav_cl : IsClosed K_av :=
          ((s24cBaseObs_isClosed Qv hLift hFull hOr.hKpar_cl).union
            (s.finite_toSet.isClosed_biUnion fun x _ => hBall_cl x)).union
          ((Finset.finite_toSet _).isClosed.union
            (((S_loc \ insert a s).finite_toSet.isClosed_biUnion fun x _ => hBall_cl x).inter
              (isClosed_le continuous_const (continuous_const.dist P.continuous_r))))
        have hBa_av : Disjoint (s24cPunctureClosedBall S1 a.1 a.2) K_av := by
          rw [Set.disjoint_left]; rintro y hya ((hb | hs') | (hc' | hfar'))
          · exact Set.disjoint_left.mp (hOr.hLoc_disj_baseObs a.1 a.2 (hSloc_notPar a haS)) hya hb
          · rcases Set.mem_iUnion₂.mp hs' with ⟨x, hxs, hyx⟩
            have hne : a ≠ x := fun h => ha_not (h ▸ hxs)
            exact Set.disjoint_left.mp
              (hOr.hLoc_pw a.1 a.2 x.1 x.2 (hSloc_notPar a haS) (hSloc_notPar x (hsS hxs)) hne) hya hyx
          · rcases Finset.mem_image.mp (Finset.mem_coe.mp hc') with ⟨x, hx, rfl⟩
            have hxsd := Finset.mem_sdiff.mp hx
            have hne : a ≠ x := fun h => hxsd.2 (h ▸ Finset.mem_insert_self a s)
            exact Set.disjoint_left.mp
              (hOr.hLoc_pw a.1 a.2 x.1 x.2 (hSloc_notPar a haS) (hSloc_notPar x hxsd.1) hne)
              hya (hctr_in_ball x)
          · rcases Set.mem_iUnion₂.mp hfar'.1 with ⟨x, hx, hyx⟩
            have hxsd := Finset.mem_sdiff.mp hx
            have hne : a ≠ x := fun h => hxsd.2 (h ▸ Finset.mem_insert_self a s)
            exact Set.disjoint_left.mp
              (hOr.hLoc_pw a.1 a.2 x.1 x.2 (hSloc_notPar a haS) (hSloc_notPar x hxsd.1) hne) hya hyx
        have hf_av : Disjoint (f '' parabLens2D) K_av := by
          rw [Set.disjoint_left]; rintro y hy (hd' | (hc' | hfar'))
          · exact Set.disjoint_left.mp hf_d hy hd'
          · rcases Finset.mem_image.mp (Finset.mem_coe.mp hc') with ⟨x, hx, rfl⟩
            have hxsd := Finset.mem_sdiff.mp hx
            exact hf_ctr x (Finset.mem_sdiff.mpr ⟨hxsd.1, fun h => hxsd.2 (Finset.mem_insert_of_mem h)⟩) hy
          · rcases Set.mem_iUnion₂.mp hfar'.1 with ⟨x, hx, hyx⟩
            have hxsd := Finset.mem_sdiff.mp hx
            have hlt := hf_far x
              (Finset.mem_sdiff.mpr ⟨hxsd.1, fun h => hxsd.2 (Finset.mem_insert_of_mem h)⟩) y ⟨hy, hyx⟩
            have hge : (26 / 100 : ℝ) * R ≤ dist (r p₀) (r y) := hfar'.2
            linarith
        have hf_bdry_a : Disjoint (f '' parabLensBdry2D) (s24cPunctureClosedBall S1 a.1 a.2) := by
          rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hya
          rw [hf_b p hp] at hya
          exact Set.disjoint_left.mp hΦ_disj
            ⟨_, Metric.self_subset_thickening hρc0 _ ⟨rfl, rfl, hp.1, hp.2⟩, rfl⟩
            (Or.inr (hBall_in_union a haS hya))
        obtain ⟨U_loc, hUloc_open, hB0_sub, hF_cd, hF_bij, hF_inj⟩ :=
          hOr.hLoc_chart a.1 a.2 (hSloc_notPar a haS)
        obtain ⟨_, f', _, hf'_c, hf'_b, hf'_d, hf'_u⟩ :=
          v0d_clear_localFill_puncture_noUF S1 a.1 a.2 (hSloc_notPar a haS)
            hUloc_open hB0_sub hF_cd hF_bij hF_inj
            hKav_cl hU₃_open hBa_av hBa_sub_U
            hf_c hf_av hf_u hf_bdry_a (hf_ctr a ha_sd)
        refine ⟨f', hf'_c, fun p hp => (hf'_b p hp).trans (hf_b p hp), ?_, ?_, ?_, hf'_u⟩
        · rw [Set.disjoint_left]; rintro y hy (hb | hu)
          · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inl hb))))
          · rcases Set.mem_iUnion₂.mp hu with ⟨x, hx, hyx⟩
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inr hyx))
            · exact Set.disjoint_left.mp hf'_d hy
                (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxs, hyx⟩)))))
        · intro x hx hmem
          exact Set.disjoint_left.mp hf'_d hmem
            (Or.inl (Or.inl (Or.inr (Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem ctr hx))))))
        · intro x hx y ⟨hyf, hyx⟩
          by_contra hge; push Not at hge
          exact Set.disjoint_left.mp hf'_d hyf
            (Or.inl (Or.inl (Or.inr (Or.inr ⟨Set.mem_iUnion₂.mpr ⟨x, hx, hyx⟩, hge⟩))))
  obtain ⟨f₁, hf₁_c, hf₁_b, hf₁_d, _, _, hf₁_u⟩ := hInd S_loc (Finset.Subset.refl _)
  refine ⟨f₁, hf₁_c, hf₁_b, ?_, fun p hp => hf₁_u ⟨p, hp, rfl⟩⟩
  rw [Set.disjoint_left]; rintro y hy (hb | hloc)
  · exact Set.disjoint_left.mp hf₁_d hy (Or.inl hb)
  · rcases Set.mem_iUnion.mp hloc with ⟨l, hl⟩
    rcases Set.mem_iUnion.mp hl with ⟨j, hj⟩
    cases hk : S1.kind l j with
    | parallelTorus => simp [hk] at hj
    | localFill =>
      simp only [hk] at hj
      have hl_mem : l ∈ L_fin :=
        (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (3 / 10)).mem_toFinset.mpr
          ⟨y, Or.inr (Set.mem_iUnion.mpr ⟨j, by simp only [hk]; exact hj⟩),
            le_of_lt (show dist (r p₀) (r y) < (3 / 10 : ℝ) * R from hf₁_u hy)⟩
      have hnp : ¬ S1.isParTorus l j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
      have hxS : (⟨l, j⟩ : LocIdx) ∈ S_loc :=
        Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hl_mem, Finset.mem_univ j⟩, hnp⟩
      exact Set.disjoint_left.mp hf₁_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨⟨l, j⟩, hxS, hj⟩))


end
#print axioms cdx24_stepC_pass1_clear_localFill_sweep
end Poincare4DModern.Core
