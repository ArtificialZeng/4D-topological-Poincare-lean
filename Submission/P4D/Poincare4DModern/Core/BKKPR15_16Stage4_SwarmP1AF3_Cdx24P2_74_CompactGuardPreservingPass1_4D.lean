import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_73_CompactGuardPass1Rooms4D

set_option maxSynthPendingDepth 3

set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical
section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
private lemma cdx24P2_p01_bodyNeckWithout_subset
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ) :
    sub24BodyNeckObsWithoutCarrier Qv l ⊆ extra05_bodyAndNeckSlabObs Qv := by
  rintro y ((((hW | hCol) | hCar) | hNS) | hSlab)
  · exact Or.inl (Or.inl (Or.inl hW))
  · exact Or.inl (Or.inl (Or.inr hCol))
  · rcases Set.mem_iUnion.mp hCar with ⟨m, hm⟩
    exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m.1, hm⟩))
  · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨m.1, hm⟩)
  · exact Or.inr (Set.mem_iUnion.mpr ⟨l, Or.inr hSlab⟩)

private lemma cdx24P2_p01_cornerImgBall_step
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    {p₀ y₁ : M} {l : Qv.Q.S.κ} {c₁ c₂ : ℝ}
    (hc₁ : c₁ ≤ 32 / 100) (hc_gap : c₁ + 1 / 108 ≤ c₂)
    (hy₁ : y₁ ∈ (Qv.Q.cornerChart l).chart.imgBall)
    (hy₁_sh : dist (r p₀) (r y₁) < c₁ * extra05_r1SlabClearRadius η_fill (r p₀)) :
    (Qv.Q.cornerChart l).chart.imgBall ⊆
      {y : M | dist (r p₀) (r y) < c₂ * extra05_r1SlabClearRadius η_fill (r p₀)} := by
  intro y hy
  set R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  have hη₁ : extra05_r1SlabClearRadius η_fill (r y₁) ≤ (4 / 3 : ℝ) * R := by
    have hlip := s24c_r1SlabClear_lipschitz η_fill (r p₀) (r y₁)
    have h1 := (abs_le.mp hlip).1
    have h2 := (abs_le.mp hlip).2
    have hlt32 : dist (r p₀) (r y₁) < (32 / 100 : ℝ) * R := hy₁_sh.trans_le (by nlinarith)
    linarith
  have hd : dist (r y₁) (r y) < extra05_r1SlabClearRadius η_fill (r y₁) / 144 := by
    have h1 := (Qv.Q.cornerChart l).imgBall_small y₁ hy₁ y hy
    have h2 : stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) (r y₁) ≤
        stage4TwoRoundEta_v4 η_fill (r y₁) := by
      rw [stage4PieceRadius_eq_div_A3]
      have hdiv : _ / (7680 : ℝ) ≤ stage4TwoRoundEta_v4 η_fill (r y₁) / 7680 :=
        div_le_div_of_nonneg_right (stage4TargetRadius_lt_etaFill_A3 _ (r y₁)).le (by norm_num)
      have hpos := (stage4TwoRoundEta_v4 η_fill).pos (r y₁)
      linarith
    have h3 := (h1.trans_le h2).trans_le (sub24_twoRoundEta_le_preSlab2 η_fill (r y₁))
    rwa [s24c_r1PreSlab2_eq_div] at h3
  have htri := dist_triangle (r p₀) (r y₁) (r y)
  change dist (r p₀) (r y) < c₂ * R
  nlinarith

private lemma cdx24P2_p01_ball_step
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {p₀ y₁ : M} {l : Qv.Q.S.κ} {j : Fin (S1.C l).g} {c₁ c₂ : ℝ}
    (hc₁ : c₁ ≤ 32 / 100) (hc_gap : c₁ + 1 / 108 ≤ c₂)
    (hy₁ : y₁ ∈ s24cPunctureClosedBall S1 l j)
    (hy₁_sh : dist (r p₀) (r y₁) < c₁ * extra05_r1SlabClearRadius η_fill (r p₀)) :
    s24cPunctureClosedBall S1 l j ⊆
      {y : M | dist (r p₀) (r y) < c₂ * extra05_r1SlabClearRadius η_fill (r p₀)} := by
  intro y hy
  set R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  have hη₁ : extra05_r1SlabClearRadius η_fill (r y₁) ≤ (4 / 3 : ℝ) * R := by
    have hlip := s24c_r1SlabClear_lipschitz η_fill (r p₀) (r y₁)
    have h1 := (abs_le.mp hlip).1
    have h2 := (abs_le.mp hlip).2
    have hlt32 : dist (r p₀) (r y₁) < (32 / 100 : ℝ) * R := hy₁_sh.trans_le (by nlinarith)
    linarith
  have hd : dist (r y₁) (r y) < extra05_r1SlabClearRadius η_fill (r y₁) / 144 := by
    have h := (s24c_punctureClosedBall_small Qv hLift S1 l j y₁ hy₁ y hy).trans_le
      (sub24_twoRoundEta_le_preSlab2 η_fill (r y₁))
    rwa [s24c_r1PreSlab2_eq_div] at h
  have htri := dist_triangle (r p₀) (r y₁) (r y)
  change dist (r p₀) (r y) < c₂ * R
  nlinarith

set_option maxHeartbeats 1800000 in
theorem cdx24P2_pass1_preserve_compactGuards
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hCL : V0Stage1ClosedLocalFillClear S1)
    {Z_bdry : Set M}
    (boxSpec : ∀ m : Qv.Q.S.κ, Cdx24P2CompactGuardSpec Qv Z_bdry m)
    (hClass : ∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
      Cdx24P2LocalGuardRadialClass S1 boxSpec l j)
    {p₀ : M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (27 / 100 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))
    {f₀ : Euc 2 → M}
    (hf₀_cont : ContinuousOn f₀ parabLens2D)
    (hf₀_bdry : ∀ p ∈ parabLensBdry2D, f₀ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf₀_bdry_Z : f₀ '' parabLensBdry2D ⊆ Z_bdry)
    (hf₀_disj : Disjoint (f₀ '' parabLens2D)
      (extra05_bodyAndNeckSlabObs Qv ∪ ⋃ m : Qv.Q.S.κ, (boxSpec m).B_box))
    (hf₀_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f₀ p)) < (27 / 100 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    ∃ f₁ : Euc 2 → M,
      ContinuousOn f₁ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₁ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₁ '' parabLens2D)
        (extra05_bodyAndNeckSlabObs Qv ∪ s24cLocalFillUnion S1 ∪
          ⋃ m : Qv.Q.S.κ, (boxSpec m).B_box) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f₁ p)) < (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) := by
  classical
  let R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  let B_all : Set M := ⋃ m : Qv.Q.S.κ, (boxSpec m).B_box
  have hBall_cl_all : IsClosed B_all := cdx24P2_guardUnion_isClosed hFull boxSpec
  let K_base : Set M := extra05_bodyAndNeckSlabObs Qv ∪ B_all
  have hKbase_cl : IsClosed K_base := (extra05_isClosed_bodyAndNeckSlabObs Qv hLift).union hBall_cl_all
  -- Shrink `ρ_c` to `ρ_col` so `Φ_col '' thickening ρ_col parabLensBdry4D` also avoids `K_base`!
  have hBdry4_disj : Disjoint (Φ_col '' parabLensBdry4D) K_base := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, ⟨hz0, hz3, hz1, hz2⟩, rfl⟩ hObs
    let p : Euc 2 := WithLp.toLp 2 ![z 1, z 2]
    have hp : p ∈ parabLensBdry2D := ⟨hz1, hz2⟩
    have hzEq : WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] = z := by
      ext k; fin_cases k
      · exact hz0.symm
      · rfl
      · rfl
      · exact hz3.symm
    have hfp : f₀ p = Φ_col z := (hf₀_bdry p hp).trans (congrArg Φ_col hzEq)
    exact Set.disjoint_left.mp hf₀_disj ⟨p, sub24_parabLensBdry2D_subset_parabLens2D hp, hfp⟩ hObs
  let W_col : Set Euc4 := Metric.thickening ρ_c parabLensBdry4D ∩ Φ_col ⁻¹' K_baseᶜ
  have hWcol_open : IsOpen W_col :=
    hΦ_sm.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hKbase_cl.isOpen_compl
  obtain ⟨ρ_a, hρa0, hρa_sub⟩ :=
    isCompact_parabLensBdry4D.exists_thickening_subset_open hWcol_open fun z hz =>
      ⟨Metric.self_subset_thickening hρc0 parabLensBdry4D hz,
        fun h => Set.disjoint_left.mp hBdry4_disj ⟨z, hz, rfl⟩ h⟩
  let ρ_col : ℝ := min ρ_a ρ_c
  have hρcol0 : 0 < ρ_col := lt_min hρa0 hρc0
  have hρcol1 : ρ_col < 1 / 4 := (min_le_right _ _).trans_lt hρc1
  have hTh_sub_c : Metric.thickening ρ_col parabLensBdry4D ⊆ Metric.thickening ρ_c parabLensBdry4D :=
    Metric.thickening_mono (min_le_right _ _) _
  have hTh_sub_a : Metric.thickening ρ_col parabLensBdry4D ⊆ Metric.thickening ρ_a parabLensBdry4D :=
    Metric.thickening_mono (min_le_left _ _) _
  have hΦ_disj_base : Disjoint (Φ_col '' Metric.thickening ρ_col parabLensBdry4D) K_base := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hObs
    exact (hρa_sub (hTh_sub_a hz)).2 hObs
  -- Finite index set of `.localFill` balls inside the `< (3 / 10) * R` shell:
  let L_fin : Finset Qv.Q.S.κ := (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (3 / 10)).toFinset
  let LocIdx := Σ l : Qv.Q.S.κ, Fin (S1.C l).g
  let S_loc : Finset LocIdx :=
    (L_fin.sigma fun l => (Finset.univ : Finset (Fin (S1.C l).g))).filter
      fun x => ¬ S1.isParTorus x.1 x.2
  have hSloc_notPar : ∀ x ∈ S_loc, ¬ S1.isParTorus x.1 x.2 := fun x hx => (Finset.mem_filter.mp hx).2
  let S_ext : Finset LocIdx :=
    S_loc.filter fun x => Disjoint (s24cPunctureClosedBall S1 x.1 x.2) K_base
  let S_int : Finset LocIdx :=
    (S_loc \ S_ext).filter fun x =>
      s24cPunctureClosedBall S1 x.1 x.2 ⊆ Qv.swarmClosedTorusCarrier x.1 ∪ (boxSpec x.1).B_box
  let S_bdy : Finset LocIdx := (S_loc \ S_ext) \ S_int
  let ctr : LocIdx → M := fun x =>
    (S1.B.base x.1).F (S1.ρ x.1) (euc2ProdToEuc4 ((S1.C x.1).u x.2, 0))
  have hctr_in_ball : ∀ x : LocIdx, ctr x ∈ s24cPunctureClosedBall S1 x.1 x.2 := fun x => by
    let p : StandardHandle :=
      (⟨(S1.C x.1).u x.2, mem_closedBall_zero_iff.mpr
        (by linarith [(S1.C x.1).size_pos (S1.δ x.1) x.2, (S1.C x.1).size_in (S1.δ x.1) x.2])⟩,
       ⟨0, mem_closedBall_self zero_le_one⟩)
    exact ⟨handleToEuc4 p, ⟨p, by simpa [p] using ((S1.C x.1).size_pos (S1.δ x.1) x.2).le, rfl⟩, rfl⟩
  have hBall_in_union : ∀ x ∈ S_loc, s24cPunctureClosedBall S1 x.1 x.2 ⊆ s24cLocalFillUnion S1 := by
    intro x hx y hy
    refine Set.mem_iUnion.mpr ⟨x.1, Set.mem_iUnion.mpr ⟨x.2, ?_⟩⟩
    cases hk : S1.kind x.1 x.2 with
    | parallelTorus =>
        exact False.elim (hSloc_notPar x hx (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
    | localFill => exact hy
  have hBall_cl : ∀ x : LocIdx, IsClosed (s24cPunctureClosedBall S1 x.1 x.2) := fun x =>
    (s24cPunctureClosedBall_isCompact S1 x.1 x.2).isClosed
  -- Phase 1A: clear all exterior `.localFill` balls `S_ext` inside `< (288 / 1000) * R` preserving `K_base`!
  let P_pts : Set M := (S_ext.image ctr : Set M)
  have hΦ_disj_P : Disjoint (Φ_col '' Metric.thickening ρ_col parabLensBdry4D) P_pts := by
    refine (hΦ_disj.mono_left (Set.image_mono hTh_sub_c)).mono_right ?_
    rintro _ hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨x, hxS, rfl⟩
    exact Or.inr (hBall_in_union x (Finset.mem_filter.mp hxS).1 (hctr_in_ball x))
  obtain ⟨f_mid0, hfm0_c, hfm0_b, hfm0_d, hfm0_s⟩ :=
    s24c_resmooth_miss_finite_pts P.continuous_r
      (by norm_num : (0 : ℝ) < 275 / 1000) (by norm_num : (0 : ℝ) ≤ 1 / 12)
      (by norm_num : 2 * (275 / 1000 : ℝ) + (275 / 1000) * (1 / 12) ≤ 1)
      (s24c_r1SlabClear_lipschitz η_fill)
      hKbase_cl (Finset.finite_toSet _)
      hρcol0 hρcol1 (hΦ_sm.mono hTh_sub_c) (hΦ_inj.mono hTh_sub_c)
      (fun z hz => hΦ_bij z (hTh_sub_c hz))
      hΦ_disj_base hΦ_disj_P
      (fun y hy => (hΦ_shell y (Set.image_mono hTh_sub_c hy)).trans (by linarith [hR]))
      hf₀_cont hf₀_bdry hf₀_disj
      (fun p hp => (hf₀_shell p hp).trans (by linarith [hR]))
  let U_288 : Set M := {y : M | dist (r p₀) (r y) < (288 / 1000 : ℝ) * R}
  have hU288_open : IsOpen U_288 := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  have hInd_ext : ∀ done : Finset LocIdx, done ⊆ S_ext →
      ∃ f : Euc 2 → M,
        ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f '' parabLens2D)
          (K_base ∪ ⋃ x ∈ done, s24cPunctureClosedBall S1 x.1 x.2) ∧
        (∀ x ∈ S_ext \ done, ctr x ∉ f '' parabLens2D) ∧
        (∀ x ∈ S_ext \ done, ∀ y ∈ f '' parabLens2D ∩ s24cPunctureClosedBall S1 x.1 x.2,
          dist (r p₀) (r y) < (275 / 1000 : ℝ) * R) ∧
        f '' parabLens2D ⊆ U_288 := by
    intro done
    induction done using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f_mid0, hfm0_c, hfm0_b, ?_, fun x hx hmem => ?_, fun x _ y hy => ?_, ?_⟩
      · simpa using hfm0_d.mono_right Set.subset_union_left
      · exact Set.disjoint_left.mp hfm0_d hmem
          (Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem ctr (Finset.mem_sdiff.mp hx).1)))
      · rcases hy.1 with ⟨p, hp, rfl⟩; exact hfm0_s p hp
      · rintro _ ⟨p, hp, rfl⟩; exact (hfm0_s p hp).trans (by dsimp only [R]; linarith)
    | @insert a s ha_not ih =>
      intro hsub
      have haE : a ∈ S_ext := hsub (Finset.mem_insert_self a s)
      have haS : a ∈ S_loc := (Finset.mem_filter.mp haE).1
      have haDisjBase : Disjoint (s24cPunctureClosedBall S1 a.1 a.2) K_base :=
        (Finset.mem_filter.mp haE).2
      have hsE : s ⊆ S_ext := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      obtain ⟨f, hf_c, hf_b, hf_d, hf_ctr, hf_far, hf_u⟩ := ih hsE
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
        have ha_sd : a ∈ S_ext \ s := Finset.mem_sdiff.mpr ⟨haE, ha_not⟩
        have hBa_sub_U : s24cPunctureClosedBall S1 a.1 a.2 ⊆ U_288 :=
          cdx24P2_p01_ball_step Qv hLift S1 (by norm_num) (by norm_num)
            hy₁_a (hf_far a ha_sd y₁ ⟨hy₁_f, hy₁_a⟩)
        let K_rem_ctr : Set M := ((S_ext \ insert a s).image ctr : Set M)
        let K_rem_far : Set M :=
          (⋃ x ∈ S_ext \ insert a s, s24cPunctureClosedBall S1 x.1 x.2) ∩
            {y : M | (275 / 1000 : ℝ) * R ≤ dist (r p₀) (r y)}
        let K_av : Set M :=
          (K_base ∪ ⋃ x ∈ s, s24cPunctureClosedBall S1 x.1 x.2) ∪ (K_rem_ctr ∪ K_rem_far)
        have hKav_cl : IsClosed K_av :=
          (hKbase_cl.union (s.finite_toSet.isClosed_biUnion fun x _ => hBall_cl x)).union
            ((Finset.finite_toSet _).isClosed.union
              (((S_ext \ insert a s).finite_toSet.isClosed_biUnion fun x _ => hBall_cl x).inter
                (isClosed_le continuous_const (continuous_const.dist P.continuous_r))))
        have hBa_av : Disjoint (s24cPunctureClosedBall S1 a.1 a.2) K_av := by
          rw [Set.disjoint_left]; rintro y hya ((hb | hs') | (hc' | hfar'))
          · exact Set.disjoint_left.mp haDisjBase hya hb
          · rcases Set.mem_iUnion₂.mp hs' with ⟨x, hxs, hyx⟩
            have hne : a ≠ x := fun h => ha_not (h ▸ hxs)
            exact Set.disjoint_left.mp
              (hCL.hLoc_pw a.1 a.2 x.1 x.2 (hSloc_notPar a haS)
                (hSloc_notPar x (Finset.mem_filter.mp (hsE hxs)).1) hne) hya hyx
          · rcases Finset.mem_image.mp (Finset.mem_coe.mp hc') with ⟨x, hx, rfl⟩
            have hxsd := Finset.mem_sdiff.mp hx
            have hne : a ≠ x := fun h => hxsd.2 (h ▸ Finset.mem_insert_self a s)
            exact Set.disjoint_left.mp
              (hCL.hLoc_pw a.1 a.2 x.1 x.2 (hSloc_notPar a haS)
                (hSloc_notPar x (Finset.mem_filter.mp hxsd.1).1) hne) hya (hctr_in_ball x)
          · rcases Set.mem_iUnion₂.mp hfar'.1 with ⟨x, hx, hyx⟩
            have hxsd := Finset.mem_sdiff.mp hx
            have hne : a ≠ x := fun h => hxsd.2 (h ▸ Finset.mem_insert_self a s)
            exact Set.disjoint_left.mp
              (hCL.hLoc_pw a.1 a.2 x.1 x.2 (hSloc_notPar a haS)
                (hSloc_notPar x (Finset.mem_filter.mp hxsd.1).1) hne) hya hyx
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
            have hge : (275 / 1000 : ℝ) * R ≤ dist (r p₀) (r y) := hfar'.2
            linarith
        have hf_bdry_a : Disjoint (f '' parabLensBdry2D) (s24cPunctureClosedBall S1 a.1 a.2) := by
          rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hya
          rw [hf_b p hp] at hya
          exact Set.disjoint_left.mp hΦ_disj
            ⟨_, Metric.self_subset_thickening hρc0 _ ⟨rfl, rfl, hp.1, hp.2⟩, rfl⟩
            (Or.inr (hBall_in_union a haS hya))
        obtain ⟨U_loc, hUloc_o, hB_sub, hF_cd, hF_bij, hF_inj⟩ :=
          hCL.hLoc_chart a.1 a.2 (hSloc_notPar a haS)
        obtain ⟨_, f', _, hf'_c, hf'_b, hf'_d, hf'_u⟩ :=
          v0d_clear_localFill_puncture_noUF S1 a.1 a.2 (hSloc_notPar a haS)
            hUloc_o hB_sub hF_cd hF_bij hF_inj hKav_cl hU288_open hBa_av hBa_sub_U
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
  obtain ⟨f_ext, hfe_c, hfe_b, hfe_d, _, _, hfe_u⟩ := hInd_ext S_ext (Finset.Subset.refl _)
  -- Phase 1B: clear all radial-sector boundary `.localFill` balls `S_bdy` inside `< (3 / 10) * R`
  -- preserving `K_base` AND all already-cleared balls!
  let U_30 : Set M := {y : M | dist (r p₀) (r y) < (3 / 10 : ℝ) * R}
  have hU30_open : IsOpen U_30 := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  have hInd_bdy : ∀ done : Finset LocIdx, done ⊆ S_bdy →
      ∃ f : Euc 2 → M,
        ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f '' parabLens2D)
          (K_base ∪ (⋃ x ∈ S_ext, s24cPunctureClosedBall S1 x.1 x.2) ∪
            (⋃ x ∈ done, s24cPunctureClosedBall S1 x.1 x.2)) ∧
        (∀ x ∈ S_bdy \ done, ∀ y ∈ f '' parabLens2D ∩ s24cPunctureClosedBall S1 x.1 x.2,
          dist (r p₀) (r y) < (288 / 1000 : ℝ) * R) ∧
        f '' parabLens2D ⊆ U_30 := by
    intro done
    induction done using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f_ext, hfe_c, hfe_b, ?_, fun x _ y hy => hfe_u hy.1,
        fun y hy => by
          have hlt : dist (r p₀) (r y) < (288 / 1000 : ℝ) * R := hfe_u hy
          change dist (r p₀) (r y) < (3 / 10 : ℝ) * R
          linarith [hR]⟩
      simpa using hfe_d
    | @insert a s ha_not ih =>
      intro hsub
      have haB : a ∈ S_bdy := hsub (Finset.mem_insert_self a s)
      have ha_s1 : a ∈ S_loc \ S_ext := (Finset.mem_sdiff.mp haB).1
      have haS : a ∈ S_loc := (Finset.mem_sdiff.mp ha_s1).1
      have ha_notExt : a ∉ S_ext := (Finset.mem_sdiff.mp ha_s1).2
      have ha_notInt : a ∉ S_int := (Finset.mem_sdiff.mp haB).2
      have hsB : s ⊆ S_bdy := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      obtain ⟨f, hf_c, hf_b, hf_d, hf_far, hf_u⟩ := ih hsB
      by_cases hAlready : Disjoint (f '' parabLens2D) (s24cPunctureClosedBall S1 a.1 a.2)
      · refine ⟨f, hf_c, hf_b, ?_, fun x hx => hf_far x (by
            have := Finset.mem_sdiff.mp hx
            exact Finset.mem_sdiff.mpr ⟨this.1, fun h => this.2 (Finset.mem_insert_of_mem h)⟩), hf_u⟩
        rw [Set.disjoint_left]; rintro y hy ((hb | he) | hd)
        · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inl hb))
        · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inr he))
        · rcases Set.mem_iUnion₂.mp hd with ⟨x, hx, hyx⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact Set.disjoint_left.mp hAlready hy hyx
          · exact Set.disjoint_left.mp hf_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxs, hyx⟩))
      · obtain ⟨y₁, hy₁_f, hy₁_a⟩ := Set.not_disjoint_iff.mp hAlready
        have hNotExt : ¬ Disjoint (s24cPunctureClosedBall S1 a.1 a.2) K_base := fun hd =>
          ha_notExt (Finset.mem_filter.mpr ⟨haS, hd⟩)
        have hNotInt : ¬ (s24cPunctureClosedBall S1 a.1 a.2 ⊆
            Qv.swarmClosedTorusCarrier a.1 ∪ (boxSpec a.1).B_box) := fun hs' =>
          ha_notInt (Finset.mem_filter.mpr ⟨ha_s1, hs'⟩)
        have hCla := hClass a.1 a.2 (hSloc_notPar a haS)
        rcases hCla with hdisj' | hsub' | ⟨z₀,ε_r,d,hε0,_hd,hε16,hεR,hball_sub,hSout_stat,hSout_loc⟩
        · exact False.elim (hNotExt hdisj')
        · exact False.elim (hNotInt hsub')
        · have hSout_img : (Qv.Q.cornerChart a.1).chart.scaledEmbed ''
              cdx24P2RadialPatch z₀ (cliffR0+4*ε_r) d ⊆ (Qv.Q.cornerChart a.1).chart.imgBall := by
            rintro _ ⟨z,hz,rfl⟩
            exact (Qv.Q.cornerChart a.1).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart a.1).scale_four.le
              ⟨z,Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2:ℝ) ≤ 4)
                (cliffRhoSq_lt_bounds (by linarith [cliffR0_pos] : 0 ≤ cliffR0+4*ε_r)
                  (by linarith [cliffR0_pos]) hz.2.1).2.2.2.2),rfl⟩
          have hy₁_img : y₁ ∈ (Qv.Q.cornerChart a.1).chart.imgBall := by
            rcases hball_sub hy₁_a with hc | ⟨z,hz,rfl⟩
            · exact False.elim (Set.disjoint_left.mp hf_d hy₁_f
                (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨a.1,hc⟩)))))))
            · exact (Qv.Q.cornerChart a.1).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart a.1).scale_four.le
                ⟨z,Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2:ℝ) ≤ 4)
                  (cliffRhoSq_lt_bounds (by linarith [cliffR0_pos] : 0 ≤ cliffR0+ε_r)
                    (by linarith) hz.2.1).2.2.2.2),rfl⟩
          have hImg_U30 : (Qv.Q.cornerChart a.1).chart.imgBall ⊆ U_30 :=
            cdx24P2_p01_cornerImgBall_step Qv (by norm_num) (by norm_num) hy₁_img
              (hf_far a (Finset.mem_sdiff.mpr ⟨haB, ha_not⟩) y₁ ⟨hy₁_f, hy₁_a⟩)
          let K_rem_far : Set M :=
            (⋃ x ∈ S_bdy \ insert a s, s24cPunctureClosedBall S1 x.1 x.2) ∩
              {y : M | (288 / 1000 : ℝ) * R ≤ dist (r p₀) (r y)}
          let K_out : Set M :=
            (sub24BodyNeckObsWithoutCarrier Qv a.1 ∪ B_all) ∪
            (⋃ x ∈ S_ext, s24cPunctureClosedBall S1 x.1 x.2) ∪
            (⋃ x ∈ s, s24cPunctureClosedBall S1 x.1 x.2) ∪ K_rem_far
          have hKout_cl : IsClosed K_out :=
            ((((sub24_bodyNeckObsWithoutCarrier_isClosed Qv hLift hFull.cornerChart_lf a.1).union
                hBall_cl_all).union (S_ext.finite_toSet.isClosed_biUnion fun x _ => hBall_cl x)).union
              (s.finite_toSet.isClosed_biUnion fun x _ => hBall_cl x)).union
              (((S_bdy \ insert a s).finite_toSet.isClosed_biUnion fun x _ => hBall_cl x).inter
                (isClosed_le continuous_const (continuous_const.dist P.continuous_r)))
          have hf_avoid_out : Disjoint (f '' parabLens2D) K_out := by
            rw [Set.disjoint_left]; rintro y hy ((((hObs | hBox) | hExt) | hS) | hF)
            · exact Set.disjoint_left.mp hf_d hy
                (Or.inl (Or.inl (Or.inl (cdx24P2_p01_bodyNeckWithout_subset Qv a.1 hObs))))
            · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inl (Or.inr hBox)))
            · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inr hExt))
            · exact Set.disjoint_left.mp hf_d hy (Or.inr hS)
            · rcases Set.mem_iUnion₂.mp hF.1 with ⟨x, hx, hyx⟩
              have hxsd := Finset.mem_sdiff.mp hx
              have hlt := hf_far x
                (Finset.mem_sdiff.mpr ⟨hxsd.1, fun h => hxsd.2 (Finset.mem_insert_of_mem h)⟩) y ⟨hy, hyx⟩
              have hge : (288 / 1000 : ℝ) * R ≤ dist (r p₀) (r y) := hF.2
              linarith
          have hf_avoid_car : Disjoint (f '' parabLens2D)
              ((Qv.Q.cornerChart a.1).chart.scaledEmbed '' {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2}) := by
            rw [← sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift a.1]
            exact hf_d.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨a.1, h⟩))))))
          have hSout_avoid_out : Disjoint
              ((Qv.Q.cornerChart a.1).chart.scaledEmbed '' cdx24P2RadialPatch z₀ (cliffR0+4*ε_r) d) K_out := by
            rw [Set.disjoint_left]; rintro y hy ((((hObs | hBox) | hExt) | hS) | hF)
            · exact Set.disjoint_left.mp hSout_stat hy (Or.inl (Or.inl hObs))
            · exact Set.disjoint_left.mp hSout_stat hy (Or.inr hBox)
            · rcases Set.mem_iUnion₂.mp hExt with ⟨x,hx,hyx⟩
              have hne : x ≠ a := fun h => ha_notExt (h ▸ hx)
              exact Set.disjoint_left.mp
                (hSout_loc x.1 x.2 (hSloc_notPar x (Finset.mem_filter.mp hx).1) hne) hy hyx
            · rcases Set.mem_iUnion₂.mp hS with ⟨x,hx,hyx⟩
              have hne : x ≠ a := fun h => ha_not (h ▸ hx)
              have hxS : x ∈ S_loc := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hsB hx)).1).1
              exact Set.disjoint_left.mp (hSout_loc x.1 x.2 (hSloc_notPar x hxS) hne) hy hyx
            · rcases Set.mem_iUnion₂.mp hF.1 with ⟨x,hx,hyx⟩
              have hxsd := Finset.mem_sdiff.mp hx
              have hne : x ≠ a := fun h => hxsd.2 (h ▸ Finset.mem_insert_self a s)
              have hxS : x ∈ S_loc := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxsd.1).1).1
              exact Set.disjoint_left.mp (hSout_loc x.1 x.2 (hSloc_notPar x hxS) hne) hy hyx
          have hSout_avoid_bdry : Disjoint
              ((Qv.Q.cornerChart a.1).chart.scaledEmbed '' cdx24P2RadialPatch z₀ (cliffR0+4*ε_r) d)
              (f '' parabLensBdry2D) :=
            hSout_stat.mono_right fun _ ⟨p, hp, hEq⟩ => by
              rw [hf_b p hp, ← hf₀_bdry p hp] at hEq
              exact Or.inl (Or.inr (hf₀_bdry_Z ⟨p, hp, hEq⟩))
          obtain ⟨f', hf'_c, hf'_b, hf'_d, hf'_u⟩ :=
            cdx24P2_cliffRadPush_clear_localPatch_one (Qv.Q.cornerChart a.1).chart
              (Qv.Q.cornerChart a.1).scale_four z₀ hε0 hε16 hεR hKout_cl hU30_open
              hf_c hf_avoid_out hf_avoid_car hf_u hSout_avoid_out hSout_avoid_bdry
              (hSout_img.trans hImg_U30)
          refine ⟨f', hf'_c, fun p hp => (hf'_b p hp).trans (hf_b p hp), ?_, ?_, hf'_u⟩
          · rw [Set.disjoint_left]; rintro y hy (((hObs | hBall) | hExt) | hD)
            · rcases sub24_extra05_bodyAndNeckSlabObs_subset_split Qv hLift a.1 hObs with hNo | hCar
              · exact Set.disjoint_left.mp hf'_d hy
                  (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hNo))))))
              · rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift a.1] at hCar
                exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inr hCar))
            · exact Set.disjoint_left.mp hf'_d hy
                (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hBall))))))
            · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hExt)))))
            · rcases Set.mem_iUnion₂.mp hD with ⟨x, hx, hyx⟩
              rcases Finset.mem_insert.mp hx with rfl | hxs
              · rcases hball_sub hyx with hc | hp
                · rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift x.1] at hc
                  exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inr hc))
                · exact Set.disjoint_left.mp hf'_d hy (Or.inr hp)
              · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxs, hyx⟩)))))
          · intro x hx y ⟨hyf, hyx⟩
            by_contra hge; push Not at hge
            exact Set.disjoint_left.mp hf'_d hyf
              (Or.inl (Or.inl (Or.inr ⟨Set.mem_iUnion₂.mpr ⟨x, hx, hyx⟩, hge⟩)))
  obtain ⟨f₁, hf₁_c, hf₁_b, hf₁_d, _, hf₁_u⟩ := hInd_bdy S_bdy (Finset.Subset.refl _)
  refine ⟨f₁, hf₁_c, hf₁_b, ?_, fun p hp => hf₁_u ⟨p, hp, rfl⟩⟩
  rw [Set.disjoint_left]; rintro y hy ((hObs | hLoc) | hBox)
  · exact Set.disjoint_left.mp hf₁_d hy (Or.inl (Or.inl (Or.inl hObs)))
  · rcases Set.mem_iUnion.mp hLoc with ⟨l, hl⟩
    rcases Set.mem_iUnion.mp hl with ⟨j, hj⟩
    cases hk : S1.kind l j with
    | parallelTorus => simp [hk] at hj
    | localFill =>
      simp only [hk] at hj
      have hnotP : ¬ S1.isParTorus l j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
      have hy_lt : dist (r p₀) (r y) < (3 / 10 : ℝ) * R := hf₁_u hy
      have hlL : l ∈ L_fin :=
        (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (3 / 10)).mem_toFinset.mpr
          ⟨y, Or.inr (Set.mem_iUnion.mpr ⟨j, by simp [hk, hj]⟩), le_of_lt hy_lt⟩
      let x : LocIdx := ⟨l, j⟩
      have hxS : x ∈ S_loc :=
        Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hlL, Finset.mem_univ j⟩, hnotP⟩
      by_cases hxE : x ∈ S_ext
      · exact Set.disjoint_left.mp hf₁_d hy (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxE, hj⟩)))
      · by_cases hxI : x ∈ S_int
        · have hsubI := (Finset.mem_filter.mp hxI).2
          rcases hsubI hj with hCar | hBoxL
          · exact Set.disjoint_left.mp hf₁_d hy
              (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hCar⟩))))))
          · exact Set.disjoint_left.mp hf₁_d hy
              (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hBoxL⟩))))
        · have hxB : x ∈ S_bdy := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxS, hxE⟩, hxI⟩
          exact Set.disjoint_left.mp hf₁_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxB, hj⟩))
  · exact Set.disjoint_left.mp hf₁_d hy (Or.inl (Or.inl (Or.inr hBox)))


end
#print axioms cdx24P2_pass1_preserve_compactGuards
end Poincare4DModern.Core
