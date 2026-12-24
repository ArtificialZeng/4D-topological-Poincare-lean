import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_71_SelectedCompactGuardSpec4D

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
private lemma cdx24P2_bodyNeckWithout_subset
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

private lemma cdx24P2_cornerImgBall_step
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

set_option maxHeartbeats 1200000 in
/-- **Pass 0 (`cdx24P2_pass0_clear_all_compactGuards`)**:
Runs BEFORE Pass 1 (no `.localFill` obstacle yet!), clearing ALL Pass-0 boxes
`⋃ l, (boxSpec l).B_box` from `f_raw` (`< (1 / 4) * R`) inside `< (27 / 100) * R`,
fixing `parabLensBdry2D` identically and preserving ALL of `extra05_bodyAndNeckSlabObs Qv`! -/
theorem cdx24P2_pass0_clear_all_compactGuards
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {Z_bdry : Set M}
    (boxSpec : ∀ l : Qv.Q.S.κ, Cdx24P2CompactGuardSpec Qv Z_bdry l)
    {p₀ : M} {f_raw : Euc 2 → M}
    (hf_cont : ContinuousOn f_raw parabLens2D)
    (hf_bdry_Z : f_raw '' parabLensBdry2D ⊆ Z_bdry)
    (hf_disj : Disjoint (f_raw '' parabLens2D) (extra05_bodyAndNeckSlabObs Qv))
    (hf_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f_raw p)) < (1 / 4 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    ∃ f₀ : Euc 2 → M,
      ContinuousOn f₀ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₀ p = f_raw p) ∧
      Disjoint (f₀ '' parabLens2D)
        (extra05_bodyAndNeckSlabObs Qv ∪ ⋃ l : Qv.Q.S.κ, (boxSpec l).B_box) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f₀ p)) < (27 / 100 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) := by
  classical
  let R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  let U_27 : Set M := {y : M | dist (r p₀) (r y) < (27 / 100 : ℝ) * R}
  have hU27_open : IsOpen U_27 := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  have hLbox_fin : {l : Qv.Q.S.κ |
      ((Qv.Q.cornerChart l).chart.imgBall ∩ {y : M | dist (r p₀) (r y) ≤ (27 / 100 : ℝ) * R}).Nonempty}.Finite := by
    refine hFull.cornerChart_lf.finite_nonempty_inter_compact ?_
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    have hr_prop : IsProperMap r := isProperMap_iff_tendsto_cocompact.mpr ⟨P.continuous_r, P.proper_r⟩
    have hEq : {y : M | dist (r p₀) (r y) ≤ (27 / 100 : ℝ) * R} =
        r ⁻¹' Metric.closedBall (r p₀) ((27 / 100 : ℝ) * R) := by
      ext y; simp [Metric.mem_closedBall, dist_comm]
    rw [hEq]
    refine hr_prop.isCompact_preimage ?_
    have hsub : ((↑) : HalfLine → ℝ) '' Metric.closedBall (r p₀) ((27 / 100 : ℝ) * R) =
        Set.Ici (0 : ℝ) ∩ Metric.closedBall ((r p₀ : HalfLine) : ℝ) ((27 / 100 : ℝ) * R) := by
      ext s; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t.2, ht⟩
      · rintro ⟨hs0, hs1⟩; exact ⟨⟨s, hs0⟩, hs1, rfl⟩
    exact Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
      (hsub ▸ (isCompact_closedBall _ _).inter_left isClosed_Ici)
  let L_box : Finset Qv.Q.S.κ := hLbox_fin.toFinset
  have hInd : ∀ done : Finset Qv.Q.S.κ, done ⊆ L_box →
      ∃ f : Euc 2 → M,
        ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = f_raw p) ∧
        Disjoint (f '' parabLens2D)
          (extra05_bodyAndNeckSlabObs Qv ∪ ⋃ l ∈ done, (boxSpec l).B_box) ∧
        (∀ l ∈ L_box \ done, ∀ y ∈ f '' parabLens2D ∩ (boxSpec l).B_box,
          dist (r p₀) (r y) < (1 / 4 : ℝ) * R) ∧
        f '' parabLens2D ⊆ U_27 := by
    intro done
    induction done using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f_raw, hf_cont, fun _ _ => rfl, by simpa using hf_disj,
        fun _ _ _ hy => by rcases hy.1 with ⟨p, hp, rfl⟩; exact hf_shell p hp,
        by rintro _ ⟨p, hp, rfl⟩; exact (hf_shell p hp).trans (by dsimp only [R]; linarith)⟩
    | @insert l s hl_not ih =>
      intro hsub
      have hlL : l ∈ L_box := hsub (Finset.mem_insert_self l s)
      have hsL : s ⊆ L_box := fun m hm => hsub (Finset.mem_insert_of_mem hm)
      obtain ⟨f, hf_c, hf_b, hf_d, hf_far, hf_u⟩ := ih hsL
      by_cases hAlready : Disjoint (f '' parabLens2D) (boxSpec l).B_box
      · refine ⟨f, hf_c, hf_b, ?_, fun m hm => hf_far m (by
            have := Finset.mem_sdiff.mp hm
            exact Finset.mem_sdiff.mpr ⟨this.1, fun h => this.2 (Finset.mem_insert_of_mem h)⟩), hf_u⟩
        rw [Set.disjoint_left]; rintro y hy (hObs | hU)
        · exact Set.disjoint_left.mp hf_d hy (Or.inl hObs)
        · rcases Set.mem_iUnion₂.mp hU with ⟨m, hm, hym⟩
          rcases Finset.mem_insert.mp hm with rfl | hms
          · exact Set.disjoint_left.mp hAlready hy hym
          · exact Set.disjoint_left.mp hf_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hms, hym⟩))
      · obtain ⟨y₁, hy₁_f, hy₁_B⟩ := Set.not_disjoint_iff.mp hAlready
        have hImg_U27 : (Qv.Q.cornerChart l).chart.imgBall ⊆ U_27 :=
          cdx24P2_cornerImgBall_step Qv (by norm_num) (by norm_num)
            ((boxSpec l).B_box_sub_imgBall hy₁_B)
            (hf_far l (Finset.mem_sdiff.mpr ⟨hlL, hl_not⟩) y₁ ⟨hy₁_f, hy₁_B⟩)
        let K_far : Set M :=
          (⋃ m ∈ L_box \ insert l s, (boxSpec m).B_box) ∩ {y : M | (1 / 4 : ℝ) * R ≤ dist (r p₀) (r y)}
        let K_out : Set M :=
          sub24BodyNeckObsWithoutCarrier Qv l ∪ (⋃ m ∈ s, (boxSpec m).B_box) ∪ K_far
        have hKout_cl : IsClosed K_out :=
          ((sub24_bodyNeckObsWithoutCarrier_isClosed Qv hLift hFull.cornerChart_lf l).union
            (s.finite_toSet.isClosed_biUnion fun m _ => (boxSpec m).B_box_isClosed)).union
            (((L_box \ insert l s).finite_toSet.isClosed_biUnion fun m _ => (boxSpec m).B_box_isClosed).inter
              (isClosed_le continuous_const (continuous_const.dist P.continuous_r)))
        have hf_avoid_out : Disjoint (f '' parabLens2D) K_out := by
          rw [Set.disjoint_left]; rintro y hy ((hObs | hS) | hF)
          · exact Set.disjoint_left.mp hf_d hy (Or.inl (cdx24P2_bodyNeckWithout_subset Qv l hObs))
          · exact Set.disjoint_left.mp hf_d hy (Or.inr hS)
          · rcases Set.mem_iUnion₂.mp hF.1 with ⟨m, hm, hym⟩
            have hms := Finset.mem_sdiff.mp hm
            have hlt := hf_far m (Finset.mem_sdiff.mpr ⟨hms.1, fun h => hms.2 (Finset.mem_insert_of_mem h)⟩)
              y ⟨hy, hym⟩
            have hge : (1 / 4 : ℝ) * R ≤ dist (r p₀) (r y) := hF.2
            linarith
        have hf_avoid_car : Disjoint (f '' parabLens2D)
            ((Qv.Q.cornerChart l).chart.scaledEmbed '' {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2}) := by
          rw [← sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift l]
          exact hf_d.mono_right (fun _ h => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, h⟩))))
        have hBout_avoid_out : Disjoint (boxSpec l).B_out K_out := by
          rw [Set.disjoint_left]; rintro y hy ((hObs | hS) | hF)
          · exact Set.disjoint_left.mp (boxSpec l).hOutStatic hy (Or.inl hObs)
          · rcases Set.mem_iUnion₂.mp hS with ⟨m, hm, hym⟩
            have hne : l ≠ m := fun h => hl_not (h ▸ hm)
            exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hne)
              ((boxSpec l).hOutImg hy) ((boxSpec m).B_box_sub_imgBall hym)
          · rcases Set.mem_iUnion₂.mp hF.1 with ⟨m, hm, hym⟩
            have hne : l ≠ m := fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s)
            exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hne)
              ((boxSpec l).hOutImg hy) ((boxSpec m).B_box_sub_imgBall hym)
        have hBout_avoid_bdry : Disjoint (boxSpec l).B_out (f '' parabLensBdry2D) :=
          (boxSpec l).hOutStatic.mono_right fun _ ⟨p, hp, hEq⟩ =>
            Or.inr (hf_bdry_Z ⟨p, hp, (hf_b p hp).symm.trans hEq⟩)
        obtain ⟨f', hf'_c, hf'_b, hf'_d, hf'_u⟩ :=
          cdx24P2_cliffRadPush_clear_compactGuard_one (Qv.Q.cornerChart l).chart (Qv.Q.cornerChart l).scale_four
            (boxSpec l).hT (boxSpec l).he (boxSpec l).he16 (boxSpec l).heR
            hKout_cl hU27_open hf_c hf_avoid_out hf_avoid_car hf_u
            hBout_avoid_out hBout_avoid_bdry ((boxSpec l).hOutImg.trans hImg_U27)
        refine ⟨f', hf'_c, fun p hp => (hf'_b p hp).trans (hf_b p hp), ?_, ?_, hf'_u⟩
        · rw [Set.disjoint_left]; rintro y hy (hObs | hU)
          · rcases sub24_extra05_bodyAndNeckSlabObs_subset_split Qv hLift l hObs with hNo | hCar
            · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inl hNo))))
            · rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift l] at hCar
              exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inr hCar))
          · rcases Set.mem_iUnion₂.mp hU with ⟨m, hm, hym⟩
            rcases Finset.mem_insert.mp hm with rfl | hms
            · exact Set.disjoint_left.mp hf'_d hy (Or.inr hym)
            · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hms, hym⟩)))))
        · intro m hm y ⟨hyf, hym⟩
          by_contra hge; push Not at hge
          exact Set.disjoint_left.mp hf'_d hyf
            (Or.inl (Or.inl (Or.inr ⟨Set.mem_iUnion₂.mpr ⟨m, hm, hym⟩, hge⟩)))
  obtain ⟨f₀, hf₀_c, hf₀_b, hf₀_d, _, hf₀_u⟩ := hInd L_box (Finset.Subset.refl _)
  refine ⟨f₀, hf₀_c, hf₀_b, ?_, fun p hp => hf₀_u ⟨p, hp, rfl⟩⟩
  rw [Set.disjoint_left]; rintro y hy (hObs | hB)
  · exact Set.disjoint_left.mp hf₀_d hy (Or.inl hObs)
  · rcases Set.mem_iUnion.mp hB with ⟨l, hl⟩
    have hl_lt : dist (r p₀) (r y) < (27 / 100 : ℝ) * R := hf₀_u hy
    have hlL : l ∈ L_box := hLbox_fin.mem_toFinset.mpr
      ⟨y, (boxSpec l).B_box_sub_imgBall hl, le_of_lt hl_lt⟩
    exact Set.disjoint_left.mp hf₀_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨l, hlL, hl⟩))

end
#print axioms cdx24P2_pass0_clear_all_compactGuards
end Poincare4DModern.Core
