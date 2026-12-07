import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Close_01_Sub23Skeleton4D

/-!
# Frontier #3 (`3 → 2`) Direct `Sub2 + Sub3` Joint Witness Closer — Module 02:
Unconditional Discharge of `Sub2A` (Clean Outward A/B Caps) & `Sub2B` (Native-Scale Fill)
(`BKKPR15_16Stage4_SwarmP1AF3_Close_02_Sub2ABUncond4D`)

Discharges 2 of the 4 remaining 2nd-level sublemmas from Module `01` UNCONDITIONALLY:
1. **`swarmP1AF3Close_sub2A_cleanOutwardCaps_uncond : P1AF3CloseSub2A_CleanOutwardCaps`** —
   combines `SwarmV5Close.v5c_exists_outward_capA_universal` +
   `SwarmV5Geom.exists_v5geom_capB_outward_pushOut` against the locally-finite closed external
   obstacle `Z_fix k` (foreign bodies, foreign punctures, foreign Whitney cores, all outer collars),
   proving all clearances, `chain3 (swarmGuideDualCoreRadius η_fill)` control diameter, and
   `IsClosed carrierUnion`.
2. **`swarmP1AF3Close_sub2B_nativeScaleFill_uncond : P1AF3CloseSub2B_NativeScaleFill`** —
   extracts native-scale simultaneous `SwarmFilledPairing` + closed `Z_fill` strictly at
   `swarmP1AF3ClosePreSlabFillRadius η_fill` via `SwarmV5.swarm_v4_simultaneous_parallel_subcap_filled`
   and `swarmP1AF3Close_scale_twoRoundEta_le_chain3_preSlab` (completely bypassing the 54× bug!).
3. **`swarmP1AF3Close_hP1A_v3_of_sub2C_sub2D`** — reduces untouched frozen
   **`Poincare4DModern.Core.hP1A_v3`** strictly to `Sub2C` (5-face `Slab(k)` cup retraction) and
   `Sub2D` (post-`y_min` wide-shell pushed branches)!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Sub2ACleanOutwardCapsUncond

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma f3close02_locallyFinite_union {κ : Type*} {f g : κ → Set M}
    (hf : LocallyFinite f) (hg : LocallyFinite g) :
    LocallyFinite (fun k => f k ∪ g k) := by
  intro x
  obtain ⟨U, hUx, hUf⟩ := hf x
  obtain ⟨V, hVx, hVg⟩ := hg x
  refine ⟨U ∩ V, Filter.inter_mem hUx hVx, (hUf.union hVg).subset ?_⟩
  rintro k ⟨y, hyf | hyg, hyU, hyV⟩
  · exact Or.inl ⟨y, hyf, hyU⟩
  · exact Or.inr ⟨y, hyg, hyV⟩

private lemma f3close02_cliffNhd_subset_imgBall
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 16) :
    (Qv.Q.cornerChart k).chart.scaledEmbed ''
        {z : Euc4 | SwarmV5Geom.cliffRhoSq z < (SwarmV5Geom.cliffR0 + δ) ^ 2} ⊆
      (Qv.Q.cornerChart k).chart.imgBall := by
  rintro _ ⟨z, hz, rfl⟩
  have hz2 : z ∈ Metric.ball (0 : Euc4) 2 :=
    (SwarmV5Geom.cliffRhoSq_lt_bounds (by linarith [SwarmV5Geom.cliffR0_pos])
      (by linarith [SwarmV5Geom.cliffR0_lt_16]) hz.le).2.2.2.2
  have hlt : 2 < (Qv.Q.cornerChart k).chart.radius / (Qv.Q.cornerChart k).chart.scale := by
    have := (lt_div_iff₀ (Qv.Q.cornerChart k).chart.scale_pos).mpr (Qv.Q.cornerChart k).scale_four
    linarith
  exact ⟨(Qv.Q.cornerChart k).chart.scaledAffine z,
    Metric.ball_subset_closedBall ((Qv.Q.cornerChart k).chart.scaledAffine_mem_ball_of_mem_ball
      (Metric.ball_subset_ball hlt.le hz2)), rfl⟩

private lemma f3close02_capB_small_dualCore
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) (k : Qv.Q.S.κ)
    {S : Set M}
    (hS_sub : S ⊆ Set.range (Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing ∪
      (Qv.Q.cornerChart k).chart.imgBall) :
    HasControlDiameter r
      (chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega)) S := by
  let jB : PreparedCapIndex (Qv.Q.transverseSurface k) :=
    Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
  let η_out := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega)
  have hη_le (t : HalfLine) :
      stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
        chainControlRadius η_out 2 (by omega) t := by
    have hsmall (ε : ControlRadius) : stage4PieceRadius_A3 ε t ≤ ε t / 7680 := by
      rw [stage4PieceRadius_eq_div_A3]
      exact div_le_div_of_nonneg_right (stage4TargetRadius_lt_etaFill_A3 ε t).le (by norm_num)
    dsimp only [η_out]
    unfold SwarmV5.swarmGuideDualCoreRadius SwarmV5.swarmGuidePieceRadius
      SwarmV5.swarmGuideGropeTightRadius stage4TwoRoundEta_v4
    have hp0 := hsmall (stage4PieceRadius_A3 (stage4PieceRadius_A3 (stage4PieceRadius_A3 η_fill)))
    have hp1 := hsmall (stage4PieceRadius_A3 (stage4PieceRadius_A3 η_fill))
    have hp2 := hsmall (stage4PieceRadius_A3 η_fill)
    have hp3 := stage4PieceRadius_eq_div_A3 η_fill t
    repeat' rw [chainControlRadius_eq_div_of_one_lipschitz _ (chainControlRadius_one_lipschitz _ (by omega))]
    rw [chainControlRadius_eq_div_of_one_lipschitz _ (stage4GropeTargetRadius_one_lipschitz_A3 η_fill)]
    norm_num at *; linarith [(stage4GropeTargetRadius_A3 η_fill).pos t]
  have hCap_sm : HasControlDiameter r (chainControlRadius η_out 2 (by omega))
      (Set.range (Qv.capSmooth k jB).disc.framing) :=
    hasControlDiameter_mono_radius hη_le
      ((Qv.Q.transverse_small k).mono (Qv.swarm_cap_range_sub_carrier k jB))
  have hImg_sm : HasControlDiameter r (chainControlRadius η_out 2 (by omega))
      (Qv.Q.cornerChart k).chart.imgBall :=
    hasControlDiameter_mono_radius hη_le (Qv.Q.cornerChart k).imgBall_small
  let u0 : Euc 2 := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
  have hu0 : ‖u0‖ = 1 / 2 := by
    have hsq : ‖u0‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u0]
    nlinarith [norm_nonneg u0]
  let p0 : StandardHandle :=
    (⟨u0, mem_closedBall_zero_iff.mpr (by rw [hu0]; norm_num)⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hmeet : (Set.range (Qv.capSmooth k jB).disc.framing ∩ (Qv.Q.cornerChart k).chart.imgBall).Nonempty := by
    refine ⟨(Qv.capSmooth k jB).disc.framing p0, ⟨p0, rfl⟩, ?_⟩
    have hfr : (Qv.capSmooth k jB).disc.framing p0 =
        (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p0) :=
      (congrFun (congrArg DFunLike.coe (Qv.capSmooth_eq k jB)) p0).trans
        (Qv.capB_matches_model_collar k p0 (by change (1 / 2 : ℝ) ≤ ‖u0‖; rw [hu0]))
    rw [hfr]
    have hp2 := swarmModelMeridianB_framing_subset_ball2 ⟨p0, rfl⟩
    have hlt : 2 < (Qv.Q.cornerChart k).chart.radius / (Qv.Q.cornerChart k).chart.scale := by
      have := (lt_div_iff₀ (Qv.Q.cornerChart k).chart.scale_pos).mpr (Qv.Q.cornerChart k).scale_four
      linarith
    exact ⟨(Qv.Q.cornerChart k).chart.scaledAffine _,
      Metric.ball_subset_closedBall ((Qv.Q.cornerChart k).chart.scaledAffine_mem_ball_of_mem_ball
        (Metric.ball_subset_ball hlt.le hp2)), rfl⟩
  exact (swarmV5BaseR3_hasControlDiameter_union_two hCap_sm hImg_sm hmeet).mono hS_sub

/-- **UNCONDITIONAL DISCHARGE OF SUBLEMMA `2A` (`swarmP1AF3Close_sub2A_cleanOutwardCaps_uncond`)**:
Constructs `SwarmP1AF3CloseOutwardCaps` for every `(Qv, hLift, hEx)` directly from
`SwarmV5Close.v5c_exists_outward_capA_universal` + `SwarmV5Geom.exists_v5geom_capB_outward_pushOut`! -/
theorem swarmP1AF3Close_sub2A_cleanOutwardCaps_uncond : P1AF3CloseSub2A_CleanOutwardCaps := by
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  have : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hPunc_sub_img (l : Qv.Q.S.κ) :
      Set.range (Qv.Q.torusPuncture l).framing ⊆ (Qv.Q.cornerChart l).chart.imgBall := by
    rintro _ ⟨p, rfl⟩
    rw [hLift.puncture_framing_eq l p]
    have hp2 : swarmModelPuncture.framing p ∈ Metric.ball (0 : Euc4) 2 := by
      rw [← swarmModelPuncture.extMap_eq p]; exact swarmModelPunctureExt_mem_ball2 _
    have hlt : 2 < (Qv.Q.cornerChart l).chart.radius / (Qv.Q.cornerChart l).chart.scale := by
      have := (lt_div_iff₀ (Qv.Q.cornerChart l).chart.scale_pos).mpr (Qv.Q.cornerChart l).scale_four
      linarith
    exact ⟨(Qv.Q.cornerChart l).chart.scaledAffine _,
      Metric.ball_subset_closedBall ((Qv.Q.cornerChart l).chart.scaledAffine_mem_ball_of_mem_ball
        (Metric.ball_subset_ball hlt.le hp2)), rfl⟩
  let Z_fix (k : Qv.Q.S.κ) : Set M :=
    (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, (Qv.Q.transverseSurface l.1).body.thickening) ∪
    (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, Set.range (Qv.Q.torusPuncture l.1).framing) ∪
    (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, Set.range (Qv.Q.S.whitney l.1).core) ∪
    (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap)
  have hZ_cl (k : Qv.Q.S.κ) : IsClosed (Z_fix k) := by
    have h1 : IsClosed (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, (Qv.Q.transverseSurface l.1).body.thickening) :=
      ((Qv.Q.transverse_lf.subset fun l =>
          (fun _ hx => Or.inl (Or.inl hx) : (Qv.Q.transverseSurface l).body.thickening ⊆
            (Qv.Q.transverseSurface l).carrier)).comp_injective Subtype.val_injective).isClosed_iUnion
        fun l => (Qv.Q.transverseSurface l.1).body.isCompact_thickening.isClosed
    have h2 : IsClosed (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, Set.range (Qv.Q.torusPuncture l.1).framing) :=
      ((hEx.cornerChart_lf.subset hPunc_sub_img).comp_injective Subtype.val_injective).isClosed_iUnion
        fun l => (isCompact_range (Qv.Q.torusPuncture l.1).framing.continuous).isClosed
    have h3 : IsClosed (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, Set.range (Qv.Q.S.whitney l.1).core) :=
      ((Qv.Q.S.whitney_lf.subset fun l => (Qv.Q.S.whitney l).range_core_subset).comp_injective
        Subtype.val_injective).isClosed_iUnion
        fun l => (isCompact_range (Qv.Q.S.whitney l.1).core.continuous).isClosed
    have h4 : IsClosed (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) :=
      Qv.Q.S.outerCollar_lf.isClosed_iUnion fun l =>
        (isCompact_range (Qv.Q.S.outerCollar l).isEmbedding.continuous).isClosed
    exact ((h1.union h2).union h3).union h4
  have hZ_disj (k : Qv.Q.S.κ) :
      Disjoint ((Qv.Q.transverseSurface k).body.thickening ∪ Set.range (Qv.Q.torusPuncture k).framing)
        (Z_fix k) := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_
    · refine disjoint_iUnion_right.mpr fun l => Disjoint.union_left (Qv.Q.body_pw l.2.symm)
        ((Qv.torusPuncture_foreign_clear k l.1 l.2.symm).mono_right subset_union_left)
    · refine disjoint_iUnion_right.mpr fun l => Disjoint.union_left
        ((Qv.torusPuncture_foreign_clear l.1 k l.2).mono_right subset_union_left).symm
        ((Qv.torusPuncture_foreign_clear k l.1 l.2.symm).mono_right subset_union_right)
    · refine disjoint_iUnion_right.mpr fun l => Disjoint.union_left
        (Qv.body_foreign_whitney_clear k l.1 l.2.symm)
        ((Qv.Q.puncture_avoids_whitney k).mono_right
          (Set.subset_iUnion (fun m => Set.range (Qv.Q.S.whitney m).core) l.1))
    · refine disjoint_iUnion_right.mpr fun l => Disjoint.union_left
        ((Qv.Q.transverse_full_collar_clear k l).mono_left fun _ hx => Or.inl (Or.inl hx))
        (Qv.torusPuncture_collar_clear k l)
  let outA (k : Qv.Q.S.κ) :=
    Classical.choice (SwarmV5Close.v5c_exists_outward_capA_universal Qv hLift k (hZ_cl k) (hZ_disj k))
  let outB (k : Qv.Q.S.κ) :=
    Classical.choice (SwarmV5Geom.exists_v5geom_capB_outward_pushOut Qv hLift k (hZ_cl k) (hZ_disj k))
  let jA (k : Qv.Q.S.κ) : PreparedCapIndex (Qv.Q.transverseSurface k) :=
    Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
  let jB (k : Qv.Q.S.κ) : PreparedCapIndex (Qv.Q.transverseSurface k) :=
    Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
  have hB_collar (k : Qv.Q.S.κ) (p : StandardHandle) (hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖) :
      (outB k).capOut.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p) :=
    ((outB k).out_agrees_half p hp).trans
      ((congrFun (congrArg DFunLike.coe (Qv.capSmooth_eq k (jB k))) p).trans
        (Qv.capB_matches_model_collar k p hp))
  have hB_range_sub (k : Qv.Q.S.κ) :
      Set.range (outB k).capOut.disc.framing ⊆
        Set.range (Qv.capSmooth k (jB k)).disc.framing ∪ (Qv.Q.cornerChart k).chart.imgBall := by
    rintro _ ⟨p, rfl⟩
    by_cases hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖
    · left; rw [(outB k).out_agrees_half p hp]; exact ⟨p, rfl⟩
    · rw [(outB k).out_eq_inner p (not_le.mp hp).le]
      let U_k : Set M := (Qv.Q.cornerChart k).chart.scaledEmbed ''
        {z : Euc4 | SwarmV5Geom.cliffRhoSq z < (SwarmV5Geom.cliffR0 + (outB k).delta) ^ 2}
      by_cases hU : (outB k).capThin.disc.framing p ∈ U_k
      · right
        have hmem : (outB k).diffeo ((outB k).capThin.disc.framing p) ∈ U_k := by
          by_contra hnot
          have heq := (outB k).diffeo_supp _ hnot
          have hinv := (outB k).diffeo.injective heq
          exact hnot (hinv.symm ▸ hU)
        exact f3close02_cliffNhd_subset_imgBall Qv k (outB k).delta_pos (outB k).delta_le hmem
      · left; rw [(outB k).diffeo_supp _ hU]; exact (outB k).thin_sub ⟨p, rfl⟩
  have hA_range_sub (k : Qv.Q.S.κ) :
      Set.range (outA k).capOut.disc.framing ⊆
        Set.range (Qv.capSmooth k (jA k)).disc.framing ∪ (Qv.Q.cornerChart k).chart.imgBall :=
    (outA k).out_range_sub.trans
      (union_subset_union_right _ (f3close02_cliffNhd_subset_imgBall Qv k (outA k).delta_pos (outA k).delta_le))
  have hB_disj_Z (k : Qv.Q.S.κ) {S : Set M} (hSZ : S ⊆ Z_fix k)
      (hOrig : Disjoint (Set.range (Qv.capSmooth k (jB k)).disc.framing) S) :
      Disjoint (Set.range (outB k).capOut.disc.framing) S := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hxS
    by_cases hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖
    · rw [(outB k).out_agrees_half p hp] at hxS
      exact Set.disjoint_left.mp hOrig ⟨p, rfl⟩ hxS
    · rw [(outB k).out_eq_inner p (not_le.mp hp).le] at hxS
      have hfix := (outB k).diffeo_fix_Z _ (Or.inl (hSZ hxS))
      have heq := (outB k).diffeo.injective hfix
      rw [heq] at hxS
      exact Set.disjoint_left.mp hOrig ((outB k).thin_sub ⟨p, rfl⟩) hxS
  have hA_disj_Z (k : Qv.Q.S.κ) {S : Set M} (hSZ : S ⊆ Z_fix k)
      (hOrig : Disjoint (Set.range (Qv.capSmooth k (jA k)).disc.framing) S) :
      Disjoint (Set.range (outA k).capOut.disc.framing) S :=
    Disjoint.mono_left (outA k).out_range_sub
      (Disjoint.union_left hOrig ((outA k).nhd_disj.mono_right (hSZ.trans subset_union_left)))
  have hOrigWhit (k l : Qv.Q.S.κ) (j : PreparedCapIndex (Qv.Q.transverseSurface k)) :
      Disjoint (Set.range (Qv.capSmooth k j).disc.framing) (Set.range (Qv.Q.S.whitney l).core) := by
    rw [Qv.capSmooth_eq k j]
    exact (Qv.Q.final_cap_whitney_clear k j).mono_right
      (Set.subset_iUnion (fun m => Set.range (Qv.Q.S.whitney m).core) l)
  have hOrigCol (k l : Qv.Q.S.κ) (j : PreparedCapIndex (Qv.Q.transverseSurface k)) :
      Disjoint (Set.range (Qv.capSmooth k j).disc.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap) :=
    (Qv.Q.transverse_full_collar_clear k l).mono_left (Qv.swarm_cap_range_sub_carrier k j)
  refine ⟨{
    capA := fun k => (outA k).capOut
    capB := fun k => (outB k).capOut
    capB_collar := hB_collar
    capB_small := fun k => f3close02_capB_small_dualCore Qv k (hB_range_sub k)
    capA_disj_whitney := fun k l => by
      by_cases hkl : l = k
      · subst l; exact (outA k).out_disj_own_whitney
      · exact hA_disj_Z k ((Set.subset_iUnion (fun m : {m : Qv.Q.S.κ // m ≠ k} =>
          Set.range (Qv.Q.S.whitney m.1).core) ⟨l, hkl⟩).trans
          (subset_union_right.trans subset_union_left)) (hOrigWhit k l (jA k))
    capB_disj_whitney := fun k l => by
      by_cases hkl : l = k
      · subst l
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hxW
        by_cases hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖
        · rw [(outB k).out_agrees_half p hp] at hxW
          exact Set.disjoint_left.mp (hOrigWhit k k (jB k)) ⟨p, rfl⟩ hxW
        · rw [(outB k).out_eq_inner p (not_le.mp hp).le] at hxW
          have heq := (outB k).diffeo.injective ((outB k).diffeo_fix_whitney _ hxW)
          rw [heq] at hxW
          exact Set.disjoint_left.mp (hOrigWhit k k (jB k)) ((outB k).thin_sub ⟨p, rfl⟩) hxW
      · exact hB_disj_Z k ((Set.subset_iUnion (fun m : {m : Qv.Q.S.κ // m ≠ k} =>
          Set.range (Qv.Q.S.whitney m.1).core) ⟨l, hkl⟩).trans
          (subset_union_right.trans subset_union_left)) (hOrigWhit k l (jB k))
    capA_disj_collar := fun k l =>
      hA_disj_Z k ((Set.subset_iUnion (fun m => Set.range (Qv.Q.S.outerCollar m).collarMap) l).trans
        subset_union_right) (hOrigCol k l (jA k))
    capB_disj_collar := fun k l =>
      hB_disj_Z k ((Set.subset_iUnion (fun m => Set.range (Qv.Q.S.outerCollar m).collarMap) l).trans
        subset_union_right) (hOrigCol k l (jB k))
    capA_open_disj_own_body := fun k => (outA k).out_open_disj_body
    capB_open_disj_own_body := fun k => (outB k).out_open_disj_body
    capA_open_disj_own_par := fun k => (outA k).out_open_disj_par
    capB_core_disj_par := fun k l sgn α ρ hα0 hα200 hρ0 hρ8 => by
      have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
      have hρ32 : ρ ≤ 1 / 32 := by linarith
      by_cases hkl : l = k
      · subst l
        rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hyT
        by_cases hu : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
        · exact Set.disjoint_left.mp
            (SwarmV5.swarm_round2Prod_parTorus_disjoint_all_capB_collarSlab Qv hLift k k
              (outB k).capOut (hB_collar k) sgn hα0 hα200 hρ0 hρ8)
            hyT ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hu, rfl⟩, rfl⟩
        · exact Set.disjoint_left.mp ((outB k).out_open_disj_par sgn hα16 hρ0 hρ32)
            ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
              mem_ball_zero_iff.mpr (lt_of_lt_of_le (not_le.mp hu) (by norm_num)), rfl⟩ hyT
      · have hForB : Disjoint (Set.range (outB k).capOut.disc.framing)
            (Qv.Q.transverseSurface l).body.thickening :=
          hB_disj_Z k ((Set.subset_iUnion (fun m : {m : Qv.Q.S.κ // m ≠ k} =>
            (Qv.Q.transverseSurface m.1).body.thickening) ⟨l, hkl⟩).trans
            (subset_union_left.trans (subset_union_left.trans subset_union_left)))
            (by rw [Qv.capSmooth_eq]; exact Qv.cap_foreign_body_clear k l (Ne.symm hkl) (jB k))
        have hForP : Disjoint (Set.range (outB k).capOut.disc.framing)
            (Set.range (Qv.Q.torusPuncture l).framing) :=
          hB_disj_Z k ((Set.subset_iUnion (fun m : {m : Qv.Q.S.κ // m ≠ k} =>
            Set.range (Qv.Q.torusPuncture m.1).framing) ⟨l, hkl⟩).trans
            (subset_union_right.trans (subset_union_left.trans subset_union_left)))
            (by rw [Qv.capSmooth_eq]; exact Qv.cap_puncture_clear k l (jB k))
        exact (Disjoint.union_right hForB hForP).mono
          (outB k).capOut.disc.range_core_subset
          (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα16 hρ0 hρ32).subset_body_union_puncture
    carrierUnion_closed := by
      have hlf : LocallyFinite (fun k : Qv.Q.S.κ =>
          Set.range (outA k).capOut.disc.framing ∪ Set.range (outB k).capOut.disc.framing) := by
        refine (f3close02_locallyFinite_union Qv.Q.transverse_lf hEx.cornerChart_lf).subset fun k => ?_
        refine union_subset ((hA_range_sub k).trans (union_subset_union_left _ (Qv.swarm_cap_range_sub_carrier k (jA k))))
          ((hB_range_sub k).trans (union_subset_union_left _ (Qv.swarm_cap_range_sub_carrier k (jB k))))
      exact hlf.isClosed_iUnion fun k =>
        ((isCompact_range (outA k).capOut.disc.framing.continuous).union
          (isCompact_range (outB k).capOut.disc.framing.continuous)).isClosed
  }⟩

end Sub2ACleanOutwardCapsUncond

section Sub2BNativeScaleFillUncond

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Locally-finite closed union of native-scale filling discs strictly at
`swarmP1AF3ClosePreSlabFillRadius η_fill` (`≤ chain3(chain3(topCap))`). -/
theorem swarmP1AF3Close_native_preSlab_filled_union_closed
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) :
    ∃ ε : SwarmV5.SwarmV4CapLabel Qv → ℝ,
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) ∧
      ∀ (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε),
        ∃ (pair : ∀ a b : F.Idx,
            SwarmV5.SwarmFilledPairing r (swarmP1AF3ClosePreSlabFillRadius η_fill) Qv.Q.bodyObstacle_v4
              (F.cap a).disc.core (F.cap b).disc.core
              {p : ClosedD2 × ClosedD2 |
                (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
              (fun p => manifoldTransverseSign4D P.orient
                (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
          (Z_fill : Set M),
          IsClosed Z_fill ∧
          Disjoint Z_fill Qv.Q.bodyObstacle_v4 ∧
          (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
              (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
              (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
            ∃ D : C(ClosedD2, M),
              (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
                whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
                  p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
                  ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
              Set.range D ⊆ Z_fill ∧
              HasControlDiameter r (swarmP1AF3ClosePreSlabFillRadius η_fill) (Set.range D)) := by
  classical
  obtain ⟨ε, hε, hThresh⟩ :=
    SwarmV5.swarm_v4_simultaneous_parallel_subcap_filled Qv (swarmP1AF3ClosePreSlabFillRadius η_fill)
      (swarmP1AF3Close_scale_twoRoundEta_le_chain3_preSlab η_fill)
  refine ⟨ε, hε, fun F => ?_⟩
  have hPairNE (a b : F.Idx) :
      Nonempty (SwarmV5.SwarmFilledPairing r (swarmP1AF3ClosePreSlabFillRadius η_fill) Qv.Q.bodyObstacle_v4
        (F.cap a).disc.core (F.cap b).disc.core
        {p : ClosedD2 × ClosedD2 |
          (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
          (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1)) :=
    hThresh (F.label a) (F.label b) (F.sgn a) (F.sgn b)
      (F.offset_le a) (F.offset_le b) (F.width_pos a) (F.width_pos b)
      (F.width_le a) (F.width_le b) (F.offset_lt a) (F.offset_lt b)
  let pair (a b : F.Idx) := Classical.choice (hPairNE a b)
  let S_ab (a b : F.Idx) :=
    {p : ClosedD2 × ClosedD2 |
      (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
      (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
  choose D_ab hD_bdry hD_disj hD_small using fun a b (p : S_ab a b) => (pair a b).fill p
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let U_pair (ab : F.Idx × F.Idx) : Set M := ⋃ p : S_ab ab.1 ab.2, Set.range (D_ab ab.1 ab.2 p)
  have hCap_sub_car (a : F.Idx) :
      Set.range (F.cap a).disc.core ⊆ (Qv.Q.transverseSurface (F.label a).1).carrier :=
    ((F.cap a).disc.range_core_subset.trans
      ((Qv.capSmooth (F.label a).1 (F.label a).2).swarmParSubCap_range_subset
        (F.sgn a) (F.offset_le a) (F.width_pos a) (F.width_le a))).trans
      (Qv.swarm_cap_range_sub_carrier (F.label a).1 (F.label a).2)
  have hD_meets_car (a b : F.Idx) (p : S_ab a b) :
      (Set.range (D_ab a b p) ∩ (Qv.Q.transverseSurface (F.label a).1).carrier).Nonempty := by
    refine ⟨D_ab a b p (boundaryS1ToD2 basePointS1), ⟨boundaryS1ToD2 basePointS1, rfl⟩, ?_⟩
    rw [hD_bdry a b p basePointS1]
    have h0 : (basePointS1 : Euc 2) 1 = 0 := rfl
    have h1 : (basePointS1 : Euc 2) 0 = 1 := rfl
    have heq : whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
        p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
        ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) basePointS1 =
        (F.cap a).disc.core p.1.1 := by
      simp only [whitneySegLoop, ContinuousMap.coe_mk, h0, le_refl, ↓reduceIte]
      congr 1; apply Subtype.ext; simp [closedD2Seg, h1]
    rw [heq]; exact hCap_sub_car a ⟨p.1.1, rfl⟩
  have hFin_b (a : F.Idx) : {b : F.Idx | (S_ab a b).Nonempty}.Finite := by
    have hFin_k : {k : Qv.Q.S.κ |
        ((Qv.Q.transverseSurface (F.label a).1).carrier ∩
          (Qv.Q.transverseSurface k).carrier).Nonempty}.Finite := by
      choose U hU_nhds hU_fin using fun x => Qv.Q.transverse_lf x
      obtain ⟨s, hs⟩ := (Qv.Q.transverseSurface (F.label a).1).isCompact_carrier.elim_nhds_subcover U
        (fun x _ => hU_nhds x)
      refine (s.finite_toSet.biUnion fun x _ => hU_fin x).subset ?_
      rintro k ⟨y, hy1, hy2⟩
      obtain ⟨x, hx, hyU⟩ := mem_iUnion₂.mp (hs.2 hy1)
      exact mem_biUnion hx ⟨y, hy2, hyU⟩
    refine (hFin_k.biUnion fun k _ => F.finite_fiber k).subset ?_
    rintro b ⟨p, hp⟩
    exact mem_biUnion ⟨(F.cap a).disc.core p.1, hCap_sub_car a ⟨p.1, rfl⟩,
      hp.2 ▸ hCap_sub_car b ⟨p.2, rfl⟩⟩ rfl
  let U_k (k : Qv.Q.S.κ) : Set M :=
    ⋃ (a : {a : F.Idx // (F.label a).1 = k}),
      ⋃ (b : {b : F.Idx // (S_ab a.1 b).Nonempty}), U_pair (a.1, b.1)
  have hUk_cpt (k : Qv.Q.S.κ) : IsCompact (U_k k) := by
    have : Finite {a : F.Idx // (F.label a).1 = k} := (F.finite_fiber k).to_subtype
    refine isCompact_iUnion fun a => ?_
    have : Finite {b : F.Idx // (S_ab a.1 b).Nonempty} := (hFin_b a.1).to_subtype
    refine isCompact_iUnion fun b => ?_
    have : Finite (S_ab a.1 b.1) := (pair a.1 b.1).finite.to_subtype
    exact isCompact_iUnion fun p => isCompact_range (D_ab a.1 b.1 p).continuous
  have hUk_lf : LocallyFinite U_k := by
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.transverse_lf ?_
    intro R
    obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic (swarmP1AF3ClosePreSlabFillRadius η_fill) R
    refine ⟨R + C, fun k x hx hxr => ?_⟩
    rcases mem_iUnion.mp hx with ⟨a, ha⟩
    rcases mem_iUnion.mp ha with ⟨b, hb⟩
    rcases mem_iUnion.mp hb with ⟨p, hp⟩
    obtain ⟨y, hyD, hyCar⟩ := hD_meets_car a.1 b.1 p
    have hd := (hD_small a.1 b.1 p x hp y hyD).le.trans (hC _ hxr)
    have hd' : |(r x).1 - (r y).1| ≤ C := by simpa [Subtype.dist_eq, Real.dist_eq] using hd
    exact ⟨y, a.2 ▸ hyCar, by linarith [(abs_le.mp hd').1]⟩
  refine ⟨pair, ⋃ k : Qv.Q.S.κ, U_k k, hUk_lf.isClosed_iUnion fun k => (hUk_cpt k).isClosed,
    disjoint_iUnion_left.mpr fun k => disjoint_iUnion_left.mpr fun a =>
      disjoint_iUnion_left.mpr fun b => disjoint_iUnion_left.mpr fun p => hD_disj a.1 b.1 p,
    fun a b p => ⟨D_ab a b p, hD_bdry a b p, ?_, hD_small a b p⟩⟩
  have hne : (S_ab a b).Nonempty := ⟨p.1, p.2⟩
  exact (subset_iUnion (fun p' : S_ab a b => Set.range (D_ab a b p')) p).trans
    ((subset_iUnion (fun b' : {b' : F.Idx // (S_ab a b').Nonempty} => U_pair (a, b'.1)) ⟨b, hne⟩).trans
      ((subset_iUnion (fun a' : {a' : F.Idx // (F.label a').1 = (F.label a).1} =>
          ⋃ (b' : {b' : F.Idx // (S_ab a'.1 b').Nonempty}), U_pair (a'.1, b'.1)) ⟨a, rfl⟩).trans
        (subset_iUnion U_k (F.label a).1)))

/-- **UNCONDITIONAL DISCHARGE OF SUBLEMMA `2B` (`swarmP1AF3Close_sub2B_nativeScaleFill_uncond`)**:
Extracts native-scale simultaneous `SwarmFilledPairing` + closed `Z_fill` on
`SwarmV5.SwarmCombinedCapIdx S1` strictly at `swarmP1AF3ClosePreSlabFillRadius η_fill`! -/
theorem swarmP1AF3Close_sub2B_nativeScaleFill_uncond : P1AF3CloseSub2B_NativeScaleFill := by
  classical
  intro η_fill M _ _ _ _ r K ι P Qv
  obtain ⟨ε, hε, hClosed⟩ := swarmP1AF3Close_native_preSlab_filled_union_closed Qv
  refine ⟨ε, hε, fun {hLift} S1 hOff => ?_⟩
  let capIdx (l : Qv.Q.S.κ) (isB : Bool) : PreparedCapIndex (Qv.Q.transverseSurface l) :=
    if isB then Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)
    else Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)
  let F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε := {
    Idx := SwarmV5.SwarmCombinedCapIdx S1
    label := Sum.elim
      (fun p => ⟨S1.parTorusLabel p.1.1 p.1.2.1 p.1.2.2, capIdx (S1.parTorusLabel p.1.1 p.1.2.1 p.1.2.2) p.2⟩)
      (fun p => ⟨p.1, capIdx p.1 p.2⟩)
    finite_fiber := fun l => by
      have hL : (Sum.inl '' ({x : SwarmV5.SwarmStage1ParPunctureIdx S1 |
          S1.parTorusLabel x.1 x.2.1 x.2.2 = l} ×ˢ (Set.univ : Set Bool)) :
          Set (SwarmV5.SwarmCombinedCapIdx S1)).Finite :=
        ((S1.parTorus_finite_fiber l).prod (Set.toFinite _)).image Sum.inl
      have hR : (Sum.inr '' (({l} : Set Qv.Q.S.κ) ×ˢ (Set.univ : Set Bool)) :
          Set (SwarmV5.SwarmCombinedCapIdx S1)).Finite :=
        ((Set.finite_singleton l).prod (Set.toFinite _)).image Sum.inr
      refine (hL.union hR).subset ?_
      rintro (⟨x, b⟩ | ⟨m, b⟩) hmem
      · exact Or.inl ⟨(x, b), ⟨hmem, Set.mem_univ b⟩, rfl⟩
      · exact Or.inr ⟨(m, b), ⟨hmem, Set.mem_univ b⟩, rfl⟩
    sgn := Sum.elim (fun p => S1.parTorusSgn p.1.1 p.1.2.1 p.1.2.2) (fun _ => false)
    offset := Sum.elim
      (fun p => if p.2 then -(8 * S1.parTorusAlpha p.1.1 p.1.2.1 p.1.2.2)
                else 8 * S1.parTorusAlpha p.1.1 p.1.2.1 p.1.2.2)
      (fun _ => 0)
    width := Sum.elim (fun p => S1.parTorusRho p.1.1 p.1.2.1 p.1.2.2) (fun _ => 1 / 32)
    offset_le := by
      rintro (⟨x, b⟩ | ⟨m, b⟩)
      · have hα := (S1.parTorus_bounds x.1 x.2.1 x.2.2).1
        cases b
        · simp only [Sum.elim_inl, Bool.false_eq_true, ↓reduceIte]
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        · simp only [Sum.elim_inl, ↓reduceIte]
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      · simp
    offset_lt := by
      rintro (⟨x, b⟩ | ⟨m, b⟩)
      · cases b <;> dsimp only [capIdx]
        · exact (hOff x).1
        · exact (hOff x).2
      · simp only [Sum.elim_inr, abs_zero]; exact (hε _).1
    width_pos := by
      rintro (⟨x, b⟩ | ⟨m, b⟩)
      · exact (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.1
      · norm_num
    width_le := by
      rintro (⟨x, b⟩ | ⟨m, b⟩)
      · exact (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.2
      · norm_num }
  obtain ⟨pair, Z_fill, hZ_cl, hZ_disj, hFill⟩ := hClosed F
  exact ⟨F, rfl, pair, Z_fill, hZ_cl, hZ_disj, hFill⟩

/-- **SHARPENED REDUCTION TO FROZEN `Poincare4DModern.Core.hP1A_v3`** (`2A` + `2B` CLOSED!):
Reduces ALL of untouched frozen `Poincare4DModern.Core.hP1A_v3` strictly to ONLY `Sub2C`
(5-face `Slab(k)` cup retraction) and `Sub2D` (post-`y_min` wide-shell pushed branches)! -/
theorem swarmP1AF3Close_hP1A_v3_of_sub2C_sub2D
    (h2C : P1AF3CloseSub2C_SlabCupRetraction)
    (h2D : P1AF3CloseSub2D_WideShellPushedBranches) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AF3Close_hP1A_v3_of_sublemmas
    swarmP1AF3Close_sub2A_cleanOutwardCaps_uncond
    swarmP1AF3Close_sub2B_nativeScaleFill_uncond
    h2C h2D

end Sub2BNativeScaleFillUncond

#print axioms swarmP1AF3Close_sub2A_cleanOutwardCaps_uncond
#print axioms swarmP1AF3Close_native_preSlab_filled_union_closed
#print axioms swarmP1AF3Close_sub2B_nativeScaleFill_uncond
#print axioms swarmP1AF3Close_hP1A_v3_of_sub2C_sub2D
end Poincare4DModern.Core
