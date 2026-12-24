import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM2_04B2_SymSphereReparam4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #69 — Frontier #2 Final M2 Module 04B: Unconditional North-Pole Reparameterization

Reparameterizes each `pre.MB_par k` inside `Metric.ball (0 : Euc 2) (1 / 8)` via `04B1`/`04B2`
so `0 : ClosedD2` avoids all `U l b`, foreign `M_par l s`, and self-double points of `MB_par' k`,
discharging `SwarmV5FinalNorthPoleClear fb pre'` and `SwarmW13Part2CNorthPoleClear fb pre'` while
preserving all `SwarmV5FinalM1Pre fb` fields (including Clause-6 fillings and `build_sym`) and all
3 `Part6A3` extra clearances.
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section ReparamM1Pre

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 4000000 in
/-- **Unconditional North-Pole Reparameterization (`swarmV5FinalM2_reparam_MB_northPoleClear`)**:
Reparameterizes each `pre.MB_par k` inside `ball 0 (1 / 8)` so `0` avoids all `U l b`, foreign
`M_par l s`, and self-double points of `MB_par' k`, preserving ALL `SwarmV5FinalM1Pre fb` fields
and all 3 `Part6A3` extra clearances verbatim! -/
theorem swarmV5FinalM2_reparam_MB_northPoleClear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (hM_neck0 : ∀ k (side : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 →
      (if side then (pre.MB_par k).core else (pre.MA_par k).core) u ∉
        (pre.C_par k).scaledEmbed '' symNeckSet 0)
    (hW_neck0 : ∀ k l (x : ClosedD2) (q : SphereS2), 1 / 64 ≤ symRadSqB q.1 → 1 / 64 ≤ symRadSqA q.1 →
      (fb.B.S3.S.whitney l).core x = (pre.C_par k).scaledEmbed (symCore 0 q.1) →
      l = k ∧ x = pre.x_sym k ∧ q = symHitPole)
    (hM_forRib : ∀ k l, k ≠ l → Disjoint (Set.range (pre.MA_par k).framing ∪ Set.range (pre.MB_par k).framing)
      ((pre.C_par l).scaledEmbed '' (symRibBoxB ∪ symRibBoxA))) :
    ∃ pre' : SwarmV5FinalM1Pre fb,
      SwarmV5FinalNorthPoleClear fb pre' ∧
      SwarmW13Part2CNorthPoleClear fb pre' ∧
      (∀ k (side : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 →
        (if side then (pre'.MB_par k).core else (pre'.MA_par k).core) u ∉
          (pre'.C_par k).scaledEmbed '' symNeckSet 0) ∧
      (∀ k l (x : ClosedD2) (q : SphereS2), 1 / 64 ≤ symRadSqB q.1 → 1 / 64 ≤ symRadSqA q.1 →
        (fb.B.S3.S.whitney l).core x = (pre'.C_par k).scaledEmbed (symCore 0 q.1) →
        l = k ∧ x = pre'.x_sym k ∧ q = symHitPole) ∧
      (∀ k l, k ≠ l → Disjoint (Set.range (pre'.MA_par k).framing ∪ Set.range (pre'.MB_par k).framing)
        ((pre'.C_par l).scaledEmbed '' (symRibBoxB ∪ symRibBoxA))) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  let κ := fb.B.S3.S.κ
  let Obs := fb.B.S3.pkg.bodyObstacle_v4
  have hEnv_cpt : ∀ k : κ, IsCompact (pre.closedEnvelope k) := fun k =>
    ((isCompact_range (pre.MA_par k).framing.continuous).union
      (isCompact_range (pre.MB_par k).framing.continuous)).union
      ((isCompact_closedBall (0 : Euc4) 2).image_of_continuousOn
        ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)).smooth_on.continuousOn.mono
          (Metric.closedBall_subset_ball (by norm_num))))
  have hMB_disj_obs : ∀ k : κ, Disjoint (Set.range (pre.MB_par k).core) Obs := fun k =>
    (swarmW13_part2C_Mpar_disj_bodyObs fb pre k).mono_left
      ((pre.MB_par k).range_core_subset.trans Set.subset_union_right)
  -- Fixed witnesses of all existing Clause-6 pair fillings & their thickening gaps
  choose invUM hinvUM_inv hinvUM_nf hinvUM_sgn hinvUM_fill using pre.U_M_par_pair_fill
  choose D_UM hDUM_bdy hDUM_obs hDUM_sm using fun l k b s p => hinvUM_fill l k b s p
  choose invMM hinvMM_inv hinvMM_nf hinvMM_sgn hinvMM_fill using pre.M_par_distinct_pair_fill
  choose D_MM hDMM_bdy hDMM_obs hDMM_sm using fun l₁ l₂ s₁ s₂ hne p => hinvMM_fill l₁ l₂ s₁ s₂ hne p
  choose invMS hinvMS_inv hinvMS_nf hinvMS_sgn hinvMS_fill using pre.M_par_self_pair_fill
  choose D_MS hDMS_bdy hDMS_obs hDMS_sm using fun k s p => hinvMS_fill k s p
  -- Thickening tolerances δ > 0 for every filling disc
  let mcore (k : κ) (s : Bool) : C(ClosedD2, M) := if s then (pre.MB_par k).core else (pre.MA_par k).core
  choose δUM hδUM_pos hδUM_spec using fun l k b p =>
    swarmV5FinalM2_hasControlDiameter_thickening_in_compact P.continuous_r η_fill
      (isCompact_range (D_UM l k b true p).continuous)
      ((isCompact_range (D_UM l k b true p).continuous).union (isCompact_range (pre.MB_par k).core.continuous))
      Set.subset_union_left (hDUM_sm l k b true p)
  choose δMM hδMM_pos hδMM_spec using fun l₁ l₂ s₁ s₂ hne p =>
    swarmV5FinalM2_hasControlDiameter_thickening_in_compact P.continuous_r η_fill
      (isCompact_range (D_MM l₁ l₂ s₁ s₂ hne p).continuous)
      (((isCompact_range (D_MM l₁ l₂ s₁ s₂ hne p).continuous).union (isCompact_range (mcore l₁ s₁).continuous)).union
        (isCompact_range (mcore l₂ s₂).continuous))
      (Set.subset_union_left.trans Set.subset_union_left) (hDMM_sm l₁ l₂ s₁ s₂ hne p)
  choose δMS hδMS_pos hδMS_spec using fun k p =>
    swarmV5FinalM2_hasControlDiameter_thickening_in_compact P.continuous_r η_fill
      (isCompact_range (D_MS k true p).continuous)
      ((isCompact_range (D_MS k true p).continuous).union (isCompact_range (pre.MB_par k).core.continuous))
      Set.subset_union_left (hDMS_sm k true p)
  -- Helper: given k and target ε > 0, uniform continuity modulus of (pre.MB_par k).core
  have hMod : ∀ (k : κ) (δ : ℝ), 0 < δ → ∃ η : ℝ, 0 < η ∧
      ∀ w₁ w₂ : ClosedD2, dist w₁ w₂ ≤ 2 * η → dist ((pre.MB_par k).core w₁) ((pre.MB_par k).core w₂) < δ := by
    intro k δ hδ
    have huc := CompactSpace.uniformContinuous_of_continuous (pre.MB_par k).core.continuous
    obtain ⟨ρ, hρ, hspec⟩ := Metric.uniformContinuous_iff.mp huc δ hδ
    exact ⟨ρ / 3, by positivity, fun w₁ w₂ hw => hspec (by linarith)⟩
  -- For each k, finite neighbor sets and hit sets
  let NearU (k : κ) : Set κ := {l | (((fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
    Set.range (fb.U.meridianA_tubed l).framing ∪ Set.range (fb.U.meridianB_tubed l).framing) ∩
    pre.closedEnvelope k).Nonempty}
  let NearM (k : κ) : Set κ := {l | (pre.closedEnvelope l ∩ pre.closedEnvelope k).Nonempty}
  have hNearU_fin : ∀ k, (NearU k).Finite := fun k => fb.U.transverse_lf.finite_nonempty_inter_compact (hEnv_cpt k)
  have hNearM_fin : ∀ k, (NearM k).Finite := fun k => pre.env_lf.finite_nonempty_inter_compact (hEnv_cpt k)
  have hUM_fin : ∀ l k b, {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb l b p.1 = (pre.MB_par k).core p.2}.Finite :=
    fun l k b => by
      cases b
      · exact swarmV5FinalM2_finite_disc_inter (fb.U.meridianA_tubed l) (pre.MB_par k) (pre.U_transverse_M_par l k false true)
      · exact swarmV5FinalM2_finite_disc_inter (fb.U.meridianB_tubed l) (pre.MB_par k) (pre.U_transverse_M_par l k true true)
  have hMM_fin : ∀ l₁ l₂ s₁ s₂, (l₁, s₁) ≠ (l₂, s₂) →
      {p : ClosedD2 × ClosedD2 | mcore l₁ s₁ p.1 = mcore l₂ s₂ p.2}.Finite := fun l₁ l₂ s₁ s₂ hne => by
    have htr : ∀ u₁ u₂ : ClosedD2, IsManifoldTransverseAt 4
        (if s₁ then discCoreMap4D (pre.MB_par l₁) else discCoreMap4D (pre.MA_par l₁))
        (if s₂ then discCoreMap4D (pre.MB_par l₂) else discCoreMap4D (pre.MA_par l₂)) u₁.1 u₂.1 :=
      fun u₁ u₂ => pre.M_par_transverse l₁ l₂ s₁ s₂ u₁ u₂ fun h => hne (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
    cases s₁ <;> cases s₂
    · exact swarmV5FinalM2_finite_disc_inter (pre.MA_par l₁) (pre.MA_par l₂) htr
    · exact swarmV5FinalM2_finite_disc_inter (pre.MA_par l₁) (pre.MB_par l₂) htr
    · exact swarmV5FinalM2_finite_disc_inter (pre.MB_par l₁) (pre.MA_par l₂) htr
    · exact swarmV5FinalM2_finite_disc_inter (pre.MB_par l₁) (pre.MB_par l₂) htr
  have hMS_fin : ∀ k, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (pre.MB_par k).core p.1 = (pre.MB_par k).core p.2}.Finite :=
    fun k => (swarmV5M2_collar_stability_self P.orient (pre.MB_par k) (pre.MB_par_bij k)
      (fun u₁ u₂ hne hEq => by
        have hi := pre.M_par_hit_interior k k true true u₁ u₂ (fun h => hne (congrArg (fun z => z.2.2) h)) hEq
        exact ⟨by nlinarith [norm_nonneg u₁.1], by nlinarith [norm_nonneg u₂.1]⟩)
      (fun u₁ u₂ hne hEq => (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
        (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr
        (pre.M_par_transverse k k true true u₁ u₂ (fun h => hne (congrArg (fun z => z.2.2) h))))).1
  -- Pick `a k ∈ ball 0 (δ_k) \ Bad_k` for each `k`
  have ha_ex : ∀ k : κ, ∃ (a : Euc 2) (ha : ‖a‖ < swarmV5FinalM2ShiftMax),
      (∀ l b (x : ClosedD2), (pre.MB_par k).core ⟨a, mem_closedBall_zero_iff.mpr
        (by have := lt_of_lt_of_le ha (min_le_left _ _); linarith)⟩ ≠
          swarmV5FinalUCore fb l b x) ∧
      a ∉ pre.M_bad k true ∧
      (∀ l b p (w₁ w₂ : ClosedD2), dist w₁ w₂ ≤ 2 * ‖a‖ →
        dist ((pre.MB_par k).core w₁) ((pre.MB_par k).core w₂) < δUM l k b p) ∧
      (∀ l s₂ (hne : (k, true) ≠ (l, s₂)) p (w₁ w₂ : ClosedD2), dist w₁ w₂ ≤ 2 * ‖a‖ →
        dist ((pre.MB_par k).core w₁) ((pre.MB_par k).core w₂) < δMM k l true s₂ hne p) ∧
      (∀ l s₁ (hne : (l, s₁) ≠ (k, true)) p (w₁ w₂ : ClosedD2), dist w₁ w₂ ≤ 2 * ‖a‖ →
        dist ((pre.MB_par k).core w₁) ((pre.MB_par k).core w₂) < δMM l k s₁ true hne p) ∧
      (∀ p (w₁ w₂ : ClosedD2), dist w₁ w₂ ≤ 2 * ‖a‖ →
        dist ((pre.MB_par k).core w₁) ((pre.MB_par k).core w₂) < δMS k p) := by
    intro k
    let _ : Fintype (NearU k) := (hNearU_fin k).fintype
    let _ : Fintype (NearM k) := (hNearM_fin k).fintype
    let _ : Fintype {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        (if true = true then (pre.MB_par k).core else (pre.MA_par k).core) p.1 =
        (if true = true then (pre.MB_par k).core else (pre.MA_par k).core) p.2} :=
      (hMS_fin k).fintype
    let d_UM : ℝ := Finset.univ.fold min 1 fun lb : NearU k × Bool =>
      let _ : Fintype {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb lb.1.1 lb.2 p.1 =
          (if true = true then (pre.MB_par k).core else (pre.MA_par k).core) p.2} :=
        (hUM_fin lb.1.1 k lb.2).fintype
      Finset.univ.fold min 1 fun p => δUM lb.1.1 k lb.2 p
    have hd_UM : 0 < d_UM ∧ ∀ l ∈ NearU k, ∀ b p, d_UM ≤ δUM l k b p := by
      have h1 := swarmV5M2_finset_fold_min_pos 1 (fun lb : NearU k × Bool =>
        let _ : Fintype {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb lb.1.1 lb.2 p.1 =
            (if true = true then (pre.MB_par k).core else (pre.MA_par k).core) p.2} :=
          (hUM_fin lb.1.1 k lb.2).fintype
        Finset.univ.fold min 1 fun p => δUM lb.1.1 k lb.2 p) zero_lt_one fun lb => by
        let _ : Fintype {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb lb.1.1 lb.2 p.1 =
            (if true = true then (pre.MB_par k).core else (pre.MA_par k).core) p.2} :=
          (hUM_fin lb.1.1 k lb.2).fintype
        exact (swarmV5M2_finset_fold_min_pos 1 _ zero_lt_one fun p => hδUM_pos lb.1.1 k lb.2 p).1
      refine ⟨h1.1, fun l hl b p => (h1.2.2 (⟨l, hl⟩, b)).trans ?_⟩
      let _ : Fintype {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb l b p.1 =
          (if true = true then (pre.MB_par k).core else (pre.MA_par k).core) p.2} :=
        (hUM_fin l k b).fintype
      exact (swarmV5M2_finset_fold_min_pos 1 _ zero_lt_one fun q => hδUM_pos l k b q).2.2 p
    let d_MML : ℝ := Finset.univ.fold min 1 fun ls : NearM k × Bool =>
      if hne : (k, true) ≠ (ls.1.1, ls.2) then
        let _ := (hMM_fin k ls.1.1 true ls.2 hne).fintype
        Finset.univ.fold min 1 fun p => δMM k ls.1.1 true ls.2 hne p
      else 1
    have hd_MML : 0 < d_MML ∧ ∀ l ∈ NearM k, ∀ s₂ (hne : (k, true) ≠ (l, s₂)) p, d_MML ≤ δMM k l true s₂ hne p := by
      have h1 := swarmV5M2_finset_fold_min_pos 1 (fun ls : NearM k × Bool =>
        if hne : (k, true) ≠ (ls.1.1, ls.2) then
          let _ := (hMM_fin k ls.1.1 true ls.2 hne).fintype
          Finset.univ.fold min 1 fun p => δMM k ls.1.1 true ls.2 hne p
        else 1) zero_lt_one fun ls => by
        by_cases hne : (k, true) ≠ (ls.1.1, ls.2)
        · rw [dite_eq_left hne]
          let _ := (hMM_fin k ls.1.1 true ls.2 hne).fintype
          exact (swarmV5M2_finset_fold_min_pos 1 _ zero_lt_one fun p => hδMM_pos _ _ _ _ hne p).1
        · rw [dite_eq_right hne]; exact zero_lt_one
      refine ⟨h1.1, fun l hl s₂ hne p => (h1.2.2 (⟨l, hl⟩, s₂)).trans ?_⟩
      dsimp only; rw [dite_eq_left hne]
      let _ := (hMM_fin k l true s₂ hne).fintype
      exact (swarmV5M2_finset_fold_min_pos 1 _ zero_lt_one fun q => hδMM_pos _ _ _ _ hne q).2.2 p
    let d_MMR : ℝ := Finset.univ.fold min 1 fun ls : NearM k × Bool =>
      if hne : (ls.1.1, ls.2) ≠ (k, true) then
        let _ := (hMM_fin ls.1.1 k ls.2 true hne).fintype
        Finset.univ.fold min 1 fun p => δMM ls.1.1 k ls.2 true hne p
      else 1
    have hd_MMR : 0 < d_MMR ∧ ∀ l ∈ NearM k, ∀ s₁ (hne : (l, s₁) ≠ (k, true)) p, d_MMR ≤ δMM l k s₁ true hne p := by
      have h1 := swarmV5M2_finset_fold_min_pos 1 (fun ls : NearM k × Bool =>
        if hne : (ls.1.1, ls.2) ≠ (k, true) then
          let _ := (hMM_fin ls.1.1 k ls.2 true hne).fintype
          Finset.univ.fold min 1 fun p => δMM ls.1.1 k ls.2 true hne p
        else 1) zero_lt_one fun ls => by
        by_cases hne : (ls.1.1, ls.2) ≠ (k, true)
        · rw [dite_eq_left hne]
          let _ := (hMM_fin ls.1.1 k ls.2 true hne).fintype
          exact (swarmV5M2_finset_fold_min_pos 1 _ zero_lt_one fun p => hδMM_pos _ _ _ _ hne p).1
        · rw [dite_eq_right hne]; exact zero_lt_one
      refine ⟨h1.1, fun l hl s₁ hne p => (h1.2.2 (⟨l, hl⟩, s₁)).trans ?_⟩
      dsimp only; rw [dite_eq_left hne]
      let _ := (hMM_fin l k s₁ true hne).fintype
      exact (swarmV5M2_finset_fold_min_pos 1 _ zero_lt_one fun q => hδMM_pos _ _ _ _ hne q).2.2 p
    let d_MS : ℝ := Finset.univ.fold min 1 fun p => δMS k p
    have hd_MS := swarmV5M2_finset_fold_min_pos 1 (fun p => δMS k p) zero_lt_one (fun p => hδMS_pos k p)
    let δ_all : ℝ := min (min d_UM d_MS) (min d_MML d_MMR)
    have hδ_all_pos : 0 < δ_all := lt_min (lt_min hd_UM.1 hd_MS.1) (lt_min hd_MML.1 hd_MMR.1)
    obtain ⟨η_all, hη_pos, hη_spec⟩ := hMod k δ_all hδ_all_pos
    let rad : ℝ := min swarmV5FinalM2ShiftMax η_all
    have hrad_pos : 0 < rad := lt_min swarmV5FinalM2ShiftMax_pos hη_pos
    let Bad : Set (Euc 2) := pre.M_bad k true ∪
      ⋃ l ∈ NearU k, ⋃ b : Bool, (fun p : ClosedD2 × ClosedD2 => p.2.1) ''
        {p | swarmV5FinalUCore fb l b p.1 = (pre.MB_par k).core p.2}
    have hBad_fin : Bad.Finite :=
      (pre.M_bad_fin k true).union (hNearU_fin k |>.biUnion fun l _ =>
        Set.finite_iUnion fun b => (hUM_fin l k b).image _)
    have hne_good : (Metric.ball (0 : Euc 2) rad \ Bad).Nonempty := by
      by_contra hem; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hem
      exact not_lt.mpr ((measure_mono hem).trans (hBad_fin.countable.measure_zero volume).le)
        (Metric.measure_ball_pos volume 0 hrad_pos)
    obtain ⟨a, ha_ball, ha_notBad⟩ := hne_good
    have ha_rad : ‖a‖ < rad := by simpa [Metric.mem_ball, dist_zero_right] using ha_ball
    have ha_max : ‖a‖ < swarmV5FinalM2ShiftMax := lt_of_lt_of_le ha_rad (min_le_left _ _)
    have ha_η : ‖a‖ < η_all := lt_of_lt_of_le ha_rad (min_le_right _ _)
    refine ⟨a, ha_max, ?_, fun hb => ha_notBad (Or.inl hb), ?_, ?_, ?_, ?_⟩
    · intro l b x hEq
      have hl : l ∈ NearU k := ⟨swarmV5FinalUCore fb l b x,
        by cases b
           · left; right; exact (fb.U.meridianA_tubed l).range_core_subset ⟨x, rfl⟩
           · right; exact (fb.U.meridianB_tubed l).range_core_subset ⟨x, rfl⟩,
        hEq ▸ Or.inl (Or.inr ((pre.MB_par k).range_core_subset ⟨_, rfl⟩))⟩
      exact ha_notBad (Or.inr (Set.mem_iUnion₂.mpr ⟨l, hl, Set.mem_iUnion.mpr ⟨b, (x, _), hEq.symm, rfl⟩⟩))
    · intro l b p w₁ w₂ hw
      have hl : l ∈ NearU k := ⟨swarmV5FinalUCore fb l b p.1.1,
        by cases b
           · left; right; exact (fb.U.meridianA_tubed l).range_core_subset ⟨p.1.1, rfl⟩
           · right; exact (fb.U.meridianB_tubed l).range_core_subset ⟨p.1.1, rfl⟩,
        p.2 ▸ Or.inl (Or.inr ((pre.MB_par k).range_core_subset ⟨p.1.2, rfl⟩))⟩
      exact lt_of_lt_of_le (hη_spec w₁ w₂ (by linarith))
        (((min_le_left _ _).trans (min_le_left _ _)).trans (hd_UM.2 l hl b p))
    · intro l s₂ hne p w₁ w₂ hw
      have hl : l ∈ NearM k := ⟨(pre.MB_par k).core p.1.1,
        by rw [show (pre.MB_par k).core p.1.1 = mcore l s₂ p.1.2 from p.2]
           cases s₂
           · exact Or.inl (Or.inl ((pre.MA_par l).range_core_subset ⟨p.1.2, rfl⟩))
           · exact Or.inl (Or.inr ((pre.MB_par l).range_core_subset ⟨p.1.2, rfl⟩)),
        Or.inl (Or.inr ((pre.MB_par k).range_core_subset ⟨p.1.1, rfl⟩))⟩
      exact lt_of_lt_of_le (hη_spec w₁ w₂ (by linarith))
        (((min_le_right _ _).trans (min_le_left _ _)).trans (hd_MML.2 l hl s₂ hne p))
    · intro l s₁ hne p w₁ w₂ hw
      have hl : l ∈ NearM k := ⟨mcore l s₁ p.1.1,
        by cases s₁
           · exact Or.inl (Or.inl ((pre.MA_par l).range_core_subset ⟨p.1.1, rfl⟩))
           · exact Or.inl (Or.inr ((pre.MB_par l).range_core_subset ⟨p.1.1, rfl⟩)),
        by rw [show mcore l s₁ p.1.1 = (pre.MB_par k).core p.1.2 from p.2]
           exact Or.inl (Or.inr ((pre.MB_par k).range_core_subset ⟨p.1.2, rfl⟩))⟩
      exact lt_of_lt_of_le (hη_spec w₁ w₂ (by linarith))
        (((min_le_right _ _).trans (min_le_right _ _)).trans (hd_MMR.2 l hl s₁ hne p))
    · intro p w₁ w₂ hw
      exact lt_of_lt_of_le (hη_spec w₁ w₂ (by linarith))
        (((min_le_left _ _).trans (min_le_right _ _)).trans (hd_MS.2.2 p))
  choose a ha_max ha_notU ha_notBad ha_UM ha_MML ha_MMR ha_MS using ha_ex
  let MB' : ∀ k : κ, CInfFramedDisc (pre.b_MB_par k) := fun k => swarmV5FinalM2ReparamDisc (pre.MB_par k) (ha_max k)
  have hMB'_rng : ∀ k, Set.range (MB' k).framing = Set.range (pre.MB_par k).framing :=
    fun k => swarmV5FinalM2ReparamDisc_framing_range (pre.MB_par k) (ha_max k)
  let eqB (k : κ) : ClosedD2 ≃ ClosedD2 := swarmV5FinalM2ShiftD2Equiv (ha_max k)
  let eqS (k : κ) : Bool → ClosedD2 ≃ ClosedD2
    | false => Equiv.refl ClosedD2
    | true => eqB k
  let mcore' (k : κ) (s : Bool) : C(ClosedD2, M) := if s then (MB' k).core else (pre.MA_par k).core
  have hmcore'_eq : ∀ k s u, mcore' k s u = mcore k s (eqS k s u) := fun k s u => by cases s <;> rfl
  let constH (f : C(ClosedD2, M)) (u₁ u₂ : ClosedD2) : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M) :=
    ⟨fun st => f (closedD2Seg u₁ u₂ st.2.1 st.2.2.1 st.2.2.2),
      f.continuous.comp ((closedD2SegPath u₁ u₂).continuous.comp continuous_snd)⟩
  let shiftH (k : κ) (s : Bool) (u₁ u₂ : ClosedD2) : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M) :=
    match s with
    | false => constH (pre.MA_par k).core u₁ u₂
    | true => swarmV5FinalM2_shift_segHomotopy (pre.MB_par k).core (ha_max k) u₁ u₂
  have hseg_in_D : ∀ {f g : C(ClosedD2, M)} {x₁ x₂ y₁ y₂ : ClosedD2} {h₁ : f x₁ = g y₁} {h₂ : f x₂ = g y₂}
      (D : C(ClosedD2, M))
      (hDb : ∀ z : BoundaryS1, D (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁ y₂ h₁ h₂ z)
      (t : Set.Icc (0 : ℝ) 1),
      f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) ∈ Set.range D ∧
      g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2) ∈ Set.range D := by
    intro f g x₁ x₂ y₁ y₂ h₁ h₂ D hDb t
    let c0 : ℝ := 1 - 2 * t.1
    have hc0 : c0 ^ 2 ≤ 1 := by
      have : -1 ≤ c0 := by dsimp [c0]; linarith [t.2.2]
      have : c0 ≤ 1 := by dsimp [c0]; linarith [t.2.1]
      nlinarith
    let s1 : ℝ := Real.sqrt (1 - c0 ^ 2)
    have hs1_nn : 0 ≤ s1 := Real.sqrt_nonneg _
    have hnorm : ∀ σ : ℝ, σ ^ 2 = 1 → ‖(WithLp.toLp 2 ![c0, σ * s1] : Euc 2)‖ = 1 := fun σ hσ => by
      have hsq : ‖(WithLp.toLp 2 ![c0, σ * s1] : Euc 2)‖ ^ 2 = 1 := by
        rw [norm_sq_toLp2, mul_pow, hσ, one_mul, Real.sq_sqrt (by linarith)]; ring
      nlinarith [norm_nonneg (WithLp.toLp 2 ![c0, σ * s1] : Euc 2)]
    let zP : BoundaryS1 := ⟨WithLp.toLp 2 ![c0, 1 * s1], mem_sphere_zero_iff_norm.mpr (hnorm 1 (by norm_num))⟩
    let zM : BoundaryS1 := ⟨WithLp.toLp 2 ![c0, (-1) * s1], mem_sphere_zero_iff_norm.mpr (hnorm (-1) (by norm_num))⟩
    have ht_eq : (1 - c0) / 2 = t.1 := by dsimp [c0]; ring
    constructor
    · refine ⟨boundaryS1ToD2 zP, ?_⟩
      rw [hDb zP]; change (if (0 : ℝ) ≤ 1 * s1 then f _ else g _) = _
      rw [one_mul, ite_eq_left_iff.mpr fun h => absurd hs1_nn h]
      congr 1; exact Subtype.ext (by simp [closedD2Seg, zP, ht_eq])
    · by_cases hs0 : s1 = 0
      · rcases sq_eq_one_iff.mp (by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 - c0 ^ 2)] : c0 ^ 2 = 1) with hp | hn
        · have ht0 : t.1 = 0 := by linarith
          refine ⟨boundaryS1ToD2 zP, ?_⟩; rw [hDb zP]
          change (if (0 : ℝ) ≤ 1 * s1 then f _ else g _) = _
          rw [one_mul, hs0]; simp only [le_refl, ↓reduceIte]
          have h1' : closedD2Seg x₁ x₂ ((1 - c0) / 2) (by linarith) (by linarith) = x₁ := Subtype.ext (by simp [closedD2Seg, hp])
          have h2' : closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2 = y₁ := Subtype.ext (by simp [closedD2Seg, ht0])
          rw [show closedD2Seg x₁ x₂ ((1 - zP.1 0) / 2) (by change 0 ≤ (1 - c0) / 2; linarith) (by change (1 - c0) / 2 ≤ 1; linarith) = x₁ from h1', h2', h₁]
        · have ht1 : t.1 = 1 := by linarith
          refine ⟨boundaryS1ToD2 zP, ?_⟩; rw [hDb zP]
          change (if (0 : ℝ) ≤ 1 * s1 then f _ else g _) = _
          rw [one_mul, hs0]; simp only [le_refl, ↓reduceIte]
          have h1' : closedD2Seg x₁ x₂ ((1 - c0) / 2) (by linarith) (by linarith) = x₂ := Subtype.ext (by simp [closedD2Seg, hn])
          have h2' : closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2 = y₂ := Subtype.ext (by simp [closedD2Seg, ht1])
          rw [show closedD2Seg x₁ x₂ ((1 - zP.1 0) / 2) (by change 0 ≤ (1 - c0) / 2; linarith) (by change (1 - c0) / 2 ≤ 1; linarith) = x₂ from h1', h2', h₂]
      · refine ⟨boundaryS1ToD2 zM, ?_⟩; rw [hDb zM]
        change (if (0 : ℝ) ≤ (-1) * s1 then f _ else g _) = _
        have hneg : ¬ (0 : ℝ) ≤ (-1) * s1 := by linarith [lt_of_le_of_ne hs1_nn (Ne.symm hs0)]
        rw [ite_eq_right_iff.mpr fun h => absurd h hneg]
        congr 1; exact Subtype.ext (by simp [closedD2Seg, zM, ht_eq])
  let pre' : SwarmV5FinalM1Pre fb := {
    C_par := pre.C_par, hR_par := pre.hR_par, C_par_pw := pre.C_par_pw
    C_par_sub_corner := pre.C_par_sub_corner, C_par_ball2_sub_corner4 := pre.C_par_ball2_sub_corner4
    b_MA_par := pre.b_MA_par, b_MB_par := pre.b_MB_par
    MA_par := pre.MA_par, MB_par := MB'
    MA_par_bij := pre.MA_par_bij
    MB_par_bij := fun k => swarmV5FinalM2ReparamDisc_bij (pre.MB_par k) (pre.MB_par_bij k) (ha_max k)
    ηM_sym := pre.ηM_sym, hηM_pos := pre.hηM_pos, hηM_le1 := pre.hηM_le1
    hMA_col := pre.hMA_col
    hMB_col := fun k p hp => (swarmV5FinalM2ReparamDisc_outer_eq (pre.MB_par k) (ha_max k) p (by linarith)).trans (pre.hMB_col k p hp)
    env_lf := by simp_rw [hMB'_rng]; exact pre.env_lf
    env_small_doubleFine := fun k => by rw [hMB'_rng]; exact pre.env_small_doubleFine k
    M_par_avoid_obs := fun k => by rw [hMB'_rng]; exact pre.M_par_avoid_obs k
    M_par_avoid_collar := fun k l => by rw [hMB'_rng]; exact pre.M_par_avoid_collar k l
    M_par_avoid_orig_body_punc := fun k l => by rw [hMB'_rng]; exact pre.M_par_avoid_orig_body_punc k l
    M_par_avoid_outer_meridian := fun k l b => by rw [hMB'_rng]; exact pre.M_par_avoid_outer_meridian k l b
    M_par_avoid_whitney_band := fun k l => by rw [hMB'_rng]; exact pre.M_par_avoid_whitney_band k l
    M_par_avoid_foreign_model := fun k l hkl => by rw [hMB'_rng]; exact pre.M_par_avoid_foreign_model k l hkl
    M_par_avoid_corner_W := fun k l side => by
      cases side; exact pre.M_par_avoid_corner_W k l false
      simpa [hMB'_rng] using pre.M_par_avoid_corner_W k l true
    ribBox_avoid_bodyObs := pre.ribBox_avoid_bodyObs
    ribBox_avoid_collar := pre.ribBox_avoid_collar
    ribBox_avoid_whitney_band := pre.ribBox_avoid_whitney_band
    ribBox_avoid_outer_meridian := pre.ribBox_avoid_outer_meridian
    U_cap_avoid_ribBox := pre.U_cap_avoid_ribBox
    chart_ball2_avoid_orig_body_punc := pre.chart_ball2_avoid_orig_body_punc
    W_foreign_avoid_chart := pre.W_foreign_avoid_chart
    M_bad := fun k s => if s then swarmV5FinalM2Shift2D (a k) ⁻¹' pre.M_bad k true else pre.M_bad k false
    M_bad_fin := fun k s => by
      cases s; exact pre.M_bad_fin k false
      exact (pre.M_bad_fin k true).preimage (swarmV5FinalM2Shift2D_bijective (ha_max k)).1.injOn
    M_bad_sub_half := fun k s u hu => by
      cases s; exact pre.M_bad_sub_half k false u hu
      exact (swarmV5FinalM2Shift2D_norm_lt_iff (ha_max k) (by norm_num) u).mp (pre.M_bad_sub_half k true _ hu)
    M_self_dp_in_bad := fun k s u₁ u₂ hne hEq => by
      cases s; exact pre.M_self_dp_in_bad k false u₁ u₂ hne hEq
      exact pre.M_self_dp_in_bad k true (eqB k u₁) (eqB k u₂) (fun h => hne ((eqB k).injective h)) hEq
    M_cross_in_bad := fun k l s₁ s₂ u₁ u₂ hne hEq => by
      have h := pre.M_cross_in_bad k l s₁ s₂ (eqS k s₁ u₁) (eqS l s₂ u₂) hne (by cases s₁ <;> cases s₂ <;> exact hEq)
      cases s₁ <;> exact h
    M_int_avoid_neck_rib := fun k s ε hε0 hε1 u hu => by
      cases s; exact pre.M_int_avoid_neck_rib k false ε hε0 hε1 u hu
      exact pre.M_int_avoid_neck_rib k true ε hε0 hε1 (eqB k u)
        ((swarmV5FinalM2Shift2D_norm_le_iff (ha_max k) (by norm_num) u.1).mpr hu)
    x_sym := pre.x_sym, x_sym_pos := pre.x_sym_pos, x_sym_lt_band := pre.x_sym_lt_band
    x_sym_hit := pre.x_sym_hit, x_sym_ne_q := pre.x_sym_ne_q
    x_sym_transverse := pre.x_sym_transverse, x_sym_unique_model := pre.x_sym_unique_model
    x_sym_not_dp := pre.x_sym_not_dp
    W_avoid_chart_rib_and_Mcollar := fun k l x => ⟨(pre.W_avoid_chart_rib_and_Mcollar k l x).1, fun s u hu => by
      cases s; exact (pre.W_avoid_chart_rib_and_Mcollar k l x).2 false u hu
      have hge : (1 / 2 : ℝ) ≤ ‖(eqB k u : Euc 2)‖ := by
        change (1 / 2 : ℝ) ≤ ‖swarmV5FinalM2Shift2D (a k) u.1‖
        rw [swarmV5FinalM2Shift2D_eq_self (a k) (by linarith)]; exact hu
      exact (pre.W_avoid_chart_rib_and_Mcollar k l x).2 true (eqB k u) hge⟩
    U_transverse_M_par := fun l k b s x u hEq => by
      cases s; exact pre.U_transverse_M_par l k b false x u hEq
      have hEq' : (if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l)) x.1 =
          discCoreMap4D (pre.MB_par k) (eqB k u).1 := by
        simpa [MB', eqB, swarmV5FinalM2ShiftD2Equiv, swarmV5FinalM2ReparamDisc_discCoreMap4D] using hEq
      have hnz := (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq').mpr
        (pre.U_transverse_M_par l k b true x (eqB k u))
      have hsgn : manifoldTransverseSign4D P.orient
          (if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l))
          (discCoreMap4D (MB' k)) x.1 u.1 =
          manifoldTransverseSign4D P.orient
          (if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l))
          (discCoreMap4D (pre.MB_par k)) x.1 (eqB k u).1 :=
        swarmV5FinalM2ReparamDisc_sign_right P.orient (pre.MB_par k) (ha_max k) _ x.1 u.1 hEq'
      exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp (hsgn.symm ▸ hnz) hEq
    M_par_transverse := fun l₁ l₂ s₁ s₂ u₁ u₂ hne hEq => by
      have hne' : (l₁, s₁, eqS l₁ s₁ u₁) ≠ (l₂, s₂, eqS l₂ s₂ u₂) := fun h => hne (by
        have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj (Prod.mk.inj h).2).1
        subst h1; subst h2; exact congrArg (fun z => (l₁, s₁, z)) ((eqS l₁ s₁).injective (Prod.mk.inj (Prod.mk.inj h).2).2))
      have hEq' : (if s₁ then discCoreMap4D (pre.MB_par l₁) else discCoreMap4D (pre.MA_par l₁)) (eqS l₁ s₁ u₁).1 =
          (if s₂ then discCoreMap4D (pre.MB_par l₂) else discCoreMap4D (pre.MA_par l₂)) (eqS l₂ s₂ u₂).1 := by
        cases s₁ <;> cases s₂ <;> simpa [MB', eqS, eqB, swarmV5FinalM2ReparamDisc_discCoreMap4D] using hEq
      have hnz := (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq').mpr
        (pre.M_par_transverse l₁ l₂ s₁ s₂ (eqS l₁ s₁ u₁) (eqS l₂ s₂ u₂) hne')
      have hsgn : manifoldTransverseSign4D P.orient
          (if s₁ then discCoreMap4D (MB' l₁) else discCoreMap4D (pre.MA_par l₁))
          (if s₂ then discCoreMap4D (MB' l₂) else discCoreMap4D (pre.MA_par l₂)) u₁.1 u₂.1 =
          manifoldTransverseSign4D P.orient
          (if s₁ then discCoreMap4D (pre.MB_par l₁) else discCoreMap4D (pre.MA_par l₁))
          (if s₂ then discCoreMap4D (pre.MB_par l₂) else discCoreMap4D (pre.MA_par l₂))
          (eqS l₁ s₁ u₁).1 (eqS l₂ s₂ u₂).1 := by
        cases s₁ <;> cases s₂
        · rfl
        · exact swarmV5FinalM2ReparamDisc_sign_right P.orient (pre.MB_par l₂) (ha_max l₂) _ u₁.1 u₂.1 hEq'
        · exact swarmV5FinalM2ReparamDisc_sign_left P.orient (pre.MB_par l₁) (ha_max l₁) _ u₁.1 u₂.1
        · exact (swarmV5FinalM2ReparamDisc_sign_left P.orient (pre.MB_par l₁) (ha_max l₁) _ u₁.1 u₂.1).trans
            (swarmV5FinalM2ReparamDisc_sign_right P.orient (pre.MB_par l₂) (ha_max l₂) _ _ u₂.1 hEq')
      exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp (hsgn.symm ▸ hnz) hEq
    U_M_par_hit_interior := fun l k b s x u hEq => by
      have hi := pre.U_M_par_hit_interior l k b s x (eqS k s u) (by cases s <;> exact hEq)
      refine ⟨hi.1, ?_⟩
      cases s; exact hi.2
      exact (swarmV5FinalM2Shift2D_norm_sq_lt_half_iff (ha_max k) u.1).mp hi.2
    M_par_hit_interior := fun l₁ l₂ s₁ s₂ u₁ u₂ hne hEq => by
      have hne' : (l₁, s₁, eqS l₁ s₁ u₁) ≠ (l₂, s₂, eqS l₂ s₂ u₂) := fun h => hne (by
        have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj (Prod.mk.inj h).2).1
        subst h1; subst h2; exact congrArg (fun z => (l₁, s₁, z)) ((eqS l₁ s₁).injective (Prod.mk.inj (Prod.mk.inj h).2).2))
      have hi := pre.M_par_hit_interior l₁ l₂ s₁ s₂ (eqS l₁ s₁ u₁) (eqS l₂ s₂ u₂) hne' (by cases s₁ <;> cases s₂ <;> exact hEq)
      constructor
      · cases s₁; exact hi.1; exact (swarmV5FinalM2Shift2D_norm_sq_lt_half_iff (ha_max l₁) u₁.1).mp hi.1
      · cases s₂; exact hi.2; exact (swarmV5FinalM2Shift2D_norm_sq_lt_half_iff (ha_max l₂) u₂.1).mp hi.2
    U_M_par_pair_fill := fun l k b s => by
      cases s
      · exact pre.U_M_par_pair_fill l k b false
      · let f := swarmV5FinalUCore fb l b
        let fwd : {p : ClosedD2 × ClosedD2 | f p.1 = (MB' k).core p.2} →
            {p : ClosedD2 × ClosedD2 | f p.1 = (pre.MB_par k).core p.2} :=
          fun p => ⟨(p.1.1, eqB k p.1.2), p.2⟩
        let bwd : {p : ClosedD2 × ClosedD2 | f p.1 = (pre.MB_par k).core p.2} →
            {p : ClosedD2 × ClosedD2 | f p.1 = (MB' k).core p.2} :=
          fun q => ⟨(q.1.1, (eqB k).symm q.1.2), by
            change f q.1.1 = (pre.MB_par k).core (eqB k ((eqB k).symm q.1.2)); rw [Equiv.apply_symm_apply]; exact q.2⟩
        let inv' := fun p => bwd (invUM l k b true (fwd p))
        have hfb : ∀ q, fwd (bwd q) = q := fun q => Subtype.ext (Prod.ext rfl (Equiv.apply_symm_apply _ _))
        have hbf : ∀ p, bwd (fwd p) = p := fun p => Subtype.ext (Prod.ext rfl (Equiv.symm_apply_apply _ _))
        refine ⟨inv', fun p => by dsimp [inv']; rw [hfb, hinvUM_inv, hbf],
          fun p heq => hinvUM_nf l k b true (fwd p) (by have := congrArg fwd heq; dsimp [inv'] at this; rwa [hfb] at this),
          fun p => ?_, fun p => ?_⟩
        · have hpEq : (if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l)) p.1.1.1 =
              discCoreMap4D (pre.MB_par k) (eqB k p.1.2).1 := by
            cases b
            · exact (discCoreMap4D_eq_core _ p.1.1).trans (p.2.trans (discCoreMap4D_eq_core _ (eqB k p.1.2)).symm)
            · exact (discCoreMap4D_eq_core _ p.1.1).trans (p.2.trans (discCoreMap4D_eq_core _ (eqB k p.1.2)).symm)
          have hqEq : (if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l)) (inv' p).1.1.1 =
              discCoreMap4D (pre.MB_par k) (eqB k (inv' p).1.2).1 := by
            cases b
            · exact (discCoreMap4D_eq_core _ (inv' p).1.1).trans ((inv' p).2.trans (discCoreMap4D_eq_core _ (eqB k (inv' p).1.2)).symm)
            · exact (discCoreMap4D_eq_core _ (inv' p).1.1).trans ((inv' p).2.trans (discCoreMap4D_eq_core _ (eqB k (inv' p).1.2)).symm)
          have hs1 := swarmV5FinalM2ReparamDisc_sign_right P.orient (pre.MB_par k) (ha_max k)
            (if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l))
            p.1.1.1 p.1.2.1 hpEq
          have hs2 := swarmV5FinalM2ReparamDisc_sign_right P.orient (pre.MB_par k) (ha_max k)
            (if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l))
            (inv' p).1.1.1 (inv' p).1.2.1 hqEq
          simp only [↓reduceIte]
          rw [hs1, hs2]
          have hq : swarmV5FinalM2Shift2D (a k) (inv' p).1.2.1 = (invUM l k b true (fwd p)).1.2.1 :=
            congrArg (fun z => z.1.2.1) (hfb _)
          rw [hq]; exact hinvUM_sgn l k b true (fwd p)
        · let q := fwd p; let q2 := invUM l k b true q
          let Htop := constH f q.1.1 q2.1.1
          let Hbot := swarmV5FinalM2_shift_segHomotopy (pre.MB_par k).core (ha_max k) q.1.2 q2.1.2
          have hHb := swarmV5FinalM2_shift_segHomotopy_spec (pre.MB_par k).core (ha_max k) q.1.2 q2.1.2
          obtain ⟨D', hDb', hDrng'⟩ := swarmV5FinalM2_glue_whitneySegLoop_collar
            (f' := f) (g' := (MB' k).core) (x₁' := p.1.1) (x₂' := (inv' p).1.1)
            (y₁' := p.1.2) (y₂' := (inv' p).1.2) (h₁' := p.2) (h₂' := (inv' p).2)
            (D_UM l k b true q) (hDUM_bdy l k b true q) Htop Hbot
            (fun _ => rfl) (fun _ => rfl) hHb.1
            (fun t => (hHb.2.1 t).trans (by
              change (pre.MB_par k).core (eqB k _) = (pre.MB_par k).core (eqB k _)
              congr 2; exact Subtype.ext (by simp [closedD2Seg, q, q2, fwd, inv', bwd, eqB, Equiv.symm_apply_apply])))
            (fun s => by rw [hHb.2.2.1 s]; change f (closedD2Seg q.1.1 q2.1.1 0 _ _) = _; rw [show closedD2Seg q.1.1 q2.1.1 0 _ _ = q.1.1 from Subtype.ext (by simp [closedD2Seg])]; exact q.2)
            (fun s => by rw [hHb.2.2.2.1 s]; change f (closedD2Seg q.1.1 q2.1.1 1 _ _) = _; rw [show closedD2Seg q.1.1 q2.1.1 1 _ _ = q2.1.1 from Subtype.ext (by simp [closedD2Seg])]; exact q2.2)
          refine ⟨D', hDb', ?_, ?_⟩
          · have hHt_sub : Set.range Htop ⊆ Set.range (D_UM l k b true q) := by
              rintro _ ⟨⟨_, t⟩, rfl⟩; exact (hseg_in_D (D_UM l k b true q) (hDUM_bdy l k b true q) t).1
            exact (((hDUM_obs l k b true q).union_left ((hDUM_obs l k b true q).mono_left hHt_sub)).union_left
              ((hMB_disj_obs k).mono_left hHb.2.2.2.2.1)).mono_left hDrng'
          · refine hδUM_spec l k b q (Set.range D') (hDrng'.trans (Set.union_subset (Set.union_subset
              Set.subset_union_left (by rintro _ ⟨⟨_, t⟩, rfl⟩; exact Or.inl (hseg_in_D _ (hDUM_bdy l k b true q) t).1))
              (hHb.2.2.2.2.1.trans Set.subset_union_right))) ?_
            intro y hy; rcases hDrng' hy with (hD | ⟨⟨_, t⟩, rfl⟩) | ⟨st, rfl⟩
            · exact ⟨y, hD, by rw [dist_self]; exact hδUM_pos l k b q⟩
            · exact ⟨_, (hseg_in_D _ (hDUM_bdy l k b true q) t).1, by
                change dist (f (closedD2Seg q.1.1 q2.1.1 t.1 t.2.1 t.2.2)) (f (closedD2Seg q.1.1 q2.1.1 t.1 t.2.1 t.2.2)) < _
                rw [dist_self]; exact hδUM_pos l k b q⟩
            · obtain ⟨w, hwEq, hdw⟩ := hHb.2.2.2.2.2 st
              exact ⟨_, (hseg_in_D _ (hDUM_bdy l k b true q) st.2).2, hwEq ▸ ha_UM k l b q _ _ hdw⟩
    M_par_distinct_pair_fill := fun l₁ l₂ s₁ s₂ hne => by
      let fwd : {p : ClosedD2 × ClosedD2 | mcore' l₁ s₁ p.1 = mcore' l₂ s₂ p.2} →
          {p : ClosedD2 × ClosedD2 | mcore l₁ s₁ p.1 = mcore l₂ s₂ p.2} :=
        fun p => ⟨(eqS l₁ s₁ p.1.1, eqS l₂ s₂ p.1.2), by change mcore l₁ s₁ _ = mcore l₂ s₂ _; rw [← hmcore'_eq, ← hmcore'_eq]; exact p.2⟩
      let bwd : {p : ClosedD2 × ClosedD2 | mcore l₁ s₁ p.1 = mcore l₂ s₂ p.2} →
          {p : ClosedD2 × ClosedD2 | mcore' l₁ s₁ p.1 = mcore' l₂ s₂ p.2} :=
        fun q => ⟨((eqS l₁ s₁).symm q.1.1, (eqS l₂ s₂).symm q.1.2), by
          change mcore' l₁ s₁ _ = mcore' l₂ s₂ _; rw [hmcore'_eq, hmcore'_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact q.2⟩
      let inv' := fun p => bwd (invMM l₁ l₂ s₁ s₂ hne (fwd p))
      have hfb : ∀ q, fwd (bwd q) = q := fun q => Subtype.ext (Prod.ext (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _))
      have hbf : ∀ p, bwd (fwd p) = p := fun p => Subtype.ext (Prod.ext (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _))
      have hsgn_eq : ∀ p : {p : ClosedD2 × ClosedD2 | mcore' l₁ s₁ p.1 = mcore' l₂ s₂ p.2},
          manifoldTransverseSign4D P.orient
            (if s₁ then discCoreMap4D (MB' l₁) else discCoreMap4D (pre.MA_par l₁))
            (if s₂ then discCoreMap4D (MB' l₂) else discCoreMap4D (pre.MA_par l₂)) p.1.1.1 p.1.2.1 =
          manifoldTransverseSign4D P.orient
            (if s₁ then discCoreMap4D (pre.MB_par l₁) else discCoreMap4D (pre.MA_par l₁))
            (if s₂ then discCoreMap4D (pre.MB_par l₂) else discCoreMap4D (pre.MA_par l₂))
            (fwd p).1.1.1 (fwd p).1.2.1 := fun p => by
        have hEq' : (if s₁ then discCoreMap4D (pre.MB_par l₁) else discCoreMap4D (pre.MA_par l₁)) (fwd p).1.1.1 =
            (if s₂ then discCoreMap4D (pre.MB_par l₂) else discCoreMap4D (pre.MA_par l₂)) (fwd p).1.2.1 := by
          cases s₁ <;> cases s₂ <;> exact (discCoreMap4D_eq_core _ _).trans ((fwd p).2.trans (discCoreMap4D_eq_core _ _).symm)
        cases s₁ <;> cases s₂
        · rfl
        · exact swarmV5FinalM2ReparamDisc_sign_right P.orient (pre.MB_par l₂) (ha_max l₂) _ _ _ hEq'
        · exact swarmV5FinalM2ReparamDisc_sign_left P.orient (pre.MB_par l₁) (ha_max l₁) _ _ _
        · exact (swarmV5FinalM2ReparamDisc_sign_left P.orient (pre.MB_par l₁) (ha_max l₁) _ _ _).trans
            (swarmV5FinalM2ReparamDisc_sign_right P.orient (pre.MB_par l₂) (ha_max l₂) _ _ _ hEq')
      refine ⟨inv', fun p => by dsimp [inv']; rw [hfb, hinvMM_inv, hbf],
        fun p heq => hinvMM_nf l₁ l₂ s₁ s₂ hne (fwd p) (by have := congrArg fwd heq; dsimp [inv'] at this; rwa [hfb] at this),
        fun p => by rw [hsgn_eq (inv' p), hsgn_eq p, show fwd (inv' p) = invMM l₁ l₂ s₁ s₂ hne (fwd p) from hfb _]; exact hinvMM_sgn l₁ l₂ s₁ s₂ hne (fwd p),
        fun p => ?_⟩
      let q := fwd p; let q2 := invMM l₁ l₂ s₁ s₂ hne q
      let Htop := shiftH l₁ s₁ q.1.1 q2.1.1
      let Hbot := shiftH l₂ s₂ q.1.2 q2.1.2
      have hH_props : ∀ (l : κ) (s : Bool) (u₁ u₂ : ClosedD2),
          (∀ t : Set.Icc (0 : ℝ) 1, shiftH l s u₁ u₂ (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) = mcore l s (closedD2Seg u₁ u₂ t.1 t.2.1 t.2.2)) ∧
          (∀ t : Set.Icc (0 : ℝ) 1, shiftH l s u₁ u₂ (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) =
            mcore' l s (closedD2Seg ((eqS l s).symm u₁) ((eqS l s).symm u₂) t.1 t.2.1 t.2.2)) ∧
          (∀ r0 : Set.Icc (0 : ℝ) 1, shiftH l s u₁ u₂ (r0, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = mcore l s u₁) ∧
          (∀ r0 : Set.Icc (0 : ℝ) 1, shiftH l s u₁ u₂ (r0, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = mcore l s u₂) ∧
          Set.range (shiftH l s u₁ u₂) ⊆ Set.range (mcore l s) := by
        intro l s u₁ u₂; cases s
        · refine ⟨fun _ => rfl, fun _ => rfl,
            fun _ => by change (pre.MA_par l).core (closedD2Seg u₁ u₂ 0 _ _) = _; exact congrArg _ (Subtype.ext (by simp [closedD2Seg])),
            fun _ => by change (pre.MA_par l).core (closedD2Seg u₁ u₂ 1 _ _) = _; exact congrArg _ (Subtype.ext (by simp [closedD2Seg])),
            by rintro _ ⟨st, rfl⟩; exact ⟨_, rfl⟩⟩
        · have hs := swarmV5FinalM2_shift_segHomotopy_spec (pre.MB_par l).core (ha_max l) u₁ u₂
          exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩
      have hT := hH_props l₁ s₁ q.1.1 q2.1.1
      have hB := hH_props l₂ s₂ q.1.2 q2.1.2
      obtain ⟨D', hDb', hDrng'⟩ := swarmV5FinalM2_glue_whitneySegLoop_collar
        (f' := mcore' l₁ s₁) (g' := mcore' l₂ s₂)
        (x₁' := p.1.1) (x₂' := (inv' p).1.1) (y₁' := p.1.2) (y₂' := (inv' p).1.2)
        (h₁' := p.2) (h₂' := (inv' p).2)
        (D_MM l₁ l₂ s₁ s₂ hne q) (hDMM_bdy l₁ l₂ s₁ s₂ hne q) Htop Hbot
        hT.1 (fun t => (hT.2.1 t).trans (congrArg _ (Subtype.ext (by simp [closedD2Seg, q, q2, fwd, inv', bwd, Equiv.symm_apply_apply]))))
        hB.1 (fun t => (hB.2.1 t).trans (congrArg _ (Subtype.ext (by simp [closedD2Seg, q, q2, fwd, inv', bwd, Equiv.symm_apply_apply]))))
        (fun r0 => (hT.2.2.1 r0).trans (q.2.trans (hB.2.2.1 r0).symm))
        (fun r0 => (hT.2.2.2.1 r0).trans (q2.2.trans (hB.2.2.2.1 r0).symm))
      have hm_obs : ∀ l s, Disjoint (Set.range (mcore l s)) Obs := fun l s =>
        (swarmW13_part2C_Mpar_disj_bodyObs fb pre l).mono_left (by
          cases s; exact (pre.MA_par l).range_core_subset.trans Set.subset_union_left
          exact (pre.MB_par l).range_core_subset.trans Set.subset_union_right)
      refine ⟨D', hDb',
        (((hDMM_obs l₁ l₂ s₁ s₂ hne q).union_left ((hm_obs l₁ s₁).mono_left hT.2.2.2.2)).union_left
          ((hm_obs l₂ s₂).mono_left hB.2.2.2.2)).mono_left hDrng',
        hδMM_spec l₁ l₂ s₁ s₂ hne q (Set.range D')
          (hDrng'.trans (Set.union_subset (Set.union_subset (Set.subset_union_left.trans Set.subset_union_left)
            (hT.2.2.2.2.trans (Set.subset_union_right.trans Set.subset_union_left)))
            (hB.2.2.2.2.trans Set.subset_union_right))) fun y hy => ?_⟩
      rcases hDrng' hy with (hD | ⟨st, rfl⟩) | ⟨st, rfl⟩
      · exact ⟨y, hD, by rw [dist_self]; exact hδMM_pos _ _ _ _ hne q⟩
      · cases s₁
        · refine ⟨_, (hseg_in_D _ (hDMM_bdy _ _ _ _ hne q) st.2).1, ?_⟩
          have hd0 : dist (Htop st) (mcore l₁ false (closedD2Seg q.1.1 q2.1.1 st.2.1 st.2.2.1 st.2.2.2)) = 0 := dist_self _
          linarith [hδMM_pos l₁ l₂ false s₂ hne q]
        · obtain ⟨w, hwEq, hdw⟩ := (swarmV5FinalM2_shift_segHomotopy_spec (pre.MB_par l₁).core (ha_max l₁) q.1.1 q2.1.1).2.2.2.2.2 st
          exact ⟨_, (hseg_in_D _ (hDMM_bdy _ _ _ _ hne q) st.2).1, hwEq ▸ ha_MML l₁ l₂ s₂ hne q _ _ hdw⟩
      · cases s₂
        · refine ⟨_, (hseg_in_D _ (hDMM_bdy _ _ _ _ hne q) st.2).2, ?_⟩
          have hd0 : dist (Hbot st) (mcore l₂ false (closedD2Seg q.1.2 q2.1.2 st.2.1 st.2.2.1 st.2.2.2)) = 0 := dist_self _
          linarith [hδMM_pos l₁ l₂ s₁ false hne q]
        · obtain ⟨w, hwEq, hdw⟩ := (swarmV5FinalM2_shift_segHomotopy_spec (pre.MB_par l₂).core (ha_max l₂) q.1.2 q2.1.2).2.2.2.2.2 st
          exact ⟨_, (hseg_in_D _ (hDMM_bdy _ _ _ _ hne q) st.2).2, hwEq ▸ ha_MMR l₂ l₁ s₁ hne q _ _ hdw⟩
    M_par_self_pair_fill := fun k s => by
      cases s
      · exact pre.M_par_self_pair_fill k false
      · let fwd : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (MB' k).core p.1 = (MB' k).core p.2} →
            {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (pre.MB_par k).core p.1 = (pre.MB_par k).core p.2} :=
          fun p => ⟨(eqB k p.1.1, eqB k p.1.2), fun h => p.2.1 ((eqB k).injective h), p.2.2⟩
        let bwd : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (pre.MB_par k).core p.1 = (pre.MB_par k).core p.2} →
            {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (MB' k).core p.1 = (MB' k).core p.2} :=
          fun q => ⟨((eqB k).symm q.1.1, (eqB k).symm q.1.2),
            fun h => q.2.1 ((eqB k).symm.injective h), by
            change (pre.MB_par k).core (eqB k ((eqB k).symm q.1.1)) = (pre.MB_par k).core (eqB k ((eqB k).symm q.1.2))
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact q.2.2⟩
        let inv' := fun p => bwd (invMS k true (fwd p))
        have hfb : ∀ q, fwd (bwd q) = q := fun q => Subtype.ext (Prod.ext (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _))
        have hbf : ∀ p, bwd (fwd p) = p := fun p => Subtype.ext (Prod.ext (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _))
        have hsgn_eq : ∀ p : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (MB' k).core p.1 = (MB' k).core p.2},
            manifoldTransverseSign4D P.orient (discCoreMap4D (MB' k)) (discCoreMap4D (MB' k)) p.1.1.1 p.1.2.1 =
            manifoldTransverseSign4D P.orient (discCoreMap4D (pre.MB_par k)) (discCoreMap4D (pre.MB_par k))
              (fwd p).1.1.1 (fwd p).1.2.1 := fun p => by
          exact (swarmV5FinalM2ReparamDisc_sign_left P.orient (pre.MB_par k) (ha_max k) _ _ _).trans
            (swarmV5FinalM2ReparamDisc_sign_right P.orient (pre.MB_par k) (ha_max k) _ _ _
              ((discCoreMap4D_eq_core _ (eqB k p.1.1)).trans ((fwd p).2.2.trans (discCoreMap4D_eq_core _ (eqB k p.1.2)).symm)))
        refine ⟨inv', fun p => by dsimp [inv']; rw [hfb, hinvMS_inv, hbf],
          fun p heq => hinvMS_nf k true (fwd p) (by have := congrArg fwd heq; dsimp [inv'] at this; rwa [hfb] at this),
          fun p => by simp only [↓reduceIte]; rw [hsgn_eq (inv' p), hsgn_eq p, show fwd (inv' p) = invMS k true (fwd p) from hfb _]; exact hinvMS_sgn k true (fwd p),
          fun p => ?_⟩
        let q := fwd p; let q2 := invMS k true q
        let Htop := swarmV5FinalM2_shift_segHomotopy (pre.MB_par k).core (ha_max k) q.1.1 q2.1.1
        let Hbot := swarmV5FinalM2_shift_segHomotopy (pre.MB_par k).core (ha_max k) q.1.2 q2.1.2
        have hT := swarmV5FinalM2_shift_segHomotopy_spec (pre.MB_par k).core (ha_max k) q.1.1 q2.1.1
        have hB := swarmV5FinalM2_shift_segHomotopy_spec (pre.MB_par k).core (ha_max k) q.1.2 q2.1.2
        obtain ⟨D', hDb', hDrng'⟩ := swarmV5FinalM2_glue_whitneySegLoop_collar
          (f' := (MB' k).core) (g' := (MB' k).core)
          (x₁' := p.1.1) (x₂' := (inv' p).1.1) (y₁' := p.1.2) (y₂' := (inv' p).1.2)
          (h₁' := p.2.2) (h₂' := (inv' p).2.2)
          (D_MS k true q) (hDMS_bdy k true q) Htop Hbot
          hT.1 (fun t => (hT.2.1 t).trans (by change (pre.MB_par k).core (eqB k _) = (pre.MB_par k).core (eqB k _); congr 2; exact Subtype.ext (by simp [closedD2Seg, q, q2, fwd, inv', bwd, eqB, Equiv.symm_apply_apply])))
          hB.1 (fun t => (hB.2.1 t).trans (by change (pre.MB_par k).core (eqB k _) = (pre.MB_par k).core (eqB k _); congr 2; exact Subtype.ext (by simp [closedD2Seg, q, q2, fwd, inv', bwd, eqB, Equiv.symm_apply_apply])))
          (fun r0 => (hT.2.2.1 r0).trans (q.2.2.trans (hB.2.2.1 r0).symm))
          (fun r0 => (hT.2.2.2.1 r0).trans (q2.2.2.trans (hB.2.2.2.1 r0).symm))
        refine ⟨D', hDb',
          (((hDMS_obs k true q).union_left ((hMB_disj_obs k).mono_left hT.2.2.2.2.1)).union_left
            ((hMB_disj_obs k).mono_left hB.2.2.2.2.1)).mono_left hDrng',
          hδMS_spec k q (Set.range D')
            (hDrng'.trans (Set.union_subset (Set.union_subset Set.subset_union_left
              (hT.2.2.2.2.1.trans Set.subset_union_right)) (hB.2.2.2.2.1.trans Set.subset_union_right))) fun y hy => ?_⟩
        rcases hDrng' hy with (hD | ⟨st, rfl⟩) | ⟨st, rfl⟩
        · exact ⟨y, hD, by rw [dist_self]; exact hδMS_pos k q⟩
        · obtain ⟨w, hwEq, hdw⟩ := hT.2.2.2.2.2 st
          exact ⟨_, (hseg_in_D _ (hDMS_bdy k true q) st.2).1, hwEq ▸ ha_MS k q _ _ hdw⟩
        · obtain ⟨w, hwEq, hdw⟩ := hB.2.2.2.2.2 st
          exact ⟨_, (hseg_in_D _ (hDMS_bdy k true q) st.2).2, hwEq ▸ ha_MS k q _ _ hdw⟩
    build_sym := fun ε hε0 hε1 => by
      obtain ⟨fam⟩ := pre.build_sym ε hε0 hε1
      let rep (k : κ) := swarmV5FinalM2_reparam_symSphere (pre.MB_par_bij k) (hε0 k) (pre.hηM_pos k) (fam.sph k) (ha_max k)
      have hsub : ∀ k, Set.range (rep k).1.sphere.framing ⊆ Set.range (fam.sph k).sphere.framing := fun k => by
        rintro _ ⟨⟨q, w⟩, rfl⟩
        by_cases hB : symRadSqB q.1 ≤ 1 / 128
        · obtain ⟨q', _, hEq⟩ := (rep k).2.2 q w hB; exact ⟨(q', w), hEq.symm⟩
        · exact ⟨(q, w), ((rep k).2.1 q w (lt_of_not_ge hB)).symm⟩
      exact ⟨{
        sph := fun k => (rep k).1
        framing_sub_env := fun k => by rw [hMB'_rng]; exact (hsub k).trans (fam.framing_sub_env k)
        framing_disj_bodyObs := fun k => (fam.framing_disj_bodyObs k).mono_left (hsub k)
        framing_disj_outerCollar := fun k l => (fam.framing_disj_outerCollar k l).mono_left (hsub k)
        framing_disj_whitney_band := fun k l => (fam.framing_disj_whitney_band k l).mono_left (hsub k)
        framing_disj_outer_rawMer := fun k l b => (fam.framing_disj_outer_rawMer k l b).mono_left (hsub k)
        model_disj_U := fun k l b q w hB hA => by rw [(rep k).2.1 q w hB]; exact fam.model_disj_U k l b q w hB hA
        model_disj_other_sym := fun k l hkl q w hB hA hm =>
          fam.model_disj_other_sym k l hkl q w hB hA ((rep k).2.1 q w hB ▸ hsub l hm)
        model_disj_own_caps := fun k q q' w w' hB hA hcap => by
          rw [(rep k).2.1 q w hB]
          rcases hcap with hq'B | hq'A
          · obtain ⟨q'', hq''B, hEq⟩ := (rep k).2.2 q' w' hq'B
            rw [hEq]; exact fam.model_disj_own_caps k q q'' w w' hB hA (Or.inl hq''B)
          · have hnotB : 1 / 128 < symRadSqB q'.1 := by
              by_contra hle; exact symRadSq_disjoint q'.1 (by linarith) (hq'A.trans (by norm_num))
            rw [(rep k).2.1 q' w' hnotB]
            exact fam.model_disj_own_caps k q q' w w' hB hA (Or.inr hq'A)
        model_whitney_hits := fun k l q x hB hA hEq => by
          change (rep k).1.sphere.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _ at hEq
          rw [(rep k).2.1 q _ hB] at hEq
          exact fam.model_whitney_hits k l q x hB hA hEq }⟩ }
  have hNP2 : SwarmW13Part2CNorthPoleClear fb pre' := by
    let u0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
    have hu0_eq : eqB = fun k => swarmV5FinalM2ShiftD2Equiv (ha_max k) := rfl
    have hval0 : ∀ k, (eqB k u0 : Euc 2) = a k := fun k => swarmV5FinalM2Shift2D_zero (a k)
    refine ⟨fun k l b x hEq => ?_, fun k l s u hne hEq => ?_⟩
    · have hEq' : (pre.MB_par k).core ⟨a k, mem_closedBall_zero_iff.mpr
          (by have := lt_of_lt_of_le (ha_max k) (min_le_left _ _); linarith)⟩ = swarmV5FinalUCore fb l b x := by
        refine (congrArg (pre.MB_par k).core (Subtype.ext (hval0 k).symm)).trans hEq
      exact ha_notU k l b x hEq'
    · by_cases hks : (k, true) = (l, s)
      · obtain ⟨rfl, hs⟩ := Prod.mk.inj hks; cases hs
        have hune : u0 ≠ u := fun hu => hne (Prod.ext rfl (Prod.ext rfl (Subtype.ext (congrArg Subtype.val hu))))
        have hb := pre.M_self_dp_in_bad k true (eqB k u0) (eqB k u)
          (fun h => hune ((eqB k).injective h)) hEq
        exact ha_notBad k (hval0 k ▸ hb.1)
      · have hb := pre.M_cross_in_bad k l true s (eqB k u0) (eqS l s u) hks
          (by cases s <;> exact hEq)
        exact ha_notBad k (hval0 k ▸ hb)
  refine ⟨pre', ⟨fun k l b ⟨x, hx⟩ => hNP2.1 k l b x hx.symm, hNP2.2⟩, hNP2,
    fun k s u hu => by
      cases s; exact hM_neck0 k false u hu
      exact hM_neck0 k true (eqB k u) ((swarmV5FinalM2Shift2D_norm_le_iff (ha_max k) (by norm_num) u.1).mpr hu),
    hW_neck0, fun k l hkl => by change Disjoint (Set.range (pre.MA_par k).framing ∪ Set.range (MB' k).framing) _; rw [hMB'_rng]; exact hM_forRib k l hkl⟩

end ReparamM1Pre

#print axioms swarmV5FinalM2_reparam_MB_northPoleClear

end Poincare4DModern.Core
