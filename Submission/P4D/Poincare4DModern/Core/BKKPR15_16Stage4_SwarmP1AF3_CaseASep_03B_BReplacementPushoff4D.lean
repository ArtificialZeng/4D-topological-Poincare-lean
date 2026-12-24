import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_03A_InnerPushoffObs4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_28_ConcreteCaseAPlan4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# CaseASep Module 03B: Constructive B-Replacement & Embedded Push-Off from Clean `sep.M_B1`

Completes the constructive B-cap separation pipeline via `CaseASep_02` + `CaseASep_03A`:
1. **`caseASep_exists_embedded_B_sep_of_clean_MB1`**: applies `thinHalfCollar_v5` family thinning
   to `sep.M_B1` against `caseASepInnerPushoffObs sep`, replaces `sep.C_parB` by the parallel
   subcaps of the thinned `M_B1` family, and obtains a literal replacement
   `sep' : Extra05Round1SeparatedCapsV2Gen` whose initial B-side caps have globally collectively
   injective cores — with **ZERO** injectivity or separation hypotheses on original `sep.C_parB`.
2. **`caseASep_exists_B_core_inj_generic_of_clean_MB1`**: feeds `sep'` into `CdxUltra25_27` to
   produce a B-core-injective `Extra05EGenericCapFamily` and a Case-A-only puncture selection `Sel`
   eliminating all Case-B targets.
3. **`caseASep_exists_B_core_inj_generic_of_orig_M1_clean`**: when `sep.M_A1 = outCaps.clean.capA`
   and `sep.M_B1 = outCaps.clean.capB`, automatically discharges inner-to-outer meridian clearance
   from `hFull.cap_outer_meridian_disj`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ThinReplacementBuilder

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

private lemma caseASep_parB_bdy_eq_of_sep
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (sep.hG_eq k))) :
    let j' := j.cast (sep.hG_eq k)
    let l := S1.parTorusLabel k j' h
    let sgn := S1.parTorusSgn k j' h
    let hb := S1.parTorus_bounds k j' h
    (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)).swarmParSubDisc
      sgn (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2 =
      (S1.T k).stage.toThickened.basisB j := by
  dsimp only
  let j' := j.cast (sep.hG_eq k)
  let l := S1.parTorusLabel k j' h
  let sgn := S1.parTorusSgn k j' h
  let hb := S1.parTorus_bounds k j' h
  apply framedDiskBoundary_ext_map; funext p
  have hp1 : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num
  have h1 := ((outCaps.toF3S2.clean.capB l).swarmParSubCap sgn
    (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2).disc.agrees_boundary p
  have h2 := (sep.hCpar_collar k j h p.1 hp1).2
  have h3 := (sep.C_parB k j h).disc.agrees_boundary p
  exact h1.symm.trans (h2.symm.trans h3)

private def caseASepThinParB
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (M_thin : ∀ l : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)))
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (sep.hG_eq k))) :
    SmoothCap4D ((S1.T k).stage.toThickened.basisB j) :=
  let j' := j.cast (sep.hG_eq k)
  let l := S1.parTorusLabel k j' h
  let sgn := S1.parTorusSgn k j' h
  let hb := S1.parTorus_bounds k j' h
  SwarmV5.swarmGuideCapCastBoundary (caseASep_parB_bdy_eq_of_sep sep k j h)
    ((M_thin l).swarmParSubCap sgn (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2)

private lemma caseASepThinParB_core_exists
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (M_thin : ∀ l : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)))
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (sep.hG_eq k))) (u : ClosedD2) :
    ∃ p : StandardHandle,
      (p.1 : Euc 2) = swarmPuncDiskDiffeo2D.toEquiv u.1 ∧
      (p.2 : Euc 2) = SwarmV5.swarmCapOffset (-(8 * S1.parTorusAlpha k (j.cast (sep.hG_eq k)) h)) ∧
      (caseASepThinParB sep M_thin k j h).disc.core u =
        (M_thin (S1.parTorusLabel k (j.cast (sep.hG_eq k)) h)).disc.framing p := by
  let j' := j.cast (sep.hG_eq k)
  let l := S1.parTorusLabel k j' h
  let sgn := S1.parTorusSgn k j' h
  let α := S1.parTorusAlpha k j' h
  let hb := S1.parTorus_bounds k j' h
  refine ⟨(⟨swarmPuncDiskDiffeo2D.toEquiv u.1, by
      rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]
      exact mem_closedBall_zero_iff.mp u.2⟩,
    ⟨SwarmV5.swarmCapOffset (-(8 * α)), by
      rw [mem_closedBall_zero_iff, SwarmV5.swarmCapOffset_norm]
      exact (extra05E_abs_neg_eight_le_half hb.1).trans (by norm_num)⟩), rfl, rfl, ?_⟩
  dsimp only [caseASepThinParB]
  change (SwarmV5.swarmGuideCapCastBoundary (caseASep_parB_bdy_eq_of_sep sep k j h)
    ((M_thin l).swarmParSubCap sgn (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2)).disc.framing
    (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
  rw [SwarmV5.swarmGuideCapCastBoundary_framing]
  exact caseASep_swarmParSubCap_core_eq_framing (M_thin l) sgn
    (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2 u

private lemma caseASepThinParB_col
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (M_thin : ∀ l : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)))
    (hThin_col : ∀ l (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (M_thin l).disc.framing p = (sep.M_B1 l).disc.framing p)
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (sep.hG_eq k))) (p : StandardHandle)
    (hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖) :
    let j' := j.cast (sep.hG_eq k)
    let l := S1.parTorusLabel k j' h
    let sgn := S1.parTorusSgn k j' h
    let hb := S1.parTorus_bounds k j' h
    (caseASepThinParB sep M_thin k j h).disc.framing p =
      ((outCaps.toF3S2.clean.capB l).swarmParSubCap sgn
        (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2).disc.framing p := by
  dsimp only [caseASepThinParB]
  rw [SwarmV5.swarmGuideCapCastBoundary_framing]
  exact caseASep_swarmParSubCap_framing_congr_half (M_thin _) (outCaps.toF3S2.clean.capB _)
    (fun q hq => (hThin_col _ q hq).trans (caseASep_MB1_half_eq_capB sep _ q hq)) _ _ _ _ p hp

private lemma caseASepThinParB_inner_disj_ownSlab
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (M_thin : ∀ l : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)))
    (hThin_col : ∀ l (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (M_thin l).disc.framing p = (sep.M_B1 l).disc.framing p)
    (hThin_inj : ∀ l, Function.Injective (M_thin l).disc.framing)
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (sep.hG_eq k))) (u : ClosedD2) (hu : ‖(u : Euc 2)‖ < 1 / 2) :
    let l := S1.parTorusLabel k (j.cast (sep.hG_eq k)) h
    (caseASepThinParB sep M_thin k j h).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
      (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖ ∧ (q.2 : Euc 2) 1 = 0}) := by
  dsimp only
  rintro ⟨_, ⟨q, ⟨hq1, _⟩, rfl⟩, hqEq⟩
  obtain ⟨p, hp1, _, hCore⟩ := caseASepThinParB_core_exists sep M_thin k j h u
  have hq_thin := (hThin_col (S1.parTorusLabel k (j.cast (sep.hG_eq k)) h) q hq1).trans
    (sep.validMB1.hCollar _ q hq1)
  have hPair : q = p := hThin_inj _ (hq_thin.trans (hqEq.trans hCore))
  have hfst : ‖(q.1 : Euc 2)‖ = ‖(p.1 : Euc 2)‖ := congrArg (fun x : StandardHandle => ‖(x.1 : Euc 2)‖) hPair
  rw [hp1, norm_swarmPuncDiskDiffeo2D] at hfst
  linarith

private lemma caseASep_thin_framing_eq_cast
    (M_thin : ∀ l : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)))
    {a b : Qv.Q.S.κ} (hab : a = b) (q : StandardHandle) :
    (M_thin a).disc.framing q = (M_thin b).disc.framing q := by
  subst hab; rfl

set_option maxHeartbeats 600000 in
private theorem caseASep_build_sep_of_thin
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (M_thin : ∀ l : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)))
    (hThin_col : ∀ l (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (M_thin l).disc.framing p = (sep.M_B1 l).disc.framing p)
    (hThin_sub : ∀ l, Set.range (M_thin l).disc.framing ⊆ Set.range (sep.M_B1 l).disc.framing)
    (hThin_core : ∀ l (u : ClosedD2), (M_thin l).disc.core u = (sep.M_B1 l).disc.core u)
    (hThin_inj : ∀ l, Function.Injective (M_thin l).disc.framing)
    (hThin_pw : Pairwise (fun l₁ l₂ : Qv.Q.S.κ =>
      Disjoint (Set.range (M_thin l₁).disc.framing) (Set.range (M_thin l₂).disc.framing)))
    (hThin_disj : ∀ l, Disjoint ((M_thin l).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2})
      (caseASepInnerPushoffObs sep l)) :
    ∃ sep' : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1,
      (sep'.hG_eq = sep.hG_eq ∧ sep'.M_A1 = sep.M_A1 ∧ sep'.M_B1 = sep.M_B1 ∧
        sep'.Z_fill_sep = sep.Z_fill_sep) ∧
      (∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep'.hG_eq) (u v : ClosedD2),
        x.2.1.isRight = true → y.2.1.isRight = true →
        (extra05E_sub25_initCap sep' x).disc.core u =
          (extra05E_sub25_initCap sep' y).disc.core v → (x, u) = (y, v)) := by
  let C_parB' := caseASepThinParB sep M_thin
  have hOldHalf (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (h : S1.isParTorus k (j.cast (sep.hG_eq k))) (u : ClosedD2) (hu : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖) :
      (C_parB' k j h).disc.core u = (sep.C_parB k j h).disc.core u :=
    (caseASepThinParB_col sep M_thin hThin_col k j h (u, ⟨0, mem_closedBall_self zero_le_one⟩) hu).trans
      (sep.hCpar_collar k j h (u, ⟨0, mem_closedBall_self zero_le_one⟩) hu).2.symm
  have hInMem (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (h : S1.isParTorus k (j.cast (sep.hG_eq k))) (u : ClosedD2) (hu : ‖(u : Euc 2)‖ < 1 / 2) :
      (C_parB' k j h).disc.core u ∈
        (M_thin (S1.parTorusLabel k (j.cast (sep.hG_eq k)) h)).disc.framing ''
          {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2} := by
    obtain ⟨p, hp1, _, hCore⟩ := caseASepThinParB_core_exists sep M_thin k j h u
    refine ⟨p, ?_, hCore.symm⟩
    change ‖(p.1 : Euc 2)‖ ≤ 1 / 2
    rw [hp1, norm_swarmPuncDiskDiffeo2D]; exact hu.le
  have hSmall (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (h : S1.isParTorus k (j.cast (sep.hG_eq k))) :
      HasControlDiameter r η_sep (Set.range (C_parB' k j h).disc.framing) := by
    refine (sep.validMB1.hSmall (S1.parTorusLabel k (j.cast (sep.hG_eq k)) h)).mono ?_
    rintro _ ⟨p, rfl⟩
    dsimp only [C_parB', caseASepThinParB]
    rw [SwarmV5.swarmGuideCapCastBoundary_framing]
    exact hThin_sub _ (caseASep_swarmParSubCap_range_subset (M_thin _) _ _ _ _ ⟨p, rfl⟩)
  have hDisjM1 (m k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (h : S1.isParTorus k (j.cast (sep.hG_eq k))) :
      Disjoint (Set.range (C_parB' k j h).disc.core)
        (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hm
    by_cases hu : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
    · rw [hOldHalf k j h u hu] at hm
      exact Set.disjoint_left.mp (sep.hCpar_disj_M1 m k j h).2 ⟨u, rfl⟩ hm
    · have hult : ‖(u : Euc 2)‖ < 1 / 2 := not_le.mp hu
      have hIn := hInMem k j h u hult
      let l := S1.parTorusLabel k (j.cast (sep.hG_eq k)) h
      rcases hm with hA | hD
      · exact Set.disjoint_left.mp (hThin_disj l) hIn
          (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, hA⟩))))
      · rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)] at hD
        rcases hD with hNS | ⟨v, _, hvEq⟩
        · by_cases hml : m = l
          · subst m
            rcases hNS with hNeck | hSlab
            · exact Set.disjoint_left.mp (hThin_disj l) hIn (Or.inl (Or.inr hNeck))
            · exact caseASepThinParB_inner_disj_ownSlab sep M_thin hThin_col hThin_inj k j h u hult hSlab
          · exact Set.disjoint_left.mp (hThin_disj l) hIn (Or.inr (mem_iUnion.mpr ⟨⟨m, hml⟩, hNS⟩))
        · obtain ⟨p, _, hp2, hCore⟩ := caseASepThinParB_core_exists sep M_thin k j h u
          by_cases hml : m = l
          · subst m
            have hvEq' : (M_thin l).disc.framing (v, ⟨0, mem_closedBall_self zero_le_one⟩) =
                (M_thin l).disc.framing p := by
              change (M_thin l).disc.core v = (M_thin l).disc.framing p
              exact (hThin_core l v).trans (hvEq.trans hCore)
            have hPair : (v, ⟨0, mem_closedBall_self zero_le_one⟩) = p := hThin_inj l hvEq'
            have hsnd := congrArg (fun x : StandardHandle => ‖(x.2 : Euc 2)‖) hPair
            have hαpos : 0 < S1.parTorusAlpha k (j.cast (sep.hG_eq k)) h :=
              (hClear.1 ⟨k, j.cast (sep.hG_eq k), h⟩).1
            simp only [hp2, norm_zero, SwarmV5.swarmCapOffset_norm, abs_neg, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hαpos] at hsnd
            linarith
          · have hvEq' : (M_thin m).disc.framing (v, ⟨0, mem_closedBall_self zero_le_one⟩) =
                (M_thin l).disc.framing p := by
              change (M_thin m).disc.core v = (M_thin l).disc.framing p
              exact (hThin_core m v).trans (hvEq.trans hCore)
            exact Set.disjoint_left.mp (hThin_pw hml) ⟨_, hvEq'⟩ ⟨p, rfl⟩
  have hOwnStage1 (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (h : S1.isParTorus k (j.cast (sep.hG_eq k))) :
      Disjoint ((C_parB' k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        (S1.T k).stage.toThickened.thickening := by
    rw [Set.disjoint_left]; rintro _ ⟨u, hu_open, rfl⟩ hT
    by_cases hu : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
    · rw [hOldHalf k j h u hu] at hT
      exact Set.disjoint_left.mp (sep.hCpar_open_disj_ownStage1 k j h).2 ⟨u, hu_open, rfl⟩ hT
    · exact Set.disjoint_left.mp (hThin_disj _) (hInMem k j h u (not_le.mp hu))
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨k, hT⟩)))))))))
  have hExt (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (h : S1.isParTorus k (j.cast (sep.hG_eq k))) :
      Disjoint (Set.range (C_parB' k j h).disc.core) (SwarmV5Close.v5cStage1ExtObstacle S1 k) := by
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hE
    by_cases hu : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
    · rw [hOldHalf k j h u hu] at hE
      exact Set.disjoint_left.mp (sep.hCpar_clear_ext k j h).2 ⟨u, rfl⟩ hE
    · have hIn := hInMem k j h u (not_le.mp hu)
      let l := S1.parTorusLabel k (j.cast (sep.hG_eq k)) h
      rcases hE with (hFor | hLoc) | (hOwnCol | hForCol)
      · rcases mem_iUnion.mp hFor with ⟨m, hm⟩
        exact Set.disjoint_left.mp (hThin_disj l) hIn
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨m.1, hm⟩)))))))))
      · exact Set.disjoint_left.mp (hThin_disj l) hIn
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr hLoc))))))))))
      · exact Set.disjoint_left.mp (hThin_disj l) hIn
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, Set.image_subset_range _ _ hOwnCol⟩))))))))
      · rcases mem_iUnion.mp hForCol with ⟨m, hm⟩
        exact Set.disjoint_left.mp (hThin_disj l) hIn
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m.1, hm⟩))))))))
  have hObs (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (h : S1.isParTorus k (j.cast (sep.hG_eq k))) :
      Disjoint ((C_parB' k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) (v0Stage4Obs Qv) := by
    rw [Set.disjoint_left]; rintro _ ⟨u, hu_open, rfl⟩ hO
    by_cases hu : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
    · rw [hOldHalf k j h u hu] at hO
      exact Set.disjoint_left.mp (sep.hCpar_open_clear_v0Stage4Obs k j h).2 ⟨u, hu_open, rfl⟩ hO
    · have hult : ‖(u : Euc 2)‖ < 1 / 2 := not_le.mp hu
      have hIn := hInMem k j h u hult
      let l := S1.parTorusLabel k (j.cast (sep.hG_eq k)) h
      rcases hO with ((hW | hCol) | hBdy) | hNS
      · exact Set.disjoint_left.mp (hThin_disj l) hIn
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hW))))))
      · rcases mem_iUnion.mp hCol with ⟨m, hm⟩
        exact Set.disjoint_left.mp (hThin_disj l) hIn
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, Set.image_subset_range _ _ hm⟩))))))))
      · exact Set.disjoint_left.mp (hThin_disj l) hIn
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hBdy)))))
      · rcases mem_iUnion.mp hNS with ⟨m, hm⟩
        by_cases hml : m = l
        · subst m
          rcases hm with hNeck | hSlab
          · exact Set.disjoint_left.mp (hThin_disj l) hIn (Or.inl (Or.inr hNeck))
          · exact caseASepThinParB_inner_disj_ownSlab sep M_thin hThin_col hThin_inj k j h u hult hSlab
        · exact Set.disjoint_left.mp (hThin_disj l) hIn (Or.inr (mem_iUnion.mpr ⟨⟨m, hml⟩, hm⟩))
  have hCresc (m k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (h : S1.isParTorus k (j.cast (sep.hG_eq k))) :
      Disjoint ((C_parB' k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent) := by
    rw [Set.disjoint_left]; rintro _ ⟨u, hu_open, rfl⟩ hC
    by_cases hu : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
    · rw [hOldHalf k j h u hu] at hC
      exact Set.disjoint_left.mp (sep.hCpar_open_clear_crescent m k j h).2 ⟨u, hu_open, rfl⟩ hC
    · exact Set.disjoint_left.mp (hThin_disj _) (hInMem k j h u (not_le.mp hu))
        (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, hC⟩)))))
  let sep' := caseASep_replace_sep_CparB sep C_parB' (caseASepThinParB_col sep M_thin hThin_col)
    hSmall hDisjM1 hOwnStage1 hExt hObs hCresc
  refine ⟨sep', ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  intro x y u v hx hy hEq
  rcases x with ⟨kx, ⟨jx | jx, hpx⟩⟩; · simp at hx
  rcases y with ⟨ky, ⟨jy | jy, hpy⟩⟩; · simp at hy
  let jx' := jx.cast (sep.hG_eq kx)
  let jy' := jy.cast (sep.hG_eq ky)
  let lx := S1.parTorusLabel kx jx' hpx
  let ly := S1.parTorusLabel ky jy' hpy
  obtain ⟨px, hpx1, hpx2, hCoreX⟩ := caseASepThinParB_core_exists sep M_thin kx jx hpx u
  obtain ⟨py, hpy1, hpy2, hCoreY⟩ := caseASepThinParB_core_exists sep M_thin ky jy hpy v
  have hEq' : (M_thin lx).disc.framing px = (M_thin ly).disc.framing py :=
    hCoreX.symm.trans (hEq.trans hCoreY)
  have hl_eq : lx = ly := by
    by_contra hne
    exact Set.disjoint_left.mp (hThin_pw hne) ⟨px, rfl⟩ ⟨py, hEq'.symm⟩
  have hPair : px = py := hThin_inj lx (hEq'.trans (caseASep_thin_framing_eq_cast M_thin hl_eq.symm py))
  have hu_eq : u = v := Subtype.ext (swarmPuncDiskDiffeo2D.toEquiv.injective
    (hpx1.symm.trans ((congrArg (fun p : StandardHandle => (p.1 : Euc 2)) hPair).trans hpy1)))
  have hα_eq : S1.parTorusAlpha kx jx' hpx = S1.parTorusAlpha ky jy' hpy := by
    have hOff := SwarmV5.swarmCapOffset_injective
      (hpx2.symm.trans ((congrArg (fun p : StandardHandle => (p.2 : Euc 2)) hPair).trans hpy2))
    linarith
  have hsig_eq : (⟨kx, jx'⟩ : Σ k, Fin (S1.C k).g) = ⟨ky, jy'⟩ := by
    by_contra hne_sig
    exact extra05E_stage1_parTorus_alpha_ne S1 hne_sig hpx hpy hl_eq hα_eq
  have hk_eq : kx = ky := congrArg Sigma.fst hsig_eq
  subst hk_eq
  have hj' : jx' = jy' := eq_of_heq (Sigma.mk.inj hsig_eq).2
  have hj_eq : jx = jy := Fin.ext (by simpa [jx', jy'] using congrArg Fin.val hj')
  subst hj_eq
  exact Prod.ext rfl hu_eq

/-- Base-preserving variant of `caseASep_exists_embedded_B_sep_of_clean_MB1`, additionally
recording exact preservation of `M_A1`, `M_B1`, and `Z_fill_sep`. -/
theorem caseASep_exists_embedded_B_sep_preserve_base_of_clean_MB1
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hMB1_inj : ∀ k l (u v : ClosedD2),
      (sep.M_B1 k).disc.core u = (sep.M_B1 l).disc.core v → (k, u) = (l, v))
    (hMB1_disj_MA1 : ∀ k m,
      Disjoint (Set.range (sep.M_B1 k).disc.core) (Set.range (sep.M_A1 m).disc.core))
    (hMB1_inner_outerB : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖}))
    (hMA1_inner_outerB : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_A1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖})) :
    ∃ sep' : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1,
      (sep'.hG_eq = sep.hG_eq ∧ sep'.M_A1 = sep.M_A1 ∧ sep'.M_B1 = sep.M_B1 ∧
        sep'.Z_fill_sep = sep.Z_fill_sep) ∧
      (∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep'.hG_eq) (u v : ClosedD2),
        x.2.1.isRight = true → y.2.1.isRight = true →
        (extra05E_sub25_initCap sep' x).disc.core u =
          (extra05E_sub25_initCap sep' y).disc.core v → (x, u) = (y, v)) := by
  obtain ⟨hInjHalf, hPwHalf⟩ := caseASep_MB1_half_inj_and_pw sep hFull hMB1_inj hMB1_inner_outerB
  obtain ⟨M_thin, hCol, hSub, hCore, hInj, hPw, hDisj⟩ :=
    caseASep_exists_thinHalfCollar_family_inj_pw_avoid sep.M_B1 (extra05E_sep_MB1_lf sep)
      hInjHalf hPwHalf (caseASepInnerPushoffObs sep)
      (caseASep_innerPushoffObs_isClosed sep hFull)
      (caseASep_innerPushoffObs_disj_SInner sep hFull hClear hMB1_disj_MA1 hMA1_inner_outerB)
  exact caseASep_build_sep_of_thin sep hClear M_thin hCol hSub hCore hInj hPw hDisj

/-- **Constructive Replacement of `sep.C_parB` from Clean `sep.M_B1`**:
Requires **ZERO** injectivity or separation hypotheses on original `sep.C_parB`! Thinning `sep.M_B1`
via `CaseASep_02.caseASep_exists_thinHalfCollar_family_inj_pw_avoid` and replacing `sep.C_parB` by
its parallel subcaps produces a literal `sep' : Extra05Round1SeparatedCapsV2Gen` whose initial B-side
caps `extra05E_sub25_initCap sep'` have globally collectively injective cores. -/
theorem caseASep_exists_embedded_B_sep_of_clean_MB1
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hMB1_inj : ∀ k l (u v : ClosedD2),
      (sep.M_B1 k).disc.core u = (sep.M_B1 l).disc.core v → (k, u) = (l, v))
    (hMB1_disj_MA1 : ∀ k m,
      Disjoint (Set.range (sep.M_B1 k).disc.core) (Set.range (sep.M_A1 m).disc.core))
    (hMB1_inner_outerB : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖}))
    (hMA1_inner_outerB : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_A1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖})) :
    ∃ sep' : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1,
      sep'.hG_eq = sep.hG_eq ∧
      (∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep'.hG_eq) (u v : ClosedD2),
        x.2.1.isRight = true → y.2.1.isRight = true →
        (extra05E_sub25_initCap sep' x).disc.core u =
          (extra05E_sub25_initCap sep' y).disc.core v → (x, u) = (y, v)) := by
  obtain ⟨sep', hBase, hB⟩ := caseASep_exists_embedded_B_sep_preserve_base_of_clean_MB1 sep hFull hClear
    hMB1_inj hMB1_disj_MA1 hMB1_inner_outerB hMA1_inner_outerB
  exact ⟨sep', hBase.1, hB⟩

end ThinReplacementBuilder

section CanonicalCleanEndpoints

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- **B-Core-Injective Generic Family & Case-A-Only Selection from Clean `sep.M_B1`**:
Replaces `sep.C_parB` via `thinHalfCollar_v5` (ignoring original `sep.C_parB` completely!) and invokes
`CdxUltra25_27` to eliminate ALL Case-B targets. -/
theorem caseASep_exists_B_core_inj_generic_of_clean_MB1
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hMB1_inj : ∀ k l (u v : ClosedD2),
      (sep.M_B1 k).disc.core u = (sep.M_B1 l).disc.core v → (k, u) = (l, v))
    (hMB1_disj_MA1 : ∀ k m,
      Disjoint (Set.range (sep.M_B1 k).disc.core) (Set.range (sep.M_A1 m).disc.core))
    (hMB1_inner_outerB : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖}))
    (hMA1_inner_outerB : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_A1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖})) :
    ∃ sep' : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
      ∃ G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep'.hG_eq))
          (extra05E_sub25_initCap sep') P.orient
          (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep'),
        (∀ x y (u v : ClosedD2), x.2.1.isRight = true → y.2.1.isRight = true →
          (G.C x).disc.core u = (G.C y).disc.core v → (x, u) = (y, v)) ∧
        ∃ Sel : Extra05EPunctureSelection G,
          ∀ x (u : Sel.P x), (Sel.partner x u).1.2.1.isRight = false := by
  obtain ⟨sep', _, hB_core⟩ := caseASep_exists_embedded_B_sep_of_clean_MB1 sep hFull hClear
    hMB1_inj hMB1_disj_MA1 hMB1_inner_outerB hMA1_inner_outerB
  obtain ⟨G, Sel, hSel⟩ := cdxUltra25_exists_generic_caseA_of_initial_B_cores hFull hB_core
  exact ⟨sep', G, (cdxUltra25_sub25_caseA_targets_iff G).mp ⟨Sel, hSel⟩, Sel, hSel⟩

/-- Specialization when `sep.M_A1 = outCaps.toF3S2.clean.capA` and `sep.M_B1 = outCaps.toF3S2.clean.capB`:
inner-to-outer meridian clearance is discharged automatically from `hFull.cap_outer_meridian_disj`. -/
theorem caseASep_exists_B_core_inj_generic_of_orig_M1_clean
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hMA1_eq : sep.M_A1 = outCaps.toF3S2.clean.capA)
    (hMB1_eq : sep.M_B1 = outCaps.toF3S2.clean.capB)
    (hMB1_inj : ∀ k l (u v : ClosedD2),
      (sep.M_B1 k).disc.core u = (sep.M_B1 l).disc.core v → (k, u) = (l, v))
    (hMB1_disj_MA1 : ∀ k m,
      Disjoint (Set.range (sep.M_B1 k).disc.core) (Set.range (sep.M_A1 m).disc.core)) :
    ∃ sep' : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
      ∃ G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep'.hG_eq))
          (extra05E_sub25_initCap sep') P.orient
          (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep'),
        (∀ x y (u v : ClosedD2), x.2.1.isRight = true → y.2.1.isRight = true →
          (G.C x).disc.core u = (G.C y).disc.core v → (x, u) = (y, v)) ∧
        ∃ Sel : Extra05EPunctureSelection G,
          ∀ x (u : Sel.P x), (Sel.partner x u).1.2.1.isRight = false := by
  have hMB1_io : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖}) := by
    intro k l u hu
    rw [hMB1_eq, outCaps.toF3S2.capB_eq_orig k]
    change (Qv.capSmooth k (extra05_capBIdx Qv k)).disc.framing
      (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∉ _
    simpa [extra05_capBIdx] using
      hFull.cap_outer_meridian_disj k l true true (u, ⟨0, mem_closedBall_self zero_le_one⟩) (Or.inr hu)
  have hMA1_io : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_A1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖}) := by
    intro k l u hu
    rw [hMA1_eq, outCaps.capA_core_eq_inner25 k u (by linarith)]
    change (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.framing
      (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∉ _
    simpa [extra05_capAIdx] using
      hFull.cap_outer_meridian_disj k l false true (u, ⟨0, mem_closedBall_self zero_le_one⟩) (Or.inr hu)
  exact caseASep_exists_B_core_inj_generic_of_clean_MB1 sep hFull hClear
    hMB1_inj hMB1_disj_MA1 hMB1_io hMA1_io

end CanonicalCleanEndpoints

#print axioms caseASep_exists_embedded_B_sep_preserve_base_of_clean_MB1
#print axioms caseASep_exists_embedded_B_sep_of_clean_MB1
#print axioms caseASep_exists_B_core_inj_generic_of_clean_MB1
#print axioms caseASep_exists_B_core_inj_generic_of_orig_M1_clean

end Poincare4DModern.Core
