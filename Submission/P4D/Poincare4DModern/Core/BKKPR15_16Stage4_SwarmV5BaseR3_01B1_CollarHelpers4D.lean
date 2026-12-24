import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_ThinFToSeal_CollarSetup4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm V5 Base R3 — Module 01B1: Parameterized Collar/Corner Setup Helpers

Public helper lemmas mirroring the private margins, relative collar excision, and fine core
`G'–G'` filling builders from `SwarmWhitney12_ThinFToSeal_CollarSetup4D`, enabling
`SwarmV5BaseR3_01B2_CollarSetup4D` to construct a `SwarmW12CollarCornerSetup A` atop an
arbitrary `C : SwarmW04H2CleanCrossFamily A` (in particular the double-fine family from
`SwarmV5BaseR3_01A_FineCleanCross4D`) without editing any frozen upstream file.

All results use only standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section BaseR3CollarHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

lemma swarmV5BaseR3_not_int_mem_bdry {p : Euc 2}
    (hp : p ∈ parabLens2D) (hni : p ∉ parabLensInt2D) : p ∈ parabLensBdry2D := by
  refine ⟨hp.1, ?_⟩
  by_contra hnot; push Not at hnot
  have h1 : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne hp.2.1 (Ne.symm hnot.1)
  have h2 : p 1 < 1 - p 0 ^ 2 := lt_of_le_of_ne hp.2.2 hnot.2
  have h0 : |p 0| < 1 := by
    have : p 0 ^ 2 < 1 := by linarith
    rw [← sq_abs] at this; nlinarith [abs_nonneg (p 0)]
  exact hni ⟨h0, h1, h2⟩

lemma swarmV5BaseR3_meridianNormalA_pos :
    0 < swarmMeridianNormalA 0 ∧ swarmMeridianNormalA 0 < 2 ∧
    0 < swarmMeridianNormalA 1 ∧ swarmMeridianNormalA 1 < 2 := by
  have h0 : swarmMeridianNormalA 0 = (1 + 1 / 64 : ℝ) * Real.cos (1 / 16) := by
    simp [swarmMeridianNormalA, rotAngle2D, torusBaseE0]
  have h1 : swarmMeridianNormalA 1 = (1 + 1 / 64 : ℝ) * Real.sin (1 / 16) := by
    simp [swarmMeridianNormalA, rotAngle2D, torusBaseE0]
  have hcos_pos : 0 < Real.cos (1 / 16) := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 16 : ℝ))]
  have hcos_le : Real.cos (1 / 16) ≤ 1 := Real.cos_le_one _
  have hsin_pos : 0 < Real.sin (1 / 16) := by
    have hgt := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 16)
    linarith
  have hsin_le : Real.sin (1 / 16) ≤ 1 := Real.sin_le_one _
  rw [h0, h1]
  exact ⟨by positivity, by nlinarith, by positivity, by nlinarith⟩

lemma swarmV5BaseR3_meridianNormalB_pos :
    0 < swarmMeridianNormalB 0 ∧ swarmMeridianNormalB 0 < 2 ∧
    0 < swarmMeridianNormalB 1 ∧ swarmMeridianNormalB 1 < 2 := by
  have h0 : swarmMeridianNormalB 0 = (1 - 1 / 64 : ℝ) * Real.cos (1 / 16) := by
    simp [swarmMeridianNormalB, rotAngle2D, torusBaseE0]
  have h1 : swarmMeridianNormalB 1 = (1 - 1 / 64 : ℝ) * Real.sin (1 / 16) := by
    simp [swarmMeridianNormalB, rotAngle2D, torusBaseE0]
  have hcos_pos : 0 < Real.cos (1 / 16) := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 16 : ℝ))]
  have hcos_le : Real.cos (1 / 16) ≤ 1 := Real.cos_le_one _
  have hsin_pos : 0 < Real.sin (1 / 16) := by
    have hgt := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 16)
    linarith
  have hsin_le : Real.sin (1 / 16) ≤ 1 := Real.sin_le_one _
  rw [h0, h1]
  exact ⟨by positivity, by nlinarith, by positivity, by nlinarith⟩

lemma swarmV5BaseR3_exists_margins
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (C : SwarmW04H2CleanCrossFamily A) :
    ∃ (ρ_inj δ_own δ_for : C.F.D.κ → ℝ),
      (∀ k, 0 < ρ_inj k) ∧
      (∀ k, ρ_inj k ≤ C.r_top k) ∧
      (∀ k, Set.InjOn (topTwistDiffeo (C.F.W k).m) (Metric.thickening (ρ_inj k) parabLensBdry4D)) ∧
      (∀ k, 0 < δ_own k) ∧ (∀ k, δ_own k ≤ C.F.ρ_cl k) ∧
      (∀ k, 0 < δ_for k) ∧ (∀ k, δ_for k ≤ C.F.ρ_cl k) ∧
      (∀ k, ∀ p ∈ parabLens2D, ∀ w ∈ Metric.thickening (δ_own k) parabLensBdry4D,
        C.Ψ k (swarmW04LensLift p) = C.F.Φ_col k w →
        p ∈ Metric.thickening (ρ_inj k) parabLensBdry2D ∧
          topTwistDiffeo (C.F.W k).m (swarmW04LensLift p) = w) ∧
      (∀ k l, l ≠ k →
        Disjoint (C.F.Φ_col k '' Metric.thickening (δ_for k) parabLensBdry4D)
          ((fun p => C.Ψ l (swarmW04LensLift p)) '' parabLens2D)) := by
  classical
  let F := C.F
  have hbdry_obs : ∀ k, ∀ z ∈ parabLensBdry4D, F.Φ_col k z ∈ stage3WhitneyObstacle P A.F := by
    intro k z hz
    rw [F.clean_sheets k z (Metric.self_subset_thickening (F.ρ_cl_pos k) parabLensBdry4D hz)]
    rcases hz.2.2.2 with hF | hG
    · left; refine ⟨WithLp.toLp 2 ![z 1, 0], ?_⟩
      ext i; fin_cases i <;> simp [parabSheetF, hz.1, hz.2.1, hF]
    · right; refine ⟨WithLp.toLp 2 ![0, z 1], ?_⟩
      ext i; fin_cases i <;> simp [parabSheetG, hz.1, hz.2.1, hG]
  have hcore_cpt : ∀ k, IsCompact ((fun p => C.Ψ k (swarmW04LensLift p)) '' parabLens2D) := fun k =>
    isCompact_parabLens2D.image_of_continuousOn
      ((C.contMDiffOn_Ψ k).continuousOn.comp swarmW04_contDiff_lensLift.continuous.continuousOn
        fun p hp => Metric.self_subset_thickening (C.hrW_pos k) parabLens4D
          ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩)
  have hper : ∀ k : F.D.κ, ∃ ρi δo δf : ℝ,
      0 < ρi ∧ ρi ≤ C.r_top k ∧
      Set.InjOn (topTwistDiffeo (F.W k).m) (Metric.thickening ρi parabLensBdry4D) ∧
      0 < δo ∧ δo ≤ F.ρ_cl k ∧
      0 < δf ∧ δf ≤ F.ρ_cl k ∧
      (∀ p ∈ parabLens2D, ∀ w ∈ Metric.thickening δo parabLensBdry4D,
        C.Ψ k (swarmW04LensLift p) = F.Φ_col k w →
        p ∈ Metric.thickening ρi parabLensBdry2D ∧
          topTwistDiffeo (F.W k).m (swarmW04LensLift p) = w) ∧
      (∀ l : F.D.κ, l ≠ k →
        Disjoint (F.Φ_col k '' Metric.thickening δf parabLensBdry4D)
          ((fun p => C.Ψ l (swarmW04LensLift p)) '' parabLens2D)) := by
    intro k
    have h0 : 0 < min (F.ρ_cl k) (1 / 8) := lt_min (F.ρ_cl_pos k) (by norm_num)
    have h1 : min (F.ρ_cl k) (1 / 8) < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨ρ', hρ'0, _, hm, _, hj⟩ := topTwistDiffeo_inv_on_thickening (F.W k).m h0 h1
    let ρi : ℝ := min (C.r_top k) ρ'
    have hρi0 : 0 < ρi := lt_min (C.hrtop_pos k) hρ'0
    have hρi_top : ρi ≤ C.r_top k := min_le_left _ _
    have hρi_ρ' : ρi ≤ ρ' := min_le_right _ _
    have htw_cl : ∀ z ∈ Metric.thickening ρi parabLensBdry4D,
        topTwistDiffeo (F.W k).m z ∈ Metric.thickening (F.ρ_cl k) parabLensBdry4D := fun z hz =>
      Metric.thickening_mono (min_le_left _ _) parabLensBdry4D
        (hm ⟨z, Metric.thickening_mono hρi_ρ' parabLensBdry4D hz, rfl⟩)
    let K_deep : Set (Euc 2) := parabLens2D \ Metric.thickening ρi parabLensBdry2D
    have hOwn_cpt : IsCompact ((fun p => C.Ψ k (swarmW04LensLift p)) '' K_deep) :=
      (isCompact_parabLens2D.diff Metric.isOpen_thickening).image_of_continuousOn
        ((C.contMDiffOn_Ψ k).continuousOn.comp swarmW04_contDiff_lensLift.continuous.continuousOn
          fun p hp => Metric.self_subset_thickening (C.hrW_pos k) parabLens4D
            ⟨rfl, rfl, hp.1.1, hp.1.2.1, hp.1.2.2⟩)
    let Vo : Set Euc4 := Metric.thickening (F.ρ_cl k) parabLensBdry4D ∩
      F.Φ_col k ⁻¹' ((fun p => C.Ψ k (swarmW04LensLift p)) '' K_deep)ᶜ
    have hVo_open : IsOpen Vo :=
      ((F.Φ_smooth k).continuousOn.mono
        (Metric.thickening_mono (F.ρ_cl_le k) parabLensBdry4D)).isOpen_inter_preimage
        Metric.isOpen_thickening hOwn_cpt.isClosed.isOpen_compl
    have hbd_Vo : parabLensBdry4D ⊆ Vo := by
      intro z hz
      refine ⟨Metric.self_subset_thickening (F.ρ_cl_pos k) parabLensBdry4D hz, ?_⟩
      rintro ⟨p, ⟨hpL, hpNot⟩, hpEq⟩
      have hpInt : p ∈ parabLensInt2D := by
        by_contra hni
        exact hpNot (Metric.self_subset_thickening hρi0 parabLensBdry2D
          (swarmV5BaseR3_not_int_mem_bdry hpL hni))
      dsimp only at hpEq
      exact C.clean_int k p hpInt (by rw [hpEq]; exact hbdry_obs k z hz)
    obtain ⟨δo_raw, hδo_raw0, hδo_sub⟩ :=
      isCompact_parabLensBdry4D.exists_thickening_subset_open hVo_open hbd_Vo
    let δo : ℝ := min δo_raw (F.ρ_cl k)
    have hδo0 : 0 < δo := lt_min hδo_raw0 (F.ρ_cl_pos k)
    have hδo_le : δo ≤ F.ρ_cl k := min_le_right _ _
    have hpb : ∀ p ∈ parabLens2D, ∀ w ∈ Metric.thickening δo parabLensBdry4D,
        C.Ψ k (swarmW04LensLift p) = F.Φ_col k w →
        p ∈ Metric.thickening ρi parabLensBdry2D ∧
          topTwistDiffeo (F.W k).m (swarmW04LensLift p) = w := by
      intro p hpL w hw hEq
      have hp_th : p ∈ Metric.thickening ρi parabLensBdry2D := by
        by_contra hnot
        exact (hδo_sub (Metric.thickening_mono (min_le_left _ _) parabLensBdry4D hw)).2
          ⟨p, ⟨hpL, hnot⟩, hEq⟩
      have hp4_th : swarmW04LensLift p ∈ Metric.thickening ρi parabLensBdry4D :=
        (swarmW04H2_lensLift_mem_thickening_bdry_iff p).mpr hp_th
      have hΨ_eq : C.Ψ k (swarmW04LensLift p) =
          F.Φ_col k (topTwistDiffeo (F.W k).m (swarmW04LensLift p)) := by
        rw [C.eq_orig_near_bdry k (swarmW04LensLift p)
              (Metric.thickening_mono hρi_top parabLensBdry4D hp4_th),
            (F.W k).eq_topTwist_near_bdry (swarmW04LensLift p)
              (Metric.thickening_mono (hρi_top.trans (C.hrtop_le_orig k)) parabLensBdry4D hp4_th)]
      rw [hΨ_eq] at hEq
      refine ⟨hp_th, F.Φ_inj k
        (Metric.thickening_mono (F.ρ_cl_le k) parabLensBdry4D (htw_cl _ hp4_th))
        (Metric.thickening_mono (hδo_le.trans (F.ρ_cl_le k)) parabLensBdry4D hw) hEq⟩
    let Bcl : Set Euc4 := Metric.cthickening (F.ρ_cl k / 2) parabLensBdry4D
    have hBcl_sub : Bcl ⊆ Metric.thickening (F.ρ_cl k) parabLensBdry4D :=
      Metric.cthickening_subset_thickening' (F.ρ_cl_pos k) (half_lt_self (F.ρ_cl_pos k))
        parabLensBdry4D
    have hCk_cpt : IsCompact (F.Φ_col k '' Bcl) :=
      isCompact_parabLensBdry4D.cthickening.image_of_continuousOn
        ((F.Φ_smooth k).continuousOn.mono
          (hBcl_sub.trans (Metric.thickening_mono (F.ρ_cl_le k) parabLensBdry4D)))
    have hNear_fin : {l : F.D.κ | (C.Ψ l '' Metric.thickening (C.r_W l) parabLens4D ∩
        (F.Φ_col k '' Bcl)).Nonempty}.Finite :=
      C.lf.finite_nonempty_inter_compact hCk_cpt
    let ForU : Set M := ⋃ l ∈ hNear_fin.toFinset.erase k,
      (fun p => C.Ψ l (swarmW04LensLift p)) '' parabLens2D
    have hFor_cpt : IsCompact ForU :=
      (Finset.finite_toSet _).isCompact_biUnion fun l _ => hcore_cpt l
    let Vf : Set Euc4 := Metric.thickening (F.ρ_cl k) parabLensBdry4D ∩ F.Φ_col k ⁻¹' ForUᶜ
    have hVf_open : IsOpen Vf :=
      ((F.Φ_smooth k).continuousOn.mono
        (Metric.thickening_mono (F.ρ_cl_le k) parabLensBdry4D)).isOpen_inter_preimage
        Metric.isOpen_thickening hFor_cpt.isClosed.isOpen_compl
    have hbd_Vf : parabLensBdry4D ⊆ Vf := by
      intro z hz
      refine ⟨Metric.self_subset_thickening (F.ρ_cl_pos k) parabLensBdry4D hz, ?_⟩
      intro hmem
      obtain ⟨l, hl_in, p, hpL, hpEq⟩ := mem_iUnion₂.mp hmem
      have hlk : l ≠ k := Finset.ne_of_mem_erase hl_in
      dsimp only at hpEq
      by_cases hpInt : p ∈ parabLensInt2D
      · exact C.clean_int l p hpInt (by rw [hpEq]; exact hbdry_obs k z hz)
      · have hpB : p ∈ parabLensBdry2D := swarmV5BaseR3_not_int_mem_bdry hpL hpInt
        have hlift_b : swarmW04LensLift p ∈ parabLensBdry4D := ⟨rfl, rfl, hpB.1, hpB.2⟩
        have h0l : 0 < min (F.ρ_cl l) (1 / 8) := lt_min (F.ρ_cl_pos l) (by norm_num)
        have h1l : min (F.ρ_cl l) (1 / 8) < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
        obtain ⟨ρl', hρl'0, _, hml, _, _⟩ := topTwistDiffeo_inv_on_thickening (F.W l).m h0l h1l
        have hmem_Nl : C.Ψ l (swarmW04LensLift p) ∈ F.N l := by
          rw [C.eq_orig_near_bdry l (swarmW04LensLift p)
                (Metric.self_subset_thickening (C.hrtop_pos l) parabLensBdry4D hlift_b),
              (F.W l).eq_topTwist_near_bdry (swarmW04LensLift p)
                (Metric.self_subset_thickening (F.W l).hrtop_pos parabLensBdry4D hlift_b)]
          exact interior_subset (F.Φ_sub l ⟨topTwistDiffeo (F.W l).m (swarmW04LensLift p),
            Metric.thickening_mono ((min_le_left _ _).trans (F.ρ_cl_le l)) parabLensBdry4D
              (hml ⟨swarmW04LensLift p,
                Metric.self_subset_thickening hρl'0 parabLensBdry4D hlift_b, rfl⟩), rfl⟩)
        have hmem_Nk : F.Φ_col k z ∈ F.N k :=
          interior_subset (F.Φ_sub k ⟨z,
            Metric.self_subset_thickening (F.ρ_c_pos k) parabLensBdry4D hz, rfl⟩)
        exact Set.disjoint_left.mp (F.N_pw hlk) hmem_Nl (by rw [hpEq]; exact hmem_Nk)
    obtain ⟨δf_raw, hδf_raw0, hδf_sub⟩ :=
      isCompact_parabLensBdry4D.exists_thickening_subset_open hVf_open hbd_Vf
    let δf : ℝ := min δf_raw (F.ρ_cl k / 2)
    have hδf0 : 0 < δf := lt_min hδf_raw0 (half_pos (F.ρ_cl_pos k))
    have hδf_le : δf ≤ F.ρ_cl k := (min_le_right _ _).trans (by linarith [F.ρ_cl_pos k])
    have hfor_disj : ∀ l : F.D.κ, l ≠ k →
        Disjoint (F.Φ_col k '' Metric.thickening δf parabLensBdry4D)
          ((fun p => C.Ψ l (swarmW04LensLift p)) '' parabLens2D) := by
      intro l hlk
      rw [Set.disjoint_left]
      rintro _ ⟨w, hw, rfl⟩ ⟨p, hpL, hpEq⟩
      have hw_cl : w ∈ Bcl := Metric.thickening_subset_cthickening _ _
        (Metric.thickening_mono (min_le_right _ _) parabLensBdry4D hw)
      have hl_near : l ∈ hNear_fin.toFinset.erase k := by
        refine Finset.mem_erase.mpr ⟨hlk, hNear_fin.mem_toFinset.mpr ?_⟩
        refine ⟨F.Φ_col k w, ?_, ⟨w, hw_cl, rfl⟩⟩
        rw [← hpEq]
        exact ⟨swarmW04LensLift p, Metric.self_subset_thickening (C.hrW_pos l) parabLens4D
          ⟨rfl, rfl, hpL.1, hpL.2.1, hpL.2.2⟩, rfl⟩
      exact (hδf_sub (Metric.thickening_mono (min_le_left _ _) parabLensBdry4D hw)).2
        (mem_iUnion₂.mpr ⟨l, hl_near, p, hpL, hpEq⟩)
    exact ⟨ρi, δo, δf, hρi0, hρi_top,
      hj.mono (Metric.thickening_mono hρi_ρ' parabLensBdry4D),
      hδo0, hδo_le, hδf0, hδf_le, hpb, hfor_disj⟩
  choose ρi δo δf hρi0 hρit hρij hδo0 hδol hδf0 hδfl hpb hfd using hper
  exact ⟨ρi, δo, δf, hρi0, hρit, hρij, hδo0, hδol, hδf0, hδfl, hpb, hfd⟩

def swarmV5BaseR3_build_excision_gen
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {D : Stage3DiscWhitneyArcs_A4 A}
    (N : D.κ → Set M) (ρ_c : D.κ → ℝ) (Φ_col : D.κ → Euc4 → M)
    (W : ∀ k : D.κ, FramedWhitneyDiscOnCollar4D r
      (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill))
      (K ∪ ⋃ i, Set.range (P.boundary i).map) (ρ_c k) (Φ_col k))
    (hN_lf : LocallyFinite N) (hN_pw : Pairwise (Disjoint on N))
    (hN_small : ∀ k, HasControlDiameter r
      (stage3WhitneyLoopRadius (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill))) (N k))
    (item : ∀ k : D.κ, Close2CollarCornerItem D k (N k) (ρ_c k) (Φ_col k) (W k))
    (η' : ControlRadius)
    (hη' : ∀ t, stage3WhitneyLoopRadius (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill)) t ≤
      chainControlRadius η' 3 (by omega) t) :
    P1ARelativeCollarExcision
      (fun k => (item k).outerCollar.collarMap '' outerCollarClosedHalf) r η'
      (stage3WhitneyObstacle P A.F) := by
  classical
  let U : D.κ → Set M := fun k => (item k).collarExt '' boostAnnulusOpen (1 / 8)
  have hOpen_homeo : ∀ k : D.κ,
      ∃ (hU : IsOpen (U k)) (e : boostAnnulusOpen (1 / 8) ≃ₜ U k),
        ∀ x : boostAnnulusOpen (1 / 8), (e x).1 = (item k).collarExt x.1 := fun k => by
    have hsub_dom : boostAnnulusOpen (1 / 8) ⊆ close2CollarDomain :=
      boostAnnulusOpen_eighth_subset_close2CollarDomain
    obtain ⟨ec, _, hec_src, hec_tgt, hec_symm, hec_apply⟩ :=
      openPartialHomeomorph_of_injOn_bijective_fderiv isOpen_close2CollarDomain
        (item k).collarExt_smooth (item k).collarExt_injOn (item k).collarExt_regular
    have hU_eq : U k = ec.symm '' boostAnnulusOpen (1 / 8) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hec_symm x (hsub_dom hx)⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (hec_symm x (hsub_dom hx)).symm⟩
    have hU_open : IsOpen (U k) := by
      rw [hU_eq]
      exact (ec.symm.isOpen_image_iff_of_subset_source (by simpa [hec_tgt] using hsub_dom)).mpr
        (isOpen_boostAnnulusOpen (1 / 8))
    have hU_sub_src : U k ⊆ ec.source := by rw [hec_src]; exact Set.image_mono hsub_dom
    refine ⟨hU_open, {
      toFun := fun x => ⟨(item k).collarExt x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨ec y.1, by
        rcases y.2 with ⟨x, hx, hEq⟩; rw [← hEq, hec_apply x (hsub_dom hx)]; exact hx⟩
      left_inv := fun x => Subtype.ext (hec_apply x.1 (hsub_dom x.2))
      right_inv := fun y => Subtype.ext (by
        rcases y.2 with ⟨x, hx, hEq⟩
        change (item k).collarExt (ec y.1) = y.1; rw [← hEq, hec_apply x (hsub_dom hx)])
      continuous_toFun := continuous_induced_rng.mpr
        ((item k).collarExt_smooth.continuousOn.comp_continuous continuous_subtype_val
          fun x => hsub_dom x.2)
      continuous_invFun := continuous_induced_rng.mpr
        (ec.continuousOn.comp_continuous continuous_subtype_val fun y => hU_sub_src y.2)
    }, fun _ => rfl⟩
  let hU_open := fun k => (hOpen_homeo k).choose
  let Φ_homeo := fun k => (hOpen_homeo k).choose_spec.choose
  let hΦ_val := fun k => (hOpen_homeo k).choose_spec.choose_spec
  have hU_sub_N (k : D.κ) : U k ⊆ N k :=
    (Set.image_mono boostAnnulusOpen_eighth_subset_close2CollarDomain).trans
      ((item k).collarExt_sub_N.trans interior_subset)
  have hB_sub (k : D.κ) : (item k).outerCollar.collarMap '' outerCollarClosedHalf ⊆ U k := by
    rintro _ ⟨p, hp, rfl⟩
    rw [← (item k).collarExt_eq p]
    refine ⟨handleToEuc4 p.1, ?_, rfl⟩
    have hp' : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := hp
    exact ⟨by rw [euc4ToEuc2Prod_handleToEuc4]; linarith only [hp'],
      by rw [euc4ToEuc2Prod_handleToEuc4]; linarith only [norm_le_one_of_closedD2 p.1.1],
      by rw [euc4ToEuc2Prod_handleToEuc4]; linarith only [norm_le_one_of_closedD2 p.1.2]⟩
  have hB_iff (k : D.κ) (x : boostAnnulusOpen (1 / 8)) :
      (Φ_homeo k x).1 ∈ (item k).outerCollar.collarMap '' outerCollarClosedHalf ↔
        x.1 ∈ boostAnnulusBox := by
    rw [hΦ_val k x]
    constructor
    · rintro ⟨p, hp, hEq⟩
      rw [← (item k).collarExt_eq p] at hEq
      have hx_eq := (item k).collarExt_injOn (outerCollarAnnulus_mem_close2CollarDomain p)
        (boostAnnulusOpen_eighth_subset_close2CollarDomain x.2) hEq
      rw [← hx_eq]
      exact ⟨by rw [euc4ToEuc2Prod_handleToEuc4]; exact hp,
        by rw [euc4ToEuc2Prod_handleToEuc4]; exact norm_le_one_of_closedD2 p.1.1,
        by rw [euc4ToEuc2Prod_handleToEuc4]; exact norm_le_one_of_closedD2 p.1.2⟩
    · intro hbox
      let p : outerCollarAnnulus :=
        ⟨(⟨(euc4ToEuc2Prod x.1).1, mem_closedBall_zero_iff.mpr hbox.2.1⟩,
          ⟨(euc4ToEuc2Prod x.1).2, mem_closedBall_zero_iff.mpr hbox.2.2⟩),
          by change (1 / 4 : ℝ) ≤ ‖(euc4ToEuc2Prod x.1).1‖; linarith only [hbox.1]⟩
      refine ⟨p, hbox.1, ?_⟩
      rw [← (item k).collarExt_eq p,
        show handleToEuc4 p.1 = x.1 from euc2ProdToEuc4_euc4ToEuc2Prod x.1]
  have hA_iff (k : D.κ) (x : boostAnnulusOpen (1 / 8)) :
      (Φ_homeo k x).1 ∈ stage3WhitneyObstacle P A.F ↔
        close2CollarEmbed (item k).r_e x.1 ∈ Set.range parabSheetF ∪ Set.range parabSheetG := by
    rw [hΦ_val k x]
    exact (item k).collarExt_obstacle_iff x.1 (boostAnnulusOpen_eighth_subset_close2CollarDomain x.2)
  exact close2_relativeCollarExcision U hU_open (hN_lf.subset hU_sub_N)
    (fun k l hkl => (hN_pw hkl).mono (hU_sub_N k) (hU_sub_N l))
    (fun k => (hasControlDiameter_mono_radius hη' (hN_small k)).mono (hU_sub_N k))
    (fun k => (item k).r_e) (fun k => (item k).hr_e_pos) (fun k => (item k).hr_e_le)
    Φ_homeo hB_iff hB_sub hA_iff

lemma swarmV5BaseR3_exists_fine_core_fillings
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (fam_big : Close2CollarCornerFamily A)
    (Gfill : SwarmW10CoreG'FillingData A fam_big) :
    ∃ (D_ne_fine : ∀ (i j : ι), i ≠ j →
        {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2} → C(ClosedD2, M))
      (D_self_fine : ∀ (i : ι),
        {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} → C(ClosedD2, M))
      (Z_fine : Set M),
      (∀ i j hij p z, D_ne_fine i j hij p (boundaryS1ToD2 z) =
        swarmW10SphereSegLoop (A.G i) (A.G j) (Gfill.u₀ i) (Gfill.u₀ j)
          p.1.1 (Gfill.inv_ne i j hij p).1.1 p.1.2 (Gfill.inv_ne i j hij p).1.2
          p.2 (Gfill.inv_ne i j hij p).2
          (Gfill.ne_avoid_pole i j hij p).1 (Gfill.ne_avoid_pole i j hij (Gfill.inv_ne i j hij p)).1
          (Gfill.ne_avoid_pole i j hij p).2 (Gfill.ne_avoid_pole i j hij (Gfill.inv_ne i j hij p)).2 z) ∧
      (∀ i p z, D_self_fine i p (boundaryS1ToD2 z) =
        swarmW10SphereSegLoop (A.G i) (A.G i) (Gfill.u₀ i) (Gfill.u₀ i)
          p.1.1 (Gfill.inv_self i p).1.1 p.1.2 (Gfill.inv_self i p).1.2
          p.2.2 (Gfill.inv_self i p).2.2
          (Gfill.self_avoid_pole i p).1 (Gfill.self_avoid_pole i (Gfill.inv_self i p)).1
          (Gfill.self_avoid_pole i p).2 (Gfill.self_avoid_pole i (Gfill.inv_self i p)).2 z) ∧
      (∀ i j hij p, HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range (D_ne_fine i j hij p))) ∧
      (∀ i p, HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range (D_self_fine i p))) ∧
      IsClosed Z_fine ∧
      Disjoint Z_fine Gfill.O_big ∧
      (∀ i j hij p, Set.range (D_ne_fine i j hij p) ⊆ Z_fine) ∧
      (∀ i p, Set.range (D_self_fine i p) ⊆ Z_fine) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let ηf : ControlRadius := swarmW12FineFillRadius η_fill
  have hexc := swarmV5BaseR3_build_excision_gen fam_big.N fam_big.ρ_c fam_big.Φ_col fam_big.W
    fam_big.N_lf fam_big.N_pw fam_big.N_small fam_big.item ηf (swarmW12_discLoop_le_excision_fine η_fill)
  obtain ⟨S0, hF0, _⟩ := swarmW04G_exists_stage3CleanDualOutput η_fill P A
  have hObs_eq : stage3WhitneyObstacle P S0.F' = stage3WhitneyObstacle P A.F := by
    unfold stage3WhitneyObstacle; congr 1; ext m; simp [hF0]
  have h1c_S0 : IsDeltaEtaOneConnected
      (fun x : {y : M // y ∉ stage3WhitneyObstacle P S0.F'} => r x.1)
      (p1aRebasedOuterRadius ηf) (chainControlRadius ηf 3 (by omega)) :=
    S0.one_connected_compl_cores_of_P
      (swarmW12_stage4Piece_le_pipe_fine η_fill)
      (fun t => (p1aPieceInputRadius_le_piece η_fill t).trans
        ((swarmW12_stage4Piece_le_chain3_outer_fine η_fill t).trans
          (chainControlRadius_le_self _ (by omega) t)))
      (fun _ => le_rfl)
  have h1c_A : IsDeltaEtaOneConnected
      (fun x : {y : M // y ∉ stage3WhitneyObstacle P A.F} => r x.1)
      (p1aRebasedOuterRadius ηf) (chainControlRadius ηf 3 (by omega)) := by
    rwa [hObs_eq] at h1c_S0
  have h1c : IsDeltaEtaOneConnected
      (fun x : {y : M // y ∉ Gfill.O_big} => r x.1) (p1aRebasedOuterRadius ηf) ηf := by
    rw [Gfill.O_big_def]; exact hexc.one_connected h1c_A
  have hG_av : ∀ (i : ι) (u : SphereS2), u ≠ Gfill.u₀ i → (A.G i).core u ∉ Gfill.O_big := by
    intro i u hu hmem
    rw [Gfill.O_big_def] at hmem
    rcases hmem with (hKb | hF) | hCol
    · rcases hKb with hK | hB
      · exact Set.disjoint_left.mp (A.G i).disjoint_K ((A.G i).range_core_subset ⟨u, rfl⟩) hK
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hB
        exact Set.disjoint_left.mp (A.G_disj_bdy i j) ((A.G i).range_core_subset ⟨u, rfl⟩) hj
    · obtain ⟨j, y, hy⟩ := mem_iUnion.mp hF
      by_cases hji : j = i
      · subst j; exact hu (A.diag_unique i y (Gfill.x₀ i) u (Gfill.u₀ i) hy (Gfill.hit₀ i)).2
      · exact Set.disjoint_left.mp (A.off_diag j i hji) ⟨y, hy⟩ ⟨u, rfl⟩
    · obtain ⟨k, p, _, hpEq⟩ := mem_iUnion.mp hCol
      have hsub : Set.range (fam_big.item k).outerCollar.collarMap ⊆ fam_big.N k := by
        rintro _ ⟨q, rfl⟩; rw [← (fam_big.item k).collarExt_eq q]
        exact interior_subset ((fam_big.item k).collarExt_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain q, rfl⟩)
      exact Set.disjoint_left.mp (fam_big.N_avoid k) (hsub ⟨p, hpEq⟩) (Or.inr (mem_iUnion.mpr ⟨i, u, rfl⟩))
  have hFill : ∀ (i j : ι) (p₁ p₂ q₁ q₂ : SphereS2)
      (h₁ : (A.G i).core p₁ = (A.G j).core q₁) (h₂ : (A.G i).core p₂ = (A.G j).core q₂)
      (hp₁ : p₁ ≠ Gfill.u₀ i) (hp₂ : p₂ ≠ Gfill.u₀ i) (hq₁ : q₁ ≠ Gfill.u₀ j) (hq₂ : q₂ ≠ Gfill.u₀ j),
      ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          swarmW10SphereSegLoop (A.G i) (A.G j) (Gfill.u₀ i) (Gfill.u₀ j) p₁ p₂ q₁ q₂ h₁ h₂ hp₁ hp₂ hq₁ hq₂ z) ∧
        Disjoint (Set.range D) Gfill.O_big ∧
        HasControlDiameter r ηf (Set.range D) := by
    intro i j p₁ p₂ q₁ q₂ h₁ h₂ hp₁ hp₂ hq₁ hq₂
    let γ := swarmW10SphereSegLoop (A.G i) (A.G j) (Gfill.u₀ i) (Gfill.u₀ j) p₁ p₂ q₁ q₂ h₁ h₂ hp₁ hp₂ hq₁ hq₂
    have hγ_av : ∀ z : BoundaryS1, γ z ∉ Gfill.O_big := fun z => by
      change (if (0 : ℝ) ≤ (z : Euc 2) 1 then _ else _) ∉ Gfill.O_big
      split_ifs
      · exact hG_av i _ (swarmW10_stereoAtInv_ne _ _)
      · exact hG_av j _ (swarmW10_stereoAtInv_ne _ _)
    have hrad : ∀ t, p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill) t ≤
        chainControlRadius (p1aRebasedOuterRadius ηf) 3 (by omega) t := fun t =>
      (swarmW02_cassonRadius_le_piece η_fill t).trans (swarmW12_stage4Piece_le_chain3_outer_fine η_fill t)
    have hpair_sm : HasControlDiameter r (p1aRebasedOuterRadius ηf)
        (Set.range (A.G i).core ∪ Set.range (A.G j).core) := by
      have hst : HasControlDiameter r (p1aRebasedOuterRadius ηf)
          (Set.range (A.G i).core ∪ ⋃ _ : Unit, Set.range (A.G j).core) :=
        hasControlDiameter_star_union
          ((hasControlDiameter_mono_radius hrad (A.G_small i)).mono (A.G i).range_core_subset)
          (fun _ => (hasControlDiameter_mono_radius hrad (A.G_small j)).mono (A.G j).range_core_subset)
          (fun _ => ⟨(A.G i).core p₁, ⟨p₁, rfl⟩, ⟨q₁, h₁.symm⟩⟩)
      simpa only [Set.iUnion_const] using hst
    have hγ_sub : Set.range γ ⊆ Set.range (A.G i).core ∪ Set.range (A.G j).core := by
      rintro _ ⟨z, rfl⟩; change (if (0 : ℝ) ≤ (z : Euc 2) 1 then _ else _) ∈ _
      split_ifs <;> [exact Or.inl ⟨_, rfl⟩; exact Or.inr ⟨_, rfl⟩]
    let γSub : C(BoundaryS1, {y : M // y ∉ Gfill.O_big}) :=
      ⟨fun z => ⟨γ z, hγ_av z⟩, γ.continuous.subtype_mk _⟩
    obtain ⟨Dsub, hDbdy, hDsm⟩ := h1c γSub (by
      rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
      exact (hpair_sm.mono hγ_sub) _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩)
    refine ⟨⟨fun u => (Dsub u).1, continuous_subtype_val.comp Dsub.continuous⟩,
      fun z => congrArg Subtype.val (hDbdy z),
      Set.disjoint_left.mpr (by rintro _ ⟨u, rfl⟩ hu; exact (Dsub u).2 hu),
      by rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩; exact hDsm _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩⟩
  choose D_ne hD_ne_bdy hD_ne_av hD_ne_sm using
    fun i j (hij : i ≠ j)
        (p : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}) =>
      hFill i j p.1.1 (Gfill.inv_ne i j hij p).1.1 p.1.2 (Gfill.inv_ne i j hij p).1.2
        p.2 (Gfill.inv_ne i j hij p).2
        (Gfill.ne_avoid_pole i j hij p).1 (Gfill.ne_avoid_pole i j hij (Gfill.inv_ne i j hij p)).1
        (Gfill.ne_avoid_pole i j hij p).2 (Gfill.ne_avoid_pole i j hij (Gfill.inv_ne i j hij p)).2
  choose D_self hD_self_bdy hD_self_av hD_self_sm using
    fun i (p : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}) =>
      hFill i i p.1.1 (Gfill.inv_self i p).1.1 p.1.2 (Gfill.inv_self i p).1.2
        p.2.2 (Gfill.inv_self i p).2.2
        (Gfill.self_avoid_pole i p).1 (Gfill.self_avoid_pole i (Gfill.inv_self i p)).1
        (Gfill.self_avoid_pole i p).2 (Gfill.self_avoid_pole i (Gfill.inv_self i p)).2
  let J_ne := Σ (i : ι) (j : {j : ι // i ≠ j}),
    {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j.1).core p.2}
  let J_self := Σ (i : ι),
    {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}
  let J := J_ne ⊕ J_self
  let anchor : J → ι := Sum.elim (fun x => x.1) (fun x => x.1)
  let D_all : J → C(ClosedD2, M) := Sum.elim
    (fun x => D_ne x.1 x.2.1.1 x.2.1.2 x.2.2) (fun x => D_self x.1 x.2)
  have hfin_fiber : ∀ i : ι, (anchor ⁻¹' {i}).Finite := fun i => by
    have hG_lf : LocallyFinite (fun j : ι => Set.range (A.G j).framing) :=
      A.FG_lf.subset fun _ => Set.subset_union_right
    have hJ_fin : {j : ι | (Set.range (A.G i).core ∩ Set.range (A.G j).framing).Nonempty}.Finite := by
      have hcov : ∀ x ∈ Set.range (A.G i).core, ∃ U, IsOpen U ∧ x ∈ U ∧
          {j : ι | (Set.range (A.G j).framing ∩ U).Nonempty}.Finite := fun x _ => by
        obtain ⟨V, hV, hfin⟩ := hG_lf x
        obtain ⟨U, hUV, hUo, hxU⟩ := _root_.mem_nhds_iff.mp hV
        exact ⟨U, hUo, hxU, hfin.subset fun j hj => hj.mono (Set.inter_subset_inter_right _ hUV)⟩
      choose U hUo hxU hUfin using hcov
      obtain ⟨t, ht⟩ := (isCompact_range (A.G i).core.continuous).elim_finite_subcover
        (fun x : Set.range (A.G i).core => U x.1 x.2) (fun x => hUo x.1 x.2)
        (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU x hx⟩)
      refine (t.finite_toSet.biUnion fun x _ => hUfin x.1 x.2).subset fun j ⟨y, hy1, hy2⟩ => ?_
      obtain ⟨x, hxt, hyU⟩ := mem_iUnion₂.mp (ht hy1)
      exact mem_iUnion₂.mpr ⟨x, hxt, y, hy2, hyU⟩
    have hne_f : ({x : J_ne | x.1 = i}).Finite := by
      refine ((hJ_fin.preimage Subtype.val_injective.injOn).biUnion fun j _ =>
        have : Finite {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j.1).core p.2} :=
          (A.GG_ne_balanced i j.1 j.2).1.to_subtype
        (Set.finite_univ.image fun p => (⟨i, ⟨j, p⟩⟩ : J_ne))).subset ?_
      rintro ⟨i', j, p⟩ hi'; change i' = i at hi'; subst i'
      exact mem_iUnion₂.mpr ⟨j, ⟨(A.G i).core p.1.1, ⟨p.1.1, rfl⟩,
        (A.G j.1).range_core_subset ⟨p.1.2, p.2.symm⟩⟩, p, Set.mem_univ _, rfl⟩
    have hself_f : ({x : J_self | x.1 = i}).Finite := by
      have : Finite {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} :=
        (A.GG_self_balanced i).1.to_subtype
      refine (Set.finite_univ.image fun p => (⟨i, p⟩ : J_self)).subset ?_
      rintro ⟨i', p⟩ hi'; change i' = i at hi'; subst i'; exact ⟨p, Set.mem_univ _, rfl⟩
    refine ((hne_f.image Sum.inl).union (hself_f.image Sum.inr)).subset ?_
    rintro (x | x) hx
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩
  have hD_lf : LocallyFinite (fun j : J => Set.range (D_all j)) :=
    swarmW08_locallyFinite_fillingDiscs_of_anchors P.continuous_r P.proper_r
      (A.FG_lf.subset fun _ => Set.subset_union_right) anchor hfin_fiber D_all
      (fun j => by
        let z0 : BoundaryS1 := ⟨WithLp.toLp 2 ![1, 0], by
          rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num⟩
        have hz0 : (0 : ℝ) ≤ (z0 : Euc 2) 1 := by simp [z0]
        rcases j with ⟨i, ⟨j, hij⟩, p⟩ | ⟨i, p⟩
        · refine ⟨D_ne i j hij p (boundaryS1ToD2 z0), ⟨_, rfl⟩, ?_⟩
          rw [hD_ne_bdy]; change (if (0 : ℝ) ≤ (z0 : Euc 2) 1 then _ else _) ∈ _
          simp only [hz0, ↓reduceIte]; exact (A.G i).range_core_subset ⟨_, rfl⟩
        · refine ⟨D_self i p (boundaryS1ToD2 z0), ⟨_, rfl⟩, ?_⟩
          rw [hD_self_bdy]; change (if (0 : ℝ) ≤ (z0 : Euc 2) 1 then _ else _) ∈ _
          simp only [hz0, ↓reduceIte]; exact (A.G i).range_core_subset ⟨_, rfl⟩)
      (fun j => by
        rcases j with ⟨i, ⟨j, hij⟩, p⟩ | ⟨i, p⟩
        · exact hD_ne_sm i j hij p
        · exact hD_self_sm i p)
  exact ⟨D_ne, D_self, ⋃ j : J, Set.range (D_all j), hD_ne_bdy, hD_self_bdy,
    hD_ne_sm, hD_self_sm,
    hD_lf.isClosed_iUnion fun j => (isCompact_range (D_all j).continuous).isClosed,
    Set.disjoint_iUnion_left.mpr fun j => by
      rcases j with ⟨i, ⟨j, hij⟩, p⟩ | ⟨i, p⟩
      · exact hD_ne_av i j hij p
      · exact hD_self_av i p,
    fun i j hij p => Set.subset_iUnion (fun x : J => Set.range (D_all x)) (Sum.inl ⟨i, ⟨j, hij⟩, p⟩),
    fun i p => Set.subset_iUnion (fun x : J => Set.range (D_all x)) (Sum.inr ⟨i, p⟩)⟩

lemma swarmV5BaseR3_corner_pt_eq
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04GWholeFamily A) (k : F.D.κ) (s : Bool) :
    F.Φ_col k (mkEuc4 0 (if s then 1 else -1) 0 0) =
      (A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint s) := by
  let sval : ℝ := if s then 1 else -1
  have hpt : mkEuc4 0 sval 0 0 = parabSheetF (WithLp.toLp 2 ![sval, 0]) := by
    ext i; fin_cases i <;> cases s <;> simp [sval, parabSheetF]
  rw [hpt, F.Φ_F k sval 0 (by cases s <;> norm_num [sval] <;> linarith [F.ρ_c_pos k])
    (by rw [abs_zero]; positivity [F.ρ_c_pos k])]
  have hbase_eq : F.D.firstStripBase k (flipEuc2 (F.orient k) (WithLp.toLp 2 ![sval, (0 : ℝ)])) =
      ((F.D.sideParam k true (Stage3MixedWhitneyArcs.endParam s) : ClosedD2) : Euc 2) := by
    change F.D.stripMap k true (stage3ArcAffine (F.D.stripY k true) false
      (flipEuc2 (F.orient k) (WithLp.toLp 2 ![sval, (0 : ℝ)]))) =
      F.D.stripMap k true (Stage3MixedWhitneyArcs.stripLine (F.D.stripY k true)
        (Stage3MixedWhitneyArcs.endParam s))
    congr 1
    cases F.orient k <;> cases s <;> ext j <;> fin_cases j <;>
      simp [sval, Stage3MixedWhitneyArcs.stripLine, Stage3MixedWhitneyArcs.endParam,
        stage3ArcAffine, flipEuc2] <;> norm_num
  have hz : (WithLp.toLp 2 ![sval, (0 : ℝ), 0, 0] : Euc4) =
      euc2ProdToEuc4 (WithLp.toLp 2 ![sval, (0 : ℝ)], 0) := by
    ext j; fin_cases j <;> rfl
  have hori : F.D.orientedFirstStripMap k (F.orient k) (WithLp.toLp 2 ![sval, (0 : ℝ), 0, 0]) =
      (A.F (F.D.pair k).firstDisc).core (F.D.sideParam k true (Stage3MixedWhitneyArcs.endParam s)) := by
    unfold Stage3DiscWhitneyArcs_A4.orientedFirstStripMap Stage3DiscWhitneyArcs_A4.firstStripMap
      stage3StripBaseLift
    rw [hz]
    simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    have harg : euc2ProdToEuc4 (F.D.firstStripBase k (flipEuc2 (F.orient k) (WithLp.toLp 2 ![sval, (0 : ℝ)])), 0) =
        handleToEuc4 (F.D.sideParam k true (Stage3MixedWhitneyArcs.endParam s),
          ⟨0, mem_closedBall_self zero_le_one⟩) := by
      rw [hbase_eq]; rfl
    rw [harg]
    exact (A.F (F.D.pair k).firstDisc).extMap_eq _
  rw [hori, F.D.sideParam_end k true s]; rfl

end BaseR3CollarHelpers

end Poincare4DModern.Core
