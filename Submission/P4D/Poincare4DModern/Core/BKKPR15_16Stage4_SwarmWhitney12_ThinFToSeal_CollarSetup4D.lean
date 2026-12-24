import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04H2_CleanCrossWhitney4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_ThinFToSeal_Helpers4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_ThinFToSeal_SphereReparam4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 12 — Step 1: Shrunk Collar, Corner, Strip-Ellipse & Pre-Clifford Filling Setup

Unconditionally prepares a unified collar-corner-filling setup `SwarmW12CollarCornerSetup A` atop:
- `04H2`'s gated `SwarmW04H2CleanCrossFamily A` (clean, globally `CrossGeneric_v4` Whitney lenses
  agreeing verbatim with `(C.F.W k).Ψ_W` near `parabLensBdry4D`),
- `10A`'s `SwarmW10CoreG'FillingData A fam_big` (pre-Clifford stereographic `G'–G'` core filling
  discs in `M \ O_big` with closed locally finite union `Z_core`),
- decoupled per-pair shrunk corner charts (`itemC`, fixed scale `ε_c k` avoiding `Z_core` and
  foreign Whitney cores) and shrunk smooth twisted outer collars (`itemR`, scale `r_e k` nested
  inside `fam_big` and strictly below `swarmW10_stripEllipses_of_collarData` bounds `δ_s k side`
  that avoid every dual-sphere hit `Gfill.x₀ i` AND every canonical shifted-Clifford meridian hit).

## Main Declarations
- `SwarmW12CollarCornerSetup`
- `SwarmW12CollarCornerSetup.col`
- `SwarmW12CollarCornerSetup.meridianA_hit_not_mem_stripBox`
- `SwarmW12CollarCornerSetup.meridianB_hit_not_mem_stripBox`
- `SwarmW12CollarCornerSetup.dual_hit_not_mem_stripBox`
- `swarmW12_exists_collarCornerSetup`

All results use only standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section MarginsAndHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma swarmW12_not_int_mem_bdry {p : Euc 2}
    (hp : p ∈ parabLens2D) (hni : p ∉ parabLensInt2D) : p ∈ parabLensBdry2D := by
  refine ⟨hp.1, ?_⟩
  by_contra hnot; push Not at hnot
  have h1 : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne hp.2.1 (Ne.symm hnot.1)
  have h2 : p 1 < 1 - p 0 ^ 2 := lt_of_le_of_ne hp.2.2 hnot.2
  have h0 : |p 0| < 1 := by
    have : p 0 ^ 2 < 1 := by linarith
    rw [← sq_abs] at this; nlinarith [abs_nonneg (p 0)]
  exact hni ⟨h0, h1, h2⟩

private lemma swarmW12_meridianNormalA_pos :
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

private lemma swarmW12_meridianNormalB_pos :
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

private lemma swarmW12_exists_margins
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
    -- Own deep-core margin `δo`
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
          (swarmW12_not_int_mem_bdry hpL hni))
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
    -- Foreign-core margin `δf`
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
      · have hpB : p ∈ parabLensBdry2D := swarmW12_not_int_mem_bdry hpL hpInt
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

private def swarmW12_build_excision_gen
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

private lemma swarmW12_exists_fine_core_fillings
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
  have hexc := swarmW12_build_excision_gen fam_big.N fam_big.ρ_c fam_big.Φ_col fam_big.W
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

private lemma swarmW12_corner_pt_eq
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

end MarginsAndHelpers

section SetupStructure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Unified unconditional setup combining a clean `CrossGeneric_v4` Whitney lens family `C`,
pre-Clifford core `G'–G'` filling data `Gfill`, shrunk corner charts `itemC` (avoiding `Gfill.Z_core`
and foreign lenses), shrunk outer collars `itemR` (nested inside `fam_big` and disjoint from all
shifted-Clifford bodies, punctures, and raw meridians), relative collar excision, and strip-ellipse
margins `δ_s` avoiding every dual-sphere hit and every meridian sheet hit. -/
structure SwarmW12CollarCornerSetup
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) where
  C : SwarmW04H2CleanCrossFamily A
  fam_big : Close2CollarCornerFamily A
  Gfill : SwarmW10CoreG'FillingData A fam_big
  itemC : ∀ k : C.F.D.κ,
    Close2CollarCornerItem C.F.D k (C.F.N k) (C.F.ρ_c k) (C.F.Φ_col k) (C.F.W k)
  itemR : ∀ k : C.F.D.κ,
    Close2CollarCornerItem C.F.D k (C.F.N k) (C.F.ρ_c k) (C.F.Φ_col k) (C.F.W k)
  excision : P1ARelativeCollarExcision
    (fun k => (itemR k).outerCollar.collarMap '' outerCollarClosedHalf) r η_fill
    (stage3WhitneyObstacle P A.F)
  ρ_inj : C.F.D.κ → ℝ
  δ_own : C.F.D.κ → ℝ
  δ_for : C.F.D.κ → ℝ
  ρ_tw_safe : C.F.D.κ → ℝ
  δ_s : C.F.D.κ → Bool → ℝ
  hρ_inj_pos : ∀ k, 0 < ρ_inj k
  hρ_inj_le_top : ∀ k, ρ_inj k ≤ C.r_top k
  htw_inj_big : ∀ k, Set.InjOn (topTwistDiffeo (C.F.W k).m)
    (Metric.thickening (ρ_inj k) parabLensBdry4D)
  htw_safe_own : ∀ k, Set.MapsTo (topTwistDiffeo (C.F.W k).m)
    (Metric.thickening (ρ_tw_safe k) parabLensBdry4D)
    (Metric.thickening (δ_own k) parabLensBdry4D)
  htw_safe_for : ∀ k, Set.MapsTo (topTwistDiffeo (C.F.W k).m)
    (Metric.thickening (ρ_tw_safe k) parabLensBdry4D)
    (Metric.thickening (δ_for k) parabLensBdry4D)
  htw_safe_cl : ∀ k, Set.MapsTo (topTwistDiffeo (C.F.W k).m)
    (Metric.thickening (ρ_tw_safe k) parabLensBdry4D)
    (Metric.thickening (C.F.ρ_cl k) parabLensBdry4D)
  htw_safe_inv : ∀ k, ∀ z ∈ Metric.thickening (ρ_tw_safe k) parabLensBdry4D,
    topTwistDiffeo (-(C.F.W k).m) (topTwistDiffeo (C.F.W k).m z) = z
  hρ_tw_le_inj : ∀ k, ρ_tw_safe k ≤ ρ_inj k
  hOwn_pullback : ∀ k, ∀ p ∈ parabLens2D, ∀ w ∈ Metric.thickening (δ_own k) parabLensBdry4D,
    C.Ψ k (swarmW04LensLift p) = C.F.Φ_col k w →
    p ∈ Metric.thickening (ρ_inj k) parabLensBdry2D ∧
      topTwistDiffeo (C.F.W k).m (swarmW04LensLift p) = w
  hFor_disj : ∀ k l, l ≠ k →
    Disjoint (C.F.Φ_col k '' Metric.thickening (δ_for k) parabLensBdry4D)
      ((fun p => C.Ψ l (swarmW04LensLift p)) '' parabLens2D)
  -- Corner-chart scale bounds (`itemC`):
  h16ε_le_rtop : ∀ k, 16 * (itemC k).ε_c ≤ C.r_top k
  h16ε_le_ρinj : ∀ k, 16 * (itemC k).ε_c ≤ ρ_inj k
  h16ε_le_own : ∀ k, 16 * (itemC k).ε_c ≤ δ_own k
  h16ε_le_for : ∀ k, 16 * (itemC k).ε_c ≤ δ_for k
  h16ε_le_ρcl : ∀ k, 16 * (itemC k).ε_c ≤ C.F.ρ_cl k
  h16ε_le_c : ∀ k, 16 * (itemC k).ε_c ≤ C.F.c k
  h2ε_lt_ρc : ∀ k, 2 * (itemC k).ε_c < C.F.ρ_c k / 4
  h2ε_lt_margin : ∀ k (side : Bool), 2 * (itemC k).ε_c < C.F.D.stripMargin k side / 2
  D_ne_fine : ∀ (i j : ι), i ≠ j →
    {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2} → C(ClosedD2, M)
  D_self_fine : ∀ (i : ι),
    {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} → C(ClosedD2, M)
  D_ne_fine_bdy : ∀ i j hij p z, D_ne_fine i j hij p (boundaryS1ToD2 z) =
    swarmW10SphereSegLoop (A.G i) (A.G j) (Gfill.u₀ i) (Gfill.u₀ j)
      p.1.1 (Gfill.inv_ne i j hij p).1.1 p.1.2 (Gfill.inv_ne i j hij p).1.2
      p.2 (Gfill.inv_ne i j hij p).2
      (Gfill.ne_avoid_pole i j hij p).1 (Gfill.ne_avoid_pole i j hij (Gfill.inv_ne i j hij p)).1
      (Gfill.ne_avoid_pole i j hij p).2 (Gfill.ne_avoid_pole i j hij (Gfill.inv_ne i j hij p)).2 z
  D_self_fine_bdy : ∀ i p z, D_self_fine i p (boundaryS1ToD2 z) =
    swarmW10SphereSegLoop (A.G i) (A.G i) (Gfill.u₀ i) (Gfill.u₀ i)
      p.1.1 (Gfill.inv_self i p).1.1 p.1.2 (Gfill.inv_self i p).1.2
      p.2.2 (Gfill.inv_self i p).2.2
      (Gfill.self_avoid_pole i p).1 (Gfill.self_avoid_pole i (Gfill.inv_self i p)).1
      (Gfill.self_avoid_pole i p).2 (Gfill.self_avoid_pole i (Gfill.inv_self i p)).2 z
  D_ne_fine_sm : ∀ i j hij p,
    HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range (D_ne_fine i j hij p))
  D_self_fine_sm : ∀ i p,
    HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range (D_self_fine i p))
  Z_fine : Set M
  Z_fine_closed : IsClosed Z_fine
  Z_fine_avoid_O_big : Disjoint Z_fine Gfill.O_big
  D_ne_fine_sub : ∀ i j hij p, Set.range (D_ne_fine i j hij p) ⊆ Z_fine
  D_self_fine_sub : ∀ i p, Set.range (D_self_fine i p) ⊆ Z_fine
  hcorner_avoid_Zcore : ∀ k,
    Disjoint ((itemC k).cornerChart.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4)
      Gfill.Z_core
  hcorner_avoid_Zfine : ∀ k,
    Disjoint ((itemC k).cornerChart.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4)
      Z_fine
  -- Outer-collar scale bounds (`itemR`):
  hr_e_lt_corner : ∀ k, (itemR k).r_e < (itemC k).ε_c / 8
  hr_e_le_rtop : ∀ k, (itemR k).r_e ≤ C.r_top k
  hr_e_le_tw : ∀ k, (itemR k).r_e ≤ ρ_tw_safe k
  hr_e_lt_ρc : ∀ k, (itemR k).r_e < C.F.ρ_c k / 4
  hr_e_lt_margin : ∀ k (side : Bool), (itemR k).r_e < C.F.D.stripMargin k side / 2
  hcol_sub_big : ∀ k,
    (itemR k).outerCollar.collarMap '' outerCollarClosedHalf ⊆ Gfill.O_big
  hcollar_disj_tubNhd : ∀ k,
    Disjoint ((itemR k).collarExt '' close2CollarDomain)
      ((itemC k).cornerChart.chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1)
  hcollar_disj_merA : ∀ k,
    Disjoint ((itemR k).collarExt '' close2CollarDomain)
      ((itemC k).cornerChart.chart.scaledEmbed '' Set.range swarmModelMeridianA.framing)
  hcollar_disj_merB : ∀ k,
    Disjoint ((itemR k).collarExt '' close2CollarDomain)
      ((itemC k).cornerChart.chart.scaledEmbed '' Set.range swarmModelMeridianB.framing)
  -- Strip-ellipse bounds (`δ_s`):
  hδ_s_pos : ∀ k side, 0 < δ_s k side
  hδ_s_lt : ∀ k side, δ_s k side < C.F.D.stripMargin k side / 2
  hr_1 : ∀ k side, (itemR k).r_e ≤ δ_s k side / 2
  hr_2 : ∀ k side,
    ((itemR k).r_e) ^ 2 ≤ (δ_s k side) ^ 3 / (2 * (1 / 4 + δ_s k side))
  hδ_s_lt_merA : ∀ k, δ_s k false < (itemC k).ε_c * swarmMeridianNormalA 1
  hδ_s_lt_merB : ∀ k, δ_s k true < (itemC k).ε_c * swarmMeridianNormalB 1
  hδ_s_avoid_dual_raw : ∀ k side,
    (Gfill.x₀ (pairArcIndex A C.F.D.pair (k, side))).1 ∉
      ((Homeomorph.addRight (mkEuc2 0 (C.F.D.stripY k side))).trans (C.F.D.stripMap k side)) ''
        {w : Euc 2 | |w 0| ≤ 1 / 4 + δ_s k side ∧ |w 1| ≤ δ_s k side}

/-- Canonical `SwarmW04HCollarData A` built from `setup.itemR` via
`SwarmW04HCollarData.ofWholeFamily` (zero transport; `col.D = setup.C.F.D`,
`col.outerCollar k = (setup.itemR k).outerCollar` definitionally). -/
def SwarmW12CollarCornerSetup.col
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (S : SwarmW12CollarCornerSetup A) : SwarmW04HCollarData A :=
  SwarmW04HCollarData.ofWholeFamily S.C.F
    (fun k => (S.itemR k).r_e)
    (fun k => (S.itemR k).collarExt)
    (fun k => (S.itemR k).b_W)
    (fun k => (S.itemR k).b_W_K)
    (fun k => (S.itemR k).outerCollar)
    (fun k => (S.itemR k).hr_e_pos)
    (fun k => (S.itemR k).hr_e_le)
    S.hr_e_lt_ρc
    S.hr_e_lt_margin
    (fun k => (S.itemR k).collarExt_def)
    (fun k => (S.itemR k).collarExt_smooth)
    (fun k => (S.itemR k).collarExt_regular)
    (fun k => (S.itemR k).collarExt_injOn)
    (fun k => (S.itemR k).collarExt_sub_N)
    (fun k => (S.itemR k).collarExt_obstacle_iff)
    (fun k => (S.itemR k).collarExt_eq)
    (fun k => (S.itemR k).pair_in_collar)

/-- Every dual-sphere intersection point `Gfill.x₀ i` lies outside every strip box on disc `i`. -/
lemma SwarmW12CollarCornerSetup.dual_hit_not_mem_stripBox
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (S : SwarmW12CollarCornerSetup A)
    {k : S.col.D.κ} {side : Bool} {i : ι}
    (hi : pairArcIndex A S.col.D.pair (k, side) = i) :
    (S.Gfill.x₀ i).1 ∉ swarmW04HStripDiffeo S.col k side ''
      {w : Euc 2 | |w 0| ≤ 1 / 4 + S.δ_s k side ∧ |w 1| ≤ S.δ_s k side} := by
  subst hi
  exact S.hδ_s_avoid_dual_raw k side

lemma SwarmW12CollarCornerSetup.corner_no_other_dp
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (S : SwarmW12CollarCornerSetup A) (k : S.C.F.D.κ)
    {z : Euc4} (hz4 : z ∈ Metric.closedBall (0 : Euc4) 4) (hz0 : z ≠ 0)
    {i j : ι} {x y : ClosedD2} (hne : (i, x) ≠ (j, y))
    (hx : (A.F i).core x = (S.itemC k).cornerChart.chart.scaledEmbed z) :
    (A.F j).core y ≠ (S.itemC k).cornerChart.chart.scaledEmbed z := by
  intro hy
  have hdp := S.C.F.D.covers i j x y hne (hx.trans hy.symm)
  obtain ⟨l, sb, hlr⟩ := hdp
  have hq : (A.F i).core x =
      (A.F (S.C.F.D.pair l).firstDisc).core ((S.C.F.D.pair l).firstPoint sb) := by
    rcases hlr with h | h
    · have h1 : (S.C.F.D.pair l).firstDisc = i := (Prod.mk.inj h.1).1
      have h2 : (S.C.F.D.pair l).firstPoint sb = x := (Prod.mk.inj h.1).2
      subst h1; rw [h2]
    · have h1 : (S.C.F.D.pair l).secondDisc = i := (Prod.mk.inj h.2).1
      have h2 : (S.C.F.D.pair l).secondPoint sb = x := (Prod.mk.inj h.2).2
      subst h1; rw [← h2]; exact ((S.C.F.D.pair l).same_image sb).symm
  have hlk : l = k := by
    by_contra hlk
    have hm1 : (A.F i).core x ∈ S.C.F.N k := by
      rw [hx]; exact interior_subset ((S.itemC k).corner_imgBall_sub_N
        ((S.itemC k).cornerChart.chart.scaledEmbed_subset_imgBall
          (S.itemC k).cornerChart.scale_four.le ⟨z, hz4, rfl⟩))
    have hm2 : (A.F i).core x ∈ S.C.F.N l := by
      rw [hq, ← swarmW12_corner_pt_eq S.C.F l sb]
      exact interior_subset (S.C.F.Φ_sub l ⟨mkEuc4 0 (if sb then 1 else -1) 0 0,
        Metric.self_subset_thickening (S.C.F.ρ_c_pos l) parabLensBdry4D
          ⟨rfl, rfl, by cases sb <;> norm_num, Or.inl (by cases sb <;> norm_num)⟩, rfl⟩)
    exact Set.disjoint_left.mp (S.C.F.N_pw hlk) hm2 hm1
  subst l
  have hbd := close2CornerEmbedUnit_scaled_bounds true (S.itemC k).hε_c_pos (S.itemC k).hε_c_le
    (Metric.closedBall_subset_closedBall (by norm_num) hz4)
  have hEq := ((S.itemC k).corner_scaledEmbed_eq z hz4).symm.trans (hx.symm.trans
    (hq.trans (swarmW12_corner_pt_eq S.C.F k sb).symm))
  have hinj := S.C.F.Φ_inj k
    (Metric.thickening_mono ((S.h16ε_le_ρcl k).trans (S.C.F.ρ_cl_le k)) parabLensBdry4D hbd.2.1)
    (Metric.self_subset_thickening (S.C.F.ρ_c_pos k) parabLensBdry4D
      ⟨rfl, rfl, by cases sb <;> norm_num, Or.inl (by cases sb <;> norm_num)⟩) hEq
  cases sb
  · have h1 := congrArg (fun p : Euc4 => p 1) hinj
    have hpos : 0 < close2CornerEmbedUnit true ((S.itemC k).ε_c • z) 1 :=
      close2CornerEmbedUnit_mapsTo true hbd.1
    change close2CornerEmbedUnit true ((S.itemC k).ε_c • z) 1 = -1 at h1
    linarith
  · have h0' : close2CornerEmbedUnit true 0 = mkEuc4 0 1 0 0 := close2CornerEmbedUnit_zero true
    have hez0 : (S.itemC k).ε_c • z = 0 := injOn_close2CornerEmbedUnit true hbd.1
      (ball_half_subset_close2CornerUnitDom (mem_ball_self (by norm_num)))
      (hinj.trans h0'.symm)
    exact hz0 ((smul_eq_zero.mp hez0).resolve_left (S.itemC k).hε_c_pos.ne')

private lemma swarmW12_unique_disc_pt_of_corner
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (S : SwarmW12CollarCornerSetup A) (k : S.C.F.D.κ)
    {z : Euc4} (hz4 : z ∈ Metric.closedBall (0 : Euc4) 4) (hz0 : z ≠ 0)
    {i : ι} {y₁ y₂ : ClosedD2}
    (hy₁ : (A.F i).core y₁ = (S.itemC k).cornerChart.chart.scaledEmbed z)
    (hy₂ : (A.F i).core y₂ = (S.itemC k).cornerChart.chart.scaledEmbed z) :
    y₁ = y₂ := by
  by_contra hne
  exact S.corner_no_other_dp k hz4 hz0 (fun h => hne (congrArg Prod.snd h)) hy₁ hy₂

/-- The unique sheet hit `yA` of the canonical A-meridian on `secondDisc k` lies outside every
strip box `(l, side)` on `secondDisc k`. -/
lemma SwarmW12CollarCornerSetup.meridianA_hit_not_mem_stripBox
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (S : SwarmW12CollarCornerSetup A) (k : S.col.D.κ)
    {yA : ClosedD2}
    (hyA : (A.F (S.col.D.pair k).secondDisc).core yA =
      (S.itemC k).cornerChart.chart.scaledEmbed (euc2ProdToEuc4 (0, swarmMeridianNormalA)))
    (l : S.col.D.κ) (side : Bool)
    (hidx : pairArcIndex A S.col.D.pair (l, side) = (S.col.D.pair k).secondDisc) :
    yA.1 ∉ swarmW04HStripDiffeo S.col l side ''
      {w : Euc 2 | |w 0| ≤ 1 / 4 + S.δ_s l side ∧ |w 1| ≤ S.δ_s l side} := by
  let zA : Euc4 := euc2ProdToEuc4 (0, swarmMeridianNormalA)
  have hzA_core : swarmModelMeridianA.core ⟨0, mem_closedBall_self zero_le_one⟩ = zA := by
    rw [swarmModelMeridianA_core_apply]; simp [zA, swarmDiskShift2D]
  have hzA4 : zA ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (hzA_core ▸ swarmModelMeridianA_framing_subset_ball2
        ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩))
  obtain ⟨hn0_pos, hn0_lt, hn1_pos, hn1_lt⟩ := swarmW12_meridianNormalA_pos
  have hzA_ne0 : zA ≠ 0 := fun h => by
    have : zA 2 = swarmMeridianNormalA 0 := rfl
    rw [h] at this; simp at this; linarith
  have hε0 := (S.itemC k).hε_c_pos
  have hεle := (S.itemC k).hε_c_le
  set sA : ℝ := Real.sqrt (1 - (S.itemC k).ε_c * swarmMeridianNormalA 0)
  set tA : ℝ := (S.itemC k).ε_c * swarmMeridianNormalA 1
  have hrad_nn : 0 ≤ 1 - (S.itemC k).ε_c * swarmMeridianNormalA 0 := by nlinarith
  have hsA_le1 : |sA| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (by nlinarith)
  have htA_pos : 0 < tA := mul_pos hε0 hn1_pos
  have htA_lt_2ε : tA < 2 * (S.itemC k).ε_c := by nlinarith
  let wA : Euc 2 := mkEuc2 (sA / 4) tA
  have hwA_box : swarmW04HStripDiffeo S.col k false wA ∈ swarmW04HStripOpenBox S.col k false := by
    refine ⟨wA, ⟨?_, ?_⟩, rfl⟩
    · change |sA / 4| < _
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [S.col.D.stripMargin_pos k false]
    · change |tA| < _
      rw [abs_of_pos htA_pos]
      exact lt_trans htA_lt_2ε (S.h2ε_lt_margin k false)
  let uA : ClosedD2 := ⟨swarmW04HStripDiffeo S.col k false wA,
    Metric.ball_subset_closedBall (swarmW04HStripOpenBox_subset_openD2 S.col k false hwA_box)⟩
  have huA_eq : (A.F (S.col.D.pair k).secondDisc).core uA =
      (S.itemC k).cornerChart.chart.scaledEmbed zA := by
    rw [(S.itemC k).corner_scaledEmbed_eq zA hzA4]
    have hpar : close2CornerEmbedUnit true ((S.itemC k).ε_c • zA) =
        parabSheetG (WithLp.toLp 2 ![tA, sA]) := by
      apply euc4_ext
      · rfl
      · change (1 : ℝ) * Real.sqrt (1 - ((S.itemC k).ε_c * 0 + (S.itemC k).ε_c * swarmMeridianNormalA 0)) = sA
        simp [sA]
      · change (S.itemC k).ε_c * swarmMeridianNormalA 0 - (S.itemC k).ε_c * 0 = 1 - sA ^ 2
        rw [Real.sq_sqrt hrad_nn]; ring
      · change (S.itemC k).ε_c * 0 = 0; ring
    rw [hpar]
    have hsh := swarmW04H_strip_sheet_eq S.col k false (w := wA)
      (by change |4 * (sA / 4)| ≤ _; rw [show 4 * (sA / 4) = sA by ring]; linarith [S.col.ρ_c_pos k])
      (by change |tA| < _; rw [abs_of_pos htA_pos]; exact lt_trans htA_lt_2ε (S.h2ε_lt_ρc k))
    simp only [Bool.false_eq_true, ↓reduceIte, pairArcIndex] at hsh
    have hwA_simp : (WithLp.toLp 2 ![wA 1, 4 * wA 0] : Euc 2) = WithLp.toLp 2 ![tA, sA] := by
      ext j; fin_cases j <;> simp [wA, mkEuc2]; ring
    rw [hwA_simp] at hsh
    exact ((A.F (S.col.D.pair k).secondDisc).extMap_eq
      (uA, ⟨0, mem_closedBall_self zero_le_one⟩)).symm.trans hsh.symm
  have hyA_eq : yA = uA := swarmW12_unique_disc_pt_of_corner S k hzA4 hzA_ne0 hyA huA_eq
  rw [hyA_eq]
  rintro ⟨w, ⟨hw0, hw1⟩, hEq⟩
  by_cases hls : (l, side) = (k, false)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hls
    have hw_eq : w = wA := (swarmW04HStripDiffeo S.col l false).injective hEq
    have h1 := congrArg (fun p : Euc 2 => p 1) hw_eq
    change w 1 = tA at h1
    rw [h1, abs_of_pos htA_pos] at hw1
    linarith [S.hδ_s_lt_merA l]
  · have hδlt : S.δ_s l side < S.col.D.stripMargin l side / 2 := S.hδ_s_lt l side
    have hmem_ls : uA.1 ∈ swarmW04HStripOpenBox S.col l side :=
      ⟨w, ⟨lt_of_le_of_lt hw0 (by linarith only [hδlt]),
           lt_of_le_of_lt hw1 hδlt⟩, hEq⟩
    exact Set.disjoint_left.mp (swarmW04HStripOpenBox_disjoint S.col hls hidx) hmem_ls hwA_box

/-- The unique sheet hit `yB` of the canonical B-meridian on `firstDisc k` lies outside every
strip box `(l, side)` on `firstDisc k`. -/
lemma SwarmW12CollarCornerSetup.meridianB_hit_not_mem_stripBox
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (S : SwarmW12CollarCornerSetup A) (k : S.col.D.κ)
    {yB : ClosedD2}
    (hyB : (A.F (S.col.D.pair k).firstDisc).core yB =
      (S.itemC k).cornerChart.chart.scaledEmbed (euc2ProdToEuc4 (swarmMeridianNormalB, 0)))
    (l : S.col.D.κ) (side : Bool)
    (hidx : pairArcIndex A S.col.D.pair (l, side) = (S.col.D.pair k).firstDisc) :
    yB.1 ∉ swarmW04HStripDiffeo S.col l side ''
      {w : Euc 2 | |w 0| ≤ 1 / 4 + S.δ_s l side ∧ |w 1| ≤ S.δ_s l side} := by
  let zB : Euc4 := euc2ProdToEuc4 (swarmMeridianNormalB, 0)
  have hzB_core : swarmModelMeridianB.core ⟨0, mem_closedBall_self zero_le_one⟩ = zB := by
    rw [swarmModelMeridianB_core_apply]; simp [zB, swarmDiskShift2D]
  have hzB4 : zB ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (hzB_core ▸ swarmModelMeridianB_framing_subset_ball2
        ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩))
  obtain ⟨hn0_pos, hn0_lt, hn1_pos, hn1_lt⟩ := swarmW12_meridianNormalB_pos
  have hzB_ne0 : zB ≠ 0 := fun h => by
    have : zB 0 = swarmMeridianNormalB 0 := rfl
    rw [h] at this; simp at this; linarith
  have hε0 := (S.itemC k).hε_c_pos
  have hεle := (S.itemC k).hε_c_le
  set sB : ℝ := Real.sqrt (1 - (S.itemC k).ε_c * swarmMeridianNormalB 0)
  set tB : ℝ := (S.itemC k).ε_c * swarmMeridianNormalB 1
  have hrad_nn : 0 ≤ 1 - (S.itemC k).ε_c * swarmMeridianNormalB 0 := by nlinarith
  have hsB_le1 : |sB| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (by nlinarith)
  have htB_pos : 0 < tB := mul_pos hε0 hn1_pos
  have htB_lt_2ε : tB < 2 * (S.itemC k).ε_c := by nlinarith
  let wB : Euc 2 := mkEuc2 (sB / 4) (if S.col.orient k then -tB else tB)
  have hwB1_abs : |wB 1| = tB := by
    change |if S.col.orient k then -tB else tB| = tB
    cases S.col.orient k <;> simp [abs_of_pos htB_pos]
  have hwB_box : swarmW04HStripDiffeo S.col k true wB ∈ swarmW04HStripOpenBox S.col k true := by
    refine ⟨wB, ⟨?_, ?_⟩, rfl⟩
    · change |sB / 4| < _
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [S.col.D.stripMargin_pos k true]
    · rw [hwB1_abs]; exact lt_trans htB_lt_2ε (S.h2ε_lt_margin k true)
  let uB : ClosedD2 := ⟨swarmW04HStripDiffeo S.col k true wB,
    Metric.ball_subset_closedBall (swarmW04HStripOpenBox_subset_openD2 S.col k true hwB_box)⟩
  have huB_eq : (A.F (S.col.D.pair k).firstDisc).core uB =
      (S.itemC k).cornerChart.chart.scaledEmbed zB := by
    rw [(S.itemC k).corner_scaledEmbed_eq zB hzB4]
    have hpar : close2CornerEmbedUnit true ((S.itemC k).ε_c • zB) =
        parabSheetF (WithLp.toLp 2 ![sB, tB]) := by
      apply euc4_ext
      · change (S.itemC k).ε_c * 0 = 0; ring
      · change (1 : ℝ) * Real.sqrt (1 - ((S.itemC k).ε_c * swarmMeridianNormalB 0 + (S.itemC k).ε_c * 0)) = sB
        simp [sB]
      · change (S.itemC k).ε_c * 0 - (S.itemC k).ε_c * swarmMeridianNormalB 0 = sB ^ 2 - 1
        rw [Real.sq_sqrt hrad_nn]; ring
      · rfl
    rw [hpar]
    have hsh := swarmW04H_strip_sheet_eq S.col k true (w := wB)
      (by change |4 * (sB / 4)| ≤ _; rw [show 4 * (sB / 4) = sB by ring]; linarith [S.col.ρ_c_pos k])
      (by rw [hwB1_abs]; exact lt_trans htB_lt_2ε (S.h2ε_lt_ρc k))
    simp only [↓reduceIte, pairArcIndex] at hsh
    have hwB_simp : (WithLp.toLp 2 ![4 * wB 0, if S.col.orient k then -wB 1 else wB 1] : Euc 2) =
        WithLp.toLp 2 ![sB, tB] := by
      ext j; fin_cases j
      · change 4 * (sB / 4) = sB; ring
      · change (if S.col.orient k then -(if S.col.orient k then -tB else tB)
          else (if S.col.orient k then -tB else tB)) = tB
        cases S.col.orient k <;> simp
    rw [hwB_simp] at hsh
    exact ((A.F (S.col.D.pair k).firstDisc).extMap_eq
      (uB, ⟨0, mem_closedBall_self zero_le_one⟩)).symm.trans hsh.symm
  have hyB_eq : yB = uB := swarmW12_unique_disc_pt_of_corner S k hzB4 hzB_ne0 hyB huB_eq
  rw [hyB_eq]
  rintro ⟨w, ⟨hw0, hw1⟩, hEq⟩
  by_cases hls : (l, side) = (k, true)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hls
    have hw_eq : w = wB := (swarmW04HStripDiffeo S.col l true).injective hEq
    rw [hw_eq, hwB1_abs] at hw1
    linarith [S.hδ_s_lt_merB l]
  · have hδlt : S.δ_s l side < S.col.D.stripMargin l side / 2 := S.hδ_s_lt l side
    have hmem_ls : uB.1 ∈ swarmW04HStripOpenBox S.col l side :=
      ⟨w, ⟨lt_of_le_of_lt hw0 (by linarith only [hδlt]),
           lt_of_le_of_lt hw1 hδlt⟩, hEq⟩
    exact Set.disjoint_left.mp (swarmW04HStripOpenBox_disjoint S.col hls hidx) hmem_ls hwB_box

set_option maxHeartbeats 1200000 in
/-- **Unconditional existence of `SwarmW12CollarCornerSetup A`**. -/
theorem swarmW12_exists_collarCornerSetup
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    Nonempty (SwarmW12CollarCornerSetup A) := by
  classical
  have : CompactSpace StandardHandle := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    infer_instance
  obtain ⟨C⟩ := swarmW04H2_exists_cleanCrossFamily A
  let F := C.F
  -- Step 1: Pre-Clifford `fam_big` and core `G'–G'` filling data `Gfill` in `M \ O_big`
  let fb := swarmW10_build_close2Family_of_wholeFamily F
    (fun _ => 1) (fun _ => 1) (fun _ => zero_lt_one) (fun _ => zero_lt_one)
  let fam_big := fb.1
  obtain ⟨hD_big, _, _, hρ_big, hΦ_big, hW_big, _, _⟩ := fb.2
  obtain ⟨Gfill⟩ := swarmW10_exists_coreG'FillingData A fam_big
  obtain ⟨D_ne_fine, D_self_fine, Z_fine, hD_ne_f_bdy, hD_self_f_bdy, hD_ne_f_sm, hD_self_f_sm,
    hZf_cl, hZf_av, hD_ne_f_sub, hD_self_f_sub⟩ :=
    swarmW12_exists_fine_core_fillings A fam_big Gfill
  -- Step 2: Collar nesting radii `r_sub k` into `fam_big`
  have hr_sub_ex : ∀ k : F.D.κ, ∃ r_sub : ℝ, 0 < r_sub ∧
      Metric.thickening r_sub parabLensBdry4D ⊆
        close2CollarEmbed (fam_big.item (hD_big.symm ▸ k)).r_e '' boostAnnulusBox := fun k =>
    swarmW10_exists_thickening_subset_bigCollarHalf
      (fam_big.item (hD_big.symm ▸ k)).hr_e_pos (fam_big.item (hD_big.symm ▸ k)).hr_e_le
  choose r_sub hr_sub_pos hr_sub_incl using hr_sub_ex
  -- Step 3: Pullback & foreign-lens margins on `C`
  obtain ⟨ρ_inj, δ_own, δ_for, hρi0, hρit, hρij, hδo0, hδol, hδf0, hδfl, hpb, hfd⟩ :=
    swarmW12_exists_margins C
  -- Step 4: Per-pair base `Close2CollarCornerItem`
  have hitem0_ex : ∀ k : F.D.κ,
      Nonempty (Close2CollarCornerItem F.D k (F.N k) (F.ρ_c k) (F.Φ_col k) (F.W k)) := fun k => by
    let r₀ : ℝ := min (F.ρ_cl k / 4) (1 / 4)
    have hr₀0 : 0 < r₀ := lt_min (by linarith [F.ρ_cl_pos k]) (by norm_num)
    have hr₀4 : r₀ ≤ 1 / 4 := min_le_right _ _
    have hOpen_cl : boostParabOpen r₀ (1 / 4) ⊆ Metric.thickening (F.ρ_cl k) parabLensBdry4D :=
      (boostParabOpen_subset_thickening hr₀0 hr₀4 (by norm_num) le_rfl).trans
        (Metric.thickening_mono (by have := min_le_left (F.ρ_cl k / 4) (1 / 4 : ℝ); linarith) _)
    exact exists_close2CollarCornerItem F.D k (F.orient k) (F.W k)
      (F.N_small k) (F.N_avoid k) (F.ρ_c_pos k) (F.ρ_c_lt k)
      (F.Φ_smooth k) (F.Φ_inj k) (F.Φ_bij k) (F.Φ_sub k) (F.Φ_F k) (F.Φ_G k)
      hr₀0 hr₀4 (hOpen_cl.trans (Metric.thickening_mono (F.ρ_cl_le k) _))
      (fun x hx => F.clean_sheets k x (hOpen_cl hx))
  let item0 : ∀ k, Close2CollarCornerItem F.D k (F.N k) (F.ρ_c k) (F.Φ_col k) (F.W k) :=
    fun k => Classical.choice (hitem0_ex k)
  -- Step 5: Corner-chart scale `ε_Z k` avoiding closed `Gfill.Z_core ∪ Z_fine`
  have hεZ_ex : ∀ k : F.D.κ, ∃ εZ : ℝ, 0 < εZ ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ min εZ (1 / 64) →
        ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
          F.Φ_col k (close2CornerEmbedUnit true (ε • z)) ∉ Gfill.Z_core ∪ Z_fine := by
    intro k
    let p0 : Euc4 := mkEuc4 0 1 0 0
    have hp0_b : p0 ∈ parabLensBdry4D := ⟨rfl, rfl, by simp [p0, mkEuc4], Or.inl (by simp [p0, mkEuc4])⟩
    have hp0_notZ : F.Φ_col k p0 ∉ Gfill.Z_core ∪ Z_fine := by
      have hmem : F.Φ_col k p0 ∈ Gfill.O_big := by
        rw [Gfill.O_big_def]
        dsimp only [p0]
        rw [show (1 : ℝ) = if true then 1 else -1 from rfl, swarmW12_corner_pt_eq F k true]
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨_, _, rfl⟩))
      rintro (hz | hz)
      · exact Set.disjoint_left.mp Gfill.Z_core_avoid_O_big hz hmem
      · exact Set.disjoint_left.mp hZf_av hz hmem
    have hV_open : IsOpen (Metric.thickening (F.ρ_c k) parabLensBdry4D ∩
        F.Φ_col k ⁻¹' (Gfill.Z_core ∪ Z_fine)ᶜ) :=
      (F.Φ_smooth k).continuousOn.isOpen_inter_preimage
        Metric.isOpen_thickening (Gfill.Z_core_closed.union hZf_cl).isOpen_compl
    have hp0_V : p0 ∈ Metric.thickening (F.ρ_c k) parabLensBdry4D ∩
        F.Φ_col k ⁻¹' (Gfill.Z_core ∪ Z_fine)ᶜ :=
      ⟨Metric.self_subset_thickening (F.ρ_c_pos k) parabLensBdry4D hp0_b, hp0_notZ⟩
    have hcont : ContinuousAt (close2CornerEmbedUnit true) 0 :=
      (contDiffOn_close2CornerEmbedUnit true).continuousOn.continuousAt
        (isOpen_close2CornerUnitDom.mem_nhds
          (ball_half_subset_close2CornerUnitDom (mem_ball_self (by norm_num))))
    have hnhds : close2CornerEmbedUnit true ⁻¹'
        (Metric.thickening (F.ρ_c k) parabLensBdry4D ∩
          F.Φ_col k ⁻¹' (Gfill.Z_core ∪ Z_fine)ᶜ) ∈ 𝓝 (0 : Euc4) :=
      hcont.preimage_mem_nhds (by rw [close2CornerEmbedUnit_zero]; exact hV_open.mem_nhds hp0_V)
    obtain ⟨ρZ, hρZ_pos, hρZ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨ρZ / 5, by positivity, fun ε hε0 hεle z hz4 => ?_⟩
    have hεz_mem : ε • z ∈ Metric.ball (0 : Euc4) ρZ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
      have hz' := mem_closedBall_zero_iff.mp hz4
      have hε1 : ε ≤ ρZ / 5 := hεle.trans (min_le_left _ _)
      nlinarith [norm_nonneg z]
    exact (hρZ_sub hεz_mem).2
  choose εZ hεZ_pos hεZ_spec using hεZ_ex
  -- Step 6: Shrunk corner charts `itemC k`
  let ε_max (k : F.D.κ) : ℝ :=
    min (ρ_inj k / 16) (min (εZ k) (min (C.r_top k / 16) (min (δ_own k / 16) (min (δ_for k / 16)
      (min (F.ρ_cl k / 16) (min (F.c k / 16) (min (F.ρ_c k / 16)
        (min (F.D.stripMargin k false / 8) (F.D.stripMargin k true / 8)))))))))
  have hε_max_pos : ∀ k, 0 < ε_max k := fun k =>
    lt_min (by linarith [hρi0 k]) (lt_min (hεZ_pos k) (lt_min (by linarith [C.hrtop_pos k])
      (lt_min (by linarith [hδo0 k]) (lt_min (by linarith [hδf0 k])
        (lt_min (by linarith [F.ρ_cl_pos k]) (lt_min (by linarith [F.c_pos k])
          (lt_min (by linarith [F.ρ_c_pos k])
            (lt_min (by linarith [F.D.stripMargin_pos k false])
              (by linarith [F.D.stripMargin_pos k true])))))))))
  have hitemC_ex : ∀ k, ∃ ic : Close2CollarCornerItem F.D k (F.N k) (F.ρ_c k) (F.Φ_col k) (F.W k),
      ic.ε_c ≤ ε_max k := fun k => by
    obtain ⟨ic, hε, _⟩ := swarmW10_shrink_close2CollarCornerItem F k (item0 k)
      (hε_max_pos k) zero_lt_one
    exact ⟨ic, hε.trans (min_le_right _ _)⟩
  choose itemC hitemC_le using hitemC_ex
  -- Step 7: Strip-ellipse widths `δ_s k side` avoiding `Gfill.x₀` and meridian A/B hits
  have hδs_ex : ∀ (k : F.D.κ) (side : Bool), ∃ d : ℝ,
      0 < d ∧ d < F.D.stripMargin k side / 2 ∧
      (side = false → d < (itemC k).ε_c * swarmMeridianNormalA 1) ∧
      (side = true → d < (itemC k).ε_c * swarmMeridianNormalB 1) ∧
      (Gfill.x₀ (pairArcIndex A F.D.pair (k, side))).1 ∉
        ((Homeomorph.addRight (mkEuc2 0 (F.D.stripY k side))).trans (F.D.stripMap k side)) ''
          {w : Euc 2 | |w 0| ≤ 1 / 4 + d ∧ |w 1| ≤ d} := by
    intro k side
    let Ψ : Euc 2 ≃ₜ Euc 2 :=
      (Homeomorph.addRight (mkEuc2 0 (F.D.stripY k side))).trans (F.D.stripMap k side)
    let i := pairArcIndex A F.D.pair (k, side)
    have hx₀_off : ¬(|(Ψ.symm (Gfill.x₀ i).1) 0| ≤ 1 / 4 ∧ (Ψ.symm (Gfill.x₀ i).1) 1 = 0) := by
      rintro ⟨hw0, hw1⟩
      let w := Ψ.symm (Gfill.x₀ i).1
      have hΨw : Ψ w = (Gfill.x₀ i).1 := Ψ.apply_symm_apply _
      have hΨ_app : Ψ w = F.D.stripMap k side (mkEuc2 (w 0) (F.D.stripY k side + w 1)) := by
        change F.D.stripMap k side (w + mkEuc2 0 (F.D.stripY k side)) = _
        congr 1; ext j; fin_cases j <;> simp [mkEuc2, add_comm]
      have hmem_Nk : (A.F i).core (Gfill.x₀ i) ∈ F.N k := by
        cases side
        · have hG := F.Φ_G k 0 (4 * w 0) (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [F.ρ_c_pos k])
            (by rw [abs_zero]; positivity [F.ρ_c_pos k])
          have hpar_b : parabSheetG (WithLp.toLp 2 ![0, 4 * w 0]) ∈ parabLensBdry4D := by
            refine ⟨by simp [parabSheetG], by simp [parabSheetG], ?_, Or.inr (by simp [parabSheetG])⟩
            change |4 * w 0| ≤ 1; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
          have heq_base : F.D.secondStripBase k (WithLp.toLp 2 ![0, 4 * w 0]) = (Gfill.x₀ i).1 := by
            rw [← hΨw, hΨ_app, hw1, add_zero]
            exact congrArg (F.D.stripMap k false) (by ext j; fin_cases j <;> simp [stage3ArcAffine, mkEuc2])
          have hcore_eq : F.Φ_col k (parabSheetG (WithLp.toLp 2 ![0, 4 * w 0])) =
              (A.F i).core (Gfill.x₀ i) := by
            rw [hG]
            have hz : (WithLp.toLp 2 ![(0 : ℝ), 4 * w 0, 0, 0] : Euc4) =
                euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), 4 * w 0], 0) := by
              ext j; fin_cases j <;> rfl
            unfold Stage3DiscWhitneyArcs_A4.secondStripMap stage3StripBaseLift
            rw [hz]; simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
            rw [show (F.D.pair k).secondDisc = i from rfl, heq_base]
            exact (A.F i).extMap_eq (Gfill.x₀ i, ⟨0, mem_closedBall_self zero_le_one⟩)
          rw [← hcore_eq]
          exact interior_subset (F.Φ_sub k ⟨_, Metric.self_subset_thickening (F.ρ_c_pos k) _ hpar_b, rfl⟩)
        · have hF := F.Φ_F k (4 * w 0) 0 (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [F.ρ_c_pos k])
            (by rw [abs_zero]; positivity [F.ρ_c_pos k])
          have hpar_b : parabSheetF (WithLp.toLp 2 ![4 * w 0, 0]) ∈ parabLensBdry4D := by
            refine ⟨by simp [parabSheetF], by simp [parabSheetF], ?_, Or.inl (by simp [parabSheetF])⟩
            change |4 * w 0| ≤ 1; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
          have hfl : flipEuc2 (F.orient k) (WithLp.toLp 2 ![4 * w 0, (0 : ℝ)]) =
              WithLp.toLp 2 ![4 * w 0, (0 : ℝ)] := by
            cases F.orient k <;> (ext j; fin_cases j <;> simp [flipEuc2])
          have heq_base : F.D.firstStripBase k (flipEuc2 (F.orient k) (WithLp.toLp 2 ![4 * w 0, 0])) =
              (Gfill.x₀ i).1 := by
            rw [hfl, ← hΨw, hΨ_app, hw1, add_zero]
            exact congrArg (F.D.stripMap k true) (by ext j; fin_cases j <;> simp [stage3ArcAffine, mkEuc2])
          have hcore_eq : F.Φ_col k (parabSheetF (WithLp.toLp 2 ![4 * w 0, 0])) =
              (A.F i).core (Gfill.x₀ i) := by
            rw [hF]
            have hz : (WithLp.toLp 2 ![4 * w 0, (0 : ℝ), 0, 0] : Euc4) =
                euc2ProdToEuc4 (WithLp.toLp 2 ![4 * w 0, (0 : ℝ)], 0) := by
              ext j; fin_cases j <;> rfl
            unfold Stage3DiscWhitneyArcs_A4.orientedFirstStripMap Stage3DiscWhitneyArcs_A4.firstStripMap
              stage3StripBaseLift
            rw [hz]; simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
            rw [show (F.D.pair k).firstDisc = i from rfl, heq_base]
            exact (A.F i).extMap_eq (Gfill.x₀ i, ⟨0, mem_closedBall_self zero_le_one⟩)
          rw [← hcore_eq]
          exact interior_subset (F.Φ_sub k ⟨_, Metric.self_subset_thickening (F.ρ_c_pos k) _ hpar_b, rfl⟩)
      exact Set.disjoint_left.mp (F.N_avoid k) hmem_Nk
        (Or.inr (mem_iUnion.mpr ⟨i, Gfill.u₀ i, (Gfill.hit₀ i).symm⟩))
    obtain ⟨d0, hd0_pos, hd0_lt, hd0_av⟩ := swarmW10_exists_strip_delta_avoid_finite
      Ψ (F.D.stripMargin_pos k side) (Set.finite_singleton (Gfill.x₀ i).1)
      (fun p hp => by rw [Set.mem_singleton_iff.mp hp]; exact hx₀_off)
    let bound : ℝ := if side then (itemC k).ε_c * swarmMeridianNormalB 1 / 2
      else (itemC k).ε_c * swarmMeridianNormalA 1 / 2
    have hbound_pos : 0 < bound := by
      cases side
      · exact div_pos (mul_pos (itemC k).hε_c_pos swarmW12_meridianNormalA_pos.2.2.1) (by norm_num)
      · exact div_pos (mul_pos (itemC k).hε_c_pos swarmW12_meridianNormalB_pos.2.2.1) (by norm_num)
    let d := min d0 bound
    refine ⟨d, lt_min hd0_pos hbound_pos, lt_of_le_of_lt (min_le_left _ _) hd0_lt,
      fun hs => lt_of_le_of_lt (min_le_right _ _) (by
        simp only [bound, hs, Bool.false_eq_true, ↓reduceIte]
        linarith [mul_pos (itemC k).hε_c_pos swarmW12_meridianNormalA_pos.2.2.1]),
      fun hs => lt_of_le_of_lt (min_le_right _ _) (by
        simp only [bound, hs, ↓reduceIte]
        linarith [mul_pos (itemC k).hε_c_pos swarmW12_meridianNormalB_pos.2.2.1]),
      fun hmem => hd0_av _ (mem_singleton _) ?_⟩
    obtain ⟨w, ⟨hw0, hw1⟩, hEq⟩ := hmem
    exact ⟨w, ⟨hw0.trans (by linarith [min_le_left d0 bound]),
      hw1.trans (min_le_left d0 bound)⟩, hEq⟩
  choose δ_s hδs_pos hδs_lt hδs_mA hδs_mB hδs_dual using hδs_ex
  -- Step 8: Model meridian/tubNhd thickening separation `δ_model k` + safe twist radius `ρ_tw_safe k`
  have htw_ex : ∀ k : F.D.κ, ∃ (δ_mod ρt : ℝ),
      0 < δ_mod ∧ 0 < ρt ∧ ρt ≤ ρ_inj k ∧
      Disjoint (Metric.thickening δ_mod parabLensBdry4D)
        ((fun z => close2CornerEmbedUnit true ((itemC k).ε_c • z)) ''
          DiffTop.cliffordTubularNhd 1) ∧
      Disjoint (Metric.thickening δ_mod parabLensBdry4D)
        ((fun z => close2CornerEmbedUnit true ((itemC k).ε_c • z)) ''
          Set.range swarmModelMeridianA.framing) ∧
      Disjoint (Metric.thickening δ_mod parabLensBdry4D)
        ((fun z => close2CornerEmbedUnit true ((itemC k).ε_c • z)) ''
          Set.range swarmModelMeridianB.framing) ∧
      Set.MapsTo (topTwistDiffeo (F.W k).m) (Metric.thickening ρt parabLensBdry4D)
        (Metric.thickening δ_mod parabLensBdry4D) ∧
      Set.MapsTo (topTwistDiffeo (F.W k).m) (Metric.thickening ρt parabLensBdry4D)
        (Metric.thickening (δ_own k) parabLensBdry4D) ∧
      Set.MapsTo (topTwistDiffeo (F.W k).m) (Metric.thickening ρt parabLensBdry4D)
        (Metric.thickening (δ_for k) parabLensBdry4D) ∧
      Set.MapsTo (topTwistDiffeo (F.W k).m) (Metric.thickening ρt parabLensBdry4D)
        (Metric.thickening (F.ρ_cl k) parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρt parabLensBdry4D,
        topTwistDiffeo (-(F.W k).m) (topTwistDiffeo (F.W k).m z) = z) := by
    intro k
    let φ : Euc4 → Euc4 := fun z => close2CornerEmbedUnit true ((itemC k).ε_c • z)
    have hφ_cont : ContinuousOn φ (Metric.closedBall (0 : Euc4) 4) :=
      (contDiffOn_close2CornerEmbedUnit true).continuousOn.comp
        (continuous_const_smul (itemC k).ε_c).continuousOn
        (fun z hz => ball_half_subset_close2CornerUnitDom
          (scaled_closedBall4_subset_ball_half (itemC k).hε_c_pos
            (by linarith [(itemC k).hε_c_le]) hz))
    have hA_sub4 : Set.range swarmModelMeridianA.framing ⊆ Metric.closedBall (0 : Euc4) 4 :=
      swarmModelMeridianA_framing_subset_ball2.trans
        ((Metric.ball_subset_ball (by norm_num)).trans Metric.ball_subset_closedBall)
    have hB_sub4 : Set.range swarmModelMeridianB.framing ⊆ Metric.closedBall (0 : Euc4) 4 :=
      swarmModelMeridianB_framing_subset_ball2.trans
        ((Metric.ball_subset_ball (by norm_num)).trans Metric.ball_subset_closedBall)
    have hKA_cpt : IsCompact (φ '' Set.range swarmModelMeridianA.framing) :=
      (isCompact_range swarmModelMeridianA.framing.continuous).image_of_continuousOn
        (hφ_cont.mono hA_sub4)
    have hKB_cpt : IsCompact (φ '' Set.range swarmModelMeridianB.framing) :=
      (isCompact_range swarmModelMeridianB.framing.continuous).image_of_continuousOn
        (hφ_cont.mono hB_sub4)
    have hsub_compl : parabLensBdry4D ⊆ (φ '' Set.range swarmModelMeridianA.framing ∪
        φ '' Set.range swarmModelMeridianB.framing)ᶜ := by
      intro q hq hmem
      rcases hmem with ⟨_, ⟨p, rfl⟩, hEq⟩ | ⟨_, ⟨p, rfl⟩, hEq⟩
      · have h0 := congrArg (fun x : Euc4 => x 0) hEq
        change (itemC k).ε_c * (swarmModelMeridianA.framing p) 3 = q 0 at h0
        rw [hq.1] at h0
        linarith [mul_pos (itemC k).hε_c_pos (swarmModelMeridianA_framing_pos p).2]
      · have h3 := congrArg (fun x : Euc4 => x 3) hEq
        change (itemC k).ε_c * (swarmModelMeridianB.framing p) 1 = q 3 at h3
        rw [hq.2.1] at h3
        linarith [mul_pos (itemC k).hε_c_pos (swarmModelMeridianB_framing_pos p).2]
    obtain ⟨δ_mer, hδ_mer0, hδ_mer_sub⟩ := isCompact_parabLensBdry4D.exists_thickening_subset_open
      (hKA_cpt.union hKB_cpt).isClosed.isOpen_compl hsub_compl
    let δ_mod : ℝ := min δ_mer ((itemC k).ε_c / 16)
    have hδ_mod0 : 0 < δ_mod := lt_min hδ_mer0 (by linarith [(itemC k).hε_c_pos])
    have hdisj_tub : Disjoint (Metric.thickening δ_mod parabLensBdry4D)
        (φ '' DiffTop.cliffordTubularNhd 1) := by
      have ht := (close2CornerEmbedUnit_tubNhd_disjoint_thickening true (itemC k).hε_c_pos
        (by linarith [(itemC k).hε_c_le]) (r_e := δ_mod)
        (lt_of_le_of_lt (min_le_right _ _) (by linarith [(itemC k).hε_c_pos]))).symm
      exact ht.mono_right (by rintro _ ⟨z, hz, rfl⟩; exact ⟨(itemC k).ε_c • z, ⟨z, hz, rfl⟩, rfl⟩)
    have hdisj_A : Disjoint (Metric.thickening δ_mod parabLensBdry4D)
        (φ '' Set.range swarmModelMeridianA.framing) :=
      Set.disjoint_left.mpr fun x hx hA =>
        hδ_mer_sub (Metric.thickening_mono (min_le_left _ _) _ hx) (Or.inl hA)
    have hdisj_B : Disjoint (Metric.thickening δ_mod parabLensBdry4D)
        (φ '' Set.range swarmModelMeridianB.framing) :=
      Set.disjoint_left.mpr fun x hx hB =>
        hδ_mer_sub (Metric.thickening_mono (min_le_left _ _) _ hx) (Or.inr hB)
    let δs : ℝ := min δ_mod (min (δ_own k) (min (δ_for k) (min (F.ρ_cl k) (1 / 8))))
    have hδs0 : 0 < δs := lt_min hδ_mod0 (lt_min (hδo0 k) (lt_min (hδf0 k)
      (lt_min (F.ρ_cl_pos k) (by norm_num))))
    have hδs4 : δs < 1 / 4 := lt_of_le_of_lt
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))) (by norm_num)
    obtain ⟨ρ0, hρ0_pos, _, hm, hi, _⟩ := topTwistDiffeo_inv_on_thickening (F.W k).m hδs0 hδs4
    let ρt : ℝ := min ρ0 (ρ_inj k)
    refine ⟨δ_mod, ρt, hδ_mod0, lt_min hρ0_pos (hρi0 k), min_le_right _ _,
      hdisj_tub, hdisj_A, hdisj_B,
      fun z hz => Metric.thickening_mono (min_le_left _ _) _
        (hm ⟨z, Metric.thickening_mono (min_le_left _ _) _ hz, rfl⟩),
      fun z hz => Metric.thickening_mono ((min_le_right _ _).trans (min_le_left _ _)) _
        (hm ⟨z, Metric.thickening_mono (min_le_left _ _) _ hz, rfl⟩),
      fun z hz => Metric.thickening_mono
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) _
        (hm ⟨z, Metric.thickening_mono (min_le_left _ _) _ hz, rfl⟩),
      fun z hz => Metric.thickening_mono
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _)))) _
        (hm ⟨z, Metric.thickening_mono (min_le_left _ _) _ hz, rfl⟩),
      fun z hz => hi z (Metric.thickening_mono (min_le_left _ _) _ hz)⟩
  choose δ_mod ρ_tw_safe hδ_mod0 hρt0 hρt_inj hdisj_tub hdisj_A hdisj_B
    htw_mod htw_own htw_for htw_cl htw_inv using htw_ex
  -- Step 9: Shrunk outer collars `itemR k`
  let r_sq (k : F.D.κ) (s : Bool) : ℝ :=
    Real.sqrt ((δ_s k s) ^ 3 / (2 * (1 / 4 + δ_s k s)))
  have hr_sq_pos : ∀ k s, 0 < r_sq k s := fun k s =>
    Real.sqrt_pos.mpr (div_pos (pow_pos (hδs_pos k s) 3) (by linarith [hδs_pos k s]))
  let r_max (k : F.D.κ) : ℝ :=
    min ((itemC k).ε_c / 16) (min (r_sub k) (min (C.r_top k) (min (ρ_tw_safe k)
      (min (F.ρ_c k / 8) (min (F.D.stripMargin k false / 4) (min (F.D.stripMargin k true / 4)
        (min (δ_s k false / 2) (min (δ_s k true / 2)
          (min (r_sq k false) (r_sq k true))))))))))
  have hr_max_pos : ∀ k, 0 < r_max k := fun k =>
    lt_min (by linarith [(itemC k).hε_c_pos]) (lt_min (hr_sub_pos k)
      (lt_min (C.hrtop_pos k) (lt_min (hρt0 k) (lt_min (by linarith [F.ρ_c_pos k])
        (lt_min (by linarith [F.D.stripMargin_pos k false])
          (lt_min (by linarith [F.D.stripMargin_pos k true])
            (lt_min (by linarith [hδs_pos k false]) (lt_min (by linarith [hδs_pos k true])
              (lt_min (hr_sq_pos k false) (hr_sq_pos k true))))))))))
  have hitemR_ex : ∀ k, ∃ ir : Close2CollarCornerItem F.D k (F.N k) (F.ρ_c k) (F.Φ_col k) (F.W k),
      ir.r_e ≤ r_max k := fun k => by
    obtain ⟨ir, _, hr⟩ := swarmW10_shrink_close2CollarCornerItem F k (item0 k)
      zero_lt_one (hr_max_pos k)
    exact ⟨ir, hr.trans (min_le_right _ _)⟩
  choose itemR hitemR_le using hitemR_ex
  have h16ε_ρcl : ∀ k, 16 * (itemC k).ε_c ≤ F.ρ_cl k := fun k => by
    have h := (hitemC_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))))))
    linarith
  have hre_tw : ∀ k, (itemR k).r_e ≤ ρ_tw_safe k := fun k =>
    (hitemR_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hcol_disj_aux : ∀ (k : F.D.κ) (S_mod : Set Euc4),
      S_mod ⊆ Metric.closedBall (0 : Euc4) 4 →
      Disjoint (Metric.thickening (δ_mod k) parabLensBdry4D)
        ((fun z => close2CornerEmbedUnit true ((itemC k).ε_c • z)) '' S_mod) →
      Disjoint ((itemR k).collarExt '' close2CollarDomain)
        ((itemC k).cornerChart.chart.scaledEmbed '' S_mod) := by
    intro k S_mod hS4 hdisj
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨z, hz, hEq⟩
    rw [(itemR k).collarExt_def x, (itemC k).corner_scaledEmbed_eq z (hS4 hz)] at hEq
    have hx_th : close2CollarEmbed (itemR k).r_e x ∈
        Metric.thickening (ρ_tw_safe k) parabLensBdry4D :=
      Metric.thickening_mono (hre_tw k) _
        (close2CollarEmbed_mem_thickening (itemR k).hr_e_pos (itemR k).hr_e_le hx)
    have hbd := close2CornerEmbedUnit_scaled_bounds true (itemC k).hε_c_pos (itemC k).hε_c_le
      (Metric.closedBall_subset_closedBall (by norm_num) (hS4 hz))
    have hinj := F.Φ_inj k
      (Metric.thickening_mono (F.ρ_cl_le k) _ (htw_cl k hx_th))
      (Metric.thickening_mono ((h16ε_ρcl k).trans (F.ρ_cl_le k)) _ hbd.2.1) hEq.symm
    exact Set.disjoint_left.mp hdisj (htw_mod k hx_th) ⟨z, hz, hinj.symm⟩
  refine ⟨{
    C := C
    fam_big := fam_big
    Gfill := Gfill
    itemC := itemC
    itemR := itemR
    excision := swarmW12_build_excision_gen F.N F.ρ_c F.Φ_col F.W F.N_lf F.N_pw F.N_small
      itemR η_fill (p1aPreparedDiscWhitneyLoopRadius_le_excision η_fill)
    ρ_inj := ρ_inj
    δ_own := δ_own
    δ_for := δ_for
    ρ_tw_safe := ρ_tw_safe
    δ_s := δ_s
    hρ_inj_pos := hρi0
    hρ_inj_le_top := hρit
    htw_inj_big := hρij
    htw_safe_own := htw_own
    htw_safe_for := htw_for
    htw_safe_cl := htw_cl
    htw_safe_inv := htw_inv
    hρ_tw_le_inj := hρt_inj
    hOwn_pullback := hpb
    hFor_disj := hfd
    h16ε_le_rtop := fun k => by
      have h := (hitemC_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))); linarith
    h16ε_le_ρinj := fun k => by
      have h := (hitemC_le k).trans (min_le_left _ _); linarith
    h16ε_le_own := fun k => by
      have h := (hitemC_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))); linarith
    h16ε_le_for := fun k => by
      have h := (hitemC_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))); linarith
    h16ε_le_ρcl := h16ε_ρcl
    h16ε_le_c := fun k => by
      have h := (hitemC_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))))); linarith
    h2ε_lt_ρc := fun k => by
      have h := (hitemC_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))); linarith [F.ρ_c_pos k]
    h2ε_lt_margin := fun k side => by
      have htail := (hitemC_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))))
      cases side
      · linarith [htail.trans (min_le_left _ _), F.D.stripMargin_pos k false]
      · linarith [htail.trans (min_le_right _ _), F.D.stripMargin_pos k true]
    D_ne_fine := D_ne_fine
    D_self_fine := D_self_fine
    D_ne_fine_bdy := hD_ne_f_bdy
    D_self_fine_bdy := hD_self_f_bdy
    D_ne_fine_sm := hD_ne_f_sm
    D_self_fine_sm := hD_self_f_sm
    Z_fine := Z_fine
    Z_fine_closed := hZf_cl
    Z_fine_avoid_O_big := hZf_av
    D_ne_fine_sub := hD_ne_f_sub
    D_self_fine_sub := hD_self_f_sub
    hcorner_avoid_Zcore := fun k => by
      rw [Set.disjoint_left]
      rintro _ ⟨z, hz4, rfl⟩ hZ
      rw [(itemC k).corner_scaledEmbed_eq z hz4] at hZ
      exact hεZ_spec k (itemC k).ε_c (itemC k).hε_c_pos
        (le_min ((hitemC_le k).trans ((min_le_right _ _).trans (min_le_left _ _)))
          (itemC k).hε_c_le) z hz4 (Or.inl hZ)
    hcorner_avoid_Zfine := fun k => by
      rw [Set.disjoint_left]
      rintro _ ⟨z, hz4, rfl⟩ hZ
      rw [(itemC k).corner_scaledEmbed_eq z hz4] at hZ
      exact hεZ_spec k (itemC k).ε_c (itemC k).hε_c_pos
        (le_min ((hitemC_le k).trans ((min_le_right _ _).trans (min_le_left _ _)))
          (itemC k).hε_c_le) z hz4 (Or.inr hZ)
    hr_e_lt_corner := fun k => by
      have h := (hitemR_le k).trans (min_le_left _ _); linarith [(itemC k).hε_c_pos]
    hr_e_le_rtop := fun k =>
      (hitemR_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    hr_e_le_tw := hre_tw
    hr_e_lt_ρc := fun k => by
      have h := (hitemR_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      linarith [F.ρ_c_pos k]
    hr_e_lt_margin := fun k side => by
      have htail := (hitemR_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
      cases side
      · linarith [htail.trans (min_le_left _ _), F.D.stripMargin_pos k false]
      · linarith [htail.trans ((min_le_right _ _).trans (min_le_left _ _)),
          F.D.stripMargin_pos k true]
    hcol_sub_big := fun k => by
      rintro _ ⟨p, hp, rfl⟩
      rw [Gfill.O_big_def]
      right; refine mem_iUnion.mpr ⟨hD_big.symm ▸ k, ?_⟩
      rw [← (itemR k).collarExt_eq p, (itemR k).collarExt_def]
      have hr_le : (itemR k).r_e ≤ r_sub k :=
        (hitemR_le k).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hmem_th : close2CollarEmbed (itemR k).r_e (handleToEuc4 p.1) ∈
          Metric.thickening (r_sub k) parabLensBdry4D :=
        Metric.thickening_mono hr_le _
          (close2CollarEmbed_mem_thickening (itemR k).hr_e_pos (itemR k).hr_e_le
            (outerCollarAnnulus_mem_close2CollarDomain p))
      obtain ⟨y, hy_box, hy_eq⟩ := hr_sub_incl k hmem_th
      let q : outerCollarAnnulus :=
        ⟨(⟨(euc4ToEuc2Prod y).1, mem_closedBall_zero_iff.mpr hy_box.2.1⟩,
          ⟨(euc4ToEuc2Prod y).2, mem_closedBall_zero_iff.mpr hy_box.2.2⟩),
          by change (1 / 4 : ℝ) ≤ ‖(euc4ToEuc2Prod y).1‖; linarith only [hy_box.1]⟩
      refine ⟨q, hy_box.1, ?_⟩
      have hm_eq : (fam_big.W (hD_big.symm ▸ k)).m = (F.W k).m := by
        have h : ∀ {ρ₁ ρ₂ : ℝ} {Φ₁ Φ₂ : Euc4 → M}
            {W₁ : FramedWhitneyDiscOnCollar4D r
              (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill))
              (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ₁ Φ₁}
            {W₂ : FramedWhitneyDiscOnCollar4D r
              (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill))
              (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ₂ Φ₂},
            ρ₁ = ρ₂ → Φ₁ = Φ₂ → HEq W₁ W₂ → W₁.m = W₂.m := by
          intro _ _ _ _ _ _ hρ hΦ hW; subst hρ; subst hΦ; cases hW; rfl
        exact h (hρ_big k) (hΦ_big k) (hW_big k)
      rw [← (fam_big.item (hD_big.symm ▸ k)).collarExt_eq q,
          (fam_big.item (hD_big.symm ▸ k)).collarExt_def,
          show handleToEuc4 q.1 = y from euc2ProdToEuc4_euc4ToEuc2Prod y,
          hy_eq, hm_eq]
      exact congrFun (hΦ_big k) _
    hcollar_disj_tubNhd := fun k => hcol_disj_aux k (DiffTop.cliffordTubularNhd 1)
      (close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall)
      (hdisj_tub k)
    hcollar_disj_merA := fun k => hcol_disj_aux k (Set.range swarmModelMeridianA.framing)
      (swarmModelMeridianA_framing_subset_ball2.trans
        ((Metric.ball_subset_ball (by norm_num)).trans Metric.ball_subset_closedBall))
      (hdisj_A k)
    hcollar_disj_merB := fun k => hcol_disj_aux k (Set.range swarmModelMeridianB.framing)
      (swarmModelMeridianB_framing_subset_ball2.trans
        ((Metric.ball_subset_ball (by norm_num)).trans Metric.ball_subset_closedBall))
      (hdisj_B k)
    hδ_s_pos := hδs_pos
    hδ_s_lt := hδs_lt
    hr_1 := fun k side => by
      have htail := (hitemR_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _)))))))
      cases side
      · exact htail.trans (min_le_left _ _)
      · exact htail.trans ((min_le_right _ _).trans (min_le_left _ _))
    hr_2 := fun k side => by
      have htail := (hitemR_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_right _ _)))))))))
      have hle_rt : (itemR k).r_e ≤ r_sq k side := by
        cases side
        · exact htail.trans (min_le_left _ _)
        · exact htail.trans (min_le_right _ _)
      have hnn : 0 ≤ (δ_s k side) ^ 3 / (2 * (1 / 4 + δ_s k side)) :=
        (div_pos (pow_pos (hδs_pos k side) 3) (by linarith [hδs_pos k side])).le
      calc ((itemR k).r_e) ^ 2 ≤ (r_sq k side) ^ 2 :=
            sq_le_sq' (by linarith [(itemR k).hr_e_pos, hr_sq_pos k side]) hle_rt
        _ = (δ_s k side) ^ 3 / (2 * (1 / 4 + δ_s k side)) := Real.sq_sqrt hnn
    hδ_s_lt_merA := fun k => hδs_mA k false rfl
    hδ_s_lt_merB := fun k => hδs_mB k true rfl
    hδ_s_avoid_dual_raw := hδs_dual
  }⟩

end SetupStructure

end Poincare4DModern.Core
