/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08C1_ParSubCapPrimitives4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06B_CliffRadPushAndPass1_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_03A_MeridianCapPrimitives4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha — `SwM1Donor_01B`: Parametric `c`-Shell & Arbitrary `Z_ext` Half-Offset Thresholds
(`BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_01B_Narrow512HalfThresholds4D`)

Self-contained lightweight module (depends ONLY on compiled `Sub25BInj_08B`, `Sub24_06B`, `R2B_03A`):
- Parallel-subcap framing, outer-collar injectivity, inner double-point finiteness, and outer-collar
  neck-slab clearance (`swM1Donor_parSubCap_*`, `swM1Donor_{MA,MB}_par_outer_clear_neckSlab`).
- `swM1Donor_M1_half_offset_thresholds_narrowC`: inner-half `{‖u‖ ≤ 1/2}` offset threshold matching
  `Sub24Prot_03A`'s parametric `sub24ModelNarrowClosedShellC c` (e.g. `c = 1 / 512`, NO `1/256` needed!)
  and clearing ANY closed external obstacle `Z_ext` avoided by `sep.M_A1` and `sep.M_B1` cores!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Narrow512Primitives

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

lemma swM1Donor_parSubCap_framing_mem
    {K₁ : Set M} {b₁ : FramedDiskBoundary M K₁} (C : SmoothCap4D b₁)
    (sgn : Bool) {offset ρ : ℝ} (hoff : |offset| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (p : StandardHandle) :
    ∃ (u' w' : ClosedD2),
      u'.1 = swarmPuncDiskDiffeo2D.toEquiv p.1.1 ∧
      w'.1 = WithLp.toLp 2 ![ρ * (p.2 : Euc2) 0, offset + (if sgn then -ρ else ρ) * (p.2 : Euc2) 1] ∧
      ‖(u' : Euc2)‖ = ‖(p.1 : Euc2)‖ ∧
      ‖(w' : Euc2)‖ ≤ |offset| + ρ ∧
      (C.swarmParSubCap sgn hoff hρ0 hρ).disc.framing p = C.disc.framing (u', w') :=
  sub25BInj_parSubCap_framing_mem C sgn hoff hρ0 hρ p

lemma swM1Donor_parSubCap_injOn_outer
    {K₁ : Set M} {b₁ : FramedDiskBoundary M K₁} (C : SmoothCap4D b₁)
    {δ_inj : ℝ}
    (hInj : Set.InjOn C.disc.framing
      {p : StandardHandle | 1 / 2 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.2 : Euc2)‖ ≤ δ_inj})
    (sgn : Bool) {offset ρ : ℝ} (hoff : |offset| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (hBound : |offset| + ρ ≤ δ_inj) :
    Set.InjOn (C.swarmParSubCap sgn hoff hρ0 hρ).disc.extMap
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1} :=
  sub25BInj_parSubCap_injOn_outer C hInj sgn hoff hρ0 hρ hBound

lemma swM1Donor_parSubCap_dp_inner_and_fin
    (orient : SmoothOrientation4D M)
    {K₁ : Set M} {b₁ : FramedDiskBoundary M K₁} (C : SmoothCap4D b₁)
    (hInner : ∀ u v : ClosedD2, u ≠ v → C.disc.core u = C.disc.core v →
      ‖(u : Euc2)‖ < 1 / 2 ∧ ‖(v : Euc2)‖ < 1 / 2)
    (hTransv : ∀ u v : ClosedD2, u ≠ v → C.disc.core u = C.disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u.1 v.1)
    (hFin : C.disc.doublePoints.Finite) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ (sgn : Bool) {o ρ : ℝ} (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
        |o| < ε →
        (∀ x y : ClosedD2, x ≠ y →
          (C.swarmParSubCap sgn ho hρ0 hρ).disc.core x = (C.swarmParSubCap sgn ho hρ0 hρ).disc.core y →
            ‖(x : Euc2)‖ < 1 / 2 ∧ ‖(y : Euc2)‖ < 1 / 2) ∧
        (C.swarmParSubCap sgn ho hρ0 hρ).disc.doublePoints.Finite :=
  sub25BInj_parSubCap_dp_inner_and_fin orient C hInner hTransv hFin

end Narrow512Primitives

section Narrow512Thresholds

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

lemma swM1Donor_neckSlab_sub_imgBall (m : Qv.Q.S.κ) :
    SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆ (Qv.Q.cornerChart m).chart.imgBall :=
  sub25BInj_neckSlab_sub_imgBall m

lemma swM1Donor_exactNeck_sub_body_union_punc (hLift : SwarmCliffordModelLiftEq_v5 Qv) (l : Qv.Q.S.κ) :
    (Qv.Q.cornerChart l).chart.scaledEmbed '' v0ModelExactNeck ⊆
      (Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing :=
  sub25BInj_exactNeck_sub_body_union_punc hLift l

lemma swM1Donor_MB_par_outer_clear_neckSlab
    (hCorner_pw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    (l m : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8) :
    let hB8 : |-(8 * α)| ≤ 1 / 2 := extra05E_abs_neg_eight_le_half (extra05_abs_le_16_of_le hα0 hα200)
    Disjoint (((sep.M_B1 l).swarmParSubCap sgn hB8 hρ0 (extra05_rho_le_32_of_le hα200 hρ8)).disc.core ''
      {u : ClosedD2 | 1 / 2 ≤ ‖(u : Euc2)‖})
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
  sub25BInj_MB_par_outer_clear_neckSlab hCorner_pw l m sgn hα0 hα200 hρ0 hρ8

lemma swM1Donor_MA_par_outer_clear_neckSlab
    (hCorner_pw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    (l m : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ
      (extra05_abs_le_16_of_le hα0 hα200) hρ0 (extra05_rho_le_32_of_le hα200 hρ8)) :
    let hA8 : |8 * α| ≤ 1 / 2 := extra05E_abs_eight_le_half (extra05_abs_le_16_of_le hα0 hα200)
    Disjoint (((sep.M_A1 l).swarmParSubCap sgn hA8 hρ0 (extra05_rho_le_32_of_le hα200 hρ8)).disc.core ''
      {u : ClosedD2 | 1 / 2 ≤ ‖(u : Euc2)‖})
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
  sub25BInj_MA_par_outer_clear_neckSlab hCorner_pw l m sgn hα0 hα200 hρ0 hρ8 T

/-- **Parametric `c`-Shell & Arbitrary Closed `Z_ext` Inner-Half Offset Thresholds**:
Matches `Sub24Prot_03A`'s `sub24ModelNarrowClosedShellC c` (at `c = 1 / 512`, NO `1/256` needed!)
and clears ANY closed external obstacle `Z_ext` avoided by `sep.M_A1 l` and `sep.M_B1 l` cores! -/
theorem swM1Donor_M1_half_offset_thresholds_narrowC
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {c : ℝ}
    (hM1_inner_clear_narrowC : ∀ l : Qv.Q.S.κ,
      Disjoint ((sep.M_A1 l).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
        ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24ModelNarrowClosedShellC c) ∧
      Disjoint ((sep.M_B1 l).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
        ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24ModelNarrowClosedShellC c))
    {Z_ext : Set M} (hZext_cl : IsClosed Z_ext)
    (hM1_clear_Zext : ∀ l : Qv.Q.S.κ,
      Disjoint (Set.range (sep.M_A1 l).disc.core) Z_ext ∧
      Disjoint (Set.range (sep.M_B1 l).disc.core) Z_ext)
    (l : Qv.Q.S.κ) :
    let Z_ns := ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m
    let S_res := (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24ModelNarrowClosedShellC c
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 64 ∧
      (∀ u : ClosedD2, ‖(u : Euc2)‖ ≤ 1 / 2 → ∀ w : ClosedD2, ‖(w : Euc2)‖ < δ →
        (sep.M_A1 l).disc.framing (u, w) ∉ v0AllCapBdy Qv ∧
        (sep.M_A1 l).disc.framing (u, w) ∉ Z_ns ∧
        (sep.M_A1 l).disc.framing (u, w) ∉ S_res ∧
        (sep.M_B1 l).disc.framing (u, w) ∉ v0AllCapBdy Qv ∧
        (sep.M_B1 l).disc.framing (u, w) ∉ S_res) ∧
      (∀ (o : ℝ), -δ < o → o < 0 → ∀ u : ClosedD2, ‖(u : Euc2)‖ ≤ 1 / 2 →
        (sep.M_B1 l).disc.extMap (euc2ProdToEuc4 (u.1, SwarmV5.swarmCapOffset o)) ∉ Z_ns) ∧
      (∀ u w : ClosedD2, ‖(w : Euc2)‖ < δ →
        (sep.M_A1 l).disc.framing (u, w) ∉ Z_ext ∧ (sep.M_B1 l).disc.framing (u, w) ∉ Z_ext) := by
  intro Z_ns S_res
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let _ : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc3) 1)
  have hCorner_pw := hFull.cornerChart_imgBall_pairwise_disjoint
  have hHalf_cpt : IsCompact {u : ClosedD2 | ‖(u : Euc2)‖ ≤ 1 / 2} :=
    (isClosed_le continuous_subtype_val.norm continuous_const).isCompact
  have hZns_cl : IsClosed Z_ns := (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1
  have hZbdy_cl : IsClosed (v0AllCapBdy Qv) := v0AllCapBdy_isClosed Qv
  have hSres_cl : IsClosed S_res :=
    ((isCompact_sub24ModelNarrowClosedShellC c).image_of_continuousOn
      ((Qv.Q.cornerChart l).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le |>.mono
        fun _ hz => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (s24cModelParTorusShell_subset_ball2 hz.1)))).isClosed
  have hSres_sub_BP : S_res ⊆ (Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing :=
    (Set.image_mono (by exact fun _ hz => hz.1)).trans (s24cParTorusShell_sub_carrier Qv hLift l)
  have hMA_half : Disjoint ((sep.M_A1 l).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ ≤ 1 / 2})
      (v0AllCapBdy Qv ∪ Z_ns ∪ S_res) := by
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ((hbdy | hns) | hres)
    · rcases mem_iUnion.mp hbdy with ⟨m, hm⟩
      by_cases hlt : ‖(u : Euc2)‖ < 1 / 2
      · exact disjoint_left.mp (sep.hMA1_inner_clear_capBdy l m) ⟨u, hlt, rfl⟩ hm
      · have hge : 1 / 2 ≤ ‖(u : Euc2)‖ := not_lt.mp hlt
        have hEq : (sep.M_A1 l).disc.core u = (outCaps.toF3S2.clean.capA l).disc.core u :=
          sep.hMA1_collar l (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge
        rw [hEq] at hm
        by_cases hlm : l = m
        · subst hlm; rcases hm with ⟨p, hp⟩ | ⟨p, hp⟩
          · exact disjoint_left.mp (outCaps.toF3S2.clean.capA_open_disj_own_body l)
              ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (hu.trans_lt (by norm_num)), rfl⟩
              (hp ▸ (Qv.Q.transverseSurface l).body.basisA_subset _ ⟨p, rfl⟩)
          · exact disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB l)
              ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩
              ⟨p.1, ((outCaps.toF3S2.clean.capB l).disc.agrees_boundary p).trans hp⟩
        · refine disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_foreignCaps l m hlm)
            ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩ ?_
          rcases hm with ⟨p, hp⟩ | ⟨p, hp⟩
          · exact Or.inl ⟨p.1, ((Qv.capSmooth m (extra05_capAIdx Qv m)).disc.agrees_boundary p).trans hp⟩
          · exact Or.inr ⟨p.1, ((Qv.capSmooth m (extra05_capBIdx Qv m)).disc.agrees_boundary p).trans hp⟩
    · rcases mem_iUnion.mp hns with ⟨m, hm⟩
      by_cases hlt : ‖(u : Euc2)‖ < 1 / 2
      · exact disjoint_left.mp (sep.hMA1_inner_clear_neckSlab l m) ⟨u, hlt, rfl⟩ hm
      · have hge : 1 / 2 ≤ ‖(u : Euc2)‖ := not_lt.mp hlt
        have hEq : (sep.M_A1 l).disc.core u = (outCaps.toF3S2.clean.capA l).disc.core u :=
          sep.hMA1_collar l (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge
        rw [hEq] at hm
        by_cases hlm : l = m
        · subst hlm; rcases hm with ⟨z, hz, hzEq⟩ | ⟨_, ⟨p, hp, rfl⟩, hpEq⟩
          · rcases swM1Donor_exactNeck_sub_body_union_punc hLift l ⟨_, ⟨z, hz, rfl⟩, hzEq⟩ with hB | hP
            · exact disjoint_left.mp (outCaps.toF3S2.clean.capA_open_disj_own_body l)
                ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (hu.trans_lt (by norm_num)), rfl⟩ hB
            · exact disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_punc l l)
                ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ hP
          · exact disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB l)
              ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩
              ⟨p, (outCaps.toF3S2.clean.capB_outer_eq l p hp.1).trans hpEq⟩
        · exact disjoint_left.mp (hCorner_pw hlm)
            (outCaps.toF3S2.capA_outer_mem_imgBall l (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge)
            (swM1Donor_neckSlab_sub_imgBall m hm)
    · by_cases hlt : ‖(u : Euc2)‖ < 1 / 2
      · exact disjoint_left.mp (hM1_inner_clear_narrowC l).1 ⟨u, hlt, rfl⟩ hres
      · have hge : 1 / 2 ≤ ‖(u : Euc2)‖ := not_lt.mp hlt
        have hEq : (sep.M_A1 l).disc.core u = (outCaps.toF3S2.clean.capA l).disc.core u :=
          sep.hMA1_collar l (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge
        rw [hEq] at hres
        rcases hSres_sub_BP hres with hB | hP
        · exact disjoint_left.mp (outCaps.toF3S2.clean.capA_open_disj_own_body l)
            ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (hu.trans_lt (by norm_num)), rfl⟩ hB
        · exact disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_punc l l)
            ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ hP
  have hMB_half : Disjoint ((sep.M_B1 l).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ ≤ 1 / 2})
      (v0AllCapBdy Qv ∪ S_res) := by
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ (hbdy | hres)
    · rcases mem_iUnion.mp hbdy with ⟨m, hm⟩
      by_cases hlt : ‖(u : Euc2)‖ < 1 / 2
      · exact disjoint_left.mp (sep.hMB1_inner_clear_capBdy l m) ⟨u, hlt, rfl⟩ hm
      · have hge : 1 / 2 ≤ ‖(u : Euc2)‖ := not_lt.mp hlt
        have hEq := sep.validMB1.hCollar l (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge
        by_cases hlm : l = m
        · subst hlm
          have hmemB : (sep.M_B1 l).disc.core u ∈
              (outCaps.toF3S2.clean.capB l).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
            ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (hu.trans_lt (by norm_num)),
              (outCaps.toF3S2.clean.capB_outer_eq l (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge).trans hEq.symm⟩
          rcases hm with ⟨p, hp⟩ | ⟨p, hp⟩
          · exact disjoint_left.mp (outCaps.toF3S2.clean.capB_open_disj_own_body l) hmemB
              (hp ▸ (Qv.Q.transverseSurface l).body.basisA_subset _ ⟨p, rfl⟩)
          · exact disjoint_left.mp (outCaps.toF3S2.clean.capB_open_disj_own_body l) hmemB
              (hp ▸ (Qv.Q.transverseSurface l).body.basisB_subset _ ⟨p, rfl⟩)
        · have h1 : (sep.M_B1 l).disc.core u ∈ (Qv.Q.cornerChart l).chart.imgBall :=
            hEq ▸ (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
              ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩)), rfl⟩
          have h2 : (sep.M_B1 l).disc.core u ∈ (Qv.Q.cornerChart m).chart.imgBall := by
            rcases hm with ⟨p, hp⟩ | ⟨p, hp⟩
            · rw [← hp, hLift.basisA_map_eq m p]
              exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
                ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                  (by rw [← swarmModelMeridianA.agrees_boundary p]; exact swarmModelMeridianA_framing_subset_ball2 ⟨p.1, rfl⟩)), rfl⟩
            · rw [← hp, hLift.basisB_map_eq m p]
              exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
                ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                  (by rw [← swarmModelMeridianB.agrees_boundary p]; exact swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩)), rfl⟩
          exact disjoint_left.mp (hCorner_pw hlm) h1 h2
    · by_cases hlt : ‖(u : Euc2)‖ < 1 / 2
      · exact disjoint_left.mp (hM1_inner_clear_narrowC l).2 ⟨u, hlt, rfl⟩ hres
      · have hge : 1 / 2 ≤ ‖(u : Euc2)‖ := not_lt.mp hlt
        have hEq : (sep.M_B1 l).disc.core u = (outCaps.toF3S2.clean.capB l).disc.core u :=
          (sep.validMB1.hCollar l (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge).trans
            (outCaps.toF3S2.clean.capB_outer_eq l (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge).symm
        rw [hEq] at hres
        rcases hSres_sub_BP hres with hB | hP
        · exact disjoint_left.mp (outCaps.toF3S2.clean.capB_open_disj_own_body l)
            ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (hu.trans_lt (by norm_num)), rfl⟩ hB
        · exact disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_punc l l)
            ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ hP
  obtain ⟨δA1, hδA10, hδA1⟩ := sub25BInj_compact_offset_clear_closed (sep.M_A1 l) hHalf_cpt
    ((hZbdy_cl.union hZns_cl).union hSres_cl) hMA_half
  obtain ⟨δB1, hδB10, hδB1⟩ := sub25BInj_compact_offset_clear_closed (sep.M_B1 l) hHalf_cpt
    (hZbdy_cl.union hSres_cl) hMB_half
  obtain ⟨δAZ, hδAZ0, hδAZ⟩ := sub25BInj_compact_offset_clear_closed (sep.M_A1 l) isCompact_univ hZext_cl
    (by rw [Set.image_univ]; exact (hM1_clear_Zext l).1)
  obtain ⟨δBZ, hδBZ0, hδBZ⟩ := sub25BInj_compact_offset_clear_closed (sep.M_B1 l) isCompact_univ hZext_cl
    (by rw [Set.image_univ]; exact (hM1_clear_Zext l).2)
  let K_slab : Set Euc4 := handleToEuc4 '' {p : StandardHandle | 1 / 2 ≤ ‖(p.1 : Euc2)‖ ∧ (p.2 : Euc2) 1 = 0}
  have hKslab_cpt : IsCompact K_slab :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
      (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)) continuous_const)).isCompact.image
      isEmbedding_handleToEuc4.continuous
  have hKslab_inj : Set.InjOn (sep.M_B1 l).disc.extMap K_slab := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    rw [(sep.M_B1 l).disc.extMap_eq p₁, (sep.M_B1 l).disc.extMap_eq p₂,
      sep.validMB1.hCollar l p₁ hp₁.1, sep.validMB1.hCollar l p₂ hp₂.1] at hEq
    exact congrArg handleToEuc4 <| swarmMeridianB_handle_injective <|
      (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨p₁, rfl⟩)))
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨p₂, rfl⟩))) hEq
  obtain ⟨U_B, hUB_open, hUB_sub, hUB_bij⟩ := (sep.M_B1 l).exists_open_bij_fderiv
  have hKslab_U : K_slab ⊆ U_B := by
    rintro _ ⟨p, _, rfl⟩
    exact hUB_sub ⟨by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2,
      by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2⟩
  obtain ⟨δ_s, hδs0, _, hWslab_inj⟩ := r2b_injOn_open_nhds_of_compact hUB_open hKslab_cpt hKslab_U
    (sep.M_B1 l).disc.contMDiff_extMap.contMDiffOn hUB_bij hKslab_inj
  let Z_nf : Set M := ((Qv.Q.cornerChart l).chart.scaledEmbed '' v0ModelExactNeck) ∪
    ⋃ m : {m : Qv.Q.S.κ // m ≠ l}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m.1
  have hZnf_cl : IsClosed Z_nf := by
    have hNeck_cpt : IsCompact ((Qv.Q.cornerChart l).chart.scaledEmbed '' v0ModelExactNeck) :=
      ((isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs
        continuous_const).isCompact.image ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp
          (continuous_subtype_val.prodMk continuous_const))).image_of_continuousOn
        (((Qv.Q.cornerChart l).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le).mono
          fun _ hz => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (v0ModelNeckAndSlab_subset_ball2 (Or.inl hz))))
    have hFor_cl : IsClosed (⋃ m : {m : Qv.Q.S.κ // m ≠ l}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m.1) := by
      have hNS_cl (m : Qv.Q.S.κ) : IsClosed (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
        have h1 : IsCompact v0ModelExactNeck :=
          (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs
            continuous_const).isCompact.image ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp
              (continuous_subtype_val.prodMk continuous_const))
        have h2 : IsCompact v0ModelOuterSlab :=
          ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
            (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
              (continuous_subtype_val.comp continuous_snd)) continuous_const)).isCompact.image
            swarmModelMeridianB.framing.continuous
        have hEq : SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m =
            (Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelNeckAndSlab := by
          ext x; constructor
          · rintro (⟨u, hu, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
            · exact ⟨_, Or.inl ⟨u, hu, rfl⟩, rfl⟩
            · exact ⟨_, Or.inr ⟨p, hp, rfl⟩, rfl⟩
          · rintro ⟨_, (⟨u, hu, rfl⟩ | ⟨p, hp, rfl⟩), rfl⟩
            · exact Or.inl ⟨u, hu, rfl⟩
            · exact Or.inr ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        rw [hEq]
        exact ((h1.union h2).image_of_continuousOn
          (((Qv.Q.cornerChart m).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le).mono
            fun _ hz => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (v0ModelNeckAndSlab_subset_ball2 hz)))).isClosed
      exact ((Qv.swarm_corner_balls_lf.comp_injective Subtype.val_injective).subset
        fun m => swM1Donor_neckSlab_sub_imgBall m.1).isClosed_iUnion fun m => hNS_cl m.1
    exact hNeck_cpt.isClosed.union hFor_cl
  let K_half : Set Euc4 := (fun u : ClosedD2 => euc2ProdToEuc4 (u.1, 0)) '' {u : ClosedD2 | ‖(u : Euc2)‖ = 1 / 2}
  have hKhalf_sub : K_half ⊆ (sep.M_B1 l).disc.extMap ⁻¹' Z_nfᶜ := by
    rintro _ ⟨u, hu, rfl⟩ hmem
    let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    change (sep.M_B1 l).disc.extMap (handleToEuc4 p0) ∈ Z_nf at hmem
    rw [(sep.M_B1 l).disc.extMap_eq p0, sep.validMB1.hCollar l p0 hu.ge] at hmem
    rcases hmem with ⟨_, ⟨z, hz, rfl⟩, hzEq⟩ | hfor
    · have hmod := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (v0ModelExactNeck_fst_snd hz).2.2.2.2.2))
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨p0, rfl⟩))) hzEq
      have h1 : 63 / 64 ≤ ‖euc4SndCLM (swarmBlendNeckShifted (1 / 16) (z.1, 0))‖ := by
        rw [(v0ModelExactNeck_fst_snd hz).2.2.1]; exact (v0ModelExactNeck_fst_snd hz).2.2.2.1
      have h2 : ‖euc4SndCLM (swarmModelMeridianB.framing p0)‖ = 63 / 128 := by
        change ‖euc4SndCLM (swarmMeridianBExt (handleToEuc4 p0))‖ = _
        unfold swarmMeridianBExt
        simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          euc4ToEuc2Prod_euc2ProdToEuc4, handleToEuc4, p0, PiLp.zero_apply, zero_div,
          Real.cos_zero, Real.sin_zero, sub_zero]
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_swarmDiskShift2D, norm_neg, hu]; norm_num
      rw [hmod, h2] at h1; norm_num at h1
    · rcases mem_iUnion.mp hfor with ⟨⟨m, hml⟩, hm⟩
      exact disjoint_left.mp (hCorner_pw hml.symm)
        ((Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
          ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelMeridianB_framing_subset_ball2 ⟨p0, rfl⟩)), rfl⟩)
        (swM1Donor_neckSlab_sub_imgBall m hm)
  obtain ⟨δ_nf, hδnf0, hδnf_sub⟩ :=
    ((isClosed_eq continuous_subtype_val.norm continuous_const).isCompact.image
      (euc2ProdToEuc4CLM.continuous.comp (continuous_subtype_val.prodMk continuous_const))).exists_thickening_subset_open
      (hZnf_cl.isOpen_compl.preimage (sep.M_B1 l).disc.contMDiff_extMap.continuous) hKhalf_sub
  let δ_half : ℝ := min δ_s δ_nf
  have hδhalf0 : 0 < δ_half := lt_min hδs0 hδnf0
  let r_in : ℝ := max (1 / 4) (1 / 2 - δ_half / 2)
  have hrin_lt : r_in < 1 / 2 := max_lt (by norm_num) (by linarith)
  obtain ⟨δ_in, hδin0, hδin⟩ := sub25BInj_compact_offset_clear_closed (sep.M_B1 l)
    (isClosed_le continuous_subtype_val.norm continuous_const : IsClosed {u : ClosedD2 | ‖(u : Euc2)‖ ≤ r_in}).isCompact
    hZns_cl (by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hm; rcases mem_iUnion.mp hm with ⟨m, hm⟩
      exact disjoint_left.mp (sep.validMB1.hInner_clear_neckSlab l m) ⟨u, hu.trans_lt hrin_lt, rfl⟩ hm)
  let δ : ℝ := min (min (min δA1 δB1) (min δAZ δBZ)) (min (1 / 64) (min (δ_half / 4) δ_in))
  have hδ0 : 0 < δ := lt_min (lt_min (lt_min hδA10 hδB10) (lt_min hδAZ0 hδBZ0))
    (lt_min (by norm_num) (lt_min (by positivity) hδin0))
  refine ⟨δ, hδ0, (min_le_right _ _).trans (min_le_left _ _), ?_, ?_, ?_⟩
  · intro u hu w hw
    have hA := hδA1 u hu w (hw.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
    have hB := hδB1 u hu w (hw.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
    exact ⟨fun h => hA (Or.inl (Or.inl h)), fun h => hA (Or.inl (Or.inr h)), fun h => hA (Or.inr h),
      fun h => hB (Or.inl h), fun h => hB (Or.inr h)⟩
  · intro o ho_gt ho_neg u hu
    by_cases hle : ‖(u : Euc2)‖ ≤ r_in
    · let ww : ClosedD2 := ⟨SwarmV5.swarmCapOffset o, mem_closedBall_zero_iff.mpr (by
        rw [SwarmV5.swarmCapOffset_norm, abs_of_neg ho_neg]
        have h64 : δ ≤ 1 / 64 := (min_le_right _ _).trans (min_le_left _ _); linarith)⟩
      have hww : ‖(ww : Euc2)‖ < δ_in := by
        change ‖SwarmV5.swarmCapOffset o‖ < δ_in
        rw [SwarmV5.swarmCapOffset_norm, abs_of_neg ho_neg]
        exact (by linarith : -o < δ).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h := hδin u hle ww hww
      rwa [← (sep.M_B1 l).disc.extMap_eq (u, ww)] at h
    · push Not at hle
      have hu_pos : 0 < ‖(u : Euc2)‖ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hle.le)
      let u_h : ClosedD2 := ⟨(1 / (2 * ‖(u : Euc2)‖)) • u.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, mul_inv, inv_mul_cancel_right₀ hu_pos.ne']; norm_num)⟩
      have huh_n : ‖(u_h : Euc2)‖ = 1 / 2 := by
        change ‖(1 / (2 * ‖(u : Euc2)‖)) • u.1‖ = 1 / 2
        rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, mul_inv, inv_mul_cancel_right₀ hu_pos.ne']; norm_num
      have hdist_u : ‖u.1 - u_h.1‖ < δ_half / 2 := by
        have hsub : u.1 - u_h.1 = (1 - 1 / (2 * ‖(u : Euc2)‖)) • u.1 := by dsimp only [u_h]; rw [sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by rw [sub_nonpos, one_le_div (by positivity)]; linarith)]
        have hval : -(1 - 1 / (2 * ‖(u : Euc2)‖)) * ‖(u : Euc2)‖ = 1 / 2 - ‖(u : Euc2)‖ := by field_simp [hu_pos.ne']; ring
        rw [hval]; linarith [le_max_right (1 / 4 : ℝ) (1 / 2 - δ_half / 2)]
      have hdist_z : dist (euc2ProdToEuc4 (u.1, SwarmV5.swarmCapOffset o)) (euc2ProdToEuc4 (u_h.1, 0)) < δ_half := by
        rw [dist_eq_norm]
        have hsub : euc2ProdToEuc4 (u.1, SwarmV5.swarmCapOffset o) - euc2ProdToEuc4 (u_h.1, 0) =
            euc2ProdToEuc4 (u.1 - u_h.1, SwarmV5.swarmCapOffset o) := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [hsub]
        have hsq : ‖euc2ProdToEuc4 (u.1 - u_h.1, SwarmV5.swarmCapOffset o)‖ ^ 2 = ‖u.1 - u_h.1‖ ^ 2 + o ^ 2 := by
          have := EuclideanSpace.norm_sq_eq (u.1 - u_h.1)
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; rw [Fin.sum_univ_two] at this
          simp only [euc2ProdToEuc4, mkEuc4, SwarmV5.swarmCapOffset, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs, WithLp.ofLp_toLp] at this ⊢; linarith
        have ho_bd : -o < δ_half / 4 :=
          (by linarith : -o < δ).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        have ho2 : o ^ 2 < (δ_half / 4) ^ 2 := by nlinarith
        nlinarith [norm_nonneg (euc2ProdToEuc4 (u.1 - u_h.1, SwarmV5.swarmCapOffset o)), norm_nonneg (u.1 - u_h.1)]
      intro hmem; rcases mem_iUnion.mp hmem with ⟨m, hm⟩
      by_cases hml : m = l
      · subst hml; rcases hm with ⟨z_n, hz_n, hz_eq⟩ | ⟨_, ⟨p, hp, rfl⟩, hpEq⟩
        · exact hδnf_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u_h.1, 0), ⟨u_h, huh_n, rfl⟩,
            hdist_z.trans_le (min_le_right _ _)⟩) (Or.inl ⟨_, ⟨z_n, hz_n, rfl⟩, hz_eq⟩)
        · have hz_W : euc2ProdToEuc4 (u.1, SwarmV5.swarmCapOffset o) ∈ Metric.thickening δ_s K_slab :=
            Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u_h.1, 0),
              ⟨(u_h, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨huh_n.ge, rfl⟩, rfl⟩, hdist_z.trans_le (min_le_left _ _)⟩
          have hEq_z := hWslab_inj hz_W (Metric.self_subset_thickening hδs0 K_slab ⟨p, hp, rfl⟩)
            (by rw [(sep.M_B1 m).disc.extMap_eq p, sep.validMB1.hCollar m p hp.1]; exact hpEq.symm)
          have hw1 := congrArg (fun z : Euc4 => (euc4SndCLM z) 1) hEq_z
          simp only [euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
            euc4ToEuc2Prod_euc2ProdToEuc4, SwarmV5.swarmCapOffset, WithLp.ofLp_toLp,
            Matrix.cons_val_one, Matrix.cons_val_zero, handleToEuc4] at hw1
          rw [hp.2] at hw1; linarith
      · exact hδnf_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u_h.1, 0), ⟨u_h, huh_n, rfl⟩,
          hdist_z.trans_le (min_le_right _ _)⟩) (Or.inr (mem_iUnion.mpr ⟨⟨m, hml⟩, hm⟩))
  · intro u w hw
    exact ⟨hδAZ u trivial w (hw.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
      hδBZ u trivial w (hw.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))⟩

end Narrow512Thresholds

#print axioms swM1Donor_parSubCap_framing_mem
#print axioms swM1Donor_parSubCap_injOn_outer
#print axioms swM1Donor_parSubCap_dp_inner_and_fin
#print axioms swM1Donor_MB_par_outer_clear_neckSlab
#print axioms swM1Donor_MA_par_outer_clear_neckSlab
#print axioms swM1Donor_M1_half_offset_thresholds_narrowC

end Poincare4DModern.Core
