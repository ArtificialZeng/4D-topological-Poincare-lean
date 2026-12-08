import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A_SeamCrossingBridge4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_08_ExteriorAnnulusAssembly4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_05_WideExitJoin4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25Seal_01_ConcreteSub25Assembly4D

/-!
# Frontier #3 `Sub2.5` `ChildB` Exterior Annulus — Module 02: Smooth 4D Framed Exterior Meridian Annulus Assembly
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02_SmoothExteriorAnnulus4D`)

Final top-level orthogonal leaf assembly connecting:
1. `childBAnn_unflip_exteriorAnnulus`: converts `flipW = true` flipped exterior annulus data
   literally into `Cdx25BExteriorAnnulusData Body x j Sph.D_sph` (feeding straight into
   `Cdx25B_08.cdx25B_childB_of_exteriorAnnuli` and `Sub25Seal_01.sub25Seal_childB_of_concreteSpec_and_annulus`).
2. `childBAnn_singleChildB_of_flippedAnnulus` & `childBAnn_childB_of_flippedExteriorAnnuli`:
   resolves BOTH 4D orientation parities `flipW : Bool` into literal `S31CSub25SingleChildBCap Body x j`
   and `Extra05ESub25ChildBData Body` via `s31c_smoothCap_flipNormal` (`S31C_04B1`).
3. `childBAnn_exteriorAnnulus_of_wideExitCorridor`: joins the vertical base bridge (`ChildBAnn_01`) +
   an incoming exterior corridor + `CdxUltra25_WideMeridianExit4D` (`cdx25B2_join_wide_exit`) into
   literal `Cdx25BExteriorAnnulusData` and `S31CSub25SingleChildBCap`.
4. `ChildBAnnStage1TorusTubeSpec` & `childBAnn_singleChildB_of_stage1TorusTube`: joins the full
   Stage-1 seam-crossing bridge (`ChildBAnn_02A`) + a Stage-1 torus meridian tube (tightened to
   `r ≤ r_end` on its seam-approach collar) + arrival closed-local-fill clearance into literal
   `Cdx25BExteriorAnnulusData` and `Nonempty (S31CSub25SingleChildBCap Body x j)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section FlippedExteriorAnnulusAssembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

/-- When `flipW = true`, normal-flipped exterior annulus data coincides literally with unflipped
`Cdx25BExteriorAnnulusData Body x j Sph.D_sph` (feeding directly into `Cdx25B_08` & `Sub25Seal_01`). -/
def childBAnn_unflip_exteriorAnnulus
    (Body : Extra05ESub25BodyData G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
      (⋃ y, (Body.branch y).bodyEnv) (s2bParBranchTorusIdx ((Body.branch x).target j)).1)
    (A : Cdx25BExteriorAnnulusData Body x j (s31c_smoothCap_flipNormal Sph.D_sph true)) :
    Cdx25BExteriorAnnulusData Body x j Sph.D_sph where
  U := A.U
  F := A.F
  hU_open := A.hU_open
  hAnn_sub := A.hAnn_sub
  hF_cd := A.hF_cd
  hF_bij := A.hF_bij
  hF_inj := A.hF_inj
  hIn := fun q => by
    refine (A.hIn q).trans ?_
    change Sph.b_punc.map (s31cFlipAtt true q) = Sph.b_punc.map q
    congr 1; apply Subtype.ext; apply Prod.ext rfl; apply Subtype.ext
    ext i; fin_cases i <;> simp [s31cFlipAtt, s31cFlipHandle, tgReflY2D]
  hOut := A.hOut
  hDisj_sphere := by
    have h := A.hDisj_sphere
    rwa [s31c_smoothCap_flipNormal_open_eq] at h
  V := A.V
  hV_open := A.hV_open
  hV_seam := by
    rintro _ ⟨q, rfl⟩
    refine A.hV_seam ⟨q, ?_⟩
    change Sph.b_punc.map (s31cFlipAtt true q) = Sph.b_punc.map q
    congr 1; apply Subtype.ext; apply Prod.ext rfl; apply Subtype.ext
    ext i; fin_cases i <;> simp [s31cFlipAtt, s31cFlipHandle, tgReflY2D]
  hAnn_K := A.hAnn_K
  hOpen_clear := A.hOpen_clear
  hAnn_exact := A.hAnn_exact
  merTube := A.merTube
  hAnn_mer := A.hAnn_mer
  hMer_small := A.hMer_small

set_option maxHeartbeats 1200000 in
/-- **Single `ChildB` Cap from Normal-Flipped Exterior Annulus (`childBAnn_singleChildB_of_flippedAnnulus`)**:
Resolves BOTH 4D orientation parities `flipW : Bool` via `s31c_smoothCap_flipNormal`, producing literal
`Nonempty (S31CSub25SingleChildBCap Body x j)` with unchanged transverse signs and `SwarmFilledPairing`. -/
theorem childBAnn_singleChildB_of_flippedAnnulus
    (Body : Extra05ESub25BodyData G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
      (⋃ y, (Body.branch y).bodyEnv) (s2bParBranchTorusIdx ((Body.branch x).target j)).1)
    (flipW : Bool)
    (A : Cdx25BExteriorAnnulusData Body x j (s31c_smoothCap_flipNormal Sph.D_sph flipW)) :
    Nonempty (S31CSub25SingleChildBCap Body x j) := by
  classical
  let D_fl := s31c_smoothCap_flipNormal Sph.D_sph flipW
  have hFin_fl : D_fl.disc.doublePoints.Finite := by
    rw [s31c_smoothCap_flipNormal_doublePoints_eq]; exact Sph.hFin
  have hCollar_fl : Set.InjOn D_fl.disc.extMap
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} :=
    s31c_smoothCap_flipNormal_collar_inj Sph.D_sph flipW Sph.hCollar_inj
  have hCoreHalf_fl : Disjoint
      (D_fl.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (D_fl.disc.core '' {u : ClosedD2 | 1 / 2 ≤ ‖(u : Euc 2)‖}) := by
    rw [s31c_smoothCap_flipNormal_core_eq]; exact Sph.hCore_half_disj
  have hBdy_sub := cdx25B_bB_subset_body (Body.branch x) j
  have hSph_body (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      Disjoint (Set.range Sph.D_sph.disc.framing) (Body.branch y).bodyEnv :=
    Sph.hFraming_disj_body.mono_right (Set.subset_iUnion (fun y => (Body.branch y).bodyEnv) y)
  have hOpen_stage1 (l : Qv.Q.S.κ) :
      Disjoint (A.F '' cdx25B_openAnnulus ∪ A.V) (S1.T l).stage.toThickened.thickening :=
    A.hOpen_clear.mono_right ((Set.subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) l).trans
      (subset_union_left.trans subset_union_left))
  have hOpen_body (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      Disjoint (A.F '' cdx25B_openAnnulus ∪ A.V) (Body.branch y).bodyEnv :=
    A.hOpen_clear.mono_right ((Set.subset_iUnion (fun y => (Body.branch y).bodyEnv) y).trans
      (subset_union_right.trans subset_union_left))
  have hOpen_ext : Disjoint (A.F '' cdx25B_openAnnulus ∪ A.V) (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) :=
    A.hOpen_clear.mono_right subset_union_right
  have hAnn_exact (m : Qv.Q.S.κ) :
      Disjoint (A.F '' cdx25B_annulus ∪ A.V)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Set.range (sep.M_B1 m).disc.core) :=
    A.hAnn_exact.mono_right (Set.subset_iUnion (fun m : Qv.Q.S.κ =>
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Set.range (sep.M_B1 m).disc.core) m)
  obtain ⟨D, hFin, hRange, hOpen, hHalf, hGerm, hOuter⟩ :=
    s31c_attachSmoothAnnulus4D_finDP D_fl hFin_fl hCollar_fl hCoreHalf_fl
      A.hU_open A.hAnn_sub A.hF_cd A.hF_bij A.hF_inj A.hIn A.hOut
      A.hDisj_sphere (A.hAnn_K.mono_left subset_union_left)
      ((hSph_body x).mono (by rw [s31c_smoothCap_flipNormal_open_eq]; exact Set.image_subset_range _ _) hBdy_sub)
      ((hOpen_body x).mono subset_union_left hBdy_sub)
      A.V A.hV_open A.hV_seam (A.hAnn_K.mono_left subset_union_right) ((hOpen_body x).mono subset_union_right hBdy_sub)
  have hHalf_orig : ∀ (u : ClosedD2) (hu : ‖(u : Euc 2)‖ ≤ 1 / 2),
      D.disc.core u = Sph.D_sph.disc.core ⟨(3 / 2 : ℝ) • u.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]; linarith⟩ :=
    fun u hu => (hHalf u hu).trans (congrFun (s31c_smoothCap_flipNormal_core_eq Sph.D_sph flipW) _)
  have hGerm_orig : ∀ u : Euc 2, ‖u‖ < 1 / 2 →
      discCoreMap4D D.disc =ᶠ[𝓝 u] fun x : Euc 2 => discCoreMap4D Sph.D_sph.disc ((3 / 2 : ℝ) • x) :=
    fun u hu => (hGerm u hu).trans (Filter.Eventually.of_forall fun y =>
      congrFun (s31c_smoothCap_flipNormal_discCoreMap4D_eq Sph.D_sph flipW) _)
  have hOuter_orig (u : ClosedD2) (hu : 1 / 2 ≤ ‖(u : Euc 2)‖) :
      D.disc.core u ∈ (Sph.D_sph.disc.core '' {w : ClosedD2 | 1 / 2 ≤ ‖(w : Euc 2)‖}) ∪
        A.F '' cdx25B_annulus ∪ A.V := by
    have h := hOuter u hu; rwa [s31c_smoothCap_flipNormal_core_eq] at h
  have hHitHalf (m : Qv.Q.S.κ) (u v : ClosedD2) (he : D.disc.core u = (sep.M_B1 m).disc.core v) : ‖(u : Euc 2)‖ < 1 / 2 := by
    by_contra h
    rcases hOuter_orig u (le_of_not_gt h) with (⟨w, hw, hwe⟩ | hAnn) | hV
    · exact not_lt_of_ge hw (Sph.hHit_inner m w v (hwe.trans he)).1
    · exact Set.disjoint_left.mp (hAnn_exact m) (Or.inl hAnn) (Or.inr ⟨v, he.symm⟩)
    · exact Set.disjoint_left.mp (hAnn_exact m) (Or.inr hV) (Or.inr ⟨v, he.symm⟩)
  have hPairAll (m : Qv.Q.S.κ) := s31c_transport_filledPairing_scale32 P.orient
    Sph.D_sph D (sep.M_B1 m) hHalf_orig hGerm_orig (Sph.hHit_inner m) (hHitHalf m) (Sph.hHit_transv m)
    (Classical.choice (Sph.hPair m))
  have hOpen' : D.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
      (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪ (A.F '' cdx25B_openAnnulus ∪ A.V) := by
    intro z hz; rcases hOpen hz with (hS | hA) | hV
    · rw [s31c_smoothCap_flipNormal_open_eq] at hS; exact Or.inl hS
    · exact Or.inr (Or.inl hA)
    · exact Or.inr (Or.inr hV)
  have hClearNeck (m : Qv.Q.S.κ) : Disjoint (Set.range D.disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hz
    by_cases hu : ‖(u : Euc 2)‖ ≤ 1 / 2
    · rw [hHalf_orig u hu] at hz; exact Set.disjoint_left.mp (Sph.hCore_clear_neckSlab m) ⟨_, rfl⟩ hz
    · rcases hOuter_orig u (le_of_not_ge hu) with (⟨w, _, he⟩ | hAnn) | hV
      · exact Set.disjoint_left.mp (Sph.hCore_clear_neckSlab m) ⟨w, he⟩ hz
      · exact Set.disjoint_left.mp (hAnn_exact m) (Or.inl hAnn) (Or.inl hz)
      · exact Set.disjoint_left.mp (hAnn_exact m) (Or.inr hV) (Or.inl hz)
  have hMerS : (A.merTube ∩ Set.range Sph.D_sph.disc.framing).Nonempty := by
    let q : attachingRegion := extra05E_baseAttPt
    refine ⟨(s31cFramedDiskBoundaryFlip Sph.b_punc flipW).map q, A.hAnn_mer (Or.inr (A.hV_seam ⟨q, rfl⟩)), ?_⟩
    rw [← s31c_smoothCap_flipNormal_range_eq Sph.D_sph flipW]; exact ⟨q.1, D_fl.disc.agrees_boundary q⟩
  refine ⟨{
    CB := D, hFin := hFin
    hOpen_disj_stage1 := fun l => (Disjoint.union_left
      ((Sph.hFraming_disj_stage1 l).mono_left (Set.image_subset_range _ _)) (hOpen_stage1 l)).mono_left hOpen'
    hOpen_disj_body := fun y => (Disjoint.union_left
      ((hSph_body y).mono_left (Set.image_subset_range _ _)) (hOpen_body y)).mono_left hOpen'
    hOpen_disj_ext := (Disjoint.union_left
      ((cdx25B_sphere_clear_ext Sph.toS31CSub25PuncturedDualSphere x.1).mono_left (Set.image_subset_range _ _))
      hOpen_ext).mono_left hOpen'
    hInner_clear_capBdy := fun m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hmem
      rw [hHalf_orig u hu.le] at hmem; exact Set.disjoint_left.mp (Sph.hCore_clear_capBdy m) ⟨_, rfl⟩ hmem
    hClear_neckSlab := hClearNeck
    merTube := A.merTube, S_dual := Set.range Sph.D_sph.disc.framing
    hMer_small := A.hMer_small, hSdual_sub := Sph.hFraming_sub, hMerS := hMerS
    hSub_merS := fun z hz => by
      rcases hRange hz with (hS | hAnn) | hV
      · rw [s31c_smoothCap_flipNormal_range_eq] at hS; exact Or.inr hS
      · exact Or.inl (A.hAnn_mer (Or.inl hAnn))
      · exact Or.inl (A.hAnn_mer (Or.inr hV))
    hHit_inner := fun m => (hPairAll m).1
    hHit_transv := fun m => (hPairAll m).2.1
    hPair := fun m => (hPairAll m).2.2 }⟩

/-- Global `Extra05ESub25ChildBData Body` from per-puncture normal-flipped exterior annuli (either parity!). -/
theorem childBAnn_childB_of_flippedExteriorAnnuli
    (Body : Extra05ESub25BodyData G)
    (hLocal : ∀ x (j : Fin (Body.branch x).genus),
      ∃ (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
          (⋃ y, (Body.branch y).bodyEnv) (s2bParBranchTorusIdx ((Body.branch x).target j)).1)
        (flipW : Bool),
        Nonempty (Cdx25BExteriorAnnulusData Body x j (s31c_smoothCap_flipNormal Sph.D_sph flipW))) :
    Nonempty (Extra05ESub25ChildBData Body) := by
  classical
  have hCap (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (Body.branch x).genus) :
      Nonempty (S31CSub25SingleChildBCap Body x j) := by
    obtain ⟨Sph, flipW, ⟨A⟩⟩ := hLocal x j
    exact childBAnn_singleChildB_of_flippedAnnulus Body x j Sph flipW A
  let C : ∀ x (j : Fin (Body.branch x).genus), S31CSub25SingleChildBCap Body x j :=
    fun x j => Classical.choice (hCap x j)
  exact ⟨{
    CB := fun x j => (C x j).CB, hFin := fun x j => (C x j).hFin
    hOpen_disj_stage1 := fun x j => (C x j).hOpen_disj_stage1
    hOpen_disj_body := fun x j => (C x j).hOpen_disj_body
    hOpen_disj_ext := fun x j => (C x j).hOpen_disj_ext
    hInner_clear_capBdy := fun x j => (C x j).hInner_clear_capBdy
    hClear_neckSlab := fun x j => (C x j).hClear_neckSlab
    m_dual := fun x j => (s2bParBranchTorusIdx ((Body.branch x).target j)).1
    merTube := fun x j => (C x j).merTube, S_dual := fun x j => (C x j).S_dual
    C_ball := fun x j => (Qv.Q.cornerChart (s2bParBranchTorusIdx ((Body.branch x).target j)).1).chart.imgBall
    hMer_small := fun x j => (C x j).hMer_small
    hCball_small := fun x j => (s31c_sub25_cball_props Qv sep _).1
    hCM := fun x j => (s31c_sub25_cball_props Qv sep _).2
    hSdual_sub := fun x j => (C x j).hSdual_sub
    hMerS := fun x j => (C x j).hMerS, hSub_merS := fun x j => (C x j).hSub_merS
    hHit_inner := fun x j => (C x j).hHit_inner, hHit_transv := fun x j => (C x j).hHit_transv
    hPair := fun x j => (C x j).hPair }⟩

/-- Closedness of the full `Cdx25BExteriorAnnulusData` obstacle union (`K ∪ Z_open ∪ Z_exact`). -/
lemma childBAnn_exteriorAnnulusObs_closed
    (Body : Extra05ESub25BodyData G) (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    IsClosed (stage3WhitneyObstacle P Qv.Q.S.F' ∪
      ((⋃ l, (S1.T l).stage.toThickened.thickening) ∪ (⋃ y, (Body.branch y).bodyEnv) ∪
        SwarmV5Close.v5cStage1ExtObstacle S1 x.1) ∪
      (⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Set.range (sep.M_B1 m).disc.core)) := by
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hStage1 : IsClosed (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) :=
    (extra05E_stage1_thickening_lf S1).isClosed_iUnion fun l => (S1.T l).stage.toThickened.isCompact_thickening.isClosed
  have hExt : IsClosed (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) := by
    have h1 : IsClosed (⋃ m : {m : Qv.Q.S.κ // m ≠ x.1}, (S1.T m.1).stage.toThickened.thickening) :=
      ((extra05E_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion fun m =>
        (S1.T m.1).stage.toThickened.isCompact_thickening.isClosed
    have h2 : IsClosed (⋃ m : Qv.Q.S.κ, ⋃ j : Fin (S1.C m).g,
        match S1.kind m j with
        | SwarmV5.SwarmStage1PunctureKind.parallelTorus => (∅ : Set M)
        | SwarmV5.SwarmStage1PunctureKind.localFill =>
            (S1.B.base m).F (S1.ρ m) '' (handleToEuc4 '' {p : StandardHandle |
              ‖(p.1 : Euc 2) - (S1.C m).u j‖ ≤ (S1.δ m).1 j})) := by
      have hEq : (⋃ m : Qv.Q.S.κ, ⋃ j : Fin (S1.C m).g,
          match S1.kind m j with
          | SwarmV5.SwarmStage1PunctureKind.parallelTorus => (∅ : Set M)
          | SwarmV5.SwarmStage1PunctureKind.localFill =>
              (S1.B.base m).F (S1.ρ m) '' (handleToEuc4 '' {p : StandardHandle |
                ‖(p.1 : Euc 2) - (S1.C m).u j‖ ≤ (S1.δ m).1 j})) =
          ⋃ m : Qv.Q.S.κ, ⋃ j : {j : Fin (S1.C m).g // ¬ S1.isParTorus m j},
            (S1.B.base m).F (S1.ρ m) '' (handleToEuc4 '' {p : StandardHandle |
              ‖(p.1 : Euc 2) - (S1.C m).u j.1‖ ≤ (S1.δ m).1 j.1}) := by
        ext z; simp only [mem_iUnion]; constructor
        · rintro ⟨m, j, hz⟩; cases hk : S1.kind m j with
          | parallelTorus => simp [hk] at hz
          | localFill =>
            simp only [hk] at hz
            exact ⟨m, ⟨j, by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]⟩, hz⟩
        · rintro ⟨m, ⟨j, hnp⟩, hz⟩; refine ⟨m, j, ?_⟩
          cases hk : S1.kind m j with
          | parallelTorus => exact False.elim (hnp (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
          | localFill => exact hz
      rw [hEq]; exact sub24_isClosed_allLocalFillClosed S1
    have h3 : IsClosed ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf ∪
        ⋃ m : {m : Qv.Q.S.κ // m ≠ x.1}, Set.range (Qv.Q.S.outerCollar m.1).collarMap) :=
      (isCompact_outerCollarClosedHalf.image (Qv.Q.S.outerCollar x.1).isEmbedding.continuous).isClosed.union
        ((Qv.Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun m =>
          (isCompact_range (Qv.Q.S.outerCollar m.1).isEmbedding.continuous).isClosed)
    exact (h1.union h2).union h3
  have hExact : IsClosed (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Set.range (sep.M_B1 m).disc.core) := by
    rw [Set.iUnion_union_distrib]
    exact (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1.union
      (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
  exact (Qv.Q.S.isClosed_obstacleW.union ((hStage1.union (r2b_bodyEnv_union_isClosed Body)).union hExt)).union hExact

end FlippedExteriorAnnulusAssembly

section WideExitAndStage1TorusAssembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

set_option maxHeartbeats 1200000 in
/-- **Wide-Exit Exterior Annulus Assembly (`childBAnn_exteriorAnnulus_of_wideExitCorridor`)**:
Connects the lifted framing bridge (`ChildBAnn_01`) + an incoming exterior corridor `A_mid` +
`CdxUltra25_WideMeridianExit4D` (`cdx25B2_join_wide_exit`) into literal
`Cdx25BExteriorAnnulusData Body x j (s31c_smoothCap_flipNormal Sph'.D_sph flipW)` and
`Nonempty (S31CSub25SingleChildBCap Body x j)`. -/
theorem childBAnn_exteriorAnnulus_of_wideExitCorridor
    (Body : Extra05ESub25BodyData G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    (Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
      (⋃ y, (Body.branch y).bodyEnv) (s2bParBranchTorusIdx ((Body.branch x).target j)).1)
    {W : Set M} (hW : IsOpen W) (hSmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) W)
    (flipW : Bool)
    (C_in : Cdx25B2RegularAnnulus M)
    (hCin_in : ∀ q : attachingRegion, C_in.F (handleToEuc4 q.1) = (s31cFramedDiskBoundaryFlip Sph'.b_punc flipW).map q)
    (F_shell : Euc4 → M)
    (hFcd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_shell swarmParTorusOpenDom)
    (hFbij : ∀ z ∈ swarmParTorusOpenDom, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_shell z) ∘ F_shell) z))
    (hFinj : Set.InjOn F_shell swarmParTorusOpenDom)
    (hSeam : ∀ q : attachingRegion, F_shell (torusBasisBMap q) = ((Body.branch x).bB j).map q)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 16)
    (hMatch : ∀ q : attachingRegion,
      C_in.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = F_shell (cdxUltra25_wideExitRawFramed d (1, q)))
    (hDisj_exit : Disjoint (C_in.F '' cdx25B_openAnnulus) ((F_shell ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_annulus))
    (hCin_room : C_in.F '' cdx25B_annulus ⊆ W)
    (hF_room : F_shell '' swarmParTorusOpenDom ⊆ W)
    (hCin_sph : Disjoint (Sph'.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (C_in.F '' cdx25B_annulus))
    (hF_sph : Disjoint (Sph'.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (F_shell '' swarmParTorusOpenDom))
    (hCin_obs : Disjoint (C_in.F '' cdx25B_annulus)
      ((stage3WhitneyObstacle P Qv.Q.S.F' ∪ ((⋃ l, (S1.T l).stage.toThickened.thickening) ∪ (⋃ y, (Body.branch y).bodyEnv) ∪
          SwarmV5Close.v5cStage1ExtObstacle S1 x.1) ∪
        (⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Set.range (sep.M_B1 m).disc.core)) ∪
        F_shell '' swarmFullThickTorus4D))
    (hF_obs : Disjoint (F_shell '' swarmParTorusOpenDom)
      (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ((⋃ l, (S1.T l).stage.toThickened.thickening) ∪
          (⋃ y, (Body.branch y).bodyEnv) ∪ SwarmV5Close.v5cStage1ExtObstacle S1 x.1) ∪
        (⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Set.range (sep.M_B1 m).disc.core) ∪
        Set.range Sph'.D_sph.disc.framing)) :
    Nonempty (Cdx25BExteriorAnnulusData Body x j (s31c_smoothCap_flipNormal Sph'.D_sph flipW)) ∧
    Nonempty (S31CSub25SingleChildBCap Body x j) := by
  let Z_all : Set M := stage3WhitneyObstacle P Qv.Q.S.F' ∪
    ((⋃ l, (S1.T l).stage.toThickened.thickening) ∪ (⋃ y, (Body.branch y).bodyEnv) ∪
      SwarmV5Close.v5cStage1ExtObstacle S1 x.1) ∪
    (⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Set.range (sep.M_B1 m).disc.core)
  have hZ_cl : IsClosed Z_all := childBAnn_exteriorAnnulusObs_closed Body x
  have hSph_cl : IsClosed (Set.range Sph'.D_sph.disc.framing) :=
    (isCompact_range Sph'.D_sph.disc.framing.continuous).isClosed
  have hZ_sph_cl : IsClosed (Z_all ∪ Set.range Sph'.D_sph.disc.framing) := hZ_cl.union hSph_cl
  have hShell_cl : IsClosed (F_shell '' swarmFullThickTorus4D) :=
    (SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.image_of_continuousOn
      (hFcd.continuousOn.mono s2b_fullThick_sub_openDom)).isClosed
  obtain ⟨hU, hsub, hcd, hbij, hinj, hOut, hIn, hOpen_exit, hClear_exit, _, _⟩ :=
    cdxUltra25_meridianExitAnnulus_lift F_shell hFcd hFbij hFinj hSeam (Z_all ∪ Set.range Sph'.D_sph.disc.framing) hF_obs
      (stage4TwoRoundEta_v4 η_fill) (stage4TwoRoundEta_v4 η_fill) (hSmall.mono hF_room) (hSmall.mono hF_room) hd hd'
  let B_exit : Cdx25B2RegularAnnulus M :=
    { U := cdxUltra25_meridianExitAnnulusDom, F := F_shell ∘ cdxUltra25_meridianExitAnnulusModel d
      hU := hU, hSub := hsub, hcd := hcd, hbij := hbij, hinj := hinj.mono hsub }
  have hB_sub_dom : B_exit.F '' cdx25B_annulus ⊆ F_shell '' swarmParTorusOpenDom := by
    obtain ⟨_, _, _, hDom, _⟩ := cdxUltra25_meridianExitAnnulus_regular hd hd'
    rintro _ ⟨z, hz, rfl⟩; exact ⟨_, hDom (hsub hz), rfl⟩
  let V_exit : Set M := W ∩ (Z_all ∪ Set.range Sph'.D_sph.disc.framing ∪ F_shell '' swarmFullThickTorus4D)ᶜ
  have hVexit_open : IsOpen V_exit := hW.inter ((hZ_sph_cl.union hShell_cl).isOpen_compl)
  have hRoom_exit : ∀ q : attachingRegion, B_exit.F (handleToEuc4 q.1) ∈ V_exit := fun q => by
    have hqA : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1 : ℝ) ≤ 1) (by norm_num) q
    have hqO : handleToEuc4 q.1 ∈ cdx25B_openAnnulus := by
      refine ⟨hqA.1, ?_, hqA.2.2⟩
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))).1‖ < 3 / 2
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp q.2]; norm_num
    refine ⟨hF_room (hB_sub_dom ⟨_, hqA, rfl⟩), ?_⟩
    rintro ((hz | hsph) | hsh)
    · exact Set.disjoint_left.mp hClear_exit ⟨_, hqA, rfl⟩ (Or.inl hz)
    · exact Set.disjoint_left.mp hClear_exit ⟨_, hqA, rfl⟩ (Or.inr hsph)
    · exact Set.disjoint_left.mp hOpen_exit ⟨_, hqO, rfl⟩ hsh
  obtain ⟨C_full, hFull_in, hFull_out', hFull_sub, _⟩ :=
    cdx25B2_join_annuli C_in B_exit hVexit_open (fun q => (hMatch q).trans (hIn q).symm) hDisj_exit hRoom_exit
  have hFull_out : ∀ q : attachingRegion,
      C_full.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = ((Body.branch x).bB j).map q :=
    fun q => (hFull_out' q).trans (hOut q)
  have hFull_W : C_full.F '' cdx25B_annulus ⊆ W :=
    hFull_sub.trans (union_subset (union_subset hCin_room inter_subset_left) (hB_sub_dom.trans hF_room))
  have hVexit_Z : Disjoint V_exit Z_all := Set.disjoint_left.mpr fun _ hv hz => hv.2 (Or.inl (Or.inl hz))
  have hVexit_sph : Disjoint (Sph'.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) V_exit :=
    Set.disjoint_left.mpr fun _ hs hv => hv.2 (Or.inl (Or.inr (Set.image_subset_range _ _ hs)))
  have hFull_Z : Disjoint (C_full.F '' cdx25B_annulus) Z_all :=
    ((hCin_obs.mono_right subset_union_left).union_left hVexit_Z |>.union_left
      (hClear_exit.mono_right subset_union_left)).mono_left hFull_sub
  have hFull_sph : Disjoint (Sph'.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (C_full.F '' cdx25B_annulus) :=
    ((hCin_sph.union_right hVexit_sph).union_right (hF_sph.mono_right hB_sub_dom)).mono_right hFull_sub
  let V_in : Set M := W ∩ Z_allᶜ
  have hVin_open : IsOpen V_in := hW.inter hZ_cl.isOpen_compl
  have hVin_seam : Set.range (s31cFramedDiskBoundaryFlip Sph'.b_punc flipW).map ⊆ V_in := by
    rintro _ ⟨q, rfl⟩
    have hqA : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1 : ℝ) ≤ 1) (by norm_num) q
    rw [← hCin_in q]
    exact ⟨hCin_room ⟨_, hqA, rfl⟩, fun hz => Set.disjoint_left.mp hCin_obs ⟨_, hqA, rfl⟩ (Or.inl hz)⟩
  have hAnn_Z : Disjoint (C_full.F '' cdx25B_annulus ∪ V_in) Z_all :=
    Disjoint.union_left hFull_Z (Set.disjoint_left.mpr fun _ hv => hv.2)
  let A_ext : Cdx25BExteriorAnnulusData Body x j (s31c_smoothCap_flipNormal Sph'.D_sph flipW) :=
    { U := C_full.U, F := C_full.F, hU_open := C_full.hU, hAnn_sub := C_full.hSub
      hF_cd := C_full.hcd, hF_bij := C_full.hbij, hF_inj := C_full.hinj
      hIn := fun q => (hFull_in q).trans (hCin_in q), hOut := hFull_out
      hDisj_sphere := by rwa [s31c_smoothCap_flipNormal_open_eq]
      V := V_in, hV_open := hVin_open, hV_seam := hVin_seam
      hAnn_K := hAnn_Z.mono_right (subset_union_left.trans subset_union_left)
      hOpen_clear := (hAnn_Z.mono_left (union_subset_union_left _ (Set.image_mono fun _ hz => ⟨hz.1, hz.2.1.le, hz.2.2⟩))).mono_right
        (subset_union_right.trans subset_union_left)
      hAnn_exact := hAnn_Z.mono_right subset_union_right
      merTube := W, hAnn_mer := union_subset hFull_W inter_subset_left, hMer_small := hSmall }
  exact ⟨⟨A_ext⟩, childBAnn_singleChildB_of_flippedAnnulus Body x j Sph' flipW A_ext⟩

/-- Lightweight interface for the Stage-1 torus meridian tube (legs 1–4 of `S31C_04B2A2` tightened
to `r ≤ r_end` on `{1 ≤ ‖u‖ ≤ 5/4}` so it joins cleanly onto `childBAnn_stage1_baseToTorus_bridge4D`). -/
structure ChildBAnnStage1TorusTubeSpec
    (Body : Extra05ESub25BodyData G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    (W : Set M)
    (Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
      (⋃ y, (Body.branch y).bodyEnv) (s2bParBranchTorusIdx ((Body.branch x).target j)).1)
    (L_end : Euc 2 →L[ℝ] Euc 2) (ε_seam L_push δ_tor_max : ℝ) (K_env : Set M) where
  α_exit : ℝ
  r_end : ℝ
  δ_tor : ℝ
  hα_lo : s31cMerTubeSeamAlpha + (3 / 4 : ℝ) * L_push ≤ α_exit
  hα_hi : α_exit ≤ s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push
  hrend_lo : 1 + (3 / 2 : ℝ) * ε_seam ≤ r_end
  hrend_hi : r_end ≤ 1 + 2 * ε_seam
  hδtor0 : 0 < δ_tor
  hδtor_le : δ_tor ≤ δ_tor_max
  A_tor : Cdx25B2RegularAnnulus M
  hIn : ∀ q : attachingRegion,
    let y := (Body.branch x).target j
    let t := s2bParBranchTorusIdx y
    A_tor.F (handleToEuc4 q.1) =
      ((S1.t t.1).torusMap t.2.1 ∘ s31cMerTubeChart4D y.2.1.isRight)
        (euc2ProdToEuc4 (WithLp.toLp 2 ![α_exit, 0] + δ_tor • L_end q.1.2.1, r_end • q.1.1.1))
  hOut : ∀ q : attachingRegion,
    A_tor.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = ((Body.branch x).bB j).map q
  hSub_W : A_tor.F '' cdx25B_annulus ⊆ W
  hDisj_sph : Disjoint (Sph'.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (A_tor.F '' cdx25B_annulus)
  hDisj_K : Disjoint (A_tor.F '' cdx25B_annulus) (stage3WhitneyObstacle P Qv.Q.S.F')
  hDisj_exact : Disjoint (A_tor.F '' cdx25B_annulus)
    (⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Set.range (sep.M_B1 m).disc.core)
  hOpen_clear : Disjoint (A_tor.F '' cdx25B_openAnnulus)
    ((⋃ l, (S1.T l).stage.toThickened.thickening) ∪ (⋃ y, (Body.branch y).bodyEnv) ∪
      SwarmV5Close.v5cStage1ExtObstacle S1 x.1)
  hInner_in_box : ∀ z ∈ cdx25B_annulus, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 →
    let y := (Body.branch x).target j
    let t := s2bParBranchTorusIdx y
    A_tor.F z ∈ ((S1.t t.1).torusMap t.2.1 ∘ s31cMerTubeChart4D y.2.1.isRight) ''
      childBAnnProdBox (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]) (2 * L_push) r_end
  hOuter_disj_Kenv : ∀ z ∈ cdx25B_annulus, 5 / 4 ≤ ‖(euc4ToEuc2Prod z).1‖ → A_tor.F z ∉ K_env

set_option maxHeartbeats 1200000 in
/-- **Full Stage-1 Torus-to-Dual-Sphere `ChildB` Assembly (`childBAnn_singleChildB_of_stage1TorusTube`)**:
Joins `childBAnn_stage1_baseToTorus_bridge4D` (`02A`) with any `ChildBAnnStage1TorusTubeSpec` into
literal `Cdx25BExteriorAnnulusData Body x j (s31c_smoothCap_flipNormal Sph'.D_sph flipW)` and
literal `Nonempty (S31CSub25SingleChildBCap Body x j)`. -/
theorem childBAnn_singleChildB_of_stage1TorusTube
    (Body : Extra05ESub25BodyData G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (own : S2BOwnBaseProbe Qv hLift)
    (hOwn : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) own.Z_own_probe)
    (hRetNS : ∀ m : Qv.Q.S.κ, m ≠ (s2bParBranchTorusIdx ((Body.branch x).target j)).1 →
      Disjoint (S1.B.swarmRetainedBase S1.ρ (s2bParBranchTorusIdx ((Body.branch x).target j)).1)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (hCL : V0Stage1ClosedLocalFillClear S1)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
      (⋃ y, (Body.branch y).bodyEnv) (s2bParBranchTorusIdx ((Body.branch x).target j)).1)
    {W : Set M} (hW : IsOpen W)
    (hRoom : S1.B.swarmRetainedBase S1.ρ (s2bParBranchTorusIdx ((Body.branch x).target j)).1 ⊆ W)
    (hSmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) W)
    (hArr_sub_W : (((S1.B.base (s2bParBranchTorusIdx ((Body.branch x).target j)).1).F
        (S1.ρ (s2bParBranchTorusIdx ((Body.branch x).target j)).1) ∘ Sph.Φ_str.toEquiv) ''
      cdx25B_turnArrival Sph) ⊆ W)
    (hArr_clear_closedLoc : Disjoint
      (((S1.B.base (s2bParBranchTorusIdx ((Body.branch x).target j)).1).F
          (S1.ρ (s2bParBranchTorusIdx ((Body.branch x).target j)).1) ∘ Sph.Φ_str.toEquiv) ''
        cdx25B_turnArrival Sph)
      (SwarmV5Close.v5cStage1ExtObstacle S1 x.1))
    (L_end : Euc 2 →L[ℝ] Euc 2) (hLend_bij : Function.Bijective L_end) (hLend_norm : ∀ w : Euc 2, ‖L_end w‖ = ‖w‖)
    (hTorTube : ∀ (Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
        (⋃ y, (Body.branch y).bodyEnv) (s2bParBranchTorusIdx ((Body.branch x).target j)).1)
      (ε_seam L_push δ_tor_max : ℝ) (K_env : Set M),
      0 < ε_seam → 0 < L_push → 0 < δ_tor_max → IsCompact K_env → K_env ⊆ W →
      Disjoint K_env (((S1.t (s2bParBranchTorusIdx ((Body.branch x).target j)).1).torusMap
          (s2bParBranchTorusIdx ((Body.branch x).target j)).2.1 ∘
        s31cMerTubeChart4D ((Body.branch x).target j).2.1.isRight) ''
        (euc2ProdToEuc4 '' ({WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]} ×ˢ Metric.closedBall (0 : Euc 2) (1 + 6 * ε_seam)))) →
      Nonempty (ChildBAnnStage1TorusTubeSpec Body x j W Sph' L_end ε_seam L_push δ_tor_max K_env)) :
    (∃ (Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
        (⋃ y, (Body.branch y).bodyEnv) (s2bParBranchTorusIdx ((Body.branch x).target j)).1)
      (flipW : Bool),
      Nonempty (Cdx25BExteriorAnnulusData Body x j (s31c_smoothCap_flipNormal Sph'.D_sph flipW))) ∧
    Nonempty (S31CSub25SingleChildBCap Body x j) := by
  let y := (Body.branch x).target j
  let t := s2bParBranchTorusIdx y
  obtain ⟨Sph', flipW, ε_seam, L_push, δ_tor_max, K_env, _, _, _, _, _, _,
    hεseam0, hLpush0, hδmax0, hKenv_cpt, _, _, hKenv_W_of, hKenv_sph, hKenv_K, hKenv_body,
    hKenv_stage1, hKenv_exact, hKenv_seamDrop, hKenv_ext_of, hBridge⟩ :=
    childBAnn_stage1_baseToTorus_bridge4D Body t.1 Sph hFull own hOwn hRetNS hCL t.2.1 t.2.2 y.2.1.isRight
      L_end hLend_bij hLend_norm hW hRoom hSmall
  have hKenv_W : K_env ⊆ W := hKenv_W_of hArr_sub_W
  have hKenv_ext : Disjoint K_env (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) := hKenv_ext_of x hArr_clear_closedLoc
  obtain ⟨T⟩ := hTorTube Sph' ε_seam L_push δ_tor_max K_env hεseam0 hLpush0 hδmax0 hKenv_cpt hKenv_W hKenv_seamDrop
  obtain ⟨C_bridge, V_tor, hVtor_open, hVtor_K, hCb_in, hCb_out, hBdy_Vtor, hCb_K, hCb_open_disj⟩ :=
    hBridge T.α_exit T.r_end T.δ_tor T.hα_lo T.hα_hi T.hrend_lo T.hrend_hi T.hδtor0 T.hδtor_le
  have hDisj_tor : Disjoint (C_bridge.F '' cdx25B_openAnnulus) (T.A_tor.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro y_pt hy1 ⟨z₂, hz₂, rfl⟩
    by_cases hle : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 5 / 4
    · exact Set.disjoint_left.mp hCb_open_disj hy1 (T.hInner_in_box z₂ hz₂ hle)
    · obtain ⟨z₁, hz₁, hEq⟩ := hy1
      exact T.hOuter_disj_Kenv z₂ hz₂ (le_of_not_ge hle) (hEq ▸ hCb_K ⟨z₁, ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩, rfl⟩)
  obtain ⟨C_full, hFull_in, hFull_out, hFull_sub, hFull_open⟩ :=
    cdx25B2_join_annuli C_bridge T.A_tor hVtor_open (fun q => (hCb_out q).trans (T.hIn q).symm) hDisj_tor
      (fun q => (T.hIn q).symm ▸ hBdy_Vtor q)
  let Z_all : Set M := stage3WhitneyObstacle P Qv.Q.S.F' ∪
    ((⋃ l, (S1.T l).stage.toThickened.thickening) ∪ (⋃ z, (Body.branch z).bodyEnv) ∪
      SwarmV5Close.v5cStage1ExtObstacle S1 x.1) ∪
    (⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Set.range (sep.M_B1 m).disc.core)
  let V_in : Set M := W ∩ Z_allᶜ
  have hVin_open : IsOpen V_in := hW.inter (childBAnn_exteriorAnnulusObs_closed Body x).isOpen_compl
  have hKenv_Z : Disjoint K_env Z_all :=
    Disjoint.union_right (Disjoint.union_right hKenv_K (Disjoint.union_right (Disjoint.union_right hKenv_stage1 hKenv_body) hKenv_ext)) hKenv_exact
  have hVin_seam : Set.range (s31cFramedDiskBoundaryFlip Sph'.b_punc flipW).map ⊆ V_in := by
    rintro _ ⟨q, rfl⟩
    have hqA : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1 : ℝ) ≤ 1) (by norm_num) q
    have hqK : (s31cFramedDiskBoundaryFlip Sph'.b_punc flipW).map q ∈ K_env := by
      rw [← hCb_in q]; exact hCb_K ⟨_, hqA, rfl⟩
    exact ⟨hKenv_W hqK, fun hz => Set.disjoint_left.mp hKenv_Z hqK hz⟩
  have hVin_Z : Disjoint V_in Z_all := Set.disjoint_left.mpr fun _ hv => hv.2
  have hFull_sub_KW : C_full.F '' cdx25B_annulus ⊆ K_env ∪ T.A_tor.F '' cdx25B_annulus :=
    hFull_sub.trans (union_subset (union_subset (hCb_K.trans subset_union_left) (hVtor_K.trans subset_union_left)) subset_union_right)
  have hFull_open_sub : C_full.F '' cdx25B_openAnnulus ⊆ K_env ∪ T.A_tor.F '' cdx25B_openAnnulus :=
    hFull_open.trans (union_subset (union_subset (hCb_K.trans subset_union_left) (hVtor_K.trans subset_union_left)) subset_union_right)
  let A_ext : Cdx25BExteriorAnnulusData Body x j (s31c_smoothCap_flipNormal Sph'.D_sph flipW) :=
    { U := C_full.U, F := C_full.F, hU_open := C_full.hU, hAnn_sub := C_full.hSub
      hF_cd := C_full.hcd, hF_bij := C_full.hbij, hF_inj := C_full.hinj
      hIn := fun q => (hFull_in q).trans (hCb_in q), hOut := fun q => (hFull_out q).trans (T.hOut q)
      hDisj_sphere := by
        rw [s31c_smoothCap_flipNormal_open_eq]
        exact (hKenv_sph.union_right T.hDisj_sph).mono_right hFull_sub_KW
      V := V_in, hV_open := hVin_open, hV_seam := hVin_seam
      hAnn_K := Disjoint.union_left ((hKenv_K.union_left T.hDisj_K).mono_left hFull_sub_KW)
        (hVin_Z.mono_right (subset_union_left.trans subset_union_left))
      hOpen_clear := Disjoint.union_left
        ((((hKenv_stage1.union_right hKenv_body).union_right hKenv_ext).union_left T.hOpen_clear).mono_left hFull_open_sub)
        (hVin_Z.mono_right (subset_union_right.trans subset_union_left))
      hAnn_exact := Disjoint.union_left ((hKenv_exact.union_left T.hDisj_exact).mono_left hFull_sub_KW)
        (hVin_Z.mono_right subset_union_right)
      merTube := W, hAnn_mer := union_subset (hFull_sub_KW.trans (union_subset hKenv_W T.hSub_W)) inter_subset_left
      hMer_small := hSmall }
  exact ⟨⟨Sph', flipW, ⟨A_ext⟩⟩, childBAnn_singleChildB_of_flippedAnnulus Body x j Sph' flipW A_ext⟩

end WideExitAndStage1TorusAssembly

#print axioms childBAnn_unflip_exteriorAnnulus
#print axioms childBAnn_singleChildB_of_flippedAnnulus
#print axioms childBAnn_childB_of_flippedExteriorAnnuli
#print axioms childBAnn_exteriorAnnulus_of_wideExitCorridor
#print axioms childBAnn_singleChildB_of_stage1TorusTube

end Poincare4DModern.Core
