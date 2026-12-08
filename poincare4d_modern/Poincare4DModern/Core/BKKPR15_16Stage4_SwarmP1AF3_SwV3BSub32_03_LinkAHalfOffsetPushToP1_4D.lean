/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BSub32_02_ControlledSupplyTopDown4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BSub32_03A_HalfOffsetWallAndCollarDock4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_03G_MixedDirectControlledAssembly4D

/-!
# Path Alpha `V3B` Link A Auto-Wall-Chart Reframe & Positive-Only `SwV3BSub32P1Good` Closer (`SwV3BSub32_03`)
Bridges `SwBBPush_04` + `SwV3BSub32_03A` + `Sub24_07B` + `CdxSolUltra_03F/03G` directly into frozen
`SwV3BSub32_02.SwV3BSub32P1Good` (strictly `[propext, Classical.choice, Quot.sound]`). -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Auto-Wall-Chart `SwBBPush_04` Reframe & `Sub24_07B` Positive-Branch Stage -/

section AutoReframeAndStage

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- `SwBBPush_04` + `Sub24Seal_06` auto-wall-chart reframe (no manual `U_wall`/`hFw_cd`/`hFw_bij`). -/
theorem swV3BSub32_03_reframe_2DCore_cap_with_autoWallChart
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {L : Set M} (hL_cl : IsClosed L) {b : FramedDiskBoundary M L} (C : SmoothCap4D b)
    {g m : ℕ} {R_src R_bdy : ℝ} (hRsrc_lt : R_src < R_bdy) (hRb1 : R_bdy < 1)
    (u_p : Fin g → Euc 2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j) (hu_in : ∀ j, ‖u_p j‖ + δ j < R_src)
    (hu_disj : Pairwise fun j₁ j₂ : Fin g => δ j₁ + δ j₂ < ‖u_p j₁ - u_p j₂‖)
    (c : Fin m → Euc 2) (r_wall R_mid R_out R_wall r_G : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r_wall i) (hrM : ∀ i, r_wall i < R_mid i)
    (hMo : ∀ i, R_mid i < R_out i) (hoW : ∀ i, R_out i ≤ R_wall i)
    (hc_in : ∀ i, ‖c i‖ + R_wall i < R_src) (hrG : ∀ i, 0 < r_G i)
    (hc_disj : Pairwise fun i₁ i₂ : Fin m => R_wall i₁ + R_wall i₂ < ‖c i₁ - c i₂‖)
    (hc_avoid_u : ∀ (i : Fin m) (j : Fin g), R_wall i + δ j < ‖c i - u_p j‖)
    (l_of : Fin m → Qv.Q.S.κ) (θ_of θ₀_of e_of s_r s_w : Fin m → ℝ)
    (hθ_of : ∀ i, |θ_of i| ≤ 3 / 4) (he0_of : ∀ i, e_of i ≠ 0) (he_of : ∀ i, |e_of i| ≤ 1 / 4)
    (hsr0 : ∀ i, 0 < s_r i) (hsw0 : ∀ i, 0 < s_w i)
    (hru_pos : ∀ i u', u' ∈ Metric.closedBall (c i) (R_mid i) → 0 < 1 + s_r i * (u' 0 - c i 0))
    (hru_le : ∀ i u', u' ∈ Metric.closedBall (c i) (R_mid i) → 1 + s_r i * (u' 0 - c i 0) ≤ 3 / 2)
    (hw_le : ∀ i u', u' ∈ Metric.closedBall (c i) (R_mid i) → |s_w i * (u' 1 - c i 1)| ≤ 2)
    (hseg_strict : ∀ i, Real.sqrt (1 - Real.sin (θ_of i) ^ 2) / s_w i < r_wall i)
    (G : Fin m → Euc4 → Euc4)
    (hG_cd : ∀ i, ContDiffOn ℝ ∞ (G i)
      {z : Euc4 | ‖euc4FstCLM z - c i‖ < R_out i ∧ ‖euc4SndCLM z‖ < r_G i})
    (hG_maps : ∀ i z, ‖euc4FstCLM z - c i‖ < R_out i → ‖euc4SndCLM z‖ < r_G i →
      G i z ∈ swV3BSub32AffineWallBox (c i) (s_r i) (s_w i))
    (hG_eq : ∀ i z, ‖euc4FstCLM z - c i‖ < R_out i → ‖euc4SndCLM z‖ < r_G i →
      swBBPush04AffineRealWall Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i) (s_r i) (s_w i) (c i) (G i z) =
        C.disc.extMap z)
    (hG_core : ∀ i (u : Euc 2), ‖u - c i‖ < R_out i →
      G i (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0))
    (sgn_n φ₀ : Fin m → ℝ) (hsgn : ∀ i, sgn_n i = 1 ∨ sgn_n i = -1)
    (hdet : ∀ i (u : Euc 2), ‖u - c i‖ < R_out i →
      0 < sgn_n i * swBBPush03Det2 (swBBPush03NormJac (G i) u))
    (hw₀ : ∀ i (u : Euc 2), ‖u - c i‖ < R_out i →
      let A := swBBPush03NormJac (G i) u
      0 < Real.cos (φ₀ i) * (sgn_n i * A 0 0 + A 1 1) +
        Real.sin (φ₀ i) * (A 1 0 - sgn_n i * A 0 1))
    (hOutside_C : ∀ u' : Euc 2, ‖u'‖ < 1 →
      (∀ j : Fin g, δ j ≤ ‖u' - u_p j‖) → (∀ i : Fin m, R_mid i ≤ ‖u' - c i‖) →
      ∀ v : ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) :
    ∃ (C' : SmoothCap4D b) (ρ_ext : Euc 2 → ℝ),
      (∀ u, 0 < ρ_ext u ∧ ρ_ext u ≤ 1) ∧
      (∀ u, R_bdy ≤ ‖u‖ → ρ_ext u = 1) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ z : Euc4, (∀ i : Fin m, R_mid i ≤ ‖euc4FstCLM z - c i‖) →
        C'.disc.extMap z =
          C.disc.extMap (euc2ProdToEuc4 (euc4FstCLM z, ρ_ext (euc4FstCLM z) • euc4SndCLM z))) ∧
      (∀ (u' : Euc 2) (v : ClosedD2), R_src ≤ ‖u'‖ → ‖u'‖ < 1 →
        C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) ∧
      (∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin g, δ j ≤ ‖u' - u_p j‖) →
        ∀ v : ClosedD2,
          C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∈ v6StepDKbB Qv ↔
            C'.disc.extMap (euc2ProdToEuc4 (u', 0)) ∈ v6StepDKbB Qv) ∧
      (∀ (u₀' u₁' : Euc 2), ‖u₀'‖ < 1 → ‖u₁'‖ < 1 →
        (∀ j : Fin g, δ j < ‖u₀' - u_p j‖) → (∀ j : Fin g, δ j < ‖u₁' - u_p j‖) →
        C'.disc.extMap (euc2ProdToEuc4 (u₀', 0)) ∉ v6StepDKbB Qv →
        C'.disc.extMap (euc2ProdToEuc4 (u₁', 0)) ∉ v6StepDKbB Qv →
        ∃ β : C(unitInterval, Euc 2), β 0 = u₀' ∧ β 1 = u₁' ∧
          ∀ s : unitInterval, ‖β s‖ < 1 ∧ (∀ j : Fin g, δ j < ‖β s - u_p j‖) ∧
            C'.disc.extMap (euc2ProdToEuc4 (β s, 0)) ∉ v6StepDKbB Qv) := by
  have hReg (i : Fin m) := swV3BSub32_03_affineWall_regular_embedding Qv hLift hCorner_pw (l_of i)
    (θ₀ := θ₀_of i) (c i) (hθ_of i) (he0_of i) (he_of i) (hsr0 i).ne' (hsw0 i).ne'
  exact swBBPush04_reframed_realWall_to_prePuncture_v3b_base Qv hLift hCorner_pw hL_cl C
    hRsrc_lt hRb1 u_p δ hδ0 hu_in hu_disj c r_wall R_mid R_out R_wall r_G hr0 hrM hMo hoW
    hc_in hrG hc_disj hc_avoid_u l_of θ_of θ₀_of e_of s_r s_w hθ_of he_of hsr0 hsw0
    hru_pos hru_le hw_le hseg_strict
    (fun i => swV3BSub32AffineWallBox (c i) (s_r i) (s_w i))
    (fun i => swV3BSub32AffineWallBox_isOpen (c i) (s_r i) (s_w i))
    (fun i => (hReg i).1) (fun i => (hReg i).2.1)
    G hG_cd hG_maps hG_eq hG_core sgn_n φ₀ hsgn hdet hw₀ hOutside_C

omit [SecondCountableTopology M] in
/-- Glues `g ≥ 1` donor handles onto any pre-puncture `V3B` reframed cap `C'` via `Sub24_07B`. -/
theorem swV3BSub32_03_stage_of_reframed_cap_and_handles
    {L : Set M} {b : FramedDiskBoundary M L} (C' : SmoothCap4D b)
    {g : ℕ} (hg : 1 ≤ g) {R_src : ℝ} (hRsrc0 : 0 < R_src) (hRsrc1 : R_src < 1)
    (u_p : Fin g → Euc 2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j) (hu_in : ∀ j, ‖u_p j‖ + δ j < R_src)
    (hu_disj : Pairwise fun j₁ j₂ => δ j₁ + δ j₂ < ‖u_p j₁ - u_p j₂‖)
    (hC_inj : Set.InjOn C'.disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u_p j‖}))
    (torusMap : Fin g → Euc4 → M) (torusOpenDom : Fin g → Set Euc4)
    (htor_open : ∀ j, IsOpen (torusOpenDom j))
    (htor_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap j) (torusOpenDom j))
    (htor_bij : ∀ j, ∀ z ∈ torusOpenDom j,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap j z) ∘ torusMap j) z))
    (htor_dom : ∀ j, modelPuncturedTorus4D ⊆ torusOpenDom j)
    (htor_inj : ∀ j, Set.InjOn (torusMap j) modelPuncturedTorus4D)
    (htor_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint (torusMap j₁ '' modelPuncturedTorus4D) (torusMap j₂ '' modelPuncturedTorus4D))
    (htor_K : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) L)
    (seamParam : Fin g → (BoundaryS1 ≃ₜ torusPuncturedBdry))
    (hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
      C'.disc.extMap (handleToEuc4 (⟨u_p j + δ j • (p.1.1 : Euc 2), by
        rw [mem_closedBall_zero_iff]
        calc ‖u_p j + δ j • (p.1.1 : Euc 2)‖ ≤ ‖u_p j‖ + ‖δ j • (p.1.1 : Euc 2)‖ := norm_add_le _ _
          _ = ‖u_p j‖ + δ j := by rw [norm_smul, Real.norm_of_nonneg (hδ0 j).le,
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := ((hu_in j).trans hRsrc1).le⟩, p.1.2)) =
      torusMap j (torusThickMap
        (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1 (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1))
    (hbase_inter_torus : ∀ j : Fin g,
      (C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u_p l‖})) ∩
        (torusMap j '' modelPuncturedTorus4D) =
      C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - u_p j‖ = δ j}))
    (hseam_open : ∀ (j : Fin g) (p : StandardHandle),
      ‖(p.1 : Euc 2) - u_p j‖ = δ j → (p.2 : Euc 2) ∈ OpenD2 →
      ∃ W : Set M, IsOpen W ∧ C'.disc.extMap (handleToEuc4 p) ∈ W ∧
        W ⊆ C'.disc.extMap '' (handleToEuc4 '' (handleInterior ∩
              {q : StandardHandle | ∀ l : Fin g, δ l < ‖(q.1 : Euc 2) - u_p l‖})) ∪
            (torusMap j '' modelPuncturedTorus4DInt) ∪
            C'.disc.extMap '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc 2) - u_p j‖ = δ j} ∩
              {q : StandardHandle | (q.2 : Euc 2) ∈ OpenD2})))
    {wall : Set M}
    (hTor_clear : ∀ j : Fin g, Disjoint (torusMap j '' modelPuncturedTorus4D) wall)
    (hOuter_pre : ∀ (u' : Euc 2) (v : ClosedD2), R_src ≤ ‖u'‖ → ‖u'‖ < 1 →
      C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ wall)
    (hFiber_pre : ∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin g, δ j ≤ ‖u' - u_p j‖) →
      ∀ v : ClosedD2,
        C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∈ wall ↔
        C'.disc.extMap (euc2ProdToEuc4 (u', 0)) ∈ wall)
    (hPath_pre : ∀ (u₀' u₁' : Euc 2), ‖u₀'‖ < 1 → ‖u₁'‖ < 1 →
      (∀ j : Fin g, δ j < ‖u₀' - u_p j‖) → (∀ j : Fin g, δ j < ‖u₁' - u_p j‖) →
      C'.disc.extMap (euc2ProdToEuc4 (u₀', 0)) ∉ wall →
      C'.disc.extMap (euc2ProdToEuc4 (u₁', 0)) ∉ wall →
      ∃ β : C(unitInterval, Euc 2), β 0 = u₀' ∧ β 1 = u₁' ∧
        ∀ s : unitInterval, ‖β s‖ < 1 ∧ (∀ j : Fin g, δ j < ‖β s - u_p j‖) ∧
          C'.disc.extMap (euc2ProdToEuc4 (β s, 0)) ∉ wall) :
    ∃ (S : SmoothModelSurfaceStage4D b) (hG : S.toThickened.genus = g),
      CdxAstraV3BStagePaths S wall ∧
      S.toThickened.thickening =
        C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u_p j‖} ∪
        ⋃ j : Fin g, torusMap j '' modelPuncturedTorus4D ∧
      (∀ (j : Fin g) (p : attachingRegion),
        (S.toThickened.basisA (j.cast hG.symm)).map p = torusMap j (torusBasisAMap p)) ∧
      (∀ (j : Fin g) (p : attachingRegion),
        (S.toThickened.basisB (j.cast hG.symm)).map p = torusMap j (torusBasisBMap p)) := by
  obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := C'.exists_open_bij_nhds
  have hDom : handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u_p j‖} ⊆ U_bij := by
    rintro _ ⟨p, _, rfl⟩; exact hUbij_sub ⟨p, trivial, rfl⟩
  have hBaseEq :
      C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u_p j‖}) =
        C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u_p j‖} := by
    ext y; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, (C'.disc.extMap_eq p).symm⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, C'.disc.extMap_eq p⟩
  have hC_K : Disjoint
      (C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u_p j‖})) L := by
    rw [hBaseEq]; exact C'.disc.disjoint_K.mono_left (Set.image_subset_range _ _)
  have hC_b : ∀ p : attachingRegion, C'.disc.extMap (handleToEuc4 p.1) = b.map p := fun p =>
    (C'.disc.extMap_eq p.1).trans (C'.disc.agrees_boundary p)
  let S_sub := sub24_07B_ofMultiPuncturedBase_outerAnnulus hg hRsrc0 hRsrc1 (R_out := 3 / 4)
    (by norm_num) (by norm_num) u_p δ hδ0 hu_in hu_disj
    C'.disc.extMap U_bij hUbij_open C'.disc.contMDiff_extMap.contMDiffOn hUbij hDom hC_inj hC_K hC_b
    torusMap torusOpenDom htor_open htor_cd htor_bij htor_dom htor_inj htor_pw htor_K
    seamParam hseam_glue hbase_inter_torus hseam_open
  let S : SmoothModelSurfaceStage4D b := S_sub.val
  obtain ⟨hG, ψ, hψ_fix, hψ_outer, hψ_map, hBase_eq, hTor_eq, hThick_eq, hBasisA_eq, hBasisB_eq⟩ := S_sub.property
  have hV3B := sub24_07B_v3bStageClear_of_outerAnnulus hg hRsrc1 (by norm_num : (3 / 4 : ℝ) < 1)
    u_p δ hδ0 C'.disc.extMap torusMap S hG ψ hψ_fix hψ_outer hψ_map hBase_eq hTor_eq
    hTor_clear hOuter_pre hFiber_pre hPath_pre
  exact ⟨S, hG, swRootWire_stagePaths_of_sub24_07B le_rfl hV3B, by rw [hThick_eq, hBaseEq],
    hBasisA_eq, hBasisB_eq⟩

end AutoReframeAndStage

/-! ## Section 2: Positive-Only Reduction into Frozen `SwV3BSub32_02.SwV3BSub32P1Good` -/

section PositiveOnlyToP1Good

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- **`P₁` Restricted Strictly to Positive-Crossing Branches (`Sel.P x ≠ ∅`)**. -/
structure SwV3BSub32PosP1Good
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (st_pos : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      SmoothModelSurfaceStage4D (extra05E_sub25_parBdry x.1)) : Prop where
  hV3B : ∀ x, CdxAstraV3BStagePaths (st_pos x) (v6StepDKbB Qv)
  hSeam : ∀ x, (st_pos x).toThickened.thickening ∩ (S1.T x.1.1).stage.toThickened.thickening =
    Set.range (extra05E_sub25_parBdry x.1).map
  hBody_pw : Pairwise fun x y =>
    Disjoint (st_pos x).toThickened.thickening (st_pos y).toThickened.thickening
  hBody_disj_foreign_stage1 : ∀ x (l : Qv.Q.S.κ), x.1.1 ≠ l →
    Disjoint (st_pos x).toThickened.thickening (S1.T l).stage.toThickened.thickening
  hBody_disj_localFill : ∀ x,
    Disjoint (st_pos x).toThickened.thickening (s2bLocalFillGropeUnion S1)
  hBody_ownCollar : ∀ x,
    Disjoint (st_pos x).toThickened.thickening ((Qv.Q.S.outerCollar x.1.1).collarMap '' outerCollarClosedHalf)
  hBody_foreignCollar : ∀ x (l : Qv.Q.S.κ), x.1.1 ≠ l →
    Disjoint (st_pos x).toThickened.thickening (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hBody_exact : ∀ x (m : Qv.Q.S.κ),
    Disjoint (st_pos x).toThickened.thickening (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  hBody_crescent : ∀ x (m : Qv.Q.S.κ),
    Disjoint (st_pos x).toThickened.thickening ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)
  hBody_small : ∀ x,
    HasControlDiameter r (extra05E_r1BodyRadius η_fill) (st_pos x).toThickened.thickening

/-- Direct discharge of `SwV3BSub32P1Good` (plus empty-branch `P₂` top caps) from `Sel.P x ≠ ∅` only. -/
theorem swV3BSub32_03_P1Good_of_posBranches
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
        cdxUltra25B_angularReserveUnion Qv) S1)
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (st_pos : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      SmoothModelSurfaceStage4D (extra05E_sub25_parBdry x.1))
    (hPos : SwV3BSub32PosP1Good sep Sel st_pos)
    (Z_pos : Set M) (hZ_cl : IsClosed Z_pos)
    (hPos_sub : ∀ x, (st_pos x).toThickened.thickening ⊆ Z_pos)
    (hZ_core : ∀ x, Sel.P x = ∅ → Disjoint (Set.range (G.C x).disc.core) Z_pos)
    (hZ_bdy : ∀ x, Sel.P x = ∅ → Disjoint (Set.range (extra05E_sub25_parBdry x).map) Z_pos) :
    ∃ (st : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        SmoothModelSurfaceStage4D (extra05E_sub25_parBdry x)),
      SwV3BSub32P1Good sep st ∧
      (∀ x (hx : Sel.P x ≠ ∅), st x = st_pos ⟨x, hx⟩) ∧
      (∀ x, Sel.P x = ∅ → Disjoint (st x).toThickened.thickening Z_pos) ∧
      ∃ (H_emp : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x = ∅},
          SmoothModelGrope4D (extra05E_sub25_parBdry x.1) 1),
        (∀ x, (H_emp x).stage = st x.1) ∧
        (∀ x, Disjoint ((H_emp x).bodyCarrier ∪ (H_emp x).openCapsCarrier) Z_pos) ∧
        (∀ x i, ((H_emp x).childA i).disc.doublePoints.Finite ∧
          ((H_emp x).childB i).disc.doublePoints.Finite ∧
          CdxUltra25TopCapGood (sep := sep) ((H_emp x).childA i) ∧
          CdxUltra25TopCapGood (sep := sep) ((H_emp x).childB i)) ∧
        (∀ x y, Disjoint (H_emp x).openCapsCarrier (st y).toThickened.thickening) ∧
        (∀ x l, Disjoint (H_emp x).openCapsCarrier (S1.T l).stage.toThickened.thickening) ∧
        (∀ x, Disjoint (H_emp x).openCapsCarrier (s2bLocalFillGropeUnion S1)) ∧
        (∀ x, Disjoint (H_emp x).openCapsCarrier
          ((Qv.Q.S.outerCollar x.1.1).collarMap '' outerCollarClosedHalf)) ∧
        (∀ x l, x.1.1 ≠ l → Disjoint (H_emp x).openCapsCarrier
          (Set.range (Qv.Q.S.outerCollar l).collarMap)) := by
  classical
  let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  let I0 := {x : I // Sel.P x = ∅}
  have hc := (v0Stage1ClearV3_closedLoc_mono_Z Set.subset_union_left hClear).1
  obtain ⟨E, hE_pw, _, hE_Z, _, hE_open⟩ :=
    cdxSolUltra_simultaneous_emptyBranch_embedded (sep := sep) (G := G)
      hFull probe hc.1 hc.2.1 Sel Z_pos hZ_cl hZ_core hZ_bdy
  have hB_ex (x : I0) := cdxSolUltra_halfBranch_of_embedded (sep := sep) (G := G) x.1 (E x) (hE_open x)
  choose B hB_sub using hB_ex
  let st : ∀ x : I, SmoothModelSurfaceStage4D (extra05E_sub25_parBdry x) := fun x =>
    if hx : Sel.P x = ∅ then (B ⟨x, hx⟩).1.stage else st_pos ⟨x, hx⟩
  have hst_emp (x : I) (hx : Sel.P x = ∅) : st x = (B ⟨x, hx⟩).1.stage := by dsimp only [st]; simp [hx]
  have hst_pos (x : I) (hx : Sel.P x ≠ ∅) : st x = st_pos ⟨x, hx⟩ := by dsimp only [st]; simp [hx]
  have hB_body (x : I0) : (B x).1.stage.toThickened.thickening = (B x).1.bodyCarrier :=
    (SwarmV5.swarmGuide_height1_bodyCarrier_eq (B x).1).symm
  have hEmp_sub (x : I0) : (st x.1).toThickened.thickening ⊆ Set.range (E x).C.disc.framing := by
    rw [hst_emp x.1 x.2, hB_body x]; exact subset_union_left.trans (hB_sub x)
  have hP1 : SwV3BSub32P1Good sep st :=
    { hV3B := fun x => by
        by_cases hx : Sel.P x = ∅
        · rcases (B ⟨x, hx⟩).2 with ⟨_, hVB, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
          rw [hst_emp x hx]; exact swRootWire_stagePaths_of_sub24_07B (by norm_num) hVB
        · rw [hst_pos x hx]; exact hPos.hV3B ⟨x, hx⟩
      hSeam := fun x => by
        by_cases hx : Sel.P x = ∅
        · rcases (B ⟨x, hx⟩).2 with ⟨hSeamB, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
          rw [hst_emp x hx, hB_body ⟨x, hx⟩]; exact hSeamB
        · rw [hst_pos x hx]; exact hPos.hSeam ⟨x, hx⟩
      hBody_pw := fun x y hxy => by
        dsimp only
        by_cases hx : Sel.P x = ∅ <;> by_cases hy : Sel.P y = ∅
        · exact (hE_pw (show (⟨x, hx⟩ : I0) ≠ ⟨y, hy⟩ from fun h => hxy (congrArg Subtype.val h))).mono
            (hEmp_sub ⟨x, hx⟩) (hEmp_sub ⟨y, hy⟩)
        · rw [hst_pos y hy]
          exact (hE_Z ⟨x, hx⟩).mono (hEmp_sub ⟨x, hx⟩) (hPos_sub ⟨y, hy⟩)
        · rw [hst_pos x hx]
          exact (hE_Z ⟨y, hy⟩).symm.mono (hPos_sub ⟨x, hx⟩) (hEmp_sub ⟨y, hy⟩)
        · rw [hst_pos x hx, hst_pos y hy]
          exact hPos.hBody_pw (fun h => hxy (congrArg Subtype.val h))
      hBody_disj_foreign_stage1 := fun x l hxl => by
        by_cases hx : Sel.P x = ∅
        · rcases (B ⟨x, hx⟩).2 with ⟨_, _, _, _, _, _, _, _, hForStB, _, _, _, _, _, _⟩
          rw [hst_emp x hx, hB_body ⟨x, hx⟩]; exact hForStB l hxl
        · rw [hst_pos x hx]; exact hPos.hBody_disj_foreign_stage1 ⟨x, hx⟩ l hxl
      hBody_disj_localFill := fun x => by
        by_cases hx : Sel.P x = ∅
        · rcases (B ⟨x, hx⟩).2 with ⟨_, _, _, _, _, _, _, _, _, hLocFillB, _, _, _, _, _⟩
          rw [hst_emp x hx, hB_body ⟨x, hx⟩]; exact hLocFillB.mono_left subset_union_left
        · rw [hst_pos x hx]; exact hPos.hBody_disj_localFill ⟨x, hx⟩
      hBody_ownCollar := fun x => by
        by_cases hx : Sel.P x = ∅
        · rcases (B ⟨x, hx⟩).2 with ⟨_, _, _, _, _, _, _, _, _, _, _, hOwnColB, _, _, _⟩
          rw [hst_emp x hx, hB_body ⟨x, hx⟩]; exact hOwnColB.mono_left subset_union_left
        · rw [hst_pos x hx]; exact hPos.hBody_ownCollar ⟨x, hx⟩
      hBody_foreignCollar := fun x l hxl => by
        by_cases hx : Sel.P x = ∅
        · rcases (B ⟨x, hx⟩).2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hForColB, _, _⟩
          rw [hst_emp x hx, hB_body ⟨x, hx⟩]; exact (hForColB l hxl).mono_left subset_union_left
        · rw [hst_pos x hx]; exact hPos.hBody_foreignCollar ⟨x, hx⟩ l hxl
      hBody_exact := fun x m => by
        by_cases hx : Sel.P x = ∅
        · rcases (B ⟨x, hx⟩).2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hExB, _⟩
          rw [hst_emp x hx, hB_body ⟨x, hx⟩]; exact hExB m
        · rw [hst_pos x hx]; exact hPos.hBody_exact ⟨x, hx⟩ m
      hBody_crescent := fun x m => by
        by_cases hx : Sel.P x = ∅
        · rcases (B ⟨x, hx⟩).2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hCrB⟩
          rw [hst_emp x hx, hB_body ⟨x, hx⟩]; exact hCrB m
        · rw [hst_pos x hx]; exact hPos.hBody_crescent ⟨x, hx⟩ m
      hBody_small := fun x => by
        by_cases hx : Sel.P x = ∅
        · rcases (B ⟨x, hx⟩).2 with ⟨_, _, _, _, _, _, hBodySmB, _, _, _, _, _, _, _, _⟩
          rw [hst_emp x hx, hB_body ⟨x, hx⟩]; exact hBodySmB
        · rw [hst_pos x hx]; exact hPos.hBody_small ⟨x, hx⟩ }
  refine ⟨st, hP1, hst_pos, fun x hx => (hE_Z ⟨x, hx⟩).mono_left (hEmp_sub ⟨x, hx⟩),
    fun x => (B x).1, fun x => (hst_emp x.1 x.2).symm,
    fun x => (hE_Z x).mono_left (hB_sub x),
    fun x i => by
      rcases (B x).2 with ⟨_, _, hFAB, hFBB, hGAB, hGBB, _, _, _, _, _, _, _, _, _⟩
      exact ⟨hFAB i, hFBB i, hGAB i, hGBB i⟩,
    fun x y => ?_,
    fun x l => by
      rcases (B x).2 with ⟨_, _, _, _, _, _, _, _, _, _, hOpenStB, _, _, _, _⟩
      exact hOpenStB l,
    fun x => by
      rcases (B x).2 with ⟨_, _, _, _, _, _, _, _, _, hLocFillB, _, _, _, _, _⟩
      exact hLocFillB.mono_left subset_union_right,
    fun x => by
      rcases (B x).2 with ⟨_, _, _, _, _, _, _, _, _, _, _, hOwnColB, _, _, _⟩
      exact hOwnColB.mono_left subset_union_right,
    fun x l hxl => by
      rcases (B x).2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hForColB, _, _⟩
      exact (hForColB l hxl).mono_left subset_union_right⟩
  by_cases hy : Sel.P y = ∅
  · by_cases hxy : x.1 = y
    · subst hxy
      rw [hst_emp x.1 x.2, hB_body x]
      exact Disjoint.union_left
        (disjoint_iUnion_left.mpr fun j => (B x).1.child_openCaps_disj_body (.inl j))
        (disjoint_iUnion_left.mpr fun j => (B x).1.child_openCaps_disj_body (.inr j))
    · exact (hE_pw (show x ≠ ⟨y, hy⟩ from fun h => hxy (congrArg Subtype.val h))).mono
        (subset_union_right.trans (hB_sub x)) (hEmp_sub ⟨y, hy⟩)
  · rw [hst_pos y hy]
    exact (hE_Z x).mono (subset_union_right.trans (hB_sub x)) (hPos_sub ⟨y, hy⟩)

end PositiveOnlyToP1Good

#print axioms swV3BSub32_03_reframe_2DCore_cap_with_autoWallChart
#print axioms swV3BSub32_03_stage_of_reframed_cap_and_handles
#print axioms swV3BSub32_03_P1Good_of_posBranches

end Poincare4DModern.Core
