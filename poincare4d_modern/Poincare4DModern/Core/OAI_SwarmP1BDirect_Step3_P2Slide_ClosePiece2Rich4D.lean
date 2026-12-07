import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P2Slide_02_CutPushClear4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_24_RichPushSlideReduction4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_28_ScaledInnerFamilyGlue4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_35_GluedCoreHits4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_45_GuardedDirectEndgame4D

/-!
# Pillar 1B Direct V2 Step 3 — Unconditional Closure of `P1BStep3CdxS2P2_RichPushSlide`
# & `P1BStep3P181S3_S1_Piece2Rich` (`P2Slide_ClosePiece2Rich4D`)
(`OAI_SwarmP1BDirect_Step3_P2Slide_ClosePiece2Rich4D`)

Glues `P2Slide_02` (`p2Slide_02_build_pushedInner` + `p2Slide_02_build_clearedInner`)
with `CdxS2P2_28` (`cdxS2P2_glue_scaled_inner_family`), `CdxS2P2_35`
(`cdxS2P2_glued_core_hits`), `P2Slide_01` (`p2Slide_final_rich_collar_shrink_origPatch`),
and `CdxS2P2_24` (`cdxS2P2_step1_piece2Rich_of_pushSlide`) to unconditionally close:
- **`Poincare4DModern.Core.p2Slide_richPushSlide_uncond : P1BStep3CdxS2P2_RichPushSlide`**
- **`Poincare4DModern.Core.p2Slide_piece2Rich_uncond : P1BStep3P181S3_S1_Piece2Rich`**
- **`Poincare4DModern.Core.p2Slide_hP1B_v3_of_piece1Rich_only : P1BStep3P181S3_S1_Piece1Rich → Poincare4DModern.Core.hP1B_v3`**
- **`Poincare4DModern.Core.p2Slide_hP1B_v3_of_readyGraftEnv_only : CdxUltra3AGraftEnvOfReady → Poincare4DModern.Core.hP1B_v3`**

Zero banned tokens, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real

set_option maxHeartbeats 1800000 in
/-- **Unconditional Closure of `P1BStep3CdxS2P2_RichPushSlide`**:
Runs `P2Slide_02` (`PI` + `CI`), glues the cleared inner family `CI.I_cl` back into
`PI.C₀` (`CdxS2P2_28`), transfers transverse hits (`CdxS2P2_35`), and performs the
final normal collar shrink inside `scale` (`P2Slide_01`). -/
theorem p2Slide_richPushSlide_uncond : P1BStep3CdxS2P2_RichPushSlide := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 P0 P1 S_clean
    hSfor hScap _hSA1 _hSD hSmix A scale _rs hs0 hs32 _C_pre _hRs _hInj _hPw _hLf
    _hS _hA1 _hD3 _hBdyfor _hMix _hAnn H
  obtain ⟨PI⟩ := p2Slide_02_build_pushedInner P1 hCol S_clean hSfor hScap hSmix
  obtain ⟨CI⟩ := p2Slide_02_build_clearedInner P1 hCol S_clean PI
  let t (a : A) : ℝ := (PI.rs₀ a + 1) / 2
  have ht_lo (a : A) : 1 / 2 ≤ t a := by dsimp [t]; linarith [(PI.hrs₀ a).1, (PI.hrs₀ a).2]
  have ht0 (a : A) : 0 < t a := by linarith [ht_lo a]
  have ht1 (a : A) : t a < 1 := by dsimp [t]; linarith [(PI.hrs₀ a).2]
  have hrs_le_t (a : A) : PI.rs₀ a ≤ t a := by dsimp [t]; linarith [(PI.hrs₀ a).2]
  have hs0_a (a : A) : 0 < PI.s_ann a := by linarith [(PI.hs_ann a).1]
  -- Step 1: Radial inner-cap gluing (`CdxS2P2_28`).
  obtain ⟨bG, G, η_g, hηg, hGinj, hGpw, hGsub, hGout, hGin, _hGb⟩ :=
    cdxS2P2_glue_scaled_inner_family PI.b₀ CI.b_cl PI.C₀ CI.I_cl
      PI.hC₀inj PI.hC₀pw CI.hIcl_inj CI.hIcl_pw CI.hIcl_lf
      t PI.s_ann CI.κ_cl ht0 ht1 hs0_a (fun a => (PI.hs_ann a).2)
      CI.hκ0 CI.hκ1 CI.hIcl_ann CI.hIcl_own CI.hIcl_other
  have hG_coreOut (a : A) (x : ClosedD2) (hx : t a ≤ ‖x.1‖) : (G a).disc.core x = (PI.C₀ a).disc.core x := by
    let p : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    change (G a).disc.framing p = _
    rw [hGout a p hx]
    change (PI.C₀ a).disc.extMap (euc2ProdToEuc4 (x.1, (CI.κ_cl a * η_g a) • (0 : Euc2))) = _
    rw [smul_zero]
    exact (PI.C₀ a).disc.extMap_eq p
  have hG_coreIn (a : A) (x : ClosedD2) (hx : ‖x.1‖ ≤ t a) :
      (G a).disc.core x = (CI.I_cl a).disc.core ⟨(t a)⁻¹ • x.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht0 a).le),
          inv_mul_le_iff₀ (ht0 a), mul_one]; exact hx)⟩ := by
    let p : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    let x' : ClosedD2 := ⟨(t a)⁻¹ • x.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht0 a).le),
        inv_mul_le_iff₀ (ht0 a), mul_one]; exact hx)⟩
    change (G a).disc.framing p = (CI.I_cl a).disc.core x'
    rw [hGin a p hx]
    change (CI.I_cl a).disc.extMap (euc2ProdToEuc4 (x'.1, η_g a • (0 : Euc2))) = _
    rw [smul_zero]
    exact discCoreMap4D_eq_core (CI.I_cl a).disc x'
  have hSepF (a : A) (h : H) :
      Disjoint ((PI.C₀ a).disc.core '' {x : ClosedD2 | t a ≤ ‖x.1‖}) (range (P1.F_patch h).core) :=
    (P1.hWh_disj_cap7 h a.1 a.2).symm.mono
      (cdxUltra3A_outerCore_sub_original P1 PI.C₀ PI.rs₀ PI.sc₀ PI.hrs₀ PI.hC₀ann a)
      (((P1.F_patch h).range_core_subset.trans (P1.hF_sub_OF h)).trans (P1.hOF_sub_W h))
  -- Step 2: Transfer transverse hits and finite incidence across radial gluing (`CdxS2P2_35`).
  obtain ⟨_hGhits, hGtr, hGfin⟩ := cdxS2P2_glued_core_hits PI.C₀ CI.I_cl G P1.F_patch t ht0 ht1
    hG_coreOut hG_coreIn hSepF CI.hIcl_hits CI.hIcl_tr CI.hIcl_fin
  have hG_annOrig (a : A) (p : StandardHandle) (hp : t a ≤ ‖(p.1 : Euc2)‖) :
      (G a).disc.framing p = (P1.cap7_pos a.1 a.2).disc.disc.extMap
        (euc2ProdToEuc4 (p.1.1, (PI.sc₀ a * (CI.κ_cl a * η_g a)) • p.2.1)) := by
    rw [hGout a p hp]
    have hκη0 : 0 < CI.κ_cl a * η_g a := mul_pos (CI.hκ0 a) (hηg a).1
    have hκη1 : CI.κ_cl a * η_g a ≤ 1 :=
      (mul_le_mul_of_nonneg_right (CI.hκ1 a) (hηg a).1.le).trans
        (by rw [one_mul]; linarith [(hηg a).2])
    let q : StandardHandle :=
      (p.1, ⟨(CI.κ_cl a * η_g a) • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hκη0.le]
        exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) hκη0.le).trans
          (by rw [mul_one]; exact hκη1))⟩)
    have hq : (PI.C₀ a).disc.extMap (euc2ProdToEuc4 (p.1.1, (CI.κ_cl a * η_g a) • p.2.1)) =
        (PI.C₀ a).disc.framing q := (PI.C₀ a).disc.extMap_eq q
    rw [hq, PI.hC₀ann a q ((hrs_le_t a).trans hp)]
    change (P1.cap7_pos a.1 a.2).disc.disc.extMap
      (euc2ProdToEuc4 (p.1.1, PI.sc₀ a • ((CI.κ_cl a * η_g a) • p.2.1))) = _
    rw [smul_smul]
  have hG_innerB (a : A) :
      ((G a).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ t a}) ∩
        (⋃ k, (P1.T6₁ k).baseCarrier) ⊆
        ⋃ h : H, (P1.F_patch h).core '' {u : ClosedD2 | ‖u.1‖ < CI.a_rad h} := by
    refine Subset.trans (inter_subset_inter_left _ ?_) (CI.hIcl_frameB a)
    rintro _ ⟨p, hp, rfl⟩
    rw [hGin a p hp]
    let q : StandardHandle :=
      (⟨(t a)⁻¹ • p.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht0 a).le),
          inv_mul_le_iff₀ (ht0 a), mul_one]; exact hp)⟩,
       ⟨η_g a • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (hηg a).1.le]
        exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) (hηg a).1.le).trans
          (by rw [mul_one]; linarith [(hηg a).2]))⟩)
    exact ⟨q, ((CI.I_cl a).disc.extMap_eq q).symm⟩
  -- Step 3: Final normal collar shrink inside `scale` (`P2Slide_01`).
  have hFinalEx (a : A) :=
    p2Slide_final_rich_collar_shrink_origPatch P1 hCol CI.a_rad a (bG a) (G a)
      (PI.sc₀ a * (CI.κ_cl a * η_g a)) (t a) (scale a) (hs0 a) (hs32 a)
      (mul_pos (PI.hsc₀ a).1 (mul_pos (CI.hκ0 a) (hηg a).1))
      (by
        have h1 : CI.κ_cl a * η_g a ≤ 1 :=
          (mul_le_mul_of_nonneg_right (CI.hκ1 a) (hηg a).1.le).trans
            (by rw [one_mul]; linarith [(hηg a).2])
        exact (mul_le_mul_of_nonneg_left h1 (PI.hsc₀ a).1.le).trans
          (by rw [mul_one]; exact (PI.hsc₀ a).2))
      (ht_lo a) (ht1 a) (hGinj a) (hG_annOrig a)
      (fun h => (hSepF a h).mono_left (by
        rintro _ ⟨u, hu, rfl⟩; exact ⟨u, hu, (hG_coreOut a u hu).symm⟩))
      (hG_innerB a)
  choose η_fin hη0 hη32 C_post _hηle _hηsc hBdySub hPost_inj hPost_subG hPost_core
    hPost_cmap hPost_ann hPost_colF hPost_openB using hFinalEx
  have hPost_sub (b : A) :
      range (C_post b).disc.framing ⊆ range (PI.I_post b).disc.framing ∪ range (PI.C₀ b).disc.framing :=
    (hPost_subG b).trans ((hGsub b).trans (union_subset_union (CI.hIcl_sub b) (image_subset_range _ _)))
  refine ⟨CI.a_rad, η_fin, t, hη0, hη32, C_post, CI.hRad, fun b => ⟨ht_lo b, ht1 b⟩,
    hPost_ann, hPost_inj,
    fun _ _ hn => (hGpw hn).mono (hPost_subG _) (hPost_subG _),
    hBdySub,
    fun b l i => (hPost_sub b |> Disjoint.mono_left) (Disjoint.union_left (PI.hIS b l i) (PI.hC₀S b l i)),
    fun b h => (hPost_sub b |> Disjoint.mono_left)
      (Disjoint.union_left ((PI.hIUA1 b h).mono_right subset_closure)
        ((PI.hC₀UA1 b h).mono_right subset_closure)),
    fun b h => (hPost_sub b |> Disjoint.mono_left) (Disjoint.union_left (PI.hID3 b h) (PI.hC₀D3 b h)),
    hPost_colF, hPost_openB, ?_, ?_, ?_⟩
  · intro b h x u hu
    rw [hPost_cmap b]
    exact hGtr b h x u hu
  · intro h
    have hEq : {p : A × ClosedD2 | (C_post p.1).disc.core p.2 ∈ range (P1.F_patch h).core} =
        {p : A × ClosedD2 | (G p.1).disc.core p.2 ∈ range (P1.F_patch h).core} := by
      ext p; simp only [mem_ofPred_eq, hPost_core]
    rw [hEq]; exact hGfin h
  · intro b x hx
    rcases hPost_sub b hx with hxI | hxC
    · exact p1bStep3_mixedChain_mono le_rfl (by omega) (PI.hImix b x hxI)
    · exact p1bStep3_mixedChain_mono le_rfl (by omega) (PI.hC₀mix b x hxC)

/-- **Unconditional Closure of Rich Step-1 Piece 2 (`P1BStep3P181S3_S1_Piece2Rich`)**! -/
theorem p2Slide_piece2Rich_uncond : P1BStep3P181S3_S1_Piece2Rich :=
  cdxS2P2_step1_piece2Rich_of_pushSlide p2Slide_richPushSlide_uncond

/-- **Pillar B Endpoint Reduced to Rich Piece 1 Only**:
`P1BStep3P181S3_S1_Piece1Rich → Poincare4DModern.Core.hP1B_v3`. -/
theorem p2Slide_hP1B_v3_of_piece1Rich_only
    (hP1 : P1BStep3P181S3_S1_Piece1Rich) : Poincare4DModern.Core.hP1B_v3 :=
  cdxS2P2_hP1B_v3_of_piece1_pushSlide hP1 p2Slide_richPushSlide_uncond

/-- **Pillar B Endpoint Reduced to `CdxUltra3AGraftEnvOfReady` Only**:
`CdxUltra3AGraftEnvOfReady → Poincare4DModern.Core.hP1B_v3`. -/
theorem p2Slide_hP1B_v3_of_readyGraftEnv_only
    (hEnv : CdxUltra3AGraftEnvOfReady) : Poincare4DModern.Core.hP1B_v3 :=
  cdxUltra3A_hP1B_v3_of_ready_graft_env_and_piece2 hEnv p2Slide_piece2Rich_uncond

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p2Slide_richPushSlide_uncond
#print axioms Poincare4DModern.Core.p2Slide_piece2Rich_uncond
#print axioms Poincare4DModern.Core.p2Slide_hP1B_v3_of_piece1Rich_only
#print axioms Poincare4DModern.Core.p2Slide_hP1B_v3_of_readyGraftEnv_only
