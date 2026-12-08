/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstB_ConcreteIncomingTube4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_CrossAB_BaseDisjInOut4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_SeamBC_ExactPoleSeamAlignment4D

/-!
# Endgame Step 3 Master 4-Segment Incoming Splice → `InstBPack + InstCPack + InstCrossPack`
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstB_02_BendAdaptSplice4D`)

Zero-circularity Step-3 concrete incoming-tube master pipeline (`#513` #2):
1. **`swFinalInstB02_threeSeg_bendAdaptExt_splice`**: splices `A_bend` (`GroupA4`/`InstA`) +
   `A_adapt` (`SeamAB`) + `A_ext` (`SwP1Wire_03B/03C`) into `A_in₀` inside `swFinalRoom01_U_slot_req`,
   preserving `#17 hRim_in`, pole rim `A_ext (3/2)`, `#18–#25, #40`, full `A_out₀`-disjointness
   (both `j = i` and `j ≠ i`), AND the pole ceiling `hIn₀_ceiling` for `SwFinal_SeamBC`.
2. **`swFinalInstB02_lift_to_B_C_Cross`**: builds automatic pairwise-disjoint safe open pole rooms
   `U_safe i` and applies `SwFinal_SeamBC.swFinalSeamBC_exact_hSeam_and_radialSplit` to `(A_in₀, A_out₀)`,
   delivering **ALL 23 fields** of `SwFinalInstBPack` (10: `#17–#25, #40`) + `SwFinalInstCPack`
   (9: `#27–#31, #33–#35, #41`) + `SwFinalInstCrossPack` (4: `#26, #32, #36, #37`) simultaneously!
3. **`swFinalInstB02_full_fourSegment_to_B_C_Cross`**: single-call composition of Theorems 1 + 2
   turning `(A_bend, A_adapt, A_ext, A_out₀)` directly into
   `SwFinalInstBPack ∧ SwFinalInstCPack ∧ SwFinalInstCrossPack` ready for `SwFinal_98.swFinal98_hP1A_v3_of_instPacks`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section InstB02FourSeg

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

private lemma swFinalInstB02_baseAll_isClosed
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2) (δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ)
    (hBase_lf : LocallyFinite (swFinalBasePunc C u δ)) :
    IsClosed (swFinalCrossABAllBasePunc C u δ) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  refine hBase_lf.isClosed_iUnion fun x => ?_
  have hS : IsClosed {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} := by
    rw [show {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} =
        ⋂ j : Fin (swFinalGroupF_g Sel x), {p : StandardHandle | δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} by ext p; simp]
    exact isClosed_iInter fun j => isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
  exact (hS.isCompact.image (C x).disc.framing.continuous).isClosed

/-- Compact pole cylinder `K_cyl i` covering `SwFinal_SeamBC`'s taper+lift ball slice. -/
def swFinalInstB02PoleCyl
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (z_p : Bool × S2BPuncIdx Sel → ClosedD2) (R_0 R_hi r_room : Bool × S2BPuncIdx Sel → ℝ)
    (i : Bool × S2BPuncIdx Sel) : Set M :=
  let l := cdxAstra25_partnerBase Sel i.2
  (Qv.Q.S.whitney l).extMap ''
    {z ∈ Metric.closedBall (euc2ProdToEuc4 ((z_p i).1, 0)) (r_room i) |
      R_0 i * (S1.ρ l).1 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_hi i * (S1.ρ l).1}

/-- Compact pole ceiling slice `K_ceil i` covering `SwFinal_SeamBC`'s `hIn₀_ceiling` domain. -/
def swFinalInstB02PoleCeil
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (z_p : Bool × S2BPuncIdx Sel → ClosedD2) (R_0 r_room : Bool × S2BPuncIdx Sel → ℝ)
    (i : Bool × S2BPuncIdx Sel) : Set M :=
  let l := cdxAstra25_partnerBase Sel i.2
  (Qv.Q.S.whitney l).extMap ''
    {z ∈ Metric.closedBall (euc2ProdToEuc4 ((z_p i).1, 0)) (r_room i) |
      R_0 i * (S1.ρ l).1 ≤ ‖(euc4ToEuc2Prod z).2‖}

private lemma swFinalInstB02_poleCyl_isCompact
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (z_p : Bool × S2BPuncIdx Sel → ClosedD2) (R_0 R_hi r_room : Bool × S2BPuncIdx Sel → ℝ)
    (i : Bool × S2BPuncIdx Sel) :
    IsCompact (swFinalInstB02PoleCyl Sel z_p R_0 R_hi r_room i) := by
  have hCl : IsClosed {z : Euc4 |
      R_0 i * (S1.ρ (cdxAstra25_partnerBase Sel i.2)).1 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ R_hi i * (S1.ρ (cdxAstra25_partnerBase Sel i.2)).1} :=
    (isClosed_le continuous_const euc4SndCLM.continuous.norm).inter
      (isClosed_le euc4SndCLM.continuous.norm continuous_const)
  exact ((isCompact_closedBall _ _).inter_right hCl).image
    (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel i.2)).contMDiff_extMap.continuous

private lemma swFinalInstB02_poleCeil_isCompact
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (z_p : Bool × S2BPuncIdx Sel → ClosedD2) (R_0 r_room : Bool × S2BPuncIdx Sel → ℝ)
    (i : Bool × S2BPuncIdx Sel) :
    IsCompact (swFinalInstB02PoleCeil Sel z_p R_0 r_room i) :=
  ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const euc4SndCLM.continuous.norm)).image
    (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel i.2)).contMDiff_extMap.continuous

/-! ## Section 1: 3-Segment `A_bend + A_adapt + A_ext → A_in₀` Splice Preserving Ceiling & `A_out₀` -/

/-- Splices `A_bend` + `A_adapt` + `A_ext` inside `swFinalRoom01_U_slot_req` into pre-lift `A_in₀`,
preserving `#17 hRim_in`, pole rim `A_ext (3/2)`, `#18–#25, #40`, full `A_out₀`-disjointness
(for ALL `i, j`), and the pole ceiling `hIn₀_ceiling` for `SwFinal_SeamBC`. -/
theorem swFinalInstB02_threeSeg_bendAdaptExt_splice
    {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
    {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    {b_clif : Qv.Q.S.κ → ℝ}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif)
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2} {δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hBase_lf : LocallyFinite (swFinalBasePunc C u δ))
    (z_p : Bool × S2BPuncIdx Sel → ClosedD2) (R_0 r_room : Bool × S2BPuncIdx Sel → ℝ)
    (A_bend A_adapt A_ext A_out₀ : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (hOut₀_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel => (A_out₀ i).F '' cdx25B_annulus))
    -- Rims & seams
    (hRim_bend : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
      (A_bend (swFinalGroupF_slot Sel x j)).F (handleToEuc4 q.1) =
        (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)))
    (hSeam_ba : ∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
      (A_bend i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (A_adapt i).F (handleToEuc4 q.1))
    (hSeam_ae : ∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
      (A_adapt i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (A_ext i).F (handleToEuc4 q.1))
    -- Pairwise & cross-segment disjointness
    (hBend_pw : Pairwise (Disjoint on fun i => (A_bend i).F '' cdx25B_annulus))
    (hAdapt_pw : Pairwise (Disjoint on fun i => (A_adapt i).F '' cdx25B_annulus))
    (hExt_pw : Pairwise (Disjoint on fun i => (A_ext i).F '' cdx25B_annulus))
    (hBend_open_ownAdapt : ∀ i, Disjoint ((A_bend i).F '' cdx25B_openAnnulus) ((A_adapt i).F '' cdx25B_annulus))
    (hAdapt_open_ownExt : ∀ i, Disjoint ((A_adapt i).F '' cdx25B_openAnnulus) ((A_ext i).F '' cdx25B_annulus))
    (hBend_ownExt : ∀ i, Disjoint ((A_bend i).F '' cdx25B_annulus) ((A_ext i).F '' cdx25B_annulus))
    (hBend_otherAdapt : ∀ i j, j ≠ i → Disjoint ((A_bend i).F '' cdx25B_annulus) ((A_adapt j).F '' cdx25B_annulus))
    (hBend_otherExt : ∀ i j, j ≠ i → Disjoint ((A_bend i).F '' cdx25B_annulus) ((A_ext j).F '' cdx25B_annulus))
    (hAdapt_otherExt : ∀ i j, j ≠ i → Disjoint ((A_adapt i).F '' cdx25B_annulus) ((A_ext j).F '' cdx25B_annulus))
    -- `U_slot_req`, thin donors, bases, `A_out₀`, and pole ceiling
    (hBend_Uslot : ∀ i, (A_bend i).F '' cdx25B_annulus ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i)
    (hAdapt_Uslot : ∀ i, (A_adapt i).F '' cdx25B_annulus ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i)
    (hExt_Uslot : ∀ i, (A_ext i).F '' cdx25B_annulus ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i)
    (hBend_thinD : ∀ i, Disjoint ((A_bend i).F '' cdx25B_annulus) (swFinalE1ThinDonorUnion R))
    (hAdapt_thinD : ∀ i, Disjoint ((A_adapt i).F '' cdx25B_annulus) (swFinalE1ThinDonorUnion R))
    (hExt_thinD : ∀ i, Disjoint ((A_ext i).F '' cdx25B_annulus) (swFinalE1ThinDonorUnion R))
    (hBend_ownBase : ∀ x (j : Fin (swFinalGroupF_g Sel x)),
      Disjoint ((A_bend (swFinalGroupF_slot Sel x j)).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
        (swFinalBasePunc C u δ x))
    (hBend_otherBase : ∀ x y (j : Fin (swFinalGroupF_g Sel x)), x ≠ y →
      Disjoint ((A_bend (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus) (swFinalBasePunc C u δ y))
    (hAdapt_allBase : ∀ i, Disjoint ((A_adapt i).F '' cdx25B_annulus) (swFinalCrossABAllBasePunc C u δ))
    (hExt_allBase : ∀ i, Disjoint ((A_ext i).F '' cdx25B_annulus) (swFinalCrossABAllBasePunc C u δ))
    (hBend_allOut : ∀ i j, Disjoint ((A_bend i).F '' cdx25B_annulus) ((A_out₀ j).F '' cdx25B_annulus))
    (hAdapt_allOut : ∀ i j, Disjoint ((A_adapt i).F '' cdx25B_annulus) ((A_out₀ j).F '' cdx25B_annulus))
    (hExt_allOut : ∀ i j, Disjoint ((A_ext i).F '' cdx25B_annulus) ((A_out₀ j).F '' cdx25B_annulus))
    (hBend_ceil : ∀ i, Disjoint ((A_bend i).F '' cdx25B_annulus) (swFinalInstB02PoleCeil Sel z_p R_0 r_room i))
    (hAdapt_ceil : ∀ i, Disjoint ((A_adapt i).F '' cdx25B_annulus) (swFinalInstB02PoleCeil Sel z_p R_0 r_room i))
    (hExt_seam_ceil : ∀ i (q : attachingRegion),
      (A_ext i).F (handleToEuc4 q.1) ∉ swFinalInstB02PoleCeil Sel z_p R_0 r_room i)
    (hExt_ceiling : ∀ i,
      let l := cdxAstra25_partnerBase Sel i.2
      ∀ z ∈ Metric.ball (euc2ProdToEuc4 ((z_p i).1, 0)) (r_room i),
        R_0 i * (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ →
          (Qv.Q.S.whitney l).extMap z ∉ (A_ext i).F '' cdx25B_annulus) :
    ∃ A_in₀ : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M,
      (∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
        (A_in₀ (swFinalGroupF_slot Sel x j)).F (handleToEuc4 q.1) =
          (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
      (∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
        (A_in₀ i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          (A_ext i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) ∧
      Pairwise (Disjoint on fun i => (A_in₀ i).F '' cdx25B_annulus) ∧
      (∀ i, (A_in₀ i).F '' cdx25B_annulus ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i) ∧
      (∀ i, Disjoint ((A_in₀ i).F '' cdx25B_annulus) (swFinalE1ThinDonorUnion R)) ∧
      (∀ x (j : Fin (swFinalGroupF_g Sel x)),
        Disjoint ((A_in₀ (swFinalGroupF_slot Sel x j)).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
          (swFinalBasePunc C u δ x)) ∧
      (∀ x y (j : Fin (swFinalGroupF_g Sel x)), x ≠ y →
        Disjoint ((A_in₀ (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus) (swFinalBasePunc C u δ y)) ∧
      (∀ i j, Disjoint ((A_in₀ i).F '' cdx25B_annulus) ((A_out₀ j).F '' cdx25B_annulus)) ∧
      (∀ i,
        let l := cdxAstra25_partnerBase Sel i.2
        ∀ z ∈ Metric.ball (euc2ProdToEuc4 ((z_p i).1, 0)) (r_room i),
          R_0 i * (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ →
            (Qv.Q.S.whitney l).extMap z ∉ (A_in₀ i).F '' cdx25B_annulus) := by
  classical
  let J := Bool × S2BPuncIdx Sel
  let U_slot (i : J) : Set M := swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i
  have hUslot_open (i : J) : IsOpen (U_slot i) := (swFinalRoom01_U_slot_req_props hFull hGood.h04A i).1
  have hUslot_sub_N (i : J) : U_slot i ⊆ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i) :=
    (swFinalRoom01_U_slot_req_props hFull hGood.h04A i).2.1
  have hBend_lf : LocallyFinite (fun i : J => (A_bend i).F '' cdx25B_annulus) :=
    (swFinalRoom01_ownerN_br_lf Sel R).subset fun i => (hBend_Uslot i).trans (hUslot_sub_N i)
  have hAdapt_lf : LocallyFinite (fun i : J => (A_adapt i).F '' cdx25B_annulus) :=
    (swFinalRoom01_ownerN_br_lf Sel R).subset fun i => (hAdapt_Uslot i).trans (hUslot_sub_N i)
  have hExt_lf : LocallyFinite (fun i : J => (A_ext i).F '' cdx25B_annulus) :=
    (swFinalRoom01_ownerN_br_lf Sel R).subset fun i => (hExt_Uslot i).trans (hUslot_sub_N i)
  have hOut_cl : IsClosed (⋃ j : J, (A_out₀ j).F '' cdx25B_annulus) :=
    hOut₀_lf.isClosed_iUnion fun j => (cdx25B_regular_annulus_compact (A_out₀ j)).isClosed
  let Z_all : Set M := swFinalE1ThinDonorUnion R ∪ swFinalCrossABAllBasePunc C u δ ∪
    ⋃ j : J, (A_out₀ j).F '' cdx25B_annulus
  have hZall_cl : IsClosed Z_all :=
    ((swFinalE1_donorUnions_closed_and_clear hGood.h04A).2.1.union
      (swFinalInstB02_baseAll_isClosed C u δ hBase_lf)).union hOut_cl
  have hExt_cl_all : IsClosed (⋃ j : J, (A_ext j).F '' cdx25B_annulus) :=
    hExt_lf.isClosed_iUnion fun j => (cdx25B_regular_annulus_compact (A_ext j)).isClosed
  -- Pass 1: `A_bend + A_adapt → A_ba` inside `U_slot i ∩ (K_ceil i)ᶜ ∩ (⋃ j, A_ext j)ᶜ`
  let W_seam1 (i : J) : Set M :=
    (swFinalInstB02PoleCeil Sel z_p R_0 r_room i)ᶜ ∩ (⋃ j : J, (A_ext j).F '' cdx25B_annulus)ᶜ
  have hWs1_open (i : J) : IsOpen (W_seam1 i) :=
    (swFinalInstB02_poleCeil_isCompact Sel z_p R_0 r_room i).isClosed.isOpen_compl.inter hExt_cl_all.isOpen_compl
  have hAdapt_disj_Z (i : J) : Disjoint ((A_adapt i).F '' cdx25B_annulus) Z_all :=
    ((hAdapt_thinD i).union_right (hAdapt_allBase i)).union_right (disjoint_iUnion_right.mpr (hAdapt_allOut i))
  have hRim1 (i : J) (q : attachingRegion) : (A_adapt i).F (handleToEuc4 q.1) ∈ W_seam1 i := by
    have hq_open : handleToEuc4 q.1 ∈ cdx25B_openAnnulus := by
      refine ⟨?_, ?_, ?_⟩ <;> simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
        mem_sphere_zero_iff_norm.mp q.2, mem_closedBall_zero_iff.mp q.1.2.2]
      norm_num
    have hq_ann : handleToEuc4 q.1 ∈ cdx25B_annulus := ⟨hq_open.1, hq_open.2.1.le, hq_open.2.2⟩
    refine ⟨Set.disjoint_left.mp (hAdapt_ceil i) ⟨_, hq_ann, rfl⟩, fun hU => ?_⟩
    rcases mem_iUnion.mp hU with ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji; exact Set.disjoint_left.mp (hAdapt_open_ownExt j) ⟨_, hq_open, rfl⟩ hj
    · exact Set.disjoint_left.mp (hAdapt_otherExt i j hji) ⟨_, hq_ann, rfl⟩ hj
  obtain ⟨A_ba, V_ba, hBA_in, hBA_out, hBA_pw, hBA_lf, hBA_sub, hBA_open, hBA_strict, hVba_Z, hVba_W, -, -⟩ :=
    swFinalGroupB_join_annulus_family P.continuous_r P.proper_r (swFinalGroupF_slot Sel) (swFinalGroupF_hSlot_inj Sel)
      hZall_cl (fun _ => ∅) (fun _ => isClosed_empty) (fun _ => Set.univ) (fun _ => isOpen_univ)
      U_slot W_seam1 hUslot_open hWs1_open A_bend A_adapt hSeam_ba hBend_pw hBend_lf hAdapt_pw hAdapt_lf
      hBend_open_ownAdapt hBend_otherAdapt hAdapt_disj_Z (fun _ _ => disjoint_empty _) (fun _ _ => subset_univ _)
      hAdapt_Uslot hRim1
  -- Pass 2: `A_ba + A_ext → A_in₀` inside `U_slot i ∩ (K_ceil i)ᶜ`
  let W_seam2 (i : J) : Set M := (swFinalInstB02PoleCeil Sel z_p R_0 r_room i)ᶜ
  have hWs2_open (i : J) : IsOpen (W_seam2 i) :=
    (swFinalInstB02_poleCeil_isCompact Sel z_p R_0 r_room i).isClosed.isOpen_compl
  have hBA_open_ownExt (i : J) : Disjoint ((A_ba i).F '' cdx25B_openAnnulus) ((A_ext i).F '' cdx25B_annulus) :=
    Disjoint.mono_left (hBA_open i) (Disjoint.union_left (Disjoint.union_left (hBend_ownExt i)
      (Set.disjoint_left.mpr fun _ hV hE => (hVba_W i hV).2.2 (mem_iUnion.mpr ⟨i, hE⟩)))
      (hAdapt_open_ownExt i))
  have hBA_otherExt (i j : J) (hji : j ≠ i) : Disjoint ((A_ba i).F '' cdx25B_annulus) ((A_ext j).F '' cdx25B_annulus) :=
    Disjoint.mono_left (hBA_sub i) (Disjoint.union_left (Disjoint.union_left (hBend_otherExt i j hji)
      (Set.disjoint_left.mpr fun _ hV hE => (hVba_W i hV).2.2 (mem_iUnion.mpr ⟨j, hE⟩)))
      (hAdapt_otherExt i j hji))
  have hExt_disj_Z (i : J) : Disjoint ((A_ext i).F '' cdx25B_annulus) Z_all :=
    ((hExt_thinD i).union_right (hExt_allBase i)).union_right (disjoint_iUnion_right.mpr (hExt_allOut i))
  obtain ⟨A_in₀, V_ae, hIn₀_in, hIn₀_out, hIn₀_pw, -, hIn₀_sub, -, hIn₀_strict, hVae_Z, hVae_W, -, -⟩ :=
    swFinalGroupB_join_annulus_family P.continuous_r P.proper_r (swFinalGroupF_slot Sel) (swFinalGroupF_hSlot_inj Sel)
      hZall_cl (fun _ => ∅) (fun _ => isClosed_empty) (fun _ => Set.univ) (fun _ => isOpen_univ)
      U_slot W_seam2 hUslot_open hWs2_open A_ba A_ext (fun i q => (hBA_out i q).trans (hSeam_ae i q))
      hBA_pw hBA_lf hExt_pw hExt_lf hBA_open_ownExt hBA_otherExt hExt_disj_Z
      (fun _ _ => disjoint_empty _) (fun _ _ => subset_univ _) hExt_Uslot hExt_seam_ceil
  have hBA_sub_U (i : J) : (A_ba i).F '' cdx25B_annulus ⊆ U_slot i :=
    (hBA_sub i).trans (union_subset (union_subset (hBend_Uslot i) ((hVba_W i).trans inter_subset_left)) (hAdapt_Uslot i))
  have hBA_thinD (i : J) : Disjoint ((A_ba i).F '' cdx25B_annulus) (swFinalE1ThinDonorUnion R) :=
    Disjoint.mono_left (hBA_sub i) (Disjoint.union_left (Disjoint.union_left (hBend_thinD i)
      ((hVba_Z i).mono_right (subset_union_left.trans subset_union_left))) (hAdapt_thinD i))
  have hBA_allOut (i j : J) : Disjoint ((A_ba i).F '' cdx25B_annulus) ((A_out₀ j).F '' cdx25B_annulus) :=
    Disjoint.mono_left (hBA_sub i) (Disjoint.union_left (Disjoint.union_left (hBend_allOut i j)
      ((hVba_Z i).mono_right ((Set.subset_iUnion (fun k => (A_out₀ k).F '' cdx25B_annulus) j).trans subset_union_right)))
      (hAdapt_allOut i j))
  have hBA_ceil (i : J) : Disjoint ((A_ba i).F '' cdx25B_annulus) (swFinalInstB02PoleCeil Sel z_p R_0 r_room i) :=
    Disjoint.mono_left (hBA_sub i) (Disjoint.union_left (Disjoint.union_left (hBend_ceil i)
      (Set.disjoint_left.mpr fun _ hV => (hVba_W i hV).2.1)) (hAdapt_ceil i))
  refine ⟨A_in₀, fun x j q => (hIn₀_in _ q).trans ((hBA_in _ q).trans (hRim_bend x j q)), hIn₀_out, hIn₀_pw,
    fun i => (hIn₀_sub i).trans (union_subset (union_subset (hBA_sub_U i) ((hVae_W i).trans inter_subset_left)) (hExt_Uslot i)),
    fun i => Disjoint.mono_left (hIn₀_sub i) (Disjoint.union_left (Disjoint.union_left (hBA_thinD i)
      ((hVae_Z i).mono_right (subset_union_left.trans subset_union_left))) (hExt_thinD i)),
    fun x j => Disjoint.mono_left ((hIn₀_strict _).trans (union_subset_union_left _ (union_subset_union_left _ (hBA_strict _))))
      (Disjoint.union_left (Disjoint.union_left
        (Disjoint.union_left (Disjoint.union_left (hBend_ownBase x j)
          ((hVba_Z _).mono_right ((Set.subset_iUnion (swFinalBasePunc C u δ) x).trans (subset_union_right.trans subset_union_left))))
          ((hAdapt_allBase _).mono_right (Set.subset_iUnion (swFinalBasePunc C u δ) x)))
        ((hVae_Z _).mono_right ((Set.subset_iUnion (swFinalBasePunc C u δ) x).trans (subset_union_right.trans subset_union_left))))
        ((hExt_allBase _).mono_right (Set.subset_iUnion (swFinalBasePunc C u δ) x))),
    fun x y j hxy => Disjoint.mono_left ((hIn₀_sub _).trans (union_subset_union_left _ (union_subset_union_left _ (hBA_sub _))))
      (Disjoint.union_left (Disjoint.union_left
        (Disjoint.union_left (Disjoint.union_left (hBend_otherBase x y j hxy)
          ((hVba_Z _).mono_right ((Set.subset_iUnion (swFinalBasePunc C u δ) y).trans (subset_union_right.trans subset_union_left))))
          ((hAdapt_allBase _).mono_right (Set.subset_iUnion (swFinalBasePunc C u δ) y)))
        ((hVae_Z _).mono_right ((Set.subset_iUnion (swFinalBasePunc C u δ) y).trans (subset_union_right.trans subset_union_left))))
        ((hExt_allBase _).mono_right (Set.subset_iUnion (swFinalBasePunc C u δ) y))),
    fun i j => Disjoint.mono_left (hIn₀_sub i) (Disjoint.union_left (Disjoint.union_left (hBA_allOut i j)
      ((hVae_Z i).mono_right ((Set.subset_iUnion (fun k => (A_out₀ k).F '' cdx25B_annulus) j).trans subset_union_right)))
      (hExt_allOut i j)),
    fun i z hz hgt hMem => ?_⟩
  have hInCeil : (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel i.2)).extMap z ∈ swFinalInstB02PoleCeil Sel z_p R_0 r_room i :=
    ⟨z, ⟨Metric.ball_subset_closedBall hz, hgt.le⟩, rfl⟩
  rcases hIn₀_sub i hMem with (hBA | hV) | hE
  · exact Set.disjoint_left.mp (hBA_ceil i) hBA hInCeil
  · exact (hVae_W i hV).2 hInCeil
  · exact hExt_ceiling i z hz hgt hE

/-! ## Section 2: Pole Taper+Lift → Simultaneous `InstBPack + InstCPack + InstCrossPack` (23 Fields) -/

/-- **Automatic Safe Pole-Room Lift (`swFinalInstB02_lift_to_B_C_Cross`)**:
Constructs pairwise-disjoint safe open pole rooms `U_safe i` around `swFinalInstB02PoleCyl` and
invokes `SwFinal_SeamBC.swFinalSeamBC_exact_hSeam_and_radialSplit` on `(A_in₀, A_out₀)` to deliver
**ALL 23 fields** of `SwFinalInstBPack` (10) + `SwFinalInstCPack` (9) + `SwFinalInstCrossPack` (4)! -/
theorem swFinalInstB02_lift_to_B_C_Cross
    {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
    {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    {b_clif : Qv.Q.S.κ → ℝ}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif)
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2} {δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hBase_lf : LocallyFinite (swFinalBasePunc C u δ))
    (z_p : Bool × S2BPuncIdx Sel → ClosedD2)
    (flipW_eff b_pole b_u b_q₀ b_w₀ : Bool × S2BPuncIdx Sel → Bool)
    (ρ_0 ρ_w R_0 R_hi r_room : Bool × S2BPuncIdx Sel → ℝ)
    (hρ0 : ∀ i, 0 < ρ_0 i) (hρw : ∀ i, 0 < ρ_w i)
    (hR0_1 : ∀ i, 1 < R_0 i) (hR_lt : ∀ i, R_0 i < R_hi i)
    (hball_a : ∀ i, ‖(z_p i : Euc 2)‖ + ρ_0 i ≤ S1.B.a (cdxAstra25_partnerBase Sel i.2))
    (hfit : ∀ i, max (ρ_0 i) (ρ_w i) + R_hi i * (S1.ρ (cdxAstra25_partnerBase Sel i.2)).1 < r_room i)
    (hroom_bij : ∀ i, ∀ z ∈ Metric.ball (euc2ProdToEuc4 ((z_p i).1, 0)) (r_room i),
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((Qv.Q.S.whitney (cdxAstra25_partnerBase Sel i.2)).extMap z) ∘
        (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel i.2)).extMap) z))
    (hroom_inj : ∀ i, Set.InjOn (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel i.2)).extMap
      (Metric.ball (euc2ProdToEuc4 ((z_p i).1, 0)) (r_room i)))
    (A_in₀ A_out₀ : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    -- Pre-lift `A_in₀` properties
    (hIn₀_rim : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
      (A_in₀ (swFinalGroupF_slot Sel x j)).F (handleToEuc4 q.1) =
        (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)))
    (hIn₀_out : ∀ i (q : attachingRegion),
      let l := cdxAstra25_partnerBase Sel i.2
      (A_in₀ i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4
          ((z_p i).1 + ρ_0 i • tgReflY2D (flipW_eff i) (tgReflX2D (b_pole i) q.1.2.1),
            R_0 i • tgReflX2D (b_u i) q.1.1.1)))
    (hIn₀_pw : Pairwise (Disjoint on fun i => (A_in₀ i).F '' cdx25B_annulus))
    (hIn₀_Uslot : ∀ i, (A_in₀ i).F '' cdx25B_annulus ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i)
    (hIn₀_thinD : ∀ i, Disjoint ((A_in₀ i).F '' cdx25B_annulus) (swFinalE1ThinDonorUnion R))
    (hIn₀_ownBase : ∀ x (j : Fin (swFinalGroupF_g Sel x)),
      Disjoint ((A_in₀ (swFinalGroupF_slot Sel x j)).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
        (swFinalBasePunc C u δ x))
    (hIn₀_otherBase : ∀ x y (j : Fin (swFinalGroupF_g Sel x)), x ≠ y →
      Disjoint ((A_in₀ (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus) (swFinalBasePunc C u δ y))
    (hIn₀_allOut : ∀ i j, Disjoint ((A_in₀ i).F '' cdx25B_annulus) ((A_out₀ j).F '' cdx25B_annulus))
    (hIn₀_ceiling : ∀ i,
      let l := cdxAstra25_partnerBase Sel i.2
      ∀ z ∈ Metric.ball (euc2ProdToEuc4 ((z_p i).1, 0)) (r_room i),
        R_0 i * (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ →
          (Qv.Q.S.whitney l).extMap z ∉ (A_in₀ i).F '' cdx25B_annulus)
    -- Compact pole cylinder `K_cyl` clearances
    (hKcyl_pw : Pairwise (Disjoint on swFinalInstB02PoleCyl Sel z_p R_0 R_hi r_room))
    (hKcyl_otherIn₀ : ∀ i j, j ≠ i →
      Disjoint (swFinalInstB02PoleCyl Sel z_p R_0 R_hi r_room i) ((A_in₀ j).F '' cdx25B_annulus))
    (hKcyl_Uslot : ∀ i,
      swFinalInstB02PoleCyl Sel z_p R_0 R_hi r_room i ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i)
    (hKcyl_thinD : ∀ i, Disjoint (swFinalInstB02PoleCyl Sel z_p R_0 R_hi r_room i) (swFinalE1ThinDonorUnion R))
    (hKcyl_bases : ∀ i, Disjoint (swFinalInstB02PoleCyl Sel z_p R_0 R_hi r_room i) (swFinalCrossABAllBasePunc C u δ))
    (hKcyl_otherOut : ∀ i j, j ≠ i →
      Disjoint (swFinalInstB02PoleCyl Sel z_p R_0 R_hi r_room i) ((A_out₀ j).F '' cdx25B_annulus))
    -- Pre-flank-aligned `A_out₀` properties (from `InstC`)
    (hC₀ : SwFinalInstCPack sep Sel R CA_ext CB_ext b_q₀ b_w₀ A_out₀)
    (hBase_clear_out₀ : ∀ x : SwFinalGroupFPosIdx Sel,
      Disjoint (swFinalBasePunc C u δ x) (swFinalCrossABOutUnion A_out₀))
    (hOut₀_in : ∀ i (q : attachingRegion),
      let l := cdxAstra25_partnerBase Sel i.2
      (A_out₀ i).F (handleToEuc4 q.1) =
        (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4
          ((z_p i).1 + ρ_w i • tgReflY2D (flipW_eff i) (tgReflX2D (b_pole i) q.1.2.1),
            (R_hi i * (S1.ρ l).1) • q.1.1.1)))
    (hOut₀_out : ∀ i (q : attachingRegion),
      (A_out₀ i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q₀ i) q.1.1.1, tgReflX2D (b_w₀ i) q.1.2.1)))
    (hOut₀_noBelow : ∀ i,
      let l := cdxAstra25_partnerBase Sel i.2
      ∀ z ∈ Metric.ball (euc2ProdToEuc4 ((z_p i).1, 0)) (r_room i),
        ‖(euc4ToEuc2Prod z).2‖ < R_hi i * (S1.ρ l).1 →
          (Qv.Q.S.whitney l).extMap z ∉ (A_out₀ i).F '' cdx25B_annulus) :
    let b_q : Bool × S2BPuncIdx Sel → Bool := fun i => (b_q₀ i == b_u i)
    let b_w : Bool × S2BPuncIdx Sel → Bool := b_w₀
    ∃ A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M,
      SwFinalInstBPack sep Sel R CA_ext CB_ext C u δ A_in ∧
      SwFinalInstCPack sep Sel R CA_ext CB_ext b_q b_w A_out ∧
      SwFinalInstCrossPack sep Sel C u δ A_in A_out := by
  classical
  intro b_q b_w
  let J := Bool × S2BPuncIdx Sel
  let K_cyl (i : J) : Set M := swFinalInstB02PoleCyl Sel z_p R_0 R_hi r_room i
  let K_tot (i : J) : Set M := (A_in₀ i).F '' cdx25B_annulus ∪ K_cyl i
  have hKtot_cl (i : J) : IsClosed (K_tot i) :=
    (cdx25B_regular_annulus_compact (A_in₀ i)).isClosed.union
      (swFinalInstB02_poleCyl_isCompact Sel z_p R_0 R_hi r_room i).isClosed
  have hKtot_pw : Pairwise (Disjoint on K_tot) := fun i j hij =>
    ((hIn₀_pw hij).union_right (hKcyl_otherIn₀ j i hij).symm).union_left
      ((hKcyl_otherIn₀ i j hij.symm).union_right (hKcyl_pw hij))
  have hKtot_lf : LocallyFinite K_tot :=
    (swFinalRoom01_ownerN_br_lf Sel R).subset fun i =>
      (union_subset (hIn₀_Uslot i) (hKcyl_Uslot i)).trans
        (swFinalRoom01_U_slot_req_props hFull hGood.h04A i).2.1
  obtain ⟨U_pw, hUpw_open, hKtot_sub_Upw, hUpw_pw⟩ :=
    swRSplice_pairwise_disjoint_open_nhds hKtot_cl hKtot_pw hKtot_lf
  have hThinD_cl : IsClosed (swFinalE1ThinDonorUnion R) := (swFinalE1_donorUnions_closed_and_clear hGood.h04A).2.1
  have hBases_cl : IsClosed (swFinalCrossABAllBasePunc C u δ) := swFinalInstB02_baseAll_isClosed C u δ hBase_lf
  have hOthOut_cl (i : J) : IsClosed (⋃ j : {j : J // j ≠ i}, (A_out₀ j.1).F '' cdx25B_annulus) :=
    (hC₀.hOut_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j =>
      (cdx25B_regular_annulus_compact (A_out₀ j.1)).isClosed
  let U_safe (i : J) : Set M :=
    U_pw i ∩ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i ∩
      (swFinalE1ThinDonorUnion R)ᶜ ∩ (swFinalCrossABAllBasePunc C u δ)ᶜ ∩
      (⋃ j : {j : J // j ≠ i}, (A_out₀ j.1).F '' cdx25B_annulus)ᶜ
  have hUsafe_open (i : J) : IsOpen (U_safe i) :=
    ((((hUpw_open i).inter (swFinalRoom01_U_slot_req_props hFull hGood.h04A i).1).inter
      hThinD_cl.isOpen_compl).inter hBases_cl.isOpen_compl).inter (hOthOut_cl i).isOpen_compl
  have hUsafe_cyl (i : J) :
      let l := cdxAstra25_partnerBase Sel i.2
      (Qv.Q.S.whitney l).extMap ''
        {z ∈ Metric.ball (euc2ProdToEuc4 ((z_p i).1, 0)) (r_room i) |
          R_0 i * (S1.ρ l).1 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_hi i * (S1.ρ l).1} ⊆
        U_safe i := by
    dsimp only
    rintro y ⟨z, ⟨hzb, hlo, hhi⟩, rfl⟩
    have hyK : (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel i.2)).extMap z ∈ K_cyl i :=
      ⟨z, ⟨Metric.ball_subset_closedBall hzb, hlo, hhi⟩, rfl⟩
    refine ⟨⟨⟨⟨hKtot_sub_Upw i (Or.inr hyK), hKcyl_Uslot i hyK⟩,
      Set.disjoint_left.mp (hKcyl_thinD i) hyK⟩, Set.disjoint_left.mp (hKcyl_bases i) hyK⟩, fun hU => ?_⟩
    rcases mem_iUnion.mp hU with ⟨⟨j, hjne⟩, hj⟩
    exact Set.disjoint_left.mp (hKcyl_otherOut i j hjne) hyK hj
  obtain ⟨A_in, A_out, hIn_in, hSeam, hRim_out, hIn_open_ownOut, hIn_ann, hIn_strict, hOut_ann, hOut_open⟩ :=
    swFinalSeamBC_exact_hSeam_and_radialSplit (R := R) (swFinalGroupF_slot Sel) z_p
      flipW_eff b_pole b_u b_q₀ b_w₀ ρ_0 ρ_w R_0 R_hi r_room hρ0 hρw hR0_1 hR_lt
      hball_a hfit hroom_bij hroom_inj U_safe hUsafe_open hUsafe_cyl A_in₀ A_out₀
      hIn₀_out hIn₀_ceiling hOut₀_in hOut₀_out (fun i => hIn₀_allOut i i) hOut₀_noBelow
  have hIn_sub_Upw (i : J) : (A_in i).F '' cdx25B_annulus ⊆ U_pw i :=
    (hIn_ann i).trans (union_subset (subset_union_left.trans (hKtot_sub_Upw i)) (fun _ h => h.1.1.1.1.1))
  have hIn_sub_Uslot (i : J) : (A_in i).F '' cdx25B_annulus ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i :=
    (hIn_ann i).trans (union_subset (hIn₀_Uslot i) (fun _ h => h.1.1.1.1.2))
  have hBPack : SwFinalInstBPack sep Sel R CA_ext CB_ext C u δ A_in :=
    swFinal98_instBPack_of_U_slot_req hFull hGood.h04A
      (fun x j q => (hIn_in _ q).trans (hIn₀_rim x j q))
      (fun _ _ hij => (hUpw_pw hij).mono (hIn_sub_Upw _) (hIn_sub_Upw _))
      (fun i j => Disjoint.mono_left (hIn_ann i) (Disjoint.union_left
        ((hIn₀_thinD i).mono_right (Set.subset_iUnion (swFinalE1ThinDonor R) j))
        (Set.disjoint_left.mpr fun _ hU hD => hU.1.1.1.2 (mem_iUnion.mpr ⟨j, hD⟩))))
      (fun x j => Disjoint.mono_left (hIn_strict _) (Disjoint.union_left (hIn₀_ownBase x j)
        (Set.disjoint_left.mpr fun _ hU hB => hU.1.1.2 (mem_iUnion.mpr ⟨x, hB⟩))))
      (fun x y j hxy => Disjoint.mono_left (hIn_ann _) (Disjoint.union_left (hIn₀_otherBase x y j hxy)
        (Set.disjoint_left.mpr fun _ hU hB => hU.1.1.2 (mem_iUnion.mpr ⟨y, hB⟩))))
      hIn_sub_Uslot
  have hCPack : SwFinalInstCPack sep Sel R CA_ext CB_ext b_q b_w A_out :=
    { hRim_out := hRim_out
      hOut_pw := fun i j hij => by
        change Disjoint ((A_out i).F '' cdx25B_annulus) ((A_out j).F '' cdx25B_annulus)
        rw [hOut_ann i, hOut_ann j]; exact hC₀.hOut_pw hij
      hOut_lf := by simpa only [hOut_ann] using hC₀.hOut_lf
      hOut_disj_ownD := fun i => by rw [hOut_open i]; exact hC₀.hOut_disj_ownD i
      hOut_disj_otherD := fun i j hji => by rw [hOut_ann i]; exact hC₀.hOut_disj_otherD i j hji
      hOut_obs := fun x j => by rw [hOut_ann _]; exact hC₀.hOut_obs x j
      hOut_zero := fun i y => by rw [hOut_ann i]; exact hC₀.hOut_zero i y
      hOut_N := fun x j => by rw [hOut_ann _]; exact hC₀.hOut_N x j
      hTop_core_out := fun i j => by rw [hOut_ann j]; exact hC₀.hTop_core_out i j }
  have hCrossPack : SwFinalInstCrossPack sep Sel C u δ A_in A_out :=
    swFinalCrossAB_instCrossPack_of_seam_and_outClear C u δ A_in A_out hSeam
      (fun x => by
        refine (hBase_clear_out₀ x).mono_right ?_
        rintro y hy; rcases mem_iUnion.mp hy with ⟨j, hj⟩
        rw [hOut_ann j] at hj; exact mem_iUnion.mpr ⟨j, hj⟩)
      hIn_open_ownOut
      (fun i j hji => by
        rw [hOut_ann j]
        exact Disjoint.mono_left (hIn_ann i) (Disjoint.union_left (hIn₀_allOut i j)
          (Set.disjoint_left.mpr fun _ hU hO => hU.1.2 (mem_iUnion.mpr ⟨⟨j, hji⟩, hO⟩))))
  exact ⟨A_in, A_out, hBPack, hCPack, hCrossPack⟩

/-! ## Section 3: 1-Call Full 4-Segment Master Pipeline (`A_bend + A_adapt + A_ext + A_out₀`) -/

/-- **1-Call 4-Segment Step-3 Master Pipeline (`swFinalInstB02_full_fourSegment_to_B_C_Cross`)**:
Directly composes `swFinalInstB02_threeSeg_bendAdaptExt_splice` + `swFinalInstB02_lift_to_B_C_Cross`
to close **ALL 23 fields** (`SwFinalInstBPack ∧ SwFinalInstCPack ∧ SwFinalInstCrossPack`) in one call! -/
theorem swFinalInstB02_full_fourSegment_to_B_C_Cross
    {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
    {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    {b_clif : Qv.Q.S.κ → ℝ}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif)
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2} {δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hBase_lf : LocallyFinite (swFinalBasePunc C u δ))
    (z_p : Bool × S2BPuncIdx Sel → ClosedD2)
    (flipW_eff b_pole b_u b_q₀ b_w₀ : Bool × S2BPuncIdx Sel → Bool)
    (ρ_0 ρ_w R_0 R_hi r_room : Bool × S2BPuncIdx Sel → ℝ)
    (hρ0 : ∀ i, 0 < ρ_0 i) (hρw : ∀ i, 0 < ρ_w i)
    (hR0_1 : ∀ i, 1 < R_0 i) (hR_lt : ∀ i, R_0 i < R_hi i)
    (hball_a : ∀ i, ‖(z_p i : Euc 2)‖ + ρ_0 i ≤ S1.B.a (cdxAstra25_partnerBase Sel i.2))
    (hfit : ∀ i, max (ρ_0 i) (ρ_w i) + R_hi i * (S1.ρ (cdxAstra25_partnerBase Sel i.2)).1 < r_room i)
    (hroom_bij : ∀ i, ∀ z ∈ Metric.ball (euc2ProdToEuc4 ((z_p i).1, 0)) (r_room i),
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((Qv.Q.S.whitney (cdxAstra25_partnerBase Sel i.2)).extMap z) ∘
        (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel i.2)).extMap) z))
    (hroom_inj : ∀ i, Set.InjOn (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel i.2)).extMap
      (Metric.ball (euc2ProdToEuc4 ((z_p i).1, 0)) (r_room i)))
    (A_bend A_adapt A_ext A_out₀ : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (hRim_bend : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
      (A_bend (swFinalGroupF_slot Sel x j)).F (handleToEuc4 q.1) =
        (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)))
    (hSeam_ba : ∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
      (A_bend i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (A_adapt i).F (handleToEuc4 q.1))
    (hSeam_ae : ∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
      (A_adapt i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (A_ext i).F (handleToEuc4 q.1))
    (hExt_out : ∀ i (q : attachingRegion),
      let l := cdxAstra25_partnerBase Sel i.2
      (A_ext i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4
          ((z_p i).1 + ρ_0 i • tgReflY2D (flipW_eff i) (tgReflX2D (b_pole i) q.1.2.1),
            R_0 i • tgReflX2D (b_u i) q.1.1.1)))
    (hBend_pw : Pairwise (Disjoint on fun i => (A_bend i).F '' cdx25B_annulus))
    (hAdapt_pw : Pairwise (Disjoint on fun i => (A_adapt i).F '' cdx25B_annulus))
    (hExt_pw : Pairwise (Disjoint on fun i => (A_ext i).F '' cdx25B_annulus))
    (hBend_open_ownAdapt : ∀ i, Disjoint ((A_bend i).F '' cdx25B_openAnnulus) ((A_adapt i).F '' cdx25B_annulus))
    (hAdapt_open_ownExt : ∀ i, Disjoint ((A_adapt i).F '' cdx25B_openAnnulus) ((A_ext i).F '' cdx25B_annulus))
    (hBend_ownExt : ∀ i, Disjoint ((A_bend i).F '' cdx25B_annulus) ((A_ext i).F '' cdx25B_annulus))
    (hBend_otherAdapt : ∀ i j, j ≠ i → Disjoint ((A_bend i).F '' cdx25B_annulus) ((A_adapt j).F '' cdx25B_annulus))
    (hBend_otherExt : ∀ i j, j ≠ i → Disjoint ((A_bend i).F '' cdx25B_annulus) ((A_ext j).F '' cdx25B_annulus))
    (hAdapt_otherExt : ∀ i j, j ≠ i → Disjoint ((A_adapt i).F '' cdx25B_annulus) ((A_ext j).F '' cdx25B_annulus))
    (hBend_Uslot : ∀ i, (A_bend i).F '' cdx25B_annulus ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i)
    (hAdapt_Uslot : ∀ i, (A_adapt i).F '' cdx25B_annulus ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i)
    (hExt_Uslot : ∀ i, (A_ext i).F '' cdx25B_annulus ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i)
    (hBend_thinD : ∀ i, Disjoint ((A_bend i).F '' cdx25B_annulus) (swFinalE1ThinDonorUnion R))
    (hAdapt_thinD : ∀ i, Disjoint ((A_adapt i).F '' cdx25B_annulus) (swFinalE1ThinDonorUnion R))
    (hExt_thinD : ∀ i, Disjoint ((A_ext i).F '' cdx25B_annulus) (swFinalE1ThinDonorUnion R))
    (hBend_ownBase : ∀ x (j : Fin (swFinalGroupF_g Sel x)),
      Disjoint ((A_bend (swFinalGroupF_slot Sel x j)).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
        (swFinalBasePunc C u δ x))
    (hBend_otherBase : ∀ x y (j : Fin (swFinalGroupF_g Sel x)), x ≠ y →
      Disjoint ((A_bend (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus) (swFinalBasePunc C u δ y))
    (hAdapt_allBase : ∀ i, Disjoint ((A_adapt i).F '' cdx25B_annulus) (swFinalCrossABAllBasePunc C u δ))
    (hExt_allBase : ∀ i, Disjoint ((A_ext i).F '' cdx25B_annulus) (swFinalCrossABAllBasePunc C u δ))
    (hBend_allOut : ∀ i j, Disjoint ((A_bend i).F '' cdx25B_annulus) ((A_out₀ j).F '' cdx25B_annulus))
    (hAdapt_allOut : ∀ i j, Disjoint ((A_adapt i).F '' cdx25B_annulus) ((A_out₀ j).F '' cdx25B_annulus))
    (hExt_allOut : ∀ i j, Disjoint ((A_ext i).F '' cdx25B_annulus) ((A_out₀ j).F '' cdx25B_annulus))
    (hBend_ceil : ∀ i, Disjoint ((A_bend i).F '' cdx25B_annulus) (swFinalInstB02PoleCeil Sel z_p R_0 r_room i))
    (hAdapt_ceil : ∀ i, Disjoint ((A_adapt i).F '' cdx25B_annulus) (swFinalInstB02PoleCeil Sel z_p R_0 r_room i))
    (hExt_seam_ceil : ∀ i (q : attachingRegion),
      (A_ext i).F (handleToEuc4 q.1) ∉ swFinalInstB02PoleCeil Sel z_p R_0 r_room i)
    (hExt_ceiling : ∀ i,
      let l := cdxAstra25_partnerBase Sel i.2
      ∀ z ∈ Metric.ball (euc2ProdToEuc4 ((z_p i).1, 0)) (r_room i),
        R_0 i * (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ →
          (Qv.Q.S.whitney l).extMap z ∉ (A_ext i).F '' cdx25B_annulus)
    (hKcyl_pw : Pairwise (Disjoint on swFinalInstB02PoleCyl Sel z_p R_0 R_hi r_room))
    (hKcyl_otherBend : ∀ i j, j ≠ i →
      Disjoint (swFinalInstB02PoleCyl Sel z_p R_0 R_hi r_room i) ((A_bend j).F '' cdx25B_annulus))
    (hKcyl_otherAdapt : ∀ i j, j ≠ i →
      Disjoint (swFinalInstB02PoleCyl Sel z_p R_0 R_hi r_room i) ((A_adapt j).F '' cdx25B_annulus))
    (hKcyl_otherExt : ∀ i j, j ≠ i →
      Disjoint (swFinalInstB02PoleCyl Sel z_p R_0 R_hi r_room i) ((A_ext j).F '' cdx25B_annulus))
    (hKcyl_Uslot : ∀ i,
      swFinalInstB02PoleCyl Sel z_p R_0 R_hi r_room i ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i)
    (hKcyl_thinD : ∀ i, Disjoint (swFinalInstB02PoleCyl Sel z_p R_0 R_hi r_room i) (swFinalE1ThinDonorUnion R))
    (hKcyl_bases : ∀ i, Disjoint (swFinalInstB02PoleCyl Sel z_p R_0 R_hi r_room i) (swFinalCrossABAllBasePunc C u δ))
    (hKcyl_otherOut : ∀ i j, j ≠ i →
      Disjoint (swFinalInstB02PoleCyl Sel z_p R_0 R_hi r_room i) ((A_out₀ j).F '' cdx25B_annulus))
    (hC₀ : SwFinalInstCPack sep Sel R CA_ext CB_ext b_q₀ b_w₀ A_out₀)
    (hBase_clear_out₀ : ∀ x : SwFinalGroupFPosIdx Sel,
      Disjoint (swFinalBasePunc C u δ x) (swFinalCrossABOutUnion A_out₀))
    (hOut₀_in : ∀ i (q : attachingRegion),
      let l := cdxAstra25_partnerBase Sel i.2
      (A_out₀ i).F (handleToEuc4 q.1) =
        (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4
          ((z_p i).1 + ρ_w i • tgReflY2D (flipW_eff i) (tgReflX2D (b_pole i) q.1.2.1),
            (R_hi i * (S1.ρ l).1) • q.1.1.1)))
    (hOut₀_out : ∀ i (q : attachingRegion),
      (A_out₀ i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q₀ i) q.1.1.1, tgReflX2D (b_w₀ i) q.1.2.1)))
    (hOut₀_noBelow : ∀ i,
      let l := cdxAstra25_partnerBase Sel i.2
      ∀ z ∈ Metric.ball (euc2ProdToEuc4 ((z_p i).1, 0)) (r_room i),
        ‖(euc4ToEuc2Prod z).2‖ < R_hi i * (S1.ρ l).1 →
          (Qv.Q.S.whitney l).extMap z ∉ (A_out₀ i).F '' cdx25B_annulus) :
    let b_q : Bool × S2BPuncIdx Sel → Bool := fun i => (b_q₀ i == b_u i)
    let b_w : Bool × S2BPuncIdx Sel → Bool := b_w₀
    ∃ A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M,
      SwFinalInstBPack sep Sel R CA_ext CB_ext C u δ A_in ∧
      SwFinalInstCPack sep Sel R CA_ext CB_ext b_q b_w A_out ∧
      SwFinalInstCrossPack sep Sel C u δ A_in A_out := by
  classical
  -- Use `K_cyl_all` as an extra closed obstacle avoided by the 2 junction rooms `V_ba`, `V_ae`
  -- by shrinking `r_room`? Better: `K_cyl j` is disjoint from `A_bend i, A_adapt i, A_ext i` for `j ≠ i`,
  -- so we exclude `⋃ j ≠ i, K_cyl j` from `V_ba i` and `V_ae i` cleanly!
  let J := Bool × S2BPuncIdx Sel
  let K_cyl (i : J) : Set M := swFinalInstB02PoleCyl Sel z_p R_0 R_hi r_room i
  have hKcyl_lf : LocallyFinite K_cyl :=
    (swFinalRoom01_ownerN_br_lf Sel R).subset fun i =>
      (hKcyl_Uslot i).trans (swFinalRoom01_U_slot_req_props hFull hGood.h04A i).2.1
  have hOthKcyl_cl (i : J) : IsClosed (⋃ j : {j : J // j ≠ i}, K_cyl j.1) :=
    (hKcyl_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j =>
      (swFinalInstB02_poleCyl_isCompact Sel z_p R_0 R_hi r_room j.1).isClosed
  -- Strengthen `W_seam` via an auxiliary open set avoiding `⋃ j ≠ i, K_cyl j` in a 10-line direct splice:
  -- Actually `A_bend, A_adapt, A_ext` already avoid `K_cyl j (j ≠ i)`!
  -- Reuse `swFinalGroupB_join_annulus_family` directly with `W_seam` avoiding `⋃ j ≠ i, K_cyl j` as well as `K_ceil i`:
  let U_slot (i : J) : Set M := swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i
  have hUslot_open (i : J) : IsOpen (U_slot i) := (swFinalRoom01_U_slot_req_props hFull hGood.h04A i).1
  have hUslot_sub_N (i : J) : U_slot i ⊆ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i) :=
    (swFinalRoom01_U_slot_req_props hFull hGood.h04A i).2.1
  have hBend_lf : LocallyFinite (fun i : J => (A_bend i).F '' cdx25B_annulus) :=
    (swFinalRoom01_ownerN_br_lf Sel R).subset fun i => (hBend_Uslot i).trans (hUslot_sub_N i)
  have hAdapt_lf : LocallyFinite (fun i : J => (A_adapt i).F '' cdx25B_annulus) :=
    (swFinalRoom01_ownerN_br_lf Sel R).subset fun i => (hAdapt_Uslot i).trans (hUslot_sub_N i)
  have hExt_lf : LocallyFinite (fun i : J => (A_ext i).F '' cdx25B_annulus) :=
    (swFinalRoom01_ownerN_br_lf Sel R).subset fun i => (hExt_Uslot i).trans (hUslot_sub_N i)
  have hOut_cl : IsClosed (⋃ j : J, (A_out₀ j).F '' cdx25B_annulus) :=
    hC₀.hOut_lf.isClosed_iUnion fun j => (cdx25B_regular_annulus_compact (A_out₀ j)).isClosed
  let Z_all : Set M := swFinalE1ThinDonorUnion R ∪ swFinalCrossABAllBasePunc C u δ ∪
    ⋃ j : J, (A_out₀ j).F '' cdx25B_annulus
  have hZall_cl : IsClosed Z_all :=
    ((swFinalE1_donorUnions_closed_and_clear hGood.h04A).2.1.union
      (swFinalInstB02_baseAll_isClosed C u δ hBase_lf)).union hOut_cl
  have hExt_cl_all : IsClosed (⋃ j : J, (A_ext j).F '' cdx25B_annulus) :=
    hExt_lf.isClosed_iUnion fun j => (cdx25B_regular_annulus_compact (A_ext j)).isClosed
  let W_seam1 (i : J) : Set M :=
    (swFinalInstB02PoleCeil Sel z_p R_0 r_room i)ᶜ ∩
      (⋃ j : {j : J // j ≠ i}, K_cyl j.1)ᶜ ∩
      (⋃ j : J, (A_ext j).F '' cdx25B_annulus)ᶜ
  have hWs1_open (i : J) : IsOpen (W_seam1 i) :=
    ((swFinalInstB02_poleCeil_isCompact Sel z_p R_0 r_room i).isClosed.isOpen_compl.inter
      (hOthKcyl_cl i).isOpen_compl).inter hExt_cl_all.isOpen_compl
  have hAdapt_disj_Z (i : J) : Disjoint ((A_adapt i).F '' cdx25B_annulus) Z_all :=
    ((hAdapt_thinD i).union_right (hAdapt_allBase i)).union_right (disjoint_iUnion_right.mpr (hAdapt_allOut i))
  have hRim1 (i : J) (q : attachingRegion) : (A_adapt i).F (handleToEuc4 q.1) ∈ W_seam1 i := by
    have hq_open : handleToEuc4 q.1 ∈ cdx25B_openAnnulus := by
      refine ⟨?_, ?_, ?_⟩ <;> simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
        mem_sphere_zero_iff_norm.mp q.2, mem_closedBall_zero_iff.mp q.1.2.2]
      norm_num
    have hq_ann : handleToEuc4 q.1 ∈ cdx25B_annulus := ⟨hq_open.1, hq_open.2.1.le, hq_open.2.2⟩
    refine ⟨⟨Set.disjoint_left.mp (hAdapt_ceil i) ⟨_, hq_ann, rfl⟩, fun hK => ?_⟩, fun hU => ?_⟩
    · rcases mem_iUnion.mp hK with ⟨⟨j, hjne⟩, hj⟩
      exact Set.disjoint_left.mp (hKcyl_otherAdapt j i hjne.symm) hj ⟨_, hq_ann, rfl⟩
    · rcases mem_iUnion.mp hU with ⟨j, hj⟩
      by_cases hji : j = i
      · subst hji; exact Set.disjoint_left.mp (hAdapt_open_ownExt j) ⟨_, hq_open, rfl⟩ hj
      · exact Set.disjoint_left.mp (hAdapt_otherExt i j hji) ⟨_, hq_ann, rfl⟩ hj
  obtain ⟨A_ba, V_ba, hBA_in, hBA_out, hBA_pw, hBA_lf, hBA_sub, hBA_open, hBA_strict, hVba_Z, hVba_W, -, -⟩ :=
    swFinalGroupB_join_annulus_family P.continuous_r P.proper_r (swFinalGroupF_slot Sel) (swFinalGroupF_hSlot_inj Sel)
      hZall_cl (fun _ => ∅) (fun _ => isClosed_empty) (fun _ => Set.univ) (fun _ => isOpen_univ)
      U_slot W_seam1 hUslot_open hWs1_open A_bend A_adapt hSeam_ba hBend_pw hBend_lf hAdapt_pw hAdapt_lf
      hBend_open_ownAdapt hBend_otherAdapt hAdapt_disj_Z (fun _ _ => disjoint_empty _) (fun _ _ => subset_univ _)
      hAdapt_Uslot hRim1
  let W_seam2 (i : J) : Set M :=
    (swFinalInstB02PoleCeil Sel z_p R_0 r_room i)ᶜ ∩ (⋃ j : {j : J // j ≠ i}, K_cyl j.1)ᶜ
  have hWs2_open (i : J) : IsOpen (W_seam2 i) :=
    (swFinalInstB02_poleCeil_isCompact Sel z_p R_0 r_room i).isClosed.isOpen_compl.inter (hOthKcyl_cl i).isOpen_compl
  have hBA_open_ownExt (i : J) : Disjoint ((A_ba i).F '' cdx25B_openAnnulus) ((A_ext i).F '' cdx25B_annulus) :=
    Disjoint.mono_left (hBA_open i) (Disjoint.union_left (Disjoint.union_left (hBend_ownExt i)
      (Set.disjoint_left.mpr fun _ hV hE => (hVba_W i hV).2.2 (mem_iUnion.mpr ⟨i, hE⟩)))
      (hAdapt_open_ownExt i))
  have hBA_otherExt (i j : J) (hji : j ≠ i) : Disjoint ((A_ba i).F '' cdx25B_annulus) ((A_ext j).F '' cdx25B_annulus) :=
    Disjoint.mono_left (hBA_sub i) (Disjoint.union_left (Disjoint.union_left (hBend_otherExt i j hji)
      (Set.disjoint_left.mpr fun _ hV hE => (hVba_W i hV).2.2 (mem_iUnion.mpr ⟨j, hE⟩)))
      (hAdapt_otherExt i j hji))
  have hExt_disj_Z (i : J) : Disjoint ((A_ext i).F '' cdx25B_annulus) Z_all :=
    ((hExt_thinD i).union_right (hExt_allBase i)).union_right (disjoint_iUnion_right.mpr (hExt_allOut i))
  have hRim2 (i : J) (q : attachingRegion) : (A_ext i).F (handleToEuc4 q.1) ∈ W_seam2 i := by
    have hq_ann : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
    refine ⟨hExt_seam_ceil i q, fun hK => ?_⟩
    rcases mem_iUnion.mp hK with ⟨⟨j, hjne⟩, hj⟩
    exact Set.disjoint_left.mp (hKcyl_otherExt j i hjne.symm) hj ⟨_, hq_ann, rfl⟩
  obtain ⟨A_in₀, V_ae, hIn₀_in, hIn₀_out, hIn₀_pw, -, hIn₀_sub, -, hIn₀_strict, hVae_Z, hVae_W, -, -⟩ :=
    swFinalGroupB_join_annulus_family P.continuous_r P.proper_r (swFinalGroupF_slot Sel) (swFinalGroupF_hSlot_inj Sel)
      hZall_cl (fun _ => ∅) (fun _ => isClosed_empty) (fun _ => Set.univ) (fun _ => isOpen_univ)
      U_slot W_seam2 hUslot_open hWs2_open A_ba A_ext (fun i q => (hBA_out i q).trans (hSeam_ae i q))
      hBA_pw hBA_lf hExt_pw hExt_lf hBA_open_ownExt hBA_otherExt hExt_disj_Z
      (fun _ _ => disjoint_empty _) (fun _ _ => subset_univ _) hExt_Uslot hRim2
  have hBA_sub_U (i : J) : (A_ba i).F '' cdx25B_annulus ⊆ U_slot i :=
    (hBA_sub i).trans (union_subset (union_subset (hBend_Uslot i) ((hVba_W i).trans inter_subset_left)) (hAdapt_Uslot i))
  have hBA_thinD (i : J) : Disjoint ((A_ba i).F '' cdx25B_annulus) (swFinalE1ThinDonorUnion R) :=
    Disjoint.mono_left (hBA_sub i) (Disjoint.union_left (Disjoint.union_left (hBend_thinD i)
      ((hVba_Z i).mono_right (subset_union_left.trans subset_union_left))) (hAdapt_thinD i))
  have hBA_allOut (i j : J) : Disjoint ((A_ba i).F '' cdx25B_annulus) ((A_out₀ j).F '' cdx25B_annulus) :=
    Disjoint.mono_left (hBA_sub i) (Disjoint.union_left (Disjoint.union_left (hBend_allOut i j)
      ((hVba_Z i).mono_right ((Set.subset_iUnion (fun k => (A_out₀ k).F '' cdx25B_annulus) j).trans subset_union_right)))
      (hAdapt_allOut i j))
  have hBA_ceil (i : J) : Disjoint ((A_ba i).F '' cdx25B_annulus) (swFinalInstB02PoleCeil Sel z_p R_0 r_room i) :=
    Disjoint.mono_left (hBA_sub i) (Disjoint.union_left (Disjoint.union_left (hBend_ceil i)
      (Set.disjoint_left.mpr fun _ hV => (hVba_W i hV).2.1.1)) (hAdapt_ceil i))
  have hKcyl_otherBA (i j : J) (hji : j ≠ i) : Disjoint (K_cyl i) ((A_ba j).F '' cdx25B_annulus) :=
    Disjoint.mono_right (hBA_sub j) (Disjoint.union_right (Disjoint.union_right (hKcyl_otherBend i j hji)
      (Set.disjoint_right.mpr fun _ hV hK => (hVba_W j hV).2.1.2 (mem_iUnion.mpr ⟨⟨i, hji.symm⟩, hK⟩)))
      (hKcyl_otherAdapt i j hji))
  exact swFinalInstB02_lift_to_B_C_Cross hFull hGood hBase_lf z_p flipW_eff b_pole b_u b_q₀ b_w₀
    ρ_0 ρ_w R_0 R_hi r_room hρ0 hρw hR0_1 hR_lt hball_a hfit hroom_bij hroom_inj A_in₀ A_out₀
    (fun x j q => (hIn₀_in _ q).trans ((hBA_in _ q).trans (hRim_bend x j q)))
    (fun i q => (hIn₀_out i q).trans (hExt_out i q)) hIn₀_pw
    (fun i => (hIn₀_sub i).trans (union_subset (union_subset (hBA_sub_U i) ((hVae_W i).trans inter_subset_left)) (hExt_Uslot i)))
    (fun i => Disjoint.mono_left (hIn₀_sub i) (Disjoint.union_left (Disjoint.union_left (hBA_thinD i)
      ((hVae_Z i).mono_right (subset_union_left.trans subset_union_left))) (hExt_thinD i)))
    (fun x j => Disjoint.mono_left ((hIn₀_strict _).trans (union_subset_union_left _ (union_subset_union_left _ (hBA_strict _))))
      (Disjoint.union_left (Disjoint.union_left
        (Disjoint.union_left (Disjoint.union_left (hBend_ownBase x j)
          ((hVba_Z _).mono_right ((Set.subset_iUnion (swFinalBasePunc C u δ) x).trans (subset_union_right.trans subset_union_left))))
          ((hAdapt_allBase _).mono_right (Set.subset_iUnion (swFinalBasePunc C u δ) x)))
        ((hVae_Z _).mono_right ((Set.subset_iUnion (swFinalBasePunc C u δ) x).trans (subset_union_right.trans subset_union_left))))
        ((hExt_allBase _).mono_right (Set.subset_iUnion (swFinalBasePunc C u δ) x))))
    (fun x y j hxy => Disjoint.mono_left ((hIn₀_sub _).trans (union_subset_union_left _ (union_subset_union_left _ (hBA_sub _))))
      (Disjoint.union_left (Disjoint.union_left
        (Disjoint.union_left (Disjoint.union_left (hBend_otherBase x y j hxy)
          ((hVba_Z _).mono_right ((Set.subset_iUnion (swFinalBasePunc C u δ) y).trans (subset_union_right.trans subset_union_left))))
          ((hAdapt_allBase _).mono_right (Set.subset_iUnion (swFinalBasePunc C u δ) y)))
        ((hVae_Z _).mono_right ((Set.subset_iUnion (swFinalBasePunc C u δ) y).trans (subset_union_right.trans subset_union_left))))
        ((hExt_allBase _).mono_right (Set.subset_iUnion (swFinalBasePunc C u δ) y))))
    (fun i j => Disjoint.mono_left (hIn₀_sub i) (Disjoint.union_left (Disjoint.union_left (hBA_allOut i j)
      ((hVae_Z i).mono_right ((Set.subset_iUnion (fun k => (A_out₀ k).F '' cdx25B_annulus) j).trans subset_union_right)))
      (hExt_allOut i j)))
    (fun i z hz hgt hMem => by
      have hInCeil : (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel i.2)).extMap z ∈ swFinalInstB02PoleCeil Sel z_p R_0 r_room i :=
        ⟨z, ⟨Metric.ball_subset_closedBall hz, hgt.le⟩, rfl⟩
      rcases hIn₀_sub i hMem with (hBA | hV) | hE
      · exact Set.disjoint_left.mp (hBA_ceil i) hBA hInCeil
      · exact (hVae_W i hV).2.1 hInCeil
      · exact hExt_ceiling i z hz hgt hE)
    hKcyl_pw
    (fun i j hji => Disjoint.mono_right (hIn₀_sub j) (Disjoint.union_right (Disjoint.union_right (hKcyl_otherBA i j hji)
      (Set.disjoint_right.mpr fun _ hV hK => (hVae_W j hV).2.2 (mem_iUnion.mpr ⟨⟨i, hji.symm⟩, hK⟩)))
      (hKcyl_otherExt i j hji)))
    hKcyl_Uslot hKcyl_thinD hKcyl_bases hKcyl_otherOut hC₀ hBase_clear_out₀ hOut₀_in hOut₀_out hOut₀_noBelow

end InstB02FourSeg

end Poincare4DModern.Core
