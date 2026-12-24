/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_98_MasterAssemblyContract4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA4_UnifiedABPerCrossingPack4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA5_ZeroWallAndPuncLowerLocal4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Final Endgame — Module `SwFinal_InstA_01`: Unified A4 + A5 + A3 + A0 → `SwFinal_98.SwFinalInstAPack`
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstA_01_A4A5ToInstAPack4D`)

Compact (`≤ 24 KB`) Group A instantiation adapter (`#508` Item #2) fusing:
- `SwFinal_GroupA3` (`#2–#8` germ-scaled collar & radii fields),
- `SwFinal_GroupA4` (unified A+B per-crossing docks, spiral routing, unsheared pushes, and `#235` bends),
- `SwFinal_GroupA5` (`#9–#11` self-hit-safe multi-push injectivity + dual-gate local closer),
- `SwFinal_01` + `SwFinal_Room01` (`U_base_req` + automatic pairwise-disjoint open base rooms for `#12–#16, #38, #39`),
- `SwFinal_98` (`SwFinalInstAPack` — all **17** verbatim Group A ledger fields `#2–#16, #38, #39`!).

Exports:
1. `swFinalInstA01_instAPack_of_a5LocalAndBaseSub`: 1-line adapter from `(A3, A5, hBase_pw, hBase_sub)` to `SwFinalInstAPack`.
2. `swFinalInstA01_crossingBalls_and_germCollar`: combines `GroupA3` crossing balls with germ-scaled `(u, δ, ε_p)`.
3. `swFinalInstA01_a4UnifiedDock_clear_U_base_req_and_v6`: `#503`-aligned proof that every pushed point `Φ_sub p w`
   (`1 < ‖snd w‖`, wall-safe, clearing `(G.C (y p)).core`) inside a `GroupA4`/`GroupA6` room lies in
   `swFinalRoom01_U_base_req (owner p)` and clears `(S1.T (owner p).1.1) ∪ v6StepDKbB Qv`.
4. `swFinalInstA01_multiPush_allPosBranches_with_hC_inj`: uniform all-`SwFinalGroupFPosIdx` wrapper around
   `swFinalGroupA5_multiPush_selfHitSafe_with_hC_inj` + `swFinalGroupA5_nativeCollar_injOn`.
5. `swFinalInstA01_to_instAPack`: **1-call closer** turning any pushed cap family `D` with pairwise-disjoint
   compact gate carrier `swFinalInstA01_baseGateCarrier ⊆ U_base_req \ Z_extra` into a upgraded cap family `C'`
   closing ALL **17** verbatim `SwFinalInstAPack` fields (`#2–#16, #38, #39`) while preserving `core`,
   native outer collar, `#17 hRim_in` rims, `BasePunc C' ⊆ BasePunc D`, and `Disjoint (BasePunc C') Z_extra`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section InstA01

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
  {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

/-- **1-Line Adapter (`SwFinalGroupA3CollarFields` + `SwFinalGroupA5LocalFields` → `SwFinalInstAPack`)**:
Directly wires `GroupA3` (`#2–#8`) + `GroupA5` (`#9–#11`) + `hBase_pw` (`#12`) + `hBase_sub`
(`#13–#16, #38, #39`) into `SwFinal_98.SwFinalInstAPack` (17 verbatim fields). -/
theorem swFinalInstA01_instAPack_of_a5LocalAndBaseSub
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hCollar : SwFinalGroupA3CollarFields Sel R_src u δ ε_p)
    (hLocal : SwFinalGroupA5LocalFields sep Sel C u δ)
    (hBase_pw : Pairwise (Disjoint on swFinalBasePunc C u δ))
    (hBase_sub : ∀ x, swFinalBasePunc C u δ x ⊆ swFinalRoom01_U_base_req sep G Sel R CA_ext CB_ext x) :
    SwFinalInstAPack sep Sel R CA_ext CB_ext C R_src u δ ε_p :=
  swFinal98_instAPack_of_U_base_req hFull h04A hCollar
    hLocal.hC_inj hLocal.hC_punc_lower hLocal.hZeroWall hBase_pw hBase_sub

/-- **Crossing-Ball Radii + Germ-Scaled Collar Fields (`#2–#8`)**:
Extracts separated crossing balls `(R_src, a)` inside `G.r_col` (`SwFinal_GroupA3`) and certifies
`SwFinalGroupA3CollarFields` (`#2–#8`) for ANY germ scales `0 < k_exp x i` with
`k_exp x i * (1 / 64) < a x i / 2`! -/
theorem swFinalInstA01_crossingBalls_and_germCollar
    (Sel : Extra05EPunctureSelection G)
    (a_cap : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
    (ha_cap : ∀ x i, 0 < a_cap x i) :
    ∃ (R_src : SwFinalGroupFPosIdx Sel → ℝ)
      (a : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ),
      (∀ x, 0 < R_src x ∧ R_src x < G.r_col x.1 ∧ R_src x < 1) ∧
      (∀ x i, 0 < a x i ∧ a x i ≤ a_cap x i ∧
        ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a x i < R_src x ∧
        ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a x i < G.r_col x.1) ∧
      (∀ x, Pairwise fun i j : Fin (swFinalGroupF_n Sel x) =>
        Disjoint (Metric.ball (swFinalGroupF_puncEquiv Sel x i).1.1 (2 * a x i))
          (Metric.ball (swFinalGroupF_puncEquiv Sel x j).1.1 (2 * a x j))) ∧
      (∀ (k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ),
        (∀ x i, 0 < k_exp x i) →
        (∀ x i, k_exp x i * (1 / 64 : ℝ) < a x i / 2) →
        let u := swFinalGroupA3_germCenter Sel k_exp
        let δ := swFinalGroupA3_germRadius Sel k_exp
        let ε_p := swFinalGroupA3_eps Sel
        SwFinalGroupA3CollarFields Sel R_src u δ ε_p ∧
        (∀ x j, Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) ⊆
          Metric.ball (swFinalGroupF_puncEquiv Sel x (swFinalGroupF_parent Sel x j)).1.1
            (a x (swFinalGroupF_parent Sel x j))) ∧
        (∀ x j, Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) ⊆ Metric.ball 0 (R_src x))) := by
  obtain ⟨R_src, a, _, _, _, hRrc, ha, hsep, hCol0, _⟩ :=
    swFinalGroupA3_crossingBalls_and_defaultCollarFields Sel a_cap ha_cap
  refine ⟨R_src, a, fun x => ⟨hCol0.hRsrc0 x, hRrc x, hCol0.hRsrc1 x⟩, ha, hsep,
    fun k_exp hk0 hk_small => swFinalGroupA3_multiGlue05_germScaled_collarFields Sel
      hCol0.hRsrc0 hCol0.hRsrc1 (fun x i => (ha x i).1) (fun x i => (ha x i).2.2.1) hsep hk0 hk_small⟩

/-- **Unified A/B Dock Patch Clearance (`#503` Aligned)**:
For any unified A/B dock family `Φ_sub` (from `SwFinal_GroupA4.swFinalGroupA4_unified_AB_docks`)
inside rooms `W_cross p ⊆ swFinalRoom01_N_br (owner p)` clearing `TopAll ∪ fullDonorUnion`, all
non-partner zero-cores, and `((S1.T (owner p).1.1) ∪ swBBPush06ParBranchP1Obs (owner p).1) \ T_y p`:
every pushed point `Φ_sub p w` (`w ∈ swFinalGroupA4Usub`, `1 < ‖euc4SndCLM w‖`, wall-safe, and
clearing `(G.C (y p)).disc.core` when `Sel.P (y p) = ∅`) lies in `swFinalRoom01_U_base_req (owner p)`
AND clears BOTH `(S1.T (owner p).1.1).stage.toThickened.thickening` AND `v6StepDKbB Qv`! -/
theorem swFinalInstA01_a4UnifiedDock_clear_U_base_req_and_v6
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    {Φ_sub : S2BPuncIdx Sel → Euc4 → M}
    (p : S2BPuncIdx Sel)
    (hΦ_mod : ∀ z ∈ swFinalGroupA4Usub,
      Φ_sub p z ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D ↔
        ‖euc4SndCLM z‖ ≤ 1)
    (hΦ_wall : ∀ z ∈ swFinalGroupA4Usub,
      ((3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1 / 2)) →
      Φ_sub p z ∉ v6StepDKbB Qv)
    (hDock_N : Φ_sub p '' swFinalGroupA4Usub ⊆ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel (true, p)))
    (hDock_obs : Disjoint (Φ_sub p '' swFinalGroupA4Usub)
      (((S1.T (swFinalGroupF_owner Sel (true, p)).1.1).stage.toThickened.thickening ∪
          swBBPush06ParBranchP1Obs sep (swFinalGroupF_owner Sel (true, p)).1) \
        ((S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D)))
    (hDock_topDon : Disjoint (Φ_sub p '' swFinalGroupA4Usub)
      (swFinalTopAll CA_ext CB_ext ∪ swFinalRoom01_fullDonorUnion R))
    (hDock_zeroOther : ∀ z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅},
      z.1 ≠ (Sel.partner p.1 p.2).1 →
      Disjoint (Φ_sub p '' swFinalGroupA4Usub) (Set.range (G.C z.1).disc.core))
    {w : Euc4} (hwU : w ∈ swFinalGroupA4Usub) (hsnd : 1 < ‖euc4SndCLM w‖)
    (hw_wall : (3 / 8 ≤ |w 1| ∧ |w 1| ≤ 5 / 8) ∨ |w 3| ≤ 1 / 2)
    (hNotOwnZero : Sel.P (Sel.partner p.1 p.2).1 = ∅ →
      Φ_sub p w ∉ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core) :
    Φ_sub p w ∈ swFinalRoom01_U_base_req sep G Sel R CA_ext CB_ext (swFinalGroupF_owner Sel (true, p)) ∧
    Φ_sub p w ∉ (S1.T (swFinalGroupF_owner Sel (true, p)).1.1).stage.toThickened.thickening ∧
    Φ_sub p w ∉ v6StepDKbB Qv := by
  have hmem : Φ_sub p w ∈ Φ_sub p '' swFinalGroupA4Usub := ⟨w, hwU, rfl⟩
  have hnotT : Φ_sub p w ∉
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D := by
    rw [hΦ_mod w hwU]; linarith
  have hS1_v6 := swFinalGroupA5_centeredPatch_clear_ownStage1_and_v6 (S1 := S1)
    hΦ_mod
    (hDock_obs.mono_right (Set.sdiff_subset_sdiff_left Set.subset_union_left))
    hΦ_wall hwU hsnd hw_wall
  have hNotP1 : Φ_sub p w ∉ swBBPush06ParBranchP1Obs sep (swFinalGroupF_owner Sel (true, p)).1 :=
    fun hP1 => Set.disjoint_left.mp hDock_obs hmem ⟨Or.inr hP1, hnotT⟩
  have hNotZero : Φ_sub p w ∉ swFinalZeroCores G Sel := by
    intro hZ
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hZ
    by_cases hEq : z.1 = (Sel.partner p.1 p.2).1
    · rw [hEq] at hz; exact hNotOwnZero (hEq ▸ z.2) hz
    · exact Set.disjoint_left.mp (hDock_zeroOther z hEq) hmem hz
  have hNotTop : Φ_sub p w ∉ swFinalTopAll CA_ext CB_ext :=
    fun hT => Set.disjoint_left.mp hDock_topDon hmem (Or.inl hT)
  have hNotDon : Φ_sub p w ∉ swFinalRoom01_fullDonorUnion R :=
    fun hD => Set.disjoint_left.mp hDock_topDon hmem (Or.inr hD)
  exact ⟨⟨⟨⟨⟨hDock_N hmem, hNotP1⟩, hNotZero⟩, hNotTop⟩, hNotDon⟩, hS1_v6.1, hS1_v6.2⟩

/-- **All-Positive-Branches Self-Hit-Safe Multi-Push with `#9 hC_inj` (`swFinalInstA01_multiPush_allPosBranches_with_hC_inj`)**:
Uniformly lifts `SwFinal_GroupA5.swFinalGroupA5_multiPush_selfHitSafe_with_hC_inj` +
`swFinalGroupA5_nativeCollar_injOn` across ALL `x : SwFinalGroupFPosIdx Sel` simultaneously! -/
theorem swFinalInstA01_multiPush_allPosBranches_with_hC_inj
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (a : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
    (ha : ∀ x i, 0 < a x i)
    (hIn_rc : ∀ x i, ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a x i < G.r_col x.1)
    (hSep : ∀ x, Pairwise fun i j : Fin (swFinalGroupF_n Sel x) =>
      Disjoint (Metric.ball (swFinalGroupF_puncEquiv Sel x i).1.1 (2 * a x i))
        (Metric.ball (swFinalGroupF_puncEquiv Sel x j).1.1 (2 * a x j)))
    (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2)
    (δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ)
    (S : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → Set M)
    (Φ : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → SmoothDiffeo4D M)
    (hClosed : ∀ x i, IsClosed (S x i))
    (hCleanK : ∀ x i, Disjoint (S x i) (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hFix : ∀ x i z, z ∉ S x i → Φ x i z = z)
    (hCore_inj_half : ∀ x, Set.InjOn (G.C x.1).disc.core
      {u' : ClosedD2 | ∀ i : Fin (swFinalGroupF_n Sel x),
        a x i / 2 ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖})
    (hCore_inj_in : ∀ x i, Set.InjOn (G.C x.1).disc.core
      {u' : ClosedD2 | (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u'.1 - u x j‖) ∧
        ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ ≤ a x i})
    (hAnn : ∀ x i (u' : ClosedD2),
      a x i / 2 ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ →
      ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ ≤ a x i →
      (G.C x.1).disc.core u' ∉ S x i)
    (hPush_bdy : ∀ x i (u' : ClosedD2),
      ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ < a x i →
      Φ x i ((G.C x.1).disc.core u') ∉ Set.range (extra05E_sub25_parBdry x.1).map)
    (hCore_in_away : ∀ x i, Disjoint
      (Φ x i '' ((G.C x.1).disc.core '' {u' : ClosedD2 |
        (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u'.1 - u x j‖) ∧
        ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ ≤ a x i / 2}))
      ((G.C x.1).disc.core '' {u' : ClosedD2 |
        (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u'.1 - u x j‖) ∧
        a x i ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖}))
    (hCore_in_pw : ∀ x, Pairwise fun i j : Fin (swFinalGroupF_n Sel x) => Disjoint
      (Φ x i '' ((G.C x.1).disc.core '' {u' : ClosedD2 |
        (∀ l : Fin (swFinalGroupF_g Sel x), δ x l ≤ ‖u'.1 - u x l‖) ∧
        ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ ≤ a x i / 2}))
      (Φ x j '' ((G.C x.1).disc.core '' {u' : ClosedD2 |
        (∀ l : Fin (swFinalGroupF_g Sel x), δ x l ≤ ‖u'.1 - u x l‖) ∧
        ‖u'.1 - (swFinalGroupF_puncEquiv Sel x j).1.1‖ ≤ a x j / 2})))
    (limit : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
    (hlim : ∀ x i, 0 < limit x i) :
    ∃ (D : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
      (ρ_eff : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ),
      (∀ x i, 0 < ρ_eff x i ∧ ρ_eff x i ≤ 1 ∧ ρ_eff x i ≤ limit x i) ∧
      (∀ x i (p : StandardHandle), ‖p.1.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ < a x i →
        (D x).disc.framing p = Φ x i ((G.C x.1).disc.extMap (euc2ProdToEuc4 (p.1.1, ρ_eff x i • p.2.1)))) ∧
      (∀ x i (u' : ClosedD2), ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ < a x i →
        (D x).disc.core u' = Φ x i ((G.C x.1).disc.core u')) ∧
      (∀ x (u' : ClosedD2), (∀ i, a x i ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖) →
        (D x).disc.core u' = (G.C x.1).disc.core u') ∧
      (∀ x (p : StandardHandle), (∀ i, a x i ≤ ‖p.1.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖) →
        ∃ v' : ClosedD2, (D x).disc.framing p = (G.C x.1).disc.framing (p.1, v')) ∧
      (∀ x (p : StandardHandle), G.r_col x.1 ≤ ‖p.1.1‖ →
        ∃ v' : ClosedD2, (D x).disc.framing p = (G.C x.1).disc.framing (p.1, v')) ∧
      (∀ x, Set.InjOn (D x).disc.extMap
        (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})) := by
  classical
  have hEcl (x : SwFinalGroupFPosIdx Sel) :
      IsClosed {u' : Euc 2 | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u' - u x j‖} := by
    rw [show {u' : Euc 2 | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u' - u x j‖} =
      ⋂ j : Fin (swFinalGroupF_g Sel x), {u' : Euc 2 | δ x j ≤ ‖u' - u x j‖} by ext; simp]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hOne (x : SwFinalGroupFPosIdx Sel) :=
    swFinalGroupA5_multiPush_selfHitSafe_with_hC_inj (G.C x.1)
      (fun i => (swFinalGroupF_puncEquiv Sel x i).1.1) (a x) (ha x)
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (G.hr_col x.1).1) (G.hr_col x.1).2
      (hIn_rc x) (hSep x) (hEcl x) (hCore_inj_half x) (hCore_inj_in x)
      (swFinalGroupA5_nativeCollar_injOn h04A x.1)
      (S x) (Φ x) (hClosed x) (hCleanK x) (hFix x) (hAnn x) (hPush_bdy x)
      (hCore_in_away x) (hCore_in_pw x) (limit x) (hlim x)
  choose D ρ_eff hρ hFr hCoreIn hCoreOut hFrOut hColFib hInj using hOne
  exact ⟨D, ρ_eff, hρ, hFr, hCoreIn, hCoreOut, hFrOut, hColFib, hInj⟩

/-- Compact 3-part gate carrier of a pushed base cap `D x` (punctured 2D core + `P_keep` collars +
native outer collar `G.r_col x.1 ≤ ‖p.1‖`) used by `swFinalInstA01_to_instAPack`. -/
def swFinalInstA01_baseGateCarrier
    (Sel : Extra05EPunctureSelection G)
    (D : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2)
    (δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ)
    (x : SwFinalGroupFPosIdx Sel) : Set M :=
  ((D x).disc.core '' {u' : ClosedD2 |
      (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u'.1 - u x j‖) ∧ ‖u'.1‖ ≤ G.r_col x.1}) ∪
  (⋃ j : Fin (swFinalGroupF_g Sel x),
    (D x).disc.framing '' {p : StandardHandle |
      p.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) ∧
      (∀ l : Fin (swFinalGroupF_g Sel x), δ x l ≤ ‖p.1.1 - u x l‖) ∧
      ‖p.1.1‖ ≤ G.r_col x.1}) ∪
  ((D x).disc.framing '' {p : StandardHandle | G.r_col x.1 ≤ ‖p.1.1‖})

private lemma swFinalInstA01_baseGateCarrier_isClosed
    (Sel : Extra05EPunctureSelection G)
    (D : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2)
    (δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ)
    (x : SwFinalGroupFPosIdx Sel) :
    IsClosed (swFinalInstA01_baseGateCarrier Sel D u δ ε_p x) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  have h1 : IsCompact ((D x).disc.core '' {u' : ClosedD2 |
      (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u'.1 - u x j‖) ∧ ‖u'.1‖ ≤ G.r_col x.1}) := by
    have hcl : IsClosed {u' : ClosedD2 |
        (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u'.1 - u x j‖) ∧ ‖u'.1‖ ≤ G.r_col x.1} := by
      have hA : IsClosed {u' : ClosedD2 | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u'.1 - u x j‖} := by
        rw [show {u' : ClosedD2 | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u'.1 - u x j‖} =
          ⋂ j : Fin (swFinalGroupF_g Sel x), {u' : ClosedD2 | δ x j ≤ ‖u'.1 - u x j‖} by ext; simp]
        exact isClosed_iInter fun j =>
          isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
      exact hA.inter (isClosed_le continuous_subtype_val.norm continuous_const)
    exact hcl.isCompact.image (D x).disc.core.continuous
  have h2 : IsCompact (⋃ j : Fin (swFinalGroupF_g Sel x),
      (D x).disc.framing '' {p : StandardHandle |
        p.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) ∧
        (∀ l : Fin (swFinalGroupF_g Sel x), δ x l ≤ ‖p.1.1 - u x l‖) ∧
        ‖p.1.1‖ ≤ G.r_col x.1}) := by
    refine isCompact_iUnion fun j => ?_
    have hcl : IsClosed {p : StandardHandle |
        p.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) ∧
        (∀ l : Fin (swFinalGroupF_g Sel x), δ x l ≤ ‖p.1.1 - u x l‖) ∧
        ‖p.1.1‖ ≤ G.r_col x.1} := by
      have hp1 : Continuous (fun p : StandardHandle => (p.1 : Euc 2)) :=
        continuous_subtype_val.comp continuous_fst
      have hB : IsClosed {p : StandardHandle | ∀ l : Fin (swFinalGroupF_g Sel x), δ x l ≤ ‖p.1.1 - u x l‖} := by
        rw [show {p : StandardHandle | ∀ l : Fin (swFinalGroupF_g Sel x), δ x l ≤ ‖p.1.1 - u x l‖} =
          ⋂ l : Fin (swFinalGroupF_g Sel x), {p : StandardHandle | δ x l ≤ ‖p.1.1 - u x l‖} by ext; simp]
        exact isClosed_iInter fun l => isClosed_le continuous_const (hp1.sub continuous_const).norm
      exact (Metric.isClosed_closedBall.preimage hp1).inter (hB.inter (isClosed_le hp1.norm continuous_const))
    exact hcl.isCompact.image (D x).disc.framing.continuous
  have h3 : IsCompact ((D x).disc.framing '' {p : StandardHandle | G.r_col x.1 ≤ ‖p.1.1‖}) := by
    have hcl : IsClosed {p : StandardHandle | G.r_col x.1 ≤ ‖p.1.1‖} :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
    exact hcl.isCompact.image (D x).disc.framing.continuous
  exact ((h1.union h2).union h3).isClosed

/-- **1-Call Master Group A Closer (`swFinalInstA01_to_instAPack` — ALL 17 `SwFinalInstAPack` Fields `#2–#16, #38, #39`!)**:
Given ANY pushed cap family `D : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)`
and collar data `(R_src, u, δ, ε_p)` satisfying:
- `hCollar : SwFinalGroupA3CollarFields Sel R_src u δ ε_p` (`#2–#8`),
- `hD_inj` + `hD_col_fib` (directly from `swFinalInstA01_multiPush_allPosBranches_with_hC_inj`),
- `swFinalInstA01_baseGateCarrier Sel D u δ ε_p` pairwise disjoint, inside `swFinalRoom01_U_base_req`,
  and clearing optional `Z_extra` (e.g. `⋃ i, donorPuncBox i` for `#32` / `CrossAB`!),
- `core ∪ P_keep` inside `‖u'‖ ≤ G.r_col x.1` clearing `(S1.T x.1.1) ∪ v6StepDKbB Qv`,

automatically constructs pairwise-disjoint locally-finite open base rooms `V_base x ⊆ U_base_req x \ Z_extra x`,
runs `SwFinal_GroupA5.swFinalGroupA5_allPosBranches_close_fields_9_10_11` with `Z_cl := (V_base x)ᶜ`, and returns
`C'` closing ALL **17** verbatim **`SwFinal_98.SwFinalInstAPack`** fields (`#2–#16, #38, #39`) while preserving
`core`, native outer collar, verbatim `#17 hRim_in` rims, `BasePunc C' ⊆ V_base ∩ BasePunc D`, and
`Disjoint (BasePunc C') Z_extra`! -/
theorem swFinalInstA01_to_instAPack
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (D : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hCollar : SwFinalGroupA3CollarFields Sel R_src u δ ε_p)
    (hD_inj : ∀ x, Set.InjOn (D x).disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hD_col_fib : ∀ x (p : StandardHandle), G.r_col x.1 ≤ ‖(p.1 : Euc 2)‖ →
      ∃ v' : ClosedD2, (D x).disc.framing p = (G.C x.1).disc.framing (p.1, v'))
    (Z_extra : SwFinalGroupFPosIdx Sel → Set M) (hZextra_cl : ∀ x, IsClosed (Z_extra x))
    (hK_in_Ureq : ∀ x, swFinalInstA01_baseGateCarrier Sel D u δ ε_p x ⊆
      swFinalRoom01_U_base_req sep G Sel R CA_ext CB_ext x)
    (hK_disj_extra : ∀ x, Disjoint (swFinalInstA01_baseGateCarrier Sel D u δ ε_p x) (Z_extra x))
    (hK_pw : Pairwise (Disjoint on swFinalInstA01_baseGateCarrier Sel D u δ ε_p))
    (hCore_op : ∀ x (u' : ClosedD2),
      (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u'.1 - u x j‖) → ‖u'.1‖ ≤ G.r_col x.1 →
      (D x).disc.core u' ∉ (S1.T x.1.1).stage.toThickened.thickening ∧ (D x).disc.core u' ∉ v6StepDKbB Qv)
    (hKeep_op : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (p : StandardHandle),
      p.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) →
      (∀ l : Fin (swFinalGroupF_g Sel x), δ x l ≤ ‖p.1.1 - u x l‖) → ‖p.1.1‖ ≤ G.r_col x.1 →
      (D x).disc.framing p ∉ (S1.T x.1.1).stage.toThickened.thickening ∧ (D x).disc.framing p ∉ v6StepDKbB Qv) :
    ∃ (C' : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
      (V_base : SwFinalGroupFPosIdx Sel → Set M),
      SwFinalInstAPack sep Sel R CA_ext CB_ext C' R_src u δ ε_p ∧
      (∀ x (u' : ClosedD2), (C' x).disc.core u' = (D x).disc.core u') ∧
      (∀ x (p : StandardHandle), G.r_col x.1 ≤ ‖p.1.1‖ → (C' x).disc.framing p = (D x).disc.framing p) ∧
      (∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
        (C' x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) =
          (D x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
      (∀ x, swFinalBasePunc C' u δ x ⊆ swFinalBasePunc D u δ x) ∧
      (∀ x, IsOpen (V_base x) ∧ swFinalBasePunc C' u δ x ⊆ V_base x ∧
        V_base x ⊆ swFinalRoom01_U_base_req sep G Sel R CA_ext CB_ext x \ Z_extra x) ∧
      Pairwise (Disjoint on V_base) ∧
      LocallyFinite V_base ∧
      (∀ x, Disjoint (swFinalBasePunc C' u δ x) (Z_extra x)) := by
  let K_b := swFinalInstA01_baseGateCarrier Sel D u δ ε_p
  let U_open (x : SwFinalGroupFPosIdx Sel) : Set M :=
    swFinalRoom01_U_base_req sep G Sel R CA_ext CB_ext x \ Z_extra x
  have hK_lf : LocallyFinite K_b :=
    (swFinalRoom01_N_br_lf Sel R).subset fun x =>
      (hK_in_Ureq x).trans (swFinalRoom01_U_base_req_props hFull h04A x).2.1
  have hU_open (x : SwFinalGroupFPosIdx Sel) : IsOpen (U_open x) :=
    (swFinalRoom01_U_base_req_props hFull h04A x).1.sdiff (hZextra_cl x)
  have hK_subU (x : SwFinalGroupFPosIdx Sel) : K_b x ⊆ U_open x := fun z hz =>
    ⟨hK_in_Ureq x hz, Set.disjoint_left.mp (hK_disj_extra x) hz⟩
  obtain ⟨V_base, hV_open, hK_V, hV_U, hV_pw, hV_lf⟩ :=
    swFinal_exists_pairwiseDisjoint_lf_openRooms K_b U_open
      (swFinalInstA01_baseGateCarrier_isClosed Sel D u δ ε_p) hK_pw hK_lf hU_open hK_subU
  obtain ⟨C', hLocal, hcore, hcol, hrim, hsubD, hdisjVc⟩ :=
    swFinalGroupA5_allPosBranches_close_fields_9_10_11 hFull h04A D u δ ε_p
      hCollar.hδ0 hCollar.hε0 (fun x => (V_base x)ᶜ) (fun x => (hV_open x).isClosed_compl)
      hD_inj hD_col_fib
      (fun x u' hu hr hnot => hnot (hK_V x (Or.inl (Or.inl ⟨u', ⟨hu, hr⟩, rfl⟩))))
      (fun x j p hp hE hr hnot => hnot (hK_V x (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, p, ⟨hp, hE, hr⟩, rfl⟩)))))
      (fun x p hr hnot => hnot (hK_V x (Or.inr ⟨p, hr, rfl⟩)))
      hCore_op hKeep_op
  have hsubV (x : SwFinalGroupFPosIdx Sel) : swFinalBasePunc C' u δ x ⊆ V_base x := fun z hz =>
    by_contra fun hnot => Set.disjoint_left.mp (hdisjVc x) hz hnot
  have hPack : SwFinalInstAPack sep Sel R CA_ext CB_ext C' R_src u δ ε_p :=
    swFinalInstA01_instAPack_of_a5LocalAndBaseSub hFull h04A hCollar hLocal
      (fun x y hxy => (hV_pw hxy).mono (hsubV x) (hsubV y))
      (fun x => (hsubV x).trans ((hV_U x).trans Set.sdiff_subset))
  exact ⟨C', V_base, hPack, hcore, hcol, hrim, hsubD,
    fun x => ⟨hV_open x, hsubV x, hV_U x⟩, hV_pw, hV_lf,
    fun x => Set.disjoint_left.mpr fun _ hz hZ => ((hV_U x) (hsubV x hz)).2 hZ⟩

#print axioms swFinalInstA01_instAPack_of_a5LocalAndBaseSub
#print axioms swFinalInstA01_crossingBalls_and_germCollar
#print axioms swFinalInstA01_a4UnifiedDock_clear_U_base_req_and_v6
#print axioms swFinalInstA01_multiPush_allPosBranches_with_hC_inj
#print axioms swFinalInstA01_to_instAPack

end InstA01

end Poincare4DModern.Core
