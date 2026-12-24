/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_98_MasterAssemblyContract4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BSub32_04B_ConditionalMasterBridge4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_04_ExtArrivalToCanonicalHandlesAndTopCaps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_03_MultiCrossingV3BAssembly4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Final Endgame — Module `SwFinal_98B`: `V3B` Interior-Wall Master Assembly Contract (`#515` / `#524` #1)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_98B_V3BInteriorWallContract4D`)

Minimal, zero-waste upgrade of `SwFinal_98` addressing `#515`'s B-partner `hZeroWall` topological
obstruction (`R2B_05B2:1048–1056`):
- **ZERO changes** to `SwFinalInstBPack` (`10` fields), `SwFinalInstCPack` (`9` fields),
  `SwFinalInstCrossPack` (`4` fields), `SwFinal_Room01` (`5` fields: `g, slot, N_br`), or any
  `A_in, A_out, D_thin, CA_ext, CB_ext`, puncture collar, or outer collar!
- **ONLY replaces field `#11 hZeroWall` (assumption #4 of `swFinal98_ledger_of_room01_pieces`,
  keeping `k = 21`)** with `SwFinal98BV3BBaseWall` — the exact weakest 4-clause `V3B` interior-wall
  contract directly consumed by compiled `SwRSplice_04.swRSplice04_allPosBranches_extArrival_to_P1P2_and_controlledInvariant`
  (`hCol_wall`, `hOuter_pre`, `hFiber_pre`, `hPath_pre`).

Exports:
1. **`SwFinal98BV3BBaseWall`** + three 1-call constructors:
   - `swFinal98B_v3bBaseWall_of_convexWallPatches` (chart-agnostic finite interior convex wall patches —
     works directly in `Φ_sub`/`R2B_05B2` `W_glass` coordinates OR any wall-aligned frame!),
   - `swFinal98B_v3bBaseWall_of_realWallChartPatches` (direct `swCaseAAltRealWallChart` / `SwV3BSub32_04B` L245 bridge),
   - `swFinal98B_v3bBaseWall_of_zeroWall` (backward compatibility with `SwFinal_98`).
2. **`SwFinal98BInstAPack`** + `swFinal98B_instAPack_of_U_base_req` + `swFinal98B_instAPack_of_zeroWall`.
3. **`swFinal98B_controlledInvariant_of_instPacks`** & **`swFinal98B_controlledInvariant_of_room01_pieces`**.
4. **`swFinal98B_hP1A_v3_of_instPacks`** & **`swFinal98B_hP1A_v3_of_room01_pieces`** (direct `k = 21`
   root closers into untouched frozen **`Poincare4DModern.Core.hP1A_v3`**).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section V3BBaseWallContract

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-! ## Section 1: Weakest Exact `V3B` Interior-Wall Contract (`SwFinal98BV3BBaseWall`) & Constructors -/

/-- **Weakest Exact `V3B` Base-Cap Wall Contract (`SwFinal98BV3BBaseWall`)**:
Exact 4-clause interior-wall replacement for `#11 hZeroWall` directly consumed by
`SwRSplice_04.swRSplice04_allPosBranches_extArrival_to_P1P2_and_controlledInvariant`
(allows interior B-partner `v6StepDKbB Qv` patches while keeping puncture collars and outer collars
100% wall-free). -/
structure SwFinal98BV3BBaseWall
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (R_src : SwFinalGroupFPosIdx Sel → ℝ)
    (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2)
    (δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ) : Prop where
  /-- (1) Puncture collars `δ x j ≤ ‖u' - u x j‖ ≤ (1 + ε_p x j) * δ x j` clear `v6StepDKbB Qv`. -/
  hCol_wall : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (u' : Euc 2) (v : ClosedD2),
    δ x j ≤ ‖u' - u x j‖ → ‖u' - u x j‖ ≤ (1 + ε_p x j) * δ x j →
    (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv
  /-- (2) Outer collar `R_src x ≤ ‖u'‖ < 1` clears `v6StepDKbB Qv`. -/
  hOuter_pre : ∀ x (u' : Euc 2) (v : ClosedD2), R_src x ≤ ‖u'‖ → ‖u'‖ < 1 →
    (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv
  /-- (3) Fiberwise wall invariance on the punctured open base. -/
  hFiber_pre : ∀ x (u' : Euc 2), ‖u'‖ < 1 →
    (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u' - u x j‖) →
    ∀ v : ClosedD2, (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∈ v6StepDKbB Qv ↔
      (C x).disc.extMap (euc2ProdToEuc4 (u', 0)) ∈ v6StepDKbB Qv
  /-- (4) Wall-clear path connectedness of the punctured open base 2D core. -/
  hPath_pre : ∀ x (u₀' u₁' : Euc 2), ‖u₀'‖ < 1 → ‖u₁'‖ < 1 →
    (∀ j : Fin (swFinalGroupF_g Sel x), δ x j < ‖u₀' - u x j‖) →
    (∀ j : Fin (swFinalGroupF_g Sel x), δ x j < ‖u₁' - u x j‖) →
    (C x).disc.extMap (euc2ProdToEuc4 (u₀', 0)) ∉ v6StepDKbB Qv →
    (C x).disc.extMap (euc2ProdToEuc4 (u₁', 0)) ∉ v6StepDKbB Qv →
    ∃ β : C(unitInterval, Euc 2), β 0 = u₀' ∧ β 1 = u₁' ∧
      ∀ s : unitInterval, ‖β s‖ < 1 ∧ (∀ j : Fin (swFinalGroupF_g Sel x), δ x j < ‖β s - u x j‖) ∧
        (C x).disc.extMap (euc2ProdToEuc4 (β s, 0)) ∉ v6StepDKbB Qv

/-- **Chart-Agnostic Finite Interior Convex-Patch Constructor
(`swFinal98B_v3bBaseWall_of_convexWallPatches`)**:
Discharges `SwFinal98BV3BBaseWall` from ANY finite family of separated interior discs
`closedBall (w x i) (r_bad x i) ⊂ ball (w x i) (R_bad x i) ⊂ ball 0 (R_src x)` avoiding all
puncture collars, outside which `C x` avoids `v6StepDKbB Qv`, and inside each of which `C x` is
fiberwise wall-invariant with convex core wall-hit locus! (Works directly in `Φ_sub`/`R2B_05B2`
`W_glass` coordinates without requiring `swCaseAAltRealWallChart`.) -/
theorem swFinal98B_v3bBaseWall_of_convexWallPatches
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hCollar : SwFinalGroupA3CollarFields Sel R_src u δ ε_p)
    (m : SwFinalGroupFPosIdx Sel → ℕ)
    (w : ∀ x, Fin (m x) → Euc 2) (r_bad R_bad : ∀ x, Fin (m x) → ℝ)
    (hr0 : ∀ x i, 0 < r_bad x i) (hrR : ∀ x i, r_bad x i < R_bad x i)
    (hw_in : ∀ x i, ‖w x i‖ + R_bad x i < R_src x)
    (hw_disj : ∀ x, Pairwise fun i₁ i₂ => R_bad x i₁ + R_bad x i₂ < ‖w x i₁ - w x i₂‖)
    (hw_avoid_col : ∀ x (i : Fin (m x)) (j : Fin (swFinalGroupF_g Sel x)),
      R_bad x i + (1 + ε_p x j) * δ x j < ‖w x i - u x j‖)
    (hPatch_fiber : ∀ x (i : Fin (m x)) (u' : Euc 2), u' ∈ closedBall (w x i) (r_bad x i) →
      ∀ v : ClosedD2, (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∈ v6StepDKbB Qv ↔
        (C x).disc.extMap (euc2ProdToEuc4 (u', 0)) ∈ v6StepDKbB Qv)
    (hPatch_conv : ∀ x (i : Fin (m x)), Convex ℝ
      {u' : Euc 2 | u' ∈ closedBall (w x i) (r_bad x i) ∧
        (C x).disc.extMap (euc2ProdToEuc4 (u', 0)) ∈ v6StepDKbB Qv})
    (hOutside_clear : ∀ x (u' : Euc 2), ‖u'‖ < 1 →
      (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u' - u x j‖) →
      (∀ i : Fin (m x), u' ∉ closedBall (w x i) (r_bad x i)) →
      ∀ v : ClosedD2, (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) :
    SwFinal98BV3BBaseWall sep Sel C R_src u δ ε_p := by
  have hu_in (x : SwFinalGroupFPosIdx Sel) (j : Fin (swFinalGroupF_g Sel x)) :
      ‖u x j‖ + δ x j < 1 := by
    nlinarith [hCollar.hu_col_in x j, hCollar.hRsrc1 x, hCollar.hδ0 x j, hCollar.hε0 x j]
  have hu_disj (x : SwFinalGroupFPosIdx Sel) :
      Pairwise fun j₁ j₂ : Fin (swFinalGroupF_g Sel x) => δ x j₁ + δ x j₂ < ‖u x j₁ - u x j₂‖ :=
    fun j₁ j₂ hne => by
      nlinarith [hCollar.hu_col_disj x hne, hCollar.hδ0 x j₁, hCollar.hδ0 x j₂,
        hCollar.hε0 x j₁, hCollar.hε0 x j₂]
  have hOuter_not_patch (x : SwFinalGroupFPosIdx Sel) (u' : Euc 2) (hR : R_src x ≤ ‖u'‖)
      (i : Fin (m x)) : u' ∉ closedBall (w x i) (r_bad x i) := by
    intro hi
    have hle : ‖u' - w x i‖ ≤ r_bad x i := by simpa [mem_closedBall, dist_eq_norm] using hi
    have htri := norm_add_le (u' - w x i) (w x i)
    rw [sub_add_cancel] at htri
    linarith [hw_in x i, hrR x i]
  have hOuter_punc (x : SwFinalGroupFPosIdx Sel) (u' : Euc 2) (hR : R_src x ≤ ‖u'‖)
      (j : Fin (swFinalGroupF_g Sel x)) : δ x j ≤ ‖u' - u x j‖ := by
    have htri := norm_add_le (u' - u x j) (u x j)
    rw [sub_add_cancel] at htri
    nlinarith [hCollar.hu_col_in x j, hCollar.hδ0 x j, hCollar.hε0 x j]
  refine ⟨fun x j u' v hlo hhi => ?_, fun x u' v hR hlt1 => ?_, fun x u' hlt1 hpunc v => ?_,
    fun x u₀' u₁' h0lt h1lt h0p h1p h0w h1w => ?_⟩
  · have hu'_lt1 : ‖u'‖ < 1 := by
      have htri := norm_add_le (u' - u x j) (u x j)
      rw [sub_add_cancel] at htri
      linarith [hCollar.hu_col_in x j, hCollar.hRsrc1 x]
    have hu'_punc : ∀ l : Fin (swFinalGroupF_g Sel x), δ x l ≤ ‖u' - u x l‖ := fun l => by
      by_cases hlj : l = j
      · subst hlj; exact hlo
      · have htri := norm_sub_le_norm_sub_add_norm_sub (u x l) u' (u x j)
        rw [norm_sub_rev (u x l) u'] at htri
        nlinarith [hCollar.hu_col_disj x hlj, hCollar.hδ0 x l, hCollar.hε0 x l]
    have hu'_not_patch : ∀ i : Fin (m x), u' ∉ closedBall (w x i) (r_bad x i) := fun i hi => by
      have hle : ‖u' - w x i‖ ≤ r_bad x i := by simpa [mem_closedBall, dist_eq_norm] using hi
      have htri := norm_sub_le_norm_sub_add_norm_sub (w x i) u' (u x j)
      rw [norm_sub_rev (w x i) u'] at htri
      linarith [hw_avoid_col x i j, hrR x i]
    exact hOutside_clear x u' hu'_lt1 hu'_punc hu'_not_patch v
  · exact hOutside_clear x u' hlt1 (hOuter_punc x u' hR) (hOuter_not_patch x u' hR) v
  · by_cases hex : ∃ i : Fin (m x), u' ∈ closedBall (w x i) (r_bad x i)
    · rcases hex with ⟨i, hi⟩
      exact hPatch_fiber x i u' hi v
    · push Not at hex
      have hv_out := hOutside_clear x u' hlt1 hpunc hex v
      have h0_out := hOutside_clear x u' hlt1 hpunc hex ⟨0, mem_closedBall_self zero_le_one⟩
      exact iff_of_false hv_out h0_out
  · let K_bad (i : Fin (m x)) : Set (Euc 2) :=
      {u' : Euc 2 | u' ∈ closedBall (w x i) (r_bad x i) ∧
        (C x).disc.extMap (euc2ProdToEuc4 (u', 0)) ∈ v6StepDKbB Qv}
    have hNotIn (z : Euc 2) (hz_out : (C x).disc.extMap (euc2ProdToEuc4 (z, 0)) ∉ v6StepDKbB Qv) :
        ∀ i : Fin (m x), z ∉ K_bad i := fun i h => hz_out h.2
    obtain ⟨β, hβ0, hβ1, hβ⟩ :=
      sub24Seal_puncturedDisk_path_avoiding_convex_patches (u x) (δ x) (hCollar.hδ0 x) (hu_in x)
        (hu_disj x) (w x) (r_bad x) (R_bad x) (hr0 x) (hrR x)
        (fun i => (hw_in x i).trans (hCollar.hRsrc1 x)) (hw_disj x)
        (fun i j => by nlinarith [hw_avoid_col x i j, hCollar.hδ0 x j, hCollar.hε0 x j])
        K_bad (hPatch_conv x) (fun i _ h => h.1) h0lt h1lt h0p h1p (hNotIn u₀' h0w) (hNotIn u₁' h1w)
    refine ⟨β, hβ0, hβ1, fun s => ⟨(hβ s).1, (hβ s).2.1, fun hmem => ?_⟩⟩
    by_cases hex : ∃ i : Fin (m x), β s ∈ closedBall (w x i) (r_bad x i)
    · rcases hex with ⟨i, hi⟩
      exact (hβ s).2.2 i ⟨hi, hmem⟩
    · push Not at hex
      exact hOutside_clear x (β s) (hβ s).1 (fun j => ((hβ s).2.1 j).le) hex
        ⟨0, mem_closedBall_self zero_le_one⟩ hmem

/-- **Direct `swCaseAAltRealWallChart` (`SwV3BSub32_04B` L245) Constructor
(`swFinal98B_v3bBaseWall_of_realWallChartPatches`)**:
1-call bridge turning `swCaseAAltRealWallChart` convex wall-patch data (for `SwFinal_GroupA0C`)
directly into `SwFinal98BV3BBaseWall`! -/
theorem swFinal98B_v3bBaseWall_of_realWallChartPatches
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hCollar : SwFinalGroupA3CollarFields Sel R_src u δ ε_p)
    (m : SwFinalGroupFPosIdx Sel → ℕ)
    (w : ∀ x, Fin (m x) → Euc 2) (r_bad R_bad : ∀ x, Fin (m x) → ℝ)
    (hr0 : ∀ x i, 0 < r_bad x i) (hrR : ∀ x i, r_bad x i < R_bad x i)
    (hw_in : ∀ x i, ‖w x i‖ + R_bad x i < R_src x)
    (hw_disj : ∀ x, Pairwise fun i₁ i₂ => R_bad x i₁ + R_bad x i₂ < ‖w x i₁ - w x i₂‖)
    (hw_avoid_col : ∀ x (i : Fin (m x)) (j : Fin (swFinalGroupF_g Sel x)),
      R_bad x i + (1 + ε_p x j) * δ x j < ‖w x i - u x j‖)
    (l_of : ∀ x, Fin (m x) → Qv.Q.S.κ) (θ_of θ₀_of e_of : ∀ x, Fin (m x) → ℝ)
    (hθ_of : ∀ x i, |θ_of x i| ≤ 3 / 4) (he_of : ∀ x i, |e_of x i| ≤ 1 / 4)
    (ru_of ww_of : ∀ x, Fin (m x) → Euc 2 → ℝ)
    (hru_pos : ∀ x i u', u' ∈ closedBall (w x i) (r_bad x i) → 0 < ru_of x i u')
    (hru_le : ∀ x i u', u' ∈ closedBall (w x i) (r_bad x i) → ru_of x i u' ≤ 3 / 2)
    (hww_le : ∀ x i u', u' ∈ closedBall (w x i) (r_bad x i) → |ww_of x i u'| ≤ 2)
    (hPatch_fiberImg : ∀ x i u', u' ∈ closedBall (w x i) (r_bad x i) → ∀ v : ClosedD2,
      ∃ n : ClosedD2, (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) =
        swCaseAAltRealWallChart Qv (l_of x i) (θ_of x i) (θ₀_of x i) (e_of x i)
          (WithLp.toLp 2 ![ru_of x i u', ww_of x i u', n.1 0, n.1 1]))
    (hBad_conv : ∀ x (i : Fin (m x)), Convex ℝ
      {u' : Euc 2 | u' ∈ closedBall (w x i) (r_bad x i) ∧
        ru_of x i u' = 1 ∧ ww_of x i u' ^ 2 + Real.sin (θ_of x i) ^ 2 ≤ 1})
    (hOutside_clear : ∀ x (u' : Euc 2), ‖u'‖ < 1 →
      (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u' - u x j‖) →
      (∀ i : Fin (m x), u' ∉ closedBall (w x i) (r_bad x i)) →
      ∀ v : ClosedD2, (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) :
    SwFinal98BV3BBaseWall sep Sel C R_src u δ ε_p := by
  have hIff (x : SwFinalGroupFPosIdx Sel) (i : Fin (m x)) (u' : Euc 2)
      (hi : u' ∈ closedBall (w x i) (r_bad x i)) (v : ClosedD2) :
      (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∈ v6StepDKbB Qv ↔
        ru_of x i u' = 1 ∧ ww_of x i u' ^ 2 + Real.sin (θ_of x i) ^ 2 ≤ 1 := by
    obtain ⟨n, hn⟩ := hPatch_fiberImg x i u' hi v
    rw [hn]
    exact swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw (l_of x i)
      (hθ_of x i) (he_of x i) (hru_pos x i u' hi) (hru_le x i u' hi) (hww_le x i u' hi) n
  refine swFinal98B_v3bBaseWall_of_convexWallPatches hCollar m w r_bad R_bad hr0 hrR hw_in hw_disj
    hw_avoid_col (fun x i u' hi v => (hIff x i u' hi v).trans
      (hIff x i u' hi ⟨0, mem_closedBall_self zero_le_one⟩).symm)
    (fun x i => ?_) hOutside_clear
  have hEq : {u' : Euc 2 | u' ∈ closedBall (w x i) (r_bad x i) ∧
        (C x).disc.extMap (euc2ProdToEuc4 (u', 0)) ∈ v6StepDKbB Qv} =
      {u' : Euc 2 | u' ∈ closedBall (w x i) (r_bad x i) ∧
        ru_of x i u' = 1 ∧ ww_of x i u' ^ 2 + Real.sin (θ_of x i) ^ 2 ≤ 1} := by
    ext u'
    exact and_congr_right fun hi => hIff x i u' hi ⟨0, mem_closedBall_self zero_le_one⟩
  rw [hEq]; exact hBad_conv x i

/-- Backward-compatibility bridge: `hZeroWall → SwFinal98BV3BBaseWall` (`m := 0`). -/
theorem swFinal98B_v3bBaseWall_of_zeroWall
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hCollar : SwFinalGroupA3CollarFields Sel R_src u δ ε_p)
    (hZeroWall : ∀ x (u' : Euc 2), ‖u'‖ < 1 →
      (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u' - u x j‖) →
      ∀ v : ClosedD2, (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) :
    SwFinal98BV3BBaseWall sep Sel C R_src u δ ε_p :=
  swFinal98B_v3bBaseWall_of_convexWallPatches hCollar (fun _ => 0) (fun _ i => Fin.elim0 i)
    (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i)
    (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i)
    (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i)
    (fun x u' hu1 hpunc _ v => hZeroWall x u' hu1 hpunc v)

/-! ## Section 2: `SwFinal98BInstAPack` (Only `#11` Replaced) & Direct `SwRSplice_04` Assembly -/

/-- **`V3B` Group A Concrete Base-Cap Pack (`SwFinal98BInstAPack` — 17 fields)**:
Identical to `SwFinal_98.SwFinalInstAPack` except `#11 hZeroWall` is replaced by
`SwFinal98BV3BBaseWall` (`hCol_wall, hOuter_pre, hFiber_pre, hPath_pre`). -/
structure SwFinal98BInstAPack
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
    (CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (R_src : SwFinalGroupFPosIdx Sel → ℝ)
    (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2)
    (δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ) : Prop where
  hCollar : SwFinalGroupA3CollarFields Sel R_src u δ ε_p
  hC_inj : ∀ x, Set.InjOn (C x).disc.extMap
    (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
  hC_punc_lower : ∀ x, Disjoint
    ((C x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
      ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
    (S1.T x.1.1).stage.toThickened.thickening
  hV3B_baseWall : SwFinal98BV3BBaseWall sep Sel C R_src u δ ε_p
  hBase_pw : Pairwise (Disjoint on swFinalBasePunc C u δ)
  hBase_lf : LocallyFinite (swFinalBasePunc C u δ)
  hBase_P1 : ∀ x, Disjoint (swFinalBasePunc C u δ x) (swBBPush06ParBranchP1Obs sep x.1)
  hBase_zero : ∀ x (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
    Disjoint (Set.range (G.C y.1).disc.core) (swFinalBasePunc C u δ x)
  hBase_N : ∀ x, swFinalBasePunc C u δ x ⊆ swFinalRoom01_N_br Sel R x
  hD_disj_allBase : ∀ (i : Bool × S2BPuncIdx Sel) (x : SwFinalGroupFPosIdx Sel),
    Disjoint (swFinalThinDonor R i) (swFinalBasePunc C u δ x)
  hTop_core_base : ∀ (i : Bool × S2BPuncIdx Sel) (x : SwFinalGroupFPosIdx Sel),
    Disjoint (swFinalTopOpenCore CA_ext CB_ext i) (swFinalBasePunc C u δ x)

/-- 1-line `SwFinal_Room01` → `SwFinal98BInstAPack` builder (`U_base_req` automatically closes
`#13 hBase_lf`, `#14 hBase_P1`, `#15 hBase_zero`, `#16 hBase_N`, `#38 hD_disj_allBase`, `#39 hTop_core_base`). -/
theorem swFinal98B_instAPack_of_U_base_req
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
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hCollar : SwFinalGroupA3CollarFields Sel R_src u δ ε_p)
    (hC_inj : ∀ x, Set.InjOn (C x).disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hC_punc_lower : ∀ x, Disjoint
      ((C x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
        ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
      (S1.T x.1.1).stage.toThickened.thickening)
    (hV3B_baseWall : SwFinal98BV3BBaseWall sep Sel C R_src u δ ε_p)
    (hBase_pw : Pairwise (Disjoint on swFinalBasePunc C u δ))
    (hBase_sub : ∀ x, swFinalBasePunc C u δ x ⊆ swFinalRoom01_U_base_req sep G Sel R CA_ext CB_ext x) :
    SwFinal98BInstAPack sep Sel R CA_ext CB_ext C R_src u δ ε_p :=
  { hCollar := hCollar
    hC_inj := hC_inj
    hC_punc_lower := hC_punc_lower
    hV3B_baseWall := hV3B_baseWall
    hBase_pw := hBase_pw
    hBase_lf := (swFinalRoom01_N_br_lf Sel R).subset fun x =>
      (hBase_sub x).trans (swFinalRoom01_U_base_req_props hFull h04A x).2.1
    hBase_P1 := fun x => (swFinalRoom01_U_base_req_props hFull h04A x).2.2.1.mono_left (hBase_sub x)
    hBase_zero := fun x y =>
      ((swFinalRoom01_U_base_req_props hFull h04A x).2.2.2.1.mono_left (hBase_sub x)).symm.mono_left
        (Set.subset_iUnion (fun z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅} =>
          Set.range (G.C z.1).disc.core) y)
    hBase_N := fun x => (hBase_sub x).trans (swFinalRoom01_U_base_req_props hFull h04A x).2.1
    hD_disj_allBase := fun i x =>
      ((swFinalRoom01_U_base_req_props hFull h04A x).2.2.2.2.2.2 i).mono_right (hBase_sub x)
    hTop_core_base := fun i x =>
      (swFinal_topOpenCore_disj_of_topAll
        (swFinalRoom01_U_base_req_props hFull h04A x).2.2.2.2.1 i).mono_right (hBase_sub x) }

/-- **4-Pack `V3B` Assembly → `SwV3BSub32P1Good`, `SwV3BSub32P2Good` & `CdxAstraV3BControlledInvariant`
(`swFinal98B_controlledInvariant_of_instPacks`)**:
Joins `A_in + A_out` across automatic pairwise-disjoint locally-finite open pole rooms `V_pole i`
and feeds directly into compiled `SwRSplice_04.swRSplice04_allPosBranches_extArrival_to_P1P2_and_controlledInvariant`
with ZERO changes to `SwFinalInstBPack`, `SwFinalInstCPack`, or `SwFinalInstCrossPack`! -/
theorem swFinal98B_controlledInvariant_of_instPacks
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
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    {b_q b_w : Bool × S2BPuncIdx Sel → Bool}
    {A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    (hA : SwFinal98BInstAPack sep Sel R CA_ext CB_ext C R_src u δ ε_p)
    (hB : SwFinalInstBPack sep Sel R CA_ext CB_ext C u δ A_in)
    (hC : SwFinalInstCPack sep Sel R CA_ext CB_ext b_q b_w A_out)
    (hX : SwFinalInstCrossPack sep Sel C u δ A_in A_out) :
    (∃ (st : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        SmoothModelSurfaceStage4D (extra05E_sub25_parBdry x))
      (CA : ∀ x (j₂ : Fin (st x).toThickened.genus), SmoothCap4D ((st x).toThickened.basisA j₂))
      (CB : ∀ x (j₂ : Fin (st x).toThickened.genus), SmoothCap4D ((st x).toThickened.basisB j₂)),
      SwV3BSub32P1Good sep st ∧ SwV3BSub32P2Good sep st CA CB) ∧
    (∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2) := by
  classical
  let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  let Ipos := SwFinalGroupFPosIdx Sel
  let J := Bool × S2BPuncIdx Sel
  let g := swFinalGroupF_g Sel
  let slot := swFinalGroupF_slot Sel
  let N_br := swFinalRoom01_N_br Sel R
  let P_idx := (x : Ipos) × Fin (g x)
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have hN_props := swFinalRoom01_N_br_props Sel R
  have hD_sub_full (i : J) : swFinalThinDonor R i ⊆ ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D :=
    swFinalRoom01_thinDonor_sub_full R i
  -- 1. Automatic pairwise-disjoint locally-finite open pole-junction rooms `V_pole i`:
  let JointCore (i : J) : Set M := (A_in i).F '' cdx25B_annulus ∪ (A_out i).F '' cdx25B_annulus
  have hJoint_cl (i : J) : IsClosed (JointCore i) :=
    (cdx25B_regular_annulus_compact (A_in i)).isClosed.union (cdx25B_regular_annulus_compact (A_out i)).isClosed
  have hJoint_pw : Pairwise (Disjoint on JointCore) := fun i j hij =>
    ((hB.hIn_pw hij).union_right (hX.hIn_otherOut i j hij.symm)).union_left
      ((hX.hIn_otherOut j i hij).symm.union_right (hC.hOut_pw hij))
  have hJoint_lf : LocallyFinite JointCore := fun y => by
    obtain ⟨U1, hU1, hF1⟩ := hB.hIn_lf y; obtain ⟨U2, hU2, hF2⟩ := hC.hOut_lf y
    refine ⟨U1 ∩ U2, Filter.inter_mem hU1 hU2, (hF1.union hF2).subset ?_⟩
    rintro i ⟨z, h1 | h2, hz1, hz2⟩; exacts [Or.inl ⟨z, h1, hz1⟩, Or.inr ⟨z, h2, hz2⟩]
  obtain ⟨U_j, hUj_open, hJoint_sub_U, hUj_pw⟩ :=
    swRSplice_pairwise_disjoint_open_nhds hJoint_cl hJoint_pw hJoint_lf
  let W_lf (i : J) : Set M := ⋃ y ∈ JointCore i, r ⁻¹' Metric.ball (r y) 1
  have hWlf_open (i : J) : IsOpen (W_lf i) :=
    isOpen_biUnion fun _ _ => Metric.isOpen_ball.preimage P.continuous_r
  have hJoint_sub_Wlf (i : J) : JointCore i ⊆ W_lf i := fun y hy =>
    Set.mem_biUnion hy (Metric.mem_ball_self zero_lt_one)
  have hWlf_lf : LocallyFinite W_lf := by
    let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r hJoint_lf fun R_b =>
      ⟨R_b + 1, fun i y hy hR => ?_⟩
    rcases Set.mem_iUnion₂.mp hy with ⟨z, hz, hball⟩
    have hd : |(r y).1 - (r z).1| < 1 := by simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.mp hball
    exact ⟨z, hz, by linarith [(abs_lt.mp hd).1]⟩
  have hBase_cl (x : Ipos) : IsClosed (swFinalBasePunc C u δ x) := by
    have hS : IsClosed {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} := by
      rw [show {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} =
          ⋂ j : Fin (g x), {p : StandardHandle | δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} by ext p; simp]
      exact isClosed_iInter fun j => isClosed_le continuous_const
        (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
    exact (hS.isCompact.image (C x).disc.framing.continuous).isClosed
  let BaseAll : Set M := ⋃ x : Ipos, swFinalBasePunc C u δ x
  let D_all : Set M := ⋃ k : J, swFinalThinDonor R k
  let Z_zero : Set M := ⋃ y : {y : I // Sel.P y = ∅}, Set.range (G.C y.1).disc.core
  let TopCores : Set M := ⋃ k : J, Set.range (CA_ext k).disc.core ∪ Set.range (CB_ext k).disc.core
  let Z_glob : Set M := BaseAll ∪ D_all ∪ Z_zero ∪ TopCores
  have hZglob_cl : IsClosed Z_glob := by
    refine (((hA.hBase_lf.isClosed_iUnion hBase_cl).union ?_).union ?_).union ?_
    · exact (h04A.hR_lf.subset hD_sub_full).isClosed_iUnion fun k =>
        (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          (((R k.1).torus k.2).htor_cd.continuousOn.comp
            ((contDiffOn_torusNormalScale (1 / 2)).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
            fun _ hz => ((R k.1).torus k.2).htor_dom_full
              (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
                (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz)))).isClosed
    · exact ((G.lf.comp_injective Subtype.val_injective).subset fun y => (G.C y.1).disc.range_core_subset).isClosed_iUnion
        fun y => (isCompact_range (G.C y.1).disc.core.continuous).isClosed
    · exact (h04A.hTop_lf.subset fun k => Set.union_subset_union (CA_ext k).disc.range_core_subset
        (CB_ext k).disc.range_core_subset).isClosed_iUnion fun k =>
        (isCompact_range (CA_ext k).disc.core.continuous).isClosed.union
          (isCompact_range (CB_ext k).disc.core.continuous).isClosed
  have hObsx_cl (x : Ipos) : IsClosed (swFinalSlotObs sep x.1) :=
    (((swBBPush06_actualParBranch_P1Obs_isClosed hFull sep x.1).union
      (S1.T x.1.1).stage.toThickened.isCompact_thickening.isClosed).union
      Qv.Q.S.isClosed_obstacleW).union (bdyV2_v6StepDKbB_isClosed Qv)
  let V_pole (i : J) : Set M :=
    if h : ∃ p : P_idx, slot p.1 p.2 = i then
      U_j i ∩ W_lf i ∩ Z_globᶜ ∩ N_br h.choose.1 ∩ (swFinalSlotObs sep h.choose.1.1)ᶜ
    else
      U_j i ∩ W_lf i ∩ Z_globᶜ
  have hVpole_open (i : J) : IsOpen (V_pole i) := by
    dsimp only [V_pole]; split_ifs with h
    · exact ((((hUj_open i).inter (hWlf_open i)).inter hZglob_cl.isOpen_compl).inter
        (hN_props.1 h.choose.1)).inter (hObsx_cl h.choose.1).isOpen_compl
    · exact ((hUj_open i).inter (hWlf_open i)).inter hZglob_cl.isOpen_compl
  have hVpole_sub_UWZ (i : J) : V_pole i ⊆ U_j i ∩ W_lf i ∩ Z_globᶜ := by
    dsimp only [V_pole]; split_ifs
    · exact fun _ h => h.1.1
    · exact Subset.rfl
  have hVpole_slot_eq (x : Ipos) (j : Fin (g x)) :
      V_pole (slot x j) = U_j (slot x j) ∩ W_lf (slot x j) ∩ Z_globᶜ ∩ N_br x ∩ (swFinalSlotObs sep x.1)ᶜ := by
    dsimp only [V_pole]
    have hex : ∃ p : P_idx, slot p.1 p.2 = slot x j := ⟨⟨x, j⟩, rfl⟩
    rw [dite_eq_left hex]
    have hp : hex.choose = ⟨x, j⟩ := swFinalGroupF_hSlot_inj Sel hex.choose_spec
    rw [hp]
  have hRim_in_Vpole (i : J) (q : attachingRegion) : (A_out i).F (handleToEuc4 q.1) ∈ V_pole i := by
    have hq1_mem : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
    have hq32_mem : euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) ∈ cdx25B_annulus :=
      cdx25B2_param_mem (by norm_num) le_rfl q
    have hmem_out : (A_out i).F (handleToEuc4 q.1) ∈ (A_out i).F '' cdx25B_annulus := ⟨_, hq1_mem, rfl⟩
    have hmem_in : (A_out i).F (handleToEuc4 q.1) ∈ (A_in i).F '' cdx25B_annulus :=
      ⟨_, hq32_mem, hX.hSeam i q⟩
    have hnotZ : (A_out i).F (handleToEuc4 q.1) ∉ Z_glob := by
      rintro (((hB | hD) | hZ) | hT)
      · rcases Set.mem_iUnion.mp hB with ⟨x, hx⟩
        exact Set.disjoint_left.mp (hX.hOut_disj_allBase i x) hmem_out hx
      · rcases Set.mem_iUnion.mp hD with ⟨k, hk⟩
        exact Set.disjoint_left.mp (hB.hIn_disj_allD i k) hmem_in hk
      · rcases Set.mem_iUnion.mp hZ with ⟨y, hy⟩
        exact Set.disjoint_left.mp (hC.hOut_zero i y) hmem_out hy
      · rcases Set.mem_iUnion.mp hT with ⟨k, hTA | hTB⟩
        · exact Set.disjoint_left.mp
            (cdxSolUltra_capCore_disj_of_openCore_and_attaching (CA_ext k)
              ((hB.hTop_core_in k i).mono_left Set.subset_union_left)
              ((hB.hIn_disj_allD i k).symm.mono_left (by
                rintro _ ⟨q', rfl⟩; exact ⟨torusBasisAMap q', (torusBasis_mem_and_not_bdry.1 q').1, rfl⟩)))
            hTA hmem_in
        · exact Set.disjoint_left.mp
            (cdxSolUltra_capCore_disj_of_openCore_and_attaching (CB_ext k)
              ((hB.hTop_core_in k i).mono_left Set.subset_union_right)
              ((hB.hIn_disj_allD i k).symm.mono_left (by
                rintro _ ⟨q', rfl⟩; exact ⟨torusBasisBMap q', (torusBasis_mem_and_not_bdry.2 q').1, rfl⟩)))
            hTB hmem_in
    have hBase3 : (A_out i).F (handleToEuc4 q.1) ∈ U_j i ∩ W_lf i ∩ Z_globᶜ :=
      ⟨⟨hJoint_sub_U i (Or.inr hmem_out), hJoint_sub_Wlf i (Or.inr hmem_out)⟩, hnotZ⟩
    dsimp only [V_pole]; split_ifs with h
    · have hs : swFinalGroupF_slot Sel h.choose.1 h.choose.2 = i := h.choose_spec
      have hN := hC.hOut_N h.choose.1 h.choose.2
      have hO := hC.hOut_obs h.choose.1 h.choose.2
      rw [hs] at hN hO
      exact ⟨⟨hBase3, hN hmem_out⟩, Set.disjoint_left.mp hO hmem_out⟩
    · exact hBase3
  -- 2. Join `A_in i + A_out i` inside `V_pole i`:
  choose A_arm hA_in_eq hA_out_eq hA_sub hA_open_sub hA_strict_sub using fun i : J =>
    sub24_08D_join_two_regular_annuli (A_in i) (A_out i) (hVpole_open i) (hX.hSeam i)
      (hX.hIn_open_ownOut i) (hRim_in_Vpole i)
  have hA_sub_U (i : J) : (A_arm i).F '' cdx25B_annulus ⊆ U_j i :=
    (hA_sub i).trans (Set.union_subset
      (Set.union_subset (Set.subset_union_left.trans (hJoint_sub_U i))
        ((hVpole_sub_UWZ i).trans (Set.inter_subset_left.trans Set.inter_subset_left)))
      (Set.subset_union_right.trans (hJoint_sub_U i)))
  have hA_sub_Wlf (i : J) : (A_arm i).F '' cdx25B_annulus ⊆ W_lf i :=
    (hA_sub i).trans (Set.union_subset
      (Set.union_subset (Set.subset_union_left.trans (hJoint_sub_Wlf i))
        ((hVpole_sub_UWZ i).trans (Set.inter_subset_left.trans Set.inter_subset_right)))
      (Set.subset_union_right.trans (hJoint_sub_Wlf i)))
  -- 3. Feed directly into compiled `SwRSplice_04.swRSplice04_allPosBranches_extArrival_to_P1P2_and_controlledInvariant`!
  have hClearAng : V0Stage1ClearV3_ClosedLoc ε
      ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
        cdxUltra25B_angularReserveUnion Qv) S1 :=
    v0Stage1ClearV3_closedLoc_mono_Z (Set.union_subset_union_right _ h04A.hZsub) h04A.hClear
  refine swRSplice04_allPosBranches_extArrival_to_P1P2_and_controlledInvariant hFull probe hClearAng Sel
    R h04A.hR_pw h04A.hR_lf CA_ext CB_ext h04A.hTop_lf
    (fun i => (h04A.hDon i).2.2.1) (fun i => (h04A.hDon i).2.2.2.1)
    (fun i => (h04A.hDon i).1) (fun i => (h04A.hDon i).2.1)
    (fun i => ((h04A.hDon i).2.2.2.2.2.2.2.2.2.1.mono_right Set.subset_union_left).mono_left
      (Set.union_subset_union (Set.image_subset_range _ _) (Set.image_subset_range _ _)))
    (fun i j => by
      rcases eq_or_ne j i with rfl | hji
      · exact Disjoint.union_left (h04A.hDon j).2.2.2.2.2.2.2.1 (h04A.hDon j).2.2.2.2.2.2.2.2.1
      · exact (((h04A.hDon i).2.2.2.2.2.2.2.2.2.2 j hji).mono_right (hD_sub_full j)).mono_left
          (Set.union_subset_union (Set.image_subset_range _ _) (Set.image_subset_range _ _)))
    (fun i y => ((h04A.hDon i).2.2.2.2.2.2.2.2.2.1.mono_right
      ((Set.subset_iUnion (fun x => Set.range (G.C x).disc.core) y.1).trans Set.subset_union_right)).mono_left
      (Set.union_subset_union
        ((Set.image_subset_range _ _).trans (CA_ext i).disc.range_core_subset)
        ((Set.image_subset_range _ _).trans (CB_ext i).disc.range_core_subset)))
    (fun i => (h04A.hDon i).2.2.2.2.1)
    (fun i => ((R i.1).torus i.2).disjoint_obstacle.mono_left (hD_sub_full i))
    (fun i => (h04A.hDon i).2.2.2.2.2.1)
    (fun i y => ((h04A.hDon i).2.2.2.2.2.2.1.mono_right
      (Set.subset_iUnion (fun x => Set.range (G.C x).disc.core) y.1)).mono_left (hD_sub_full i))
    C g (swFinalGroupF_hg Sel) R_src hA.hCollar.hRsrc0 hA.hCollar.hRsrc1 u δ ε_p
    hA.hCollar.hδ0 hA.hCollar.hε0 hA.hCollar.hε_le hA.hCollar.hu_col_in hA.hCollar.hu_col_disj
    hA.hC_inj hA.hC_punc_lower
    hA.hV3B_baseWall.hCol_wall hA.hV3B_baseWall.hOuter_pre
    hA.hV3B_baseWall.hFiber_pre hA.hV3B_baseWall.hPath_pre
    slot (swFinalGroupF_hSlot_inj Sel) b_q b_w A_arm
    (fun x j q => (hA_in_eq (slot x j) q).trans (hB.hRim_in x j q))
    (fun x j q => (hA_out_eq (slot x j) q).trans (hC.hRim_out x j q))
    hA.hBase_pw hA.hBase_lf
    (fun i j hij => (hUj_pw hij).mono (hA_sub_U i) (hA_sub_U j))
    (hWlf_lf.subset hA_sub_Wlf)
    (fun i => Disjoint.mono_left (hA_open_sub i) (Disjoint.union_left (Disjoint.union_left (hB.hIn_disj_allD i i)
      (Set.disjoint_left.mpr fun _ hV hD => (hVpole_sub_UWZ i hV).2 (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, hD⟩))))))
      (hC.hOut_disj_ownD i)))
    (fun i j hji => Disjoint.mono_left (hA_sub i) (Disjoint.union_left (Disjoint.union_left (hB.hIn_disj_allD i j)
      (Set.disjoint_left.mpr fun _ hV hD => (hVpole_sub_UWZ i hV).2 (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, hD⟩))))))
      (hC.hOut_disj_otherD i j hji)))
    (fun x j => Disjoint.mono_left (hA_strict_sub (slot x j)) (Disjoint.union_left (Disjoint.union_left (hB.hIn_disj_ownBase x j)
      (Set.disjoint_left.mpr fun _ hV hB' => (hVpole_sub_UWZ (slot x j) hV).2 (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨x, hB'⟩))))))
      (hX.hOut_disj_allBase (slot x j) x)))
    (fun x y j hxy => Disjoint.mono_left (hA_sub (slot x j)) (Disjoint.union_left (Disjoint.union_left (hB.hIn_disj_otherBase x y j hxy)
      (Set.disjoint_left.mpr fun _ hV hB' => (hVpole_sub_UWZ (slot x j) hV).2 (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨y, hB'⟩))))))
      (hX.hOut_disj_allBase (slot x j) y)))
    hA.hD_disj_allBase hA.hBase_P1 hA.hBase_zero
    (fun x j => Disjoint.mono_left (hA_sub (slot x j)) (Disjoint.union_left (Disjoint.union_left (hB.hIn_obs x j)
      (Set.disjoint_left.mpr fun _ hV hO => by rw [hVpole_slot_eq x j] at hV; exact hV.2 hO))
      (hC.hOut_obs x j)))
    (fun i y => Disjoint.mono_left (hA_sub i) (Disjoint.union_left (Disjoint.union_left (hB.hIn_zero i y)
      (Set.disjoint_left.mpr fun _ hV hZ => (hVpole_sub_UWZ i hV).2 (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨y, hZ⟩)))))
      (hC.hOut_zero i y)))
    (fun x j => sub24_08F3_thinDonor_clear_P1Obs hFull h04A (slot x j) x.1)
    (fun i => Disjoint.union_right (Set.disjoint_iUnion_right.mpr fun x => hA.hTop_core_base i x)
      (Set.disjoint_iUnion_right.mpr fun j => Disjoint.mono_right (hA_sub j)
        (Disjoint.union_right (Disjoint.union_right (hB.hTop_core_in i j)
          (Set.disjoint_right.mpr fun _ hV hT => (hVpole_sub_UWZ j hV).2 (Or.inr (Set.mem_iUnion.mpr ⟨i,
            hT.imp (fun h => Set.image_subset_range _ _ h) (fun h => Set.image_subset_range _ _ h)⟩))))
          (hC.hTop_core_out i j))))
    N_br hN_props.1 hN_props.2.1 hA.hBase_N
    (fun x j => Set.union_subset ((hA_sub (slot x j)).trans (Set.union_subset
      (Set.union_subset (hB.hIn_N x j) fun _ hV => by rw [hVpole_slot_eq x j] at hV; exact hV.1.2)
      (hC.hOut_N x j))) (hN_props.2.2.1 x j))

/-- **Direct `k = 21` `SwFinal_Room01` Pieces → `CdxAstraV3BControlledInvariant`
(`swFinal98B_controlledInvariant_of_room01_pieces`)**:
Identical to `SwFinal_98.swFinal98_ledger_of_room01_pieces` (`k = 21`) with ONLY assumption #4
(`hZeroWall → hV3B_baseWall`) replaced! -/
theorem swFinal98B_controlledInvariant_of_room01_pieces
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
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hCollar : SwFinalGroupA3CollarFields Sel R_src u δ ε_p)
    (hC_inj : ∀ x, Set.InjOn (C x).disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hC_punc_lower : ∀ x, Disjoint
      ((C x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
        ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
      (S1.T x.1.1).stage.toThickened.thickening)
    (hV3B_baseWall : SwFinal98BV3BBaseWall sep Sel C R_src u δ ε_p)
    {b_q b_w : Bool × S2BPuncIdx Sel → Bool}
    {A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    (hSeam : ∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
      (A_in i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (A_out i).F (handleToEuc4 q.1))
    (hRim_in : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
      (A_in (swFinalGroupF_slot Sel x j)).F (handleToEuc4 q.1) =
        (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)))
    (hRim_out : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
      (A_out (swFinalGroupF_slot Sel x j)).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((((R (swFinalGroupF_slot Sel x j).1).torus (swFinalGroupF_slot Sel x j).2).torusMap ∘
          torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q (swFinalGroupF_slot Sel x j)) q.1.1.1,
            tgReflX2D (b_w (swFinalGroupF_slot Sel x j)) q.1.2.1)))
    (hBase_sub : ∀ x, swFinalBasePunc C u δ x ⊆ swFinalRoom01_U_base_req sep G Sel R CA_ext CB_ext x)
    (hIn_sub : ∀ i, (A_in i).F '' cdx25B_annulus ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i)
    (hOut_sub : ∀ i, (A_out i).F '' cdx25B_annulus ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i)
    (hBase_pw : Pairwise (Disjoint on swFinalBasePunc C u δ))
    (hIn_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel => (A_in i).F '' cdx25B_annulus))
    (hOut_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel => (A_out i).F '' cdx25B_annulus))
    (hIn_otherOut : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      Disjoint ((A_in i).F '' cdx25B_annulus) ((A_out j).F '' cdx25B_annulus))
    (hIn_allD : ∀ i j : Bool × S2BPuncIdx Sel,
      Disjoint ((A_in i).F '' cdx25B_annulus) (swFinalThinDonor R j))
    (hOut_otherD : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      Disjoint ((A_out i).F '' cdx25B_annulus) (swFinalThinDonor R j))
    (hIn_otherBase : ∀ x y (j : Fin (swFinalGroupF_g Sel x)), x ≠ y →
      Disjoint ((A_in (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus) (swFinalBasePunc C u δ y))
    (hOut_allBase : ∀ (i : Bool × S2BPuncIdx Sel) (x : SwFinalGroupFPosIdx Sel),
      Disjoint ((A_out i).F '' cdx25B_annulus) (swFinalBasePunc C u δ x))
    (hIn_open_ownOut : ∀ i, Disjoint ((A_in i).F '' cdx25B_openAnnulus) ((A_out i).F '' cdx25B_annulus))
    (hOut_disj_ownD : ∀ i, Disjoint ((A_out i).F '' cdx25B_openAnnulus) (swFinalThinDonor R i))
    (hIn_disj_ownBase : ∀ x (j : Fin (swFinalGroupF_g Sel x)),
      Disjoint ((A_in (swFinalGroupF_slot Sel x j)).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
        (swFinalBasePunc C u δ x)) :
    ∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2 :=
  (swFinal98B_controlledInvariant_of_instPacks hFull h04A
    (swFinal98B_instAPack_of_U_base_req hFull h04A hCollar hC_inj hC_punc_lower hV3B_baseWall hBase_pw hBase_sub)
    (swFinal98_instBPack_of_U_slot_req hFull h04A hRim_in hIn_pw hIn_allD hIn_disj_ownBase hIn_otherBase hIn_sub)
    (swFinal98_instCPack_of_U_slot_req hFull h04A hRim_out hOut_pw hOut_disj_ownD hOut_otherD hOut_sub)
    ⟨hSeam, hOut_allBase, hIn_open_ownOut, hIn_otherOut⟩).2

end V3BBaseWallContract

/-! ## Section 3: 1-Shot `k = 21` Root Closers → Untouched Frozen `Poincare4DModern.Core.hP1A_v3` -/

section FinalClosers98B

/-- **1-Shot `SwFinal_98B` 4-Pack Root Closer (`swFinal98B_hP1A_v3_of_instPacks`)**:
Direct drop-in replacement of `swFinal98_hP1A_v3_of_instPacks` with `SwFinal98BInstAPack` (replacing
only `#11 hZeroWall` by `SwFinal98BV3BBaseWall`) directly into untouched frozen
**`Poincare4DModern.Core.hP1A_v3`**! -/
theorem swFinal98B_hP1A_v3_of_instPacks
    (hInst :
      ∀ (η_fill : ControlRadius)
        {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type}
        {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
        (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
        (hLift : SwarmCliffordModelLiftEq_v5 Qv)
        (_hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift),
        ∃ (r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ),
          (∀ l, 0 < r_res l) ∧ (∀ l, r_res l ≤ 1 / 4) ∧
          (∀ k, 0 < ρ_user k) ∧ (∀ l, 0 < cut_extra l) ∧
          ∀ (oc : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
            (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
            (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
            (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
            (Z_res : Set M)
            (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
              (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
            (Sel : Extra05EPunctureSelection G)
            (R : Bool → CdxAstraV3BDonorFamily Sel)
            (CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
              SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
                (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
            (CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
              SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
                (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
            (b_clif : Qv.Q.S.κ → ℝ),
            SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif →
            ∃ (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
              (R_src : SwFinalGroupFPosIdx Sel → ℝ)
              (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2)
              (δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ)
              (b_q b_w : Bool × S2BPuncIdx Sel → Bool)
              (A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M),
              SwFinal98BInstAPack sep Sel R CA_ext CB_ext C R_src u δ ε_p ∧
              SwFinalInstBPack sep Sel R CA_ext CB_ext C u δ A_in ∧
              SwFinalInstCPack sep Sel R CA_ext CB_ext b_q b_w A_out ∧
              SwFinalInstCrossPack sep Sel C u δ A_in A_out) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine sub24_08F3_hP1A_v3_of_canonical04A_splitPole_supply ?_
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨r_res, ρ_user, cut_extra, hr0, hrle, hρ0, hcut0, hMk⟩ := hInst η_fill Qv hLift hEx
  refine ⟨r_res, ρ_user, cut_extra, hr0, hrle, hρ0, hcut0,
    fun oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif h04A hb0 hoff hthin hfor hpunc => ?_⟩
  obtain ⟨C, R_src, u, δ, ε_p, b_q, b_w, A_in, A_out, hA, hB, hC, hX⟩ :=
    hMk oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif ⟨h04A, hb0, hoff, hthin, hfor, hpunc⟩
  exact (swFinal98B_controlledInvariant_of_instPacks hEx.toFull h04A hA hB hC hX).2

/-- **Direct `k = 21` `SwFinal_Room01` Pieces → Untouched Frozen `Poincare4DModern.Core.hP1A_v3`
(`swFinal98B_hP1A_v3_of_room01_pieces`)**:
Exact `k = 21` room-pieces closer replacing ONLY assumption #4 (`hZeroWall → hV3B_baseWall`)! -/
theorem swFinal98B_hP1A_v3_of_room01_pieces
    (hPieces :
      ∀ (η_fill : ControlRadius)
        {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type}
        {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
        (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
        (hLift : SwarmCliffordModelLiftEq_v5 Qv)
        (_hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift),
        ∃ (r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ),
          (∀ l, 0 < r_res l) ∧ (∀ l, r_res l ≤ 1 / 4) ∧
          (∀ k, 0 < ρ_user k) ∧ (∀ l, 0 < cut_extra l) ∧
          ∀ (oc : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
            (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
            (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
            (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
            (Z_res : Set M)
            (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
              (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
            (Sel : Extra05EPunctureSelection G)
            (R : Bool → CdxAstraV3BDonorFamily Sel)
            (CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
              SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
                (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
            (CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
              SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
                (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
            (b_clif : Qv.Q.S.κ → ℝ),
            SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif →
            ∃ (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
              (R_src : SwFinalGroupFPosIdx Sel → ℝ)
              (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2)
              (δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ)
              (b_q b_w : Bool × S2BPuncIdx Sel → Bool)
              (A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M),
              SwFinalGroupA3CollarFields Sel R_src u δ ε_p ∧
              (∀ x, Set.InjOn (C x).disc.extMap
                (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})) ∧
              (∀ x, Disjoint
                ((C x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
                  ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
                (S1.T x.1.1).stage.toThickened.thickening) ∧
              SwFinal98BV3BBaseWall sep Sel C R_src u δ ε_p ∧
              (∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
                (A_in i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (A_out i).F (handleToEuc4 q.1)) ∧
              (∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
                (A_in (swFinalGroupF_slot Sel x j)).F (handleToEuc4 q.1) =
                  (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
              (∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
                (A_out (swFinalGroupF_slot Sel x j)).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                  ((((R (swFinalGroupF_slot Sel x j).1).torus (swFinalGroupF_slot Sel x j).2).torusMap ∘
                    torusNormalScale (1 / 2)) ∘ torusChordMap)
                    (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q (swFinalGroupF_slot Sel x j)) q.1.1.1,
                      tgReflX2D (b_w (swFinalGroupF_slot Sel x j)) q.1.2.1))) ∧
              (∀ x, swFinalBasePunc C u δ x ⊆ swFinalRoom01_U_base_req sep G Sel R CA_ext CB_ext x) ∧
              (∀ i, (A_in i).F '' cdx25B_annulus ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i) ∧
              (∀ i, (A_out i).F '' cdx25B_annulus ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i) ∧
              Pairwise (Disjoint on swFinalBasePunc C u δ) ∧
              Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel => (A_in i).F '' cdx25B_annulus) ∧
              Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel => (A_out i).F '' cdx25B_annulus) ∧
              (∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
                Disjoint ((A_in i).F '' cdx25B_annulus) ((A_out j).F '' cdx25B_annulus)) ∧
              (∀ i j : Bool × S2BPuncIdx Sel,
                Disjoint ((A_in i).F '' cdx25B_annulus) (swFinalThinDonor R j)) ∧
              (∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
                Disjoint ((A_out i).F '' cdx25B_annulus) (swFinalThinDonor R j)) ∧
              (∀ x y (j : Fin (swFinalGroupF_g Sel x)), x ≠ y →
                Disjoint ((A_in (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus) (swFinalBasePunc C u δ y)) ∧
              (∀ (i : Bool × S2BPuncIdx Sel) (x : SwFinalGroupFPosIdx Sel),
                Disjoint ((A_out i).F '' cdx25B_annulus) (swFinalBasePunc C u δ x)) ∧
              (∀ i, Disjoint ((A_in i).F '' cdx25B_openAnnulus) ((A_out i).F '' cdx25B_annulus)) ∧
              (∀ i, Disjoint ((A_out i).F '' cdx25B_openAnnulus) (swFinalThinDonor R i)) ∧
              (∀ x (j : Fin (swFinalGroupF_g Sel x)),
                Disjoint ((A_in (swFinalGroupF_slot Sel x j)).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
                  (swFinalBasePunc C u δ x))) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine swFinal98B_hP1A_v3_of_instPacks ?_
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨r_res, ρ_user, cut_extra, hr0, hrle, hρ0, hcut0, hMk⟩ := hPieces η_fill Qv hLift hEx
  refine ⟨r_res, ρ_user, cut_extra, hr0, hrle, hρ0, hcut0,
    fun oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif hGood => ?_⟩
  obtain ⟨C, R_src, u, δ, ε_p, b_q, b_w, A_in, A_out,
      hCollar, hC_inj, hC_punc_lower, hV3B_baseWall, hSeam, hRim_in, hRim_out,
      hBase_sub, hIn_sub, hOut_sub, hBase_pw, hIn_pw, hOut_pw, hIn_otherOut,
      hIn_allD, hOut_otherD, hIn_otherBase, hOut_allBase, hIn_open_ownOut,
      hOut_disj_ownD, hIn_disj_ownBase⟩ :=
    hMk oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif hGood
  exact ⟨C, R_src, u, δ, ε_p, b_q, b_w, A_in, A_out,
    swFinal98B_instAPack_of_U_base_req hEx.toFull hGood.h04A hCollar hC_inj hC_punc_lower
      hV3B_baseWall hBase_pw hBase_sub,
    swFinal98_instBPack_of_U_slot_req hEx.toFull hGood.h04A hRim_in hIn_pw hIn_allD
      hIn_disj_ownBase hIn_otherBase hIn_sub,
    swFinal98_instCPack_of_U_slot_req hEx.toFull hGood.h04A hRim_out hOut_pw
      hOut_disj_ownD hOut_otherD hOut_sub,
    ⟨hSeam, hOut_allBase, hIn_open_ownOut, hIn_otherOut⟩⟩

end FinalClosers98B

#print axioms Poincare4DModern.Core.swFinal98B_v3bBaseWall_of_convexWallPatches
#print axioms Poincare4DModern.Core.swFinal98B_v3bBaseWall_of_realWallChartPatches
#print axioms Poincare4DModern.Core.swFinal98B_v3bBaseWall_of_zeroWall
#print axioms Poincare4DModern.Core.swFinal98B_instAPack_of_U_base_req
#print axioms Poincare4DModern.Core.swFinal98B_controlledInvariant_of_instPacks
#print axioms Poincare4DModern.Core.swFinal98B_controlledInvariant_of_room01_pieces
#print axioms Poincare4DModern.Core.swFinal98B_hP1A_v3_of_instPacks
#print axioms Poincare4DModern.Core.swFinal98B_hP1A_v3_of_room01_pieces

end Poincare4DModern.Core
