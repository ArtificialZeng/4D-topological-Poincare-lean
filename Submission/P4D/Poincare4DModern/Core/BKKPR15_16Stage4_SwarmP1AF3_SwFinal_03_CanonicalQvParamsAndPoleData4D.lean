/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_98_MasterAssemblyContract4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupC1_PoleToDonorMultiSlotRooms4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02D_SafeSplitRampAndPoleToDonor4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Canonical `Qv`-Only Parameters & Shared Per-Slot Pole Data (`SwFinal_03`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_03_CanonicalQvParamsAndPoleData4D`)

Compact (`≤ 26 KB`), strictly compiled-`.olean`-only instantiation module locking ONE concrete
`Qv`-only triple `(r_res, ρ_user, cut_extra)` directly from compiled `SwP1MidJ_02D`, ONE unique
shared `SwFinalCanonical08F2Good` instance (`Sub24_08F2` + `SwFinal_00`), and ONE zero-circularity
shared per-slot pole-data package across `InstA`, `InstB`, `InstC`, `SeamBC`, `InstCross`, and
`SwFinal_98/99`:

1. **`SwFinal03MidJ02DQvParams`** & **`swFinal03_tighten_midJ02D_qvParams`**:
   Tightens `SwP1MidJ_02D`'s pure-`Qv` triple to `r_res l = r_unell l / 2`, `ρ_user l ≤ 1 / 4`
   (guaranteeing `R_mid l = (3/2)*(S1.ρ l).1 ≤ 3/8 ≤ 1` for `SwFinal_GroupC` unconditionally),
   and **`cut_extra l = α_cut l / 2 < α_cut l`** (strict, fixing `h04A.hCut`'s `≤` vs `02D`'s `<`!).
2. **`swFinal03_z_p`**, **`swFinal03_z_p_props`**, **`swFinal03_sameBase_offset_and_pole_ne`**:
   Deterministic shared donor poles `z_p : Bool × S2BPuncIdx Sel → ClosedD2` (aligned verbatim
   with BOTH `cdxAstra25_partnerBase` and `SwP1Wire_03B`'s `torOf`), proving **strict same-base
   donor-offset injectivity** (`α i ≠ α j` for `i ≠ j` on the same base `l`).
3. **`swFinal03_exists_sameBase_gaps_and_poleRooms`**:
   Unconditionally extracts positive per-slot `(gap_α, gap_z, ρ_band, ρ_ret, d_thin)` plus
   `SwFinal_GroupC1`'s canonical `(U_box, W_out, r_zone1)` over `SwFinal_Room01.swFinalRoom01_N_br`.
4. **`swFinal03_shared_poleData_for_wire03B_midJ02D_and_seamBC`**:
   Zero-circularity 2-stage shared pole data:
   - **Stage A (pre-`SwP1Wire_03B`)**: `(R_sync, R_mid, d_thin, r_room, ρ_cap, R_hi_cap)` with
     `ball (z_p i, 0) (r_room i) ⊆ ball (x_l l, 0) (δ_far l)` and `ρ_cap` clearing `ρ_band`,
     `ρ_ret`, `δ_far / 8`, `gap_z / 4`, and `(c_z / 16) * gap_α`;
   - **Stage B (post-`SwP1Wire_03B/03C` + `SwP1MidJ_02D` via `SwFinal_SeamBC`)**: turns ANY
     `(R_0, ρ_0, δ_ceil, ρ_max, ρ_extra)` into `(R_hi, R_in, ρ_w)` satisfying ALL `SwP1MidJ_02D`,
     `SwFinal_SeamBC`, and `SwFinal_GroupC` inequalities simultaneously!
5. **`swFinal03_exists_canonical_midJ02D_qvParams_and_08F2Good`** &
   **`swFinal03_hP1A_v3_of_midJ02D_and_instPacks`**:
   Unconditionally instantiates concrete `SwP1MidJ_02D` `(r_res, ρ_user, cut_extra)` → ONE unique
   shared `SwFinalCanonical08F2Good` (with automatic `z_p`-nearness & `c_z` pole separation!) and
   wires tightened `SwFinal03MidJ02DQvParams` + the 4 `SwFinal_98` packs directly into untouched
   frozen **`Poincare4DModern.Core.hP1A_v3`**.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private partnerBase_finite from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D

section QvParams

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-! ## Section 1: Pure `Qv`-Only Parameter Contract & Exact Tightener -/

/-- Exact pure `Qv`-only parameter contract simultaneously satisfying `Sub24_08F2`, `SwFinal_00`,
`SwP1MidJ_02D`, `SwFinal_GroupC`, and `SwFinal_SeamBC`. -/
structure SwFinal03MidJ02DQvParams
    (r_res ρ_user cut_extra α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ) :
    Prop where
  hr_pos : ∀ l, 0 < r_res l
  hr_le : ∀ l, r_res l ≤ 1 / 4
  hr_eq : ∀ l, r_res l = r_unell l / 2
  hρ_pos : ∀ l, 0 < ρ_user l
  hρ_le_quarter : ∀ l, ρ_user l ≤ 1 / 4
  hRcol_bd : ∀ l, (3 / 2 : ℝ) * ρ_user l < R_col l
  hcz_bd : ∀ l, (3 / 2 : ℝ) * ρ_user l * L_αv l < c_z l / 4
  hδfar_bd : ∀ l, (1 + L_φ l) * ((3 / 2 : ℝ) * ρ_user l) < δ_far l / 4
  hcut_pos : ∀ l, 0 < cut_extra l
  hcut_lt_αcut : ∀ l, cut_extra l < α_cut l
  hαcut_le : ∀ l, α_cut l ≤ 1 / 200
  hrpole_pos : ∀ l, 0 < r_pole l
  hRcol_eq : ∀ l, R_col l = (59 / 64 : ℝ) * r_pole l
  hrunell_pos : ∀ l, 0 < r_unell l
  hrunell_lt : ∀ l, r_unell l < 1 / 8
  hδfar_pos : ∀ l, 0 < δ_far l
  hδfar_le : ∀ l, δ_far l ≤ δ_W l
  hcz_pos : ∀ l, 0 < c_z l
  hLφ_pos : ∀ l, 0 < L_φ l
  hLαv_pos : ∀ l, 0 < L_αv l

/-- Converts any raw `SwP1MidJ_02D` pure-`Qv` tuple into concrete tightened `(r_res, ρ_user, cut_extra)`
satisfying `SwFinal03MidJ02DQvParams` (`r_res = r_unell / 2`, `ρ_user ≤ 1 / 4`, `cut_extra = α_cut / 2`). -/
theorem swFinal03_tighten_midJ02D_qvParams
    {α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ}
    (hα0 : ∀ l, 0 < α_cut l) (hα200 : ∀ l, α_cut l ≤ 1 / 200)
    (hrp0 : ∀ l, 0 < r_pole l) (hRc_eq : ∀ l, R_col l = (59 / 64 : ℝ) * r_pole l)
    (hru0 : ∀ l, 0 < r_unell l) (hru8 : ∀ l, r_unell l < 1 / 8)
    (hδf0 : ∀ l, 0 < δ_far l) (hδf_le : ∀ l, δ_far l ≤ δ_W l)
    (hcz0 : ∀ l, 0 < c_z l) (hLφ0 : ∀ l, 0 < L_φ l) (hLαv0 : ∀ l, 0 < L_αv l) :
    let r_res : Qv.Q.S.κ → ℝ := fun l => r_unell l / 2
    let ρ_user : Qv.Q.S.κ → ℝ := fun l =>
      min (1 / 4 : ℝ)
        ((1 / 2 : ℝ) * min (min (R_col l) (c_z l / (4 * L_αv l))) (δ_far l / (8 * (1 + L_φ l))))
    let cut_extra : Qv.Q.S.κ → ℝ := fun l => α_cut l / 2
    SwFinal03MidJ02DQvParams (Qv := Qv) r_res ρ_user cut_extra α_cut r_pole R_col r_unell
      δ_W δ_far c_z L_φ L_αv := by
  intro r_res ρ_user cut_extra
  have hRc0 (l : Qv.Q.S.κ) : 0 < R_col l := by have := hrp0 l; rw [hRc_eq l]; positivity
  have hρ_le_raw (l : Qv.Q.S.κ) :
      ρ_user l ≤ (1 / 2 : ℝ) *
        min (min (R_col l) (c_z l / (4 * L_αv l))) (δ_far l / (8 * (1 + L_φ l))) :=
    min_le_right _ _
  refine {
    hr_pos := fun l => half_pos (hru0 l)
    hr_le := fun l => by dsimp only [r_res]; linarith [hru8 l]
    hr_eq := fun _ => rfl
    hρ_pos := fun l => by
      dsimp only [ρ_user]
      exact lt_min (by norm_num) (mul_pos (by norm_num) (lt_min
        (lt_min (hRc0 l) (div_pos (hcz0 l) (by linarith [hLαv0 l])))
        (div_pos (hδf0 l) (by linarith [hLφ0 l]))))
    hρ_le_quarter := fun _ => min_le_left _ _
    hRcol_bd := fun l => by
      have h1 : ρ_user l ≤ (1 / 2 : ℝ) * R_col l :=
        (hρ_le_raw l).trans (mul_le_mul_of_nonneg_left
          ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num))
      linarith [hRc0 l]
    hcz_bd := fun l => by
      have h2 : ρ_user l ≤ (1 / 2 : ℝ) * (c_z l / (4 * L_αv l)) :=
        (hρ_le_raw l).trans (mul_le_mul_of_nonneg_left
          ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num))
      have hmul := mul_le_mul_of_nonneg_right h2 (hLαv0 l).le
      have hsimp : (1 / 2 : ℝ) * (c_z l / (4 * L_αv l)) * L_αv l = c_z l / 8 := by
        field_simp [(hLαv0 l).ne']; ring
      rw [hsimp] at hmul; linarith [hcz0 l]
    hδfar_bd := fun l => by
      have h3 : ρ_user l ≤ (1 / 2 : ℝ) * (δ_far l / (8 * (1 + L_φ l))) :=
        (hρ_le_raw l).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
      have hL1 : (0 : ℝ) < 1 + L_φ l := by linarith [hLφ0 l]
      have hmul := mul_le_mul_of_nonneg_left h3 hL1.le
      have hsimp : (1 + L_φ l) * ((1 / 2 : ℝ) * (δ_far l / (8 * (1 + L_φ l)))) = δ_far l / 16 := by
        field_simp [hL1.ne']; ring
      rw [hsimp] at hmul; linarith [hδf0 l]
    hcut_pos := fun l => half_pos (hα0 l)
    hcut_lt_αcut := fun l => half_lt_self (hα0 l)
    hαcut_le := hα200, hrpole_pos := hrp0, hRcol_eq := hRc_eq, hrunell_pos := hru0,
    hrunell_lt := hru8, hδfar_pos := hδf0, hδfar_le := hδf_le, hcz_pos := hcz0,
    hLφ_pos := hLφ0, hLαv_pos := hLαv0 }

end QvParams

/-! ## Section 2: Shared Per-Slot Donor Poles, Strict Offset Injectivity & Multi-Slot Rooms -/

section CanonicalPoleData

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
  {Sel : Extra05EPunctureSelection G}
  {R : Bool → CdxAstraV3BDonorFamily Sel}
  {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
    SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
  {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
    SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
  {b_clif : Qv.Q.S.κ → ℝ}

local notation "J_don" => Bool × S2BPuncIdx Sel

private lemma swFinal03_torusChordMap_zero :
    torusChordMap (0 : Euc4) = torusThickMap torusBaseE0 torusBaseE0 0 := by
  unfold torusChordMap
  have h0 : euc4ToEuc2Prod (0 : Euc4) = (0, 0) :=
    Prod.ext (by ext i; fin_cases i <;> simp [euc4ToEuc2Prod])
      (by ext i; fin_cases i <;> simp [euc4ToEuc2Prod])
  rw [h0]; simp [chordS1, torusBaseE0]

private lemma swFinal03_torusChordMap_zero_mem_full :
    torusChordMap (0 : Euc4) ∈ swarmFullThickTorus4D := by
  rw [swFinal03_torusChordMap_zero]
  exact ⟨torusBaseE0, torusBaseE0, 0, norm_torusBaseE0, norm_torusBaseE0, by simp, rfl⟩

/-- Aligns `cdxAstra25_partnerBase` with `SwP1Wire_03B`'s `s2bParBranchTorusIdx`. -/
lemma swFinal03_partnerBase_eq_torusIdx (i : J_don) :
    cdxAstra25_partnerBase Sel i.2 = (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1 := by
  dsimp only [cdxAstra25_partnerBase]
  rcases (Sel.partner i.2.1 i.2.2).1 with ⟨k, ⟨j | j, h⟩⟩ <;> rfl

/-- Deterministic shared per-slot assigned donor pole `z_p : Bool × S2BPuncIdx Sel → ClosedD2`. -/
def swFinal03_z_p (R : Bool → CdxAstraV3BDonorFamily Sel) (i : J_don) : ClosedD2 :=
  Classical.choose ((R i.1).properties.2.2.2.2.2 i.2)

/-- Canonical properties of `swFinal03_z_p R i` (band/inner-disk, donor-pole hit, strict puncture clearance). -/
theorem swFinal03_z_p_props (R : Bool → CdxAstraV3BDonorFamily Sel) (i : J_don) :
    let l := cdxAstra25_partnerBase Sel i.2
    let z_p := swFinal03_z_p R i
    ‖z_p.1‖ < Qv.Q.bandStart l ∧ ‖z_p.1‖ < 1 / 2 ∧ ‖z_p.1‖ < S1.B.a l ∧
    (Qv.Q.S.whitney l).core z_p = ((R i.1).torus i.2).torusMap (torusChordMap 0) ∧
    (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖z_p.1 - (S1.C l).u m‖) := by
  intro l z_p
  obtain ⟨hband, hhit, hstrict, _⟩ := Classical.choose_spec ((R i.1).properties.2.2.2.2.2 i.2)
  exact ⟨hband, hband.trans (Qv.Q.bandStart_lt_half l), hband.trans (S1.B.a_room l).1, hhit, hstrict⟩

private lemma swFinal03_parTorus_chordZero_eq
    {l : Qv.Q.S.κ} {α w : ℝ} (hα : |α| ≤ 1 / 16) (hw0 : 0 < w) (hw : w ≤ 1 / 32)
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l false α w hα hw0 hw) :
    T.torusMap (torusChordMap 0) =
      (Qv.Q.cornerChart l).chart.scaledEmbed
        (WithLp.toLp 2 ![1 + Real.sin α / 64, 0, 1 - Real.sin α / 64, 0]) := by
  calc T.torusMap (torusChordMap 0)
      = (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap false α w (torusChordMap 0)) :=
        T.torusMap_eq (torusChordMap 0)
    _ = (Qv.Q.cornerChart l).chart.scaledEmbed
          (WithLp.toLp 2 ![1 + Real.sin α / 64, 0, 1 - Real.sin α / 64, 0]) := by
        rw [swFinal03_torusChordMap_zero, swarmParTorusMap_puncture_center false hα hw0 hw]

/-- **Strict Same-Base Offset & Pole Injectivity (`swFinal03_sameBase_offset_and_pole_ne`)**:
For any `i ≠ j` on the same base `l`, proves `W.core (z_p i) ≠ W.core (z_p j)`, `(z_p i).1 ≠ (z_p j).1`,
AND **`(R i.1).num.offset i.2 ≠ (R j.1).num.offset j.2`** (discharging `SwFinal_GroupC`'s `hα_inj`!). -/
theorem swFinal03_sameBase_offset_and_pole_ne
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif)
    {i j : J_don} (hij : i ≠ j)
    (hl : cdxAstra25_partnerBase Sel i.2 = cdxAstra25_partnerBase Sel j.2) :
    let l := cdxAstra25_partnerBase Sel i.2
    (Qv.Q.S.whitney l).core (swFinal03_z_p R i) ≠ (Qv.Q.S.whitney l).core (swFinal03_z_p R j) ∧
    (swFinal03_z_p R i).1 ≠ (swFinal03_z_p R j).1 ∧
    (R i.1).num.offset i.2 ≠ (R j.1).num.offset j.2 := by
  intro l
  have hcore_ne : (Qv.Q.S.whitney l).core (swFinal03_z_p R i) ≠
      (Qv.Q.S.whitney l).core (swFinal03_z_p R j) := by
    intro hEq
    have hi := (swFinal03_z_p_props R i).2.2.2.1
    have hj := (swFinal03_z_p_props R j).2.2.2.1
    have hwl : (Qv.Q.S.whitney l).core (swFinal03_z_p R j) =
        (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel j.2)).core (swFinal03_z_p R j) :=
      congrArg (fun k => (Qv.Q.S.whitney k).core (swFinal03_z_p R j)) hl
    have hpt : ((R i.1).torus i.2).torusMap (torusChordMap 0) =
        ((R j.1).torus j.2).torusMap (torusChordMap 0) :=
      hi.symm.trans (hEq.trans (hwl.trans hj))
    exact Set.disjoint_left.mp (hGood.h04A.hR_pw hij)
      ⟨torusChordMap 0, swFinal03_torusChordMap_zero_mem_full, rfl⟩
      ⟨torusChordMap 0, swFinal03_torusChordMap_zero_mem_full, hpt.symm⟩
  refine ⟨hcore_ne, fun hzeq => hcore_ne (congrArg (Qv.Q.S.whitney l).core (Subtype.ext hzeq)), fun hαeq => ?_⟩
  have hi_eq := swFinal03_parTorus_chordZero_eq ((R i.1).num.offset_bd i.2)
    ((R i.1).num.width_pos i.2) ((R i.1).num.width_bd i.2) ((R i.1).torus i.2)
  have hj_eq0 := swFinal03_parTorus_chordZero_eq ((R j.1).num.offset_bd j.2)
    ((R j.1).num.width_pos j.2) ((R j.1).num.width_bd j.2) ((R j.1).torus j.2)
  have hcl : (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel j.2)).chart.scaledEmbed
      (WithLp.toLp 2 ![1 + Real.sin ((R j.1).num.offset j.2) / 64, 0,
        1 - Real.sin ((R j.1).num.offset j.2) / 64, 0]) =
      (Qv.Q.cornerChart l).chart.scaledEmbed
        (WithLp.toLp 2 ![1 + Real.sin ((R i.1).num.offset i.2) / 64, 0,
          1 - Real.sin ((R i.1).num.offset i.2) / 64, 0]) := by
    rw [hαeq]; exact congrArg (fun k => (Qv.Q.cornerChart k).chart.scaledEmbed _) hl.symm
  have hpt : ((R i.1).torus i.2).torusMap (torusChordMap 0) =
      ((R j.1).torus j.2).torusMap (torusChordMap 0) :=
    hi_eq.trans (hj_eq0.trans hcl).symm
  exact Set.disjoint_left.mp (hGood.h04A.hR_pw hij)
    ⟨torusChordMap 0, swFinal03_torusChordMap_zero_mem_full, rfl⟩
    ⟨torusChordMap 0, swFinal03_torusChordMap_zero_mem_full, hpt.symm⟩

private lemma swFinal03_sameBase_fiber_finite (l : Qv.Q.S.κ) :
    {j : J_don | cdxAstra25_partnerBase Sel j.2 = l}.Finite :=
  ((Set.finite_univ : (Set.univ : Set Bool).Finite).prod (partnerBase_finite Sel l)).subset
    fun _ h => ⟨Set.mem_univ _, h⟩

/-- **Unconditional Same-Base Gaps, Retained Margins, `d_thin`, & `GroupC1` Pole Rooms**:
On ANY `SwFinalCanonical08F2Good`, produces positive `(gap_α, gap_z, ρ_band, ρ_ret, d_thin)` plus
`SwFinal_GroupC1`'s canonical `(U_box, W_out, r_zone1)` over `SwFinal_Room01.swFinalRoom01_N_br`. -/
theorem swFinal03_exists_sameBase_gaps_and_poleRooms
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif) :
    let N_br := swFinalRoom01_N_br Sel R
    let K_box : J_don → Set M := fun i => sub24_08F2_donorPuncBox ((R i.1).torus i.2)
    let AllCores : Set M := ⋃ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, Set.range (G.C x).disc.core
    ∃ (gap_α gap_z ρ_band ρ_ret d_thin r_zone1 : J_don → ℝ) (U_box W_out : J_don → Set M),
      (∀ i, 0 < gap_α i ∧ ∀ j, i ≠ j → cdxAstra25_partnerBase Sel i.2 = cdxAstra25_partnerBase Sel j.2 →
        gap_α i ≤ |(R i.1).num.offset i.2 - (R j.1).num.offset j.2|) ∧
      (∀ i, 0 < gap_z i ∧ ∀ j, i ≠ j → cdxAstra25_partnerBase Sel i.2 = cdxAstra25_partnerBase Sel j.2 →
        gap_z i ≤ ‖(swFinal03_z_p R i).1 - (swFinal03_z_p R j).1‖) ∧
      (∀ i, 0 < ρ_band i ∧ ‖(swFinal03_z_p R i).1‖ + ρ_band i < S1.B.a (cdxAstra25_partnerBase Sel i.2)) ∧
      (∀ i, 0 < ρ_ret i ∧ ∀ m : Fin (S1.C (cdxAstra25_partnerBase Sel i.2)).g,
        (S1.δ (cdxAstra25_partnerBase Sel i.2)).1 m + ρ_ret i <
          ‖(swFinal03_z_p R i).1 - (S1.C (cdxAstra25_partnerBase Sel i.2)).u m‖) ∧
      (∀ i, 0 < d_thin i ∧ d_thin i < b_clif (cdxAstra25_partnerBase Sel i.2) ∧
        d_thin i ≤ 1 / 2 ∧ d_thin i ≤ 1) ∧
      (∀ i, IsOpen (U_box i)) ∧ (∀ i, K_box i ⊆ U_box i) ∧
      (∀ i, U_box i ⊆ (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel i.2)).chart.imgBall ∩
        N_br (swFinalGroupF_owner Sel i)) ∧
      Pairwise (Disjoint on U_box) ∧ LocallyFinite U_box ∧
      (∀ i, W_out i = U_box i ∩ (swFinalSlotObs sep (swFinalGroupF_owner Sel i).1)ᶜ) ∧
      (∀ i, IsOpen (W_out i)) ∧ (∀ i, W_out i ⊆ U_box i) ∧
      Pairwise (Disjoint on W_out) ∧ LocallyFinite W_out ∧
      (∀ i, Disjoint (W_out i) (swFinalSlotObs sep (swFinalGroupF_owner Sel i).1)) ∧
      (∀ i, Disjoint (W_out i) (swFinalZeroCores G Sel)) ∧
      (∀ i, Disjoint (W_out i) AllCores) ∧
      (∀ i, Disjoint (W_out i) (swFinalTopAll CA_ext CB_ext)) ∧
      (∀ i j, j ≠ i → Disjoint (W_out i) (swFinalE1FullDonor R j)) ∧
      (∀ i, 0 < r_zone1 i ∧
        ∀ {L_φ R_sync R_mid ρ_w : ℝ} {φ : Euc 2 → Euc 2}, 0 ≤ L_φ →
          (∀ v : Euc 2, ‖v‖ ≤ R_mid → ‖φ v‖ ≤ L_φ * ‖v‖) →
          2 * ρ_w + (1 + L_φ) * R_mid < r_zone1 i →
          ∀ (u v : Euc 2), ‖v‖ ≤ R_mid →
            ‖u - swP1MidJ_02D1_shearBump R_sync R_mid ‖v‖ • φ v‖ ≤ 2 * ρ_w →
            (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel i.2)).extMap
              (euc2ProdToEuc4 ((swFinal03_z_p R i).1 + u, v)) ∈ U_box i) := by
  classical
  intro N_br K_box AllCores
  let fib (i : J_don) : Finset J_don :=
    ((swFinal03_sameBase_fiber_finite (Sel := Sel) (cdxAstra25_partnerBase Sel i.2)).toFinset).erase i
  let gap_α : J_don → ℝ := fun i =>
    if h : (fib i).Nonempty then
      (fib i).inf' h (fun j => |(R i.1).num.offset i.2 - (R j.1).num.offset j.2|) else 1
  let gap_z : J_don → ℝ := fun i =>
    if h : (fib i).Nonempty then
      (fib i).inf' h (fun j => ‖(swFinal03_z_p R i).1 - (swFinal03_z_p R j).1‖) else 1
  have hgapα (i : J_don) : 0 < gap_α i ∧
      ∀ j, i ≠ j → cdxAstra25_partnerBase Sel i.2 = cdxAstra25_partnerBase Sel j.2 →
        gap_α i ≤ |(R i.1).num.offset i.2 - (R j.1).num.offset j.2| := by
    refine ⟨?_, fun j hij hl => ?_⟩
    · dsimp only [gap_α]; split_ifs with h
      · exact (Finset.lt_inf'_iff h).mpr fun j hj => abs_pos.mpr (sub_ne_zero.mpr
          (swFinal03_sameBase_offset_and_pole_ne hGood (Finset.ne_of_mem_erase hj).symm
            ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hj)).symm).2.2)
      · exact zero_lt_one
    · have hjmem : j ∈ fib i := Finset.mem_erase.mpr ⟨hij.symm, (Set.Finite.mem_toFinset _).mpr hl.symm⟩
      have hne : (fib i).Nonempty := ⟨j, hjmem⟩
      dsimp only [gap_α]; simp only [hne, ↓reduceDIte]
      exact Finset.inf'_le (fun k => |(R i.1).num.offset i.2 - (R k.1).num.offset k.2|) hjmem
  have hgapz (i : J_don) : 0 < gap_z i ∧
      ∀ j, i ≠ j → cdxAstra25_partnerBase Sel i.2 = cdxAstra25_partnerBase Sel j.2 →
        gap_z i ≤ ‖(swFinal03_z_p R i).1 - (swFinal03_z_p R j).1‖ := by
    refine ⟨?_, fun j hij hl => ?_⟩
    · dsimp only [gap_z]; split_ifs with h
      · exact (Finset.lt_inf'_iff h).mpr fun j hj => norm_sub_pos_iff.mpr
          (swFinal03_sameBase_offset_and_pole_ne hGood (Finset.ne_of_mem_erase hj).symm
            ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hj)).symm).2.1
      · exact zero_lt_one
    · have hjmem : j ∈ fib i := Finset.mem_erase.mpr ⟨hij.symm, (Set.Finite.mem_toFinset _).mpr hl.symm⟩
      have hne : (fib i).Nonempty := ⟨j, hjmem⟩
      dsimp only [gap_z]; simp only [hne, ↓reduceDIte]
      exact Finset.inf'_le (fun k => ‖(swFinal03_z_p R i).1 - (swFinal03_z_p R k).1‖) hjmem
  let ρ_band : J_don → ℝ := fun i =>
    (S1.B.a (cdxAstra25_partnerBase Sel i.2) - ‖(swFinal03_z_p R i).1‖) / 2
  have hρband (i : J_don) :
      0 < ρ_band i ∧ ‖(swFinal03_z_p R i).1‖ + ρ_band i < S1.B.a (cdxAstra25_partnerBase Sel i.2) := by
    have ha := (swFinal03_z_p_props R i).2.2.1
    exact ⟨by dsimp only [ρ_band]; linarith, by dsimp only [ρ_band]; linarith⟩
  let ρ_ret : J_don → ℝ := fun i =>
    let l := cdxAstra25_partnerBase Sel i.2
    if h : (Finset.univ : Finset (Fin (S1.C l).g)).Nonempty then
      ((Finset.univ : Finset (Fin (S1.C l).g)).inf' h
        (fun m => ‖(swFinal03_z_p R i).1 - (S1.C l).u m‖ - (S1.δ l).1 m)) / 2 else 1
  have hρret (i : J_don) : 0 < ρ_ret i ∧
      ∀ m : Fin (S1.C (cdxAstra25_partnerBase Sel i.2)).g,
        (S1.δ (cdxAstra25_partnerBase Sel i.2)).1 m + ρ_ret i <
          ‖(swFinal03_z_p R i).1 - (S1.C (cdxAstra25_partnerBase Sel i.2)).u m‖ := by
    let l := cdxAstra25_partnerBase Sel i.2
    have hst := (swFinal03_z_p_props R i).2.2.2.2
    refine ⟨?_, fun m => ?_⟩
    · dsimp only [ρ_ret]; split_ifs with h
      · exact half_pos ((Finset.lt_inf'_iff h).mpr fun m _ => sub_pos.mpr (hst m))
      · exact zero_lt_one
    · have hne : (Finset.univ : Finset (Fin (S1.C l).g)).Nonempty := ⟨m, Finset.mem_univ m⟩
      have hle : (Finset.univ : Finset (Fin (S1.C l).g)).inf' hne
          (fun k => ‖(swFinal03_z_p R i).1 - (S1.C l).u k‖ - (S1.δ l).1 k) ≤
          ‖(swFinal03_z_p R i).1 - (S1.C l).u m‖ - (S1.δ l).1 m := Finset.inf'_le _ (Finset.mem_univ m)
      have hinf0 : 0 < (Finset.univ : Finset (Fin (S1.C l).g)).inf' hne
          (fun k => ‖(swFinal03_z_p R i).1 - (S1.C l).u k‖ - (S1.δ l).1 k) :=
        (Finset.lt_inf'_iff hne).mpr fun k _ => sub_pos.mpr (hst k)
      dsimp only [ρ_ret]; simp only [hne, ↓reduceDIte]; linarith
  let d_thin : J_don → ℝ := fun i => min (1 / 2 : ℝ) (b_clif (cdxAstra25_partnerBase Sel i.2) / 2)
  have hdthin (i : J_don) : 0 < d_thin i ∧ d_thin i < b_clif (cdxAstra25_partnerBase Sel i.2) ∧
      d_thin i ≤ 1 / 2 ∧ d_thin i ≤ 1 := by
    have hb0 := hGood.hb_clif_pos (cdxAstra25_partnerBase Sel i.2)
    exact ⟨lt_min (by norm_num) (half_pos hb0), (min_le_right _ _).trans_lt (half_lt_self hb0),
      min_le_left _ _, (min_le_left _ _).trans (by norm_num)⟩
  have hK_sub_N (i : J_don) : K_box i ⊆ N_br (swFinalGroupF_owner Sel i) :=
    (((swFinalC1_puncBox_sub_cornerOpenBall_and_clears hFull hGood.h04A hGood.hTop_clear_puncBox).2.2.2.2.2.1 i).trans
      (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel i.2)).chart.imgOpenBall_subset_imgBall).trans
      (swFinalRoom01_cornerBall_sub_ownerN_br Sel R i)
  obtain ⟨U_box, W_out, hUb_open, hK_Ub, hUb_ballN, hUb_pw, hUb_lf, _, _, _,
      hWout_eq, hWout_open, hWout_sub, _, hWout_pw, hWout_lf, hWout_obs,
      hWout_zero, hWout_cores, hWout_top, hWout_forD⟩ :=
    swFinalC1_exists_poleToDonor_multiSlot_openRooms hFull hGood.h04A hGood.hTop_clear_puncBox
      N_br (swFinalRoom01_N_br_props Sel R).1 hK_sub_N
  have hPole_in_Ub (i : J_don) :
      (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel i.2)).core (swFinal03_z_p R i) ∈ U_box i := by
    rw [(swFinal03_z_p_props R i).2.2.2.1]
    refine hK_Ub i ⟨0, ?_, rfl⟩
    have h0 : euc4ToEuc2Prod (0 : Euc4) = (0, 0) :=
      Prod.ext (by ext k; fin_cases k <;> simp [euc4ToEuc2Prod])
        (by ext k; fin_cases k <;> simp [euc4ToEuc2Prod])
    change ‖(euc4ToEuc2Prod (0 : Euc4)).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod (0 : Euc4)).2‖ ≤ 1
    rw [h0]; norm_num
  choose r_zone1 hr_z0 hr_z using fun i : J_don =>
    swFinalC1_midJ02D_zone1_radius_in_Ubox (cdxAstra25_partnerBase Sel i.2) (swFinal03_z_p R i)
      (hUb_open i) (hPole_in_Ub i)
  exact ⟨gap_α, gap_z, ρ_band, ρ_ret, d_thin, r_zone1, U_box, W_out,
    hgapα, hgapz, hρband, hρret, hdthin, hUb_open, hK_Ub, hUb_ballN, hUb_pw, hUb_lf,
    hWout_eq, hWout_open, hWout_sub, hWout_pw, hWout_lf, hWout_obs, hWout_zero, hWout_cores,
    hWout_top, hWout_forD, fun i => ⟨hr_z0 i, hr_z i⟩⟩

/-! ## Section 3: Zero-Circularity 2-Stage Shared Pole Data (`Wire_03B/03C` + `MidJ_02D` + `SeamBC`) -/

/-- **Zero-Circularity 2-Stage Shared Pole-Data Package
(`swFinal03_shared_poleData_for_wire03B_midJ02D_and_seamBC`)**:
- **Stage A (pre-`SwP1Wire_03B`)**: outputs `(R_sync, R_mid, d_thin, r_room, ρ_cap, R_hi_cap)`
  satisfying ALL base/slot inequalities and `ball (z_p i, 0) (r_room i) ⊆ ball (x_l l, 0) (δ_far l)`;
- **Stage B (post-`SwP1Wire_03B/03C` + `SwP1MidJ_02D`)**: turns ANY `(R_0, ρ_0, δ_ceil, ρ_max, ρ_extra)`
  into `(R_hi, R_in, ρ_w)` discharging ALL `SwP1MidJ_02D`, `SwFinal_SeamBC`, and `SwFinal_GroupC`
  inequalities simultaneously! -/
theorem swFinal03_shared_poleData_for_wire03B_midJ02D_and_seamBC
    {α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ}
    (x_l : Qv.Q.S.κ → ClosedD2)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hP : SwFinal03MidJ02DQvParams (Qv := Qv) r_res ρ_user cut_extra α_cut r_pole R_col r_unell
      δ_W δ_far c_z L_φ L_αv)
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif)
    (hz_near : ∀ i : J_don,
      ‖(swFinal03_z_p R i).1 - (x_l (cdxAstra25_partnerBase Sel i.2)).1‖ <
        δ_far (cdxAstra25_partnerBase Sel i.2) / 4) :
    ∃ (R_sync R_mid : Qv.Q.S.κ → ℝ) (d_thin r_room ρ_cap R_hi_cap : J_don → ℝ),
      (∀ l, R_sync l = (5 / 4 : ℝ) * (S1.ρ l).1 ∧ R_mid l = (3 / 2 : ℝ) * (S1.ρ l).1 ∧
        0 < R_sync l ∧ R_sync l < R_mid l ∧ R_mid l < R_col l ∧ R_mid l ≤ 1 ∧
        L_αv l * R_mid l < c_z l / 4 ∧ (1 + L_φ l) * R_mid l < δ_far l / 4) ∧
      (∀ i : J_don, (R i.1).num.offset i.2 < α_cut (cdxAstra25_partnerBase Sel i.2)) ∧
      (∀ i : J_don, 0 < d_thin i ∧ d_thin i < b_clif (cdxAstra25_partnerBase Sel i.2) ∧
        d_thin i ≤ 1 / 2 ∧ d_thin i ≤ 1) ∧
      (∀ i : J_don, 0 < r_room i ∧ r_room i = δ_far (cdxAstra25_partnerBase Sel i.2) / 2 ∧
        Metric.ball (euc2ProdToEuc4 ((swFinal03_z_p R i).1, 0)) (r_room i) ⊆
          Metric.ball (euc2ProdToEuc4 ((x_l (cdxAstra25_partnerBase Sel i.2)).1, 0))
            (δ_far (cdxAstra25_partnerBase Sel i.2))) ∧
      (∀ i : J_don, 0 < ρ_cap i ∧ 1 < R_hi_cap i ∧ R_hi_cap i = 9 / 8 ∧
        ‖(swFinal03_z_p R i).1‖ + ρ_cap i ≤ S1.B.a (cdxAstra25_partnerBase Sel i.2) ∧
        (∀ m : Fin (S1.C (cdxAstra25_partnerBase Sel i.2)).g,
          (S1.δ (cdxAstra25_partnerBase Sel i.2)).1 m + ρ_cap i <
            ‖(swFinal03_z_p R i).1 - (S1.C (cdxAstra25_partnerBase Sel i.2)).u m‖)) ∧
      (∀ (R_0 ρ_0 δ_ceil ρ_max ρ_extra : J_don → ℝ),
        (∀ i, 1 < R_0 i) → (∀ i, R_0 i < 9 / 8) →
        (∀ i, 0 < ρ_0 i) → (∀ i, ρ_0 i ≤ ρ_cap i) →
        (∀ i, 0 < δ_ceil i) → (∀ i, 0 < ρ_max i) → (∀ i, 0 < ρ_extra i) →
        ∃ (R_hi R_in ρ_w : J_don → ℝ),
          (∀ i : J_don,
            let l := cdxAstra25_partnerBase Sel i.2
            1 < R_hi i ∧ R_0 i < R_hi i ∧ R_hi i < 9 / 8 ∧ R_hi i ≤ R_0 i + δ_ceil i ∧
            R_in i = R_hi i * (S1.ρ l).1 ∧ 0 < R_in i ∧ (S1.ρ l).1 < R_in i ∧ R_in i < R_sync l ∧
            0 < ρ_w i ∧ ρ_w i ≤ ρ_0 i ∧ ρ_w i ≤ ρ_max i ∧ ρ_w i ≤ ρ_extra i ∧ ρ_w i ≤ ρ_cap i ∧
            ‖(swFinal03_z_p R i).1‖ + ρ_0 i ≤ S1.B.a l ∧
            max (ρ_0 i) (ρ_w i) + R_hi i * (S1.ρ l).1 < r_room i) ∧
          (∀ i j : J_don, i ≠ j → cdxAstra25_partnerBase Sel i.2 = cdxAstra25_partnerBase Sel j.2 →
            2 * ρ_w i + 2 * ρ_w j <
              (c_z (cdxAstra25_partnerBase Sel i.2) / 2) *
                |(R i.1).num.offset i.2 - (R j.1).num.offset j.2|)) := by
  classical
  obtain ⟨gap_α, gap_z, ρ_band, ρ_ret, d_thin, _, _, _, hgapα, hgapz, hρband, hρret, hdthin, _⟩ :=
    swFinal03_exists_sameBase_gaps_and_poleRooms hFull hGood
  let R_sync : Qv.Q.S.κ → ℝ := fun l => (5 / 4 : ℝ) * (S1.ρ l).1
  let R_mid : Qv.Q.S.κ → ℝ := fun l => (3 / 2 : ℝ) * (S1.ρ l).1
  let r_room : J_don → ℝ := fun i => δ_far (cdxAstra25_partnerBase Sel i.2) / 2
  let R_hi_cap : J_don → ℝ := fun _ => 9 / 8
  let ρ_cap : J_don → ℝ := fun i =>
    let l := cdxAstra25_partnerBase Sel i.2
    min (ρ_band i) (min (ρ_ret i) (min (δ_far l / 8) (min (gap_z i / 4) ((c_z l / 16) * gap_α i))))
  have hρcap_pos (i : J_don) : 0 < ρ_cap i := by
    dsimp only [ρ_cap]
    exact lt_min (hρband i).1 (lt_min (hρret i).1 (lt_min
      (div_pos (hP.hδfar_pos _) (by norm_num))
      (lt_min (div_pos (hgapz i).1 (by norm_num))
        (mul_pos (div_pos (hP.hcz_pos _) (by norm_num)) (hgapα i).1))))
  have hρcap_band (i : J_don) : ρ_cap i ≤ ρ_band i := min_le_left _ _
  have hρcap_ret (i : J_don) : ρ_cap i ≤ ρ_ret i := (min_le_right _ _).trans (min_le_left _ _)
  have hρcap_far (i : J_don) : ρ_cap i ≤ δ_far (cdxAstra25_partnerBase Sel i.2) / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρcap_lip (i : J_don) : ρ_cap i ≤ (c_z (cdxAstra25_partnerBase Sel i.2) / 16) * gap_α i :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hRbase (l : Qv.Q.S.κ) :
      R_sync l = (5 / 4 : ℝ) * (S1.ρ l).1 ∧ R_mid l = (3 / 2 : ℝ) * (S1.ρ l).1 ∧
      0 < R_sync l ∧ R_sync l < R_mid l ∧ R_mid l < R_col l ∧ R_mid l ≤ 1 ∧
      L_αv l * R_mid l < c_z l / 4 ∧ (1 + L_φ l) * R_mid l < δ_far l / 4 := by
    have hρ0 : 0 < (S1.ρ l).1 := (S1.ρ l).2.1
    have hρ_le : (S1.ρ l).1 ≤ ρ_user l := hGood.h04A.hρ l
    refine ⟨rfl, rfl, by dsimp only [R_sync]; positivity, by dsimp only [R_sync, R_mid]; linarith,
      by dsimp only [R_mid]; linarith [hP.hRcol_bd l],
      by dsimp only [R_mid]; linarith [hP.hρ_le_quarter l],
      by dsimp only [R_mid]; nlinarith [hP.hcz_bd l, hP.hLαv_pos l],
      by dsimp only [R_mid]; nlinarith [hP.hδfar_bd l, hP.hLφ_pos l]⟩
  have hball_sub (i : J_don) :
      Metric.ball (euc2ProdToEuc4 ((swFinal03_z_p R i).1, 0)) (r_room i) ⊆
        Metric.ball (euc2ProdToEuc4 ((x_l (cdxAstra25_partnerBase Sel i.2)).1, 0))
          (δ_far (cdxAstra25_partnerBase Sel i.2)) := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have hdiff : euc2ProdToEuc4 ((swFinal03_z_p R i).1, 0) -
        euc2ProdToEuc4 ((x_l (cdxAstra25_partnerBase Sel i.2)).1, 0) =
        euc2ProdToEuc4 ((swFinal03_z_p R i).1 - (x_l (cdxAstra25_partnerBase Sel i.2)).1, 0) := by
      ext k; fin_cases k <;> simp [euc2ProdToEuc4]
    have hnorm_eq : ‖euc2ProdToEuc4 ((swFinal03_z_p R i).1 - (x_l (cdxAstra25_partnerBase Sel i.2)).1, 0)‖ =
        ‖(swFinal03_z_p R i).1 - (x_l (cdxAstra25_partnerBase Sel i.2)).1‖ := by
      have hsq : ‖euc2ProdToEuc4 ((swFinal03_z_p R i).1 - (x_l (cdxAstra25_partnerBase Sel i.2)).1, 0)‖ ^ 2 =
          ‖(swFinal03_z_p R i).1 - (x_l (cdxAstra25_partnerBase Sel i.2)).1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (euc2ProdToEuc4 ((swFinal03_z_p R i).1 - (x_l (cdxAstra25_partnerBase Sel i.2)).1, 0)),
        norm_nonneg ((swFinal03_z_p R i).1 - (x_l (cdxAstra25_partnerBase Sel i.2)).1)]
    have htri := norm_add_le (z - euc2ProdToEuc4 ((swFinal03_z_p R i).1, 0))
      (euc2ProdToEuc4 ((swFinal03_z_p R i).1, 0) -
        euc2ProdToEuc4 ((x_l (cdxAstra25_partnerBase Sel i.2)).1, 0))
    rw [sub_add_sub_cancel, hdiff, hnorm_eq] at htri
    dsimp only [r_room] at hz; linarith [hz_near i, hP.hδfar_pos (cdxAstra25_partnerBase Sel i.2)]
  refine ⟨R_sync, R_mid, d_thin, r_room, ρ_cap, R_hi_cap, hRbase,
    fun i => (hGood.h04A.hCut i).trans_lt (hP.hcut_lt_αcut _), hdthin,
    fun i => ⟨half_pos (hP.hδfar_pos _), rfl, hball_sub i⟩,
    fun i => ⟨hρcap_pos i, by dsimp only [R_hi_cap]; norm_num, rfl,
      by linarith [hρcap_band i, (hρband i).2],
      fun m => by linarith [hρcap_ret i, (hρret i).2 m]⟩, ?_⟩
  intro R_0 ρ_0 δ_ceil ρ_max ρ_extra hR0_1 hR0_98 hρ0_pos hρ0_le hδc_pos hρmax_pos hρext_pos
  let R_hi : J_don → ℝ := fun i => min ((R_0 i + 9 / 8 : ℝ) / 2) (R_0 i + δ_ceil i / 2)
  let R_in : J_don → ℝ := fun i => R_hi i * (S1.ρ (cdxAstra25_partnerBase Sel i.2)).1
  let ρ_w : J_don → ℝ := fun i => min (ρ_cap i) (min (ρ_0 i) (min (ρ_max i) (ρ_extra i)))
  refine ⟨R_hi, R_in, ρ_w, fun i => ?_, fun i j hij hl => ?_⟩
  · let l := cdxAstra25_partnerBase Sel i.2
    have hρl0 : 0 < (S1.ρ l).1 := (S1.ρ l).2.1
    have hR0_lt_Rhi : R_0 i < R_hi i := lt_min (by linarith [hR0_98 i]) (by linarith [hδc_pos i])
    have hRhi_lt_98 : R_hi i < 9 / 8 := (min_le_left _ _).trans_lt (by linarith [hR0_98 i])
    have hRhi_le_ceil : R_hi i ≤ R_0 i + δ_ceil i := (min_le_right _ _).trans (by linarith [hδc_pos i])
    have hRhi_gt1 : 1 < R_hi i := (hR0_1 i).trans hR0_lt_Rhi
    have hρw_pos : 0 < ρ_w i :=
      lt_min (hρcap_pos i) (lt_min (hρ0_pos i) (lt_min (hρmax_pos i) (hρext_pos i)))
    have hρw_cap : ρ_w i ≤ ρ_cap i := min_le_left _ _
    have hρw_0 : ρ_w i ≤ ρ_0 i := (min_le_right _ _).trans (min_le_left _ _)
    have hρw_max : ρ_w i ≤ ρ_max i := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hρw_ext : ρ_w i ≤ ρ_extra i := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hRin_lt_far4 : R_hi i * (S1.ρ l).1 < δ_far l / 4 := by
      have h1 : R_hi i * (S1.ρ l).1 < R_mid l := by dsimp only [R_mid]; nlinarith
      have h2 : R_mid l < (1 + L_φ l) * R_mid l := by
        have hRm0 : 0 < R_mid l := by dsimp only [R_mid]; positivity
        nlinarith [hP.hLφ_pos l]
      linarith [(hRbase l).2.2.2.2.2.2.2]
    have hmax_le : max (ρ_0 i) (ρ_w i) ≤ δ_far l / 8 :=
      max_le ((hρ0_le i).trans (hρcap_far i)) (hρw_cap.trans (hρcap_far i))
    refine ⟨hRhi_gt1, hR0_lt_Rhi, hRhi_lt_98, hRhi_le_ceil, rfl,
      by dsimp only [R_in]; positivity, by dsimp only [R_in]; nlinarith,
      by dsimp only [R_in, R_sync]; nlinarith, hρw_pos, hρw_0, hρw_max, hρw_ext, hρw_cap,
      by linarith [hρ0_le i, hρcap_band i, (hρband i).2], by dsimp only [r_room]; linarith [hP.hδfar_pos l]⟩
  · have hρwi : ρ_w i ≤ (c_z (cdxAstra25_partnerBase Sel i.2) / 16) * gap_α i :=
      (min_le_left _ _).trans (hρcap_lip i)
    have hρwj : ρ_w j ≤ (c_z (cdxAstra25_partnerBase Sel j.2) / 16) * gap_α j :=
      (min_le_left _ _).trans (hρcap_lip j)
    rw [← hl] at hρwj
    have hgi : gap_α i ≤ |(R i.1).num.offset i.2 - (R j.1).num.offset j.2| := (hgapα i).2 j hij hl
    have hgj : gap_α j ≤ |(R i.1).num.offset i.2 - (R j.1).num.offset j.2| := by
      rw [abs_sub_comm]; exact (hgapα j).2 i hij.symm hl.symm
    have hαpos : 0 < |(R i.1).num.offset i.2 - (R j.1).num.offset j.2| :=
      abs_pos.mpr (sub_ne_zero.mpr (swFinal03_sameBase_offset_and_pole_ne hGood hij hl).2.2)
    have hcz0 : 0 < c_z (cdxAstra25_partnerBase Sel i.2) := hP.hcz_pos _
    nlinarith

end CanonicalPoleData

/-! ## Section 4: Unconditional `SwP1MidJ_02D` Concrete Triple + Unique Shared `08F2Good` & Root Bridge -/

section ConcreteMidJ02DAndRoot

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- **Unconditional Concrete `SwP1MidJ_02D` `Qv`-Only Triple + Unique Shared `SwFinalCanonical08F2Good`**:
Constructs ONE concrete tightened `SwFinal03MidJ02DQvParams` triple directly from compiled
`SwP1MidJ_02D.swP1MidJ_02D_pureQv_params_for_04A`, instantiates ONE unique shared
`SwFinalCanonical08F2Good`, and automatically certifies `z_p` nearness (`< δ_far / 4`) and
uniform `c_z` pole separation across ALL same-base donor slots! -/
theorem swFinal03_exists_canonical_midJ02D_qvParams_and_08F2Good
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    ∃ (r_res ρ_user cut_extra α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ)
      (x_l : Qv.Q.S.κ → ClosedD2) (b_q b_w_base : Qv.Q.S.κ → Bool)
      (φ_cut : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2)
      (oc : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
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
      SwFinal03MidJ02DQvParams (Qv := Qv) r_res ρ_user cut_extra α_cut r_pole R_col r_unell
        δ_W δ_far c_z L_φ L_αv ∧
      SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif ∧
      (∀ l, Set.InjOn (Qv.Q.S.whitney l).extMap (Metric.ball (euc2ProdToEuc4 ((x_l l).1, 0)) (δ_W l)) ∧
        (∀ α ∈ Metric.ball (0 : ℝ) (α_cut l), ∀ v ∈ Metric.closedBall (0 : Euc 2) 1,
          ‖φ_cut l α v‖ ≤ L_φ l * ‖v‖) ∧
        (∀ α₁ ∈ Metric.ball (0 : ℝ) (α_cut l), ∀ α₂ ∈ Metric.ball (0 : ℝ) (α_cut l),
          ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, ‖φ_cut l α₁ v - φ_cut l α₂ v‖ ≤ L_αv l * |α₁ - α₂| * ‖v‖)) ∧
      (∀ i : Bool × S2BPuncIdx Sel,
        ‖(swFinal03_z_p R i).1 - (x_l (cdxAstra25_partnerBase Sel i.2)).1‖ <
          δ_far (cdxAstra25_partnerBase Sel i.2) / 4) ∧
      (∀ (i j : Bool × S2BPuncIdx Sel),
        cdxAstra25_partnerBase Sel i.2 = cdxAstra25_partnerBase Sel j.2 →
        c_z (cdxAstra25_partnerBase Sel i.2) * |(R i.1).num.offset i.2 - (R j.1).num.offset j.2| ≤
          ‖(swFinal03_z_p R i).1 - (swFinal03_z_p R j).1‖) ∧
      (∀ (i : Bool × S2BPuncIdx Sel) (flipW b_pole : Bool) {R_in R_sync R_mid d_thin : ℝ},
        let l := cdxAstra25_partnerBase Sel i.2
        0 < R_in → R_in < R_sync → R_sync < R_mid → R_mid < R_col l →
        (1 + L_φ l) * R_mid < δ_far l / 4 → 0 < d_thin → d_thin ≤ 1 →
        let F_don := ((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)
        let H_don := F_don ∘ torusChordMap
        ∃ ρ_max : ℝ, 0 < ρ_max ∧
          ∀ {ρ_w : ℝ}, 0 < ρ_w → ρ_w ≤ ρ_max →
            ∃ A_out : Cdx25B2RegularAnnulus M,
              (∀ q : attachingRegion,
                A_out.F (handleToEuc4 q.1) =
                  (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4
                    ((swFinal03_z_p R i).1 + ρ_w • tgReflY2D flipW (tgReflX2D b_pole q.1.2.1), R_in • q.1.1.1))) ∧
              (∀ q : attachingRegion,
                A_out.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                  H_don (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q l) q.1.1.1,
                    tgReflX2D (b_w_base l == (flipW == b_pole)) q.1.2.1))) ∧
              (∀ y ∈ A_out.F '' cdx25B_annulus,
                (∃ u v : Euc 2,
                  euc2ProdToEuc4 ((swFinal03_z_p R i).1 + u, v) ∈ Metric.ball (euc2ProdToEuc4 ((x_l l).1, 0)) (δ_far l) ∧
                  R_in ≤ ‖v‖ ∧ ‖v‖ ≤ R_mid ∧
                  ‖u - swP1MidJ_02D1_shearBump R_sync R_mid ‖v‖ • φ_cut l ((R i.1).num.offset i.2) v‖ ≤ 2 * ρ_w ∧
                  y = (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 ((swFinal03_z_p R i).1 + u, v))) ∨
                (y ∈ H_don '' {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ < d_thin} ∨
                 y ∈ H_don '' {w : Euc4 | r_res l ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
                   ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1})) ∧
              (∀ z ∈ Metric.ball (euc2ProdToEuc4 ((x_l l).1, 0)) (δ_far l),
                ‖(euc4ToEuc2Prod z).2‖ < R_in → (Qv.Q.S.whitney l).extMap z ∉ A_out.F '' cdx25B_annulus) ∧
              Disjoint (A_out.F '' cdx25B_openAnnulus) (F_don '' modelPuncturedTorus4D)) := by
  obtain ⟨r_res₀, _, α_cut, x_l, r_pole, R_col, r_unell, δ_W, δ_far, c_z, L_φ, L_αv,
      b_q, b_w_base, φ_cut, hRes0, _, hCut0, hProp, hBuild⟩ :=
    swP1MidJ_02D_pureQv_params_for_04A Qv hLift hEx.toFull
  let hP := swFinal03_tighten_midJ02D_qvParams (Qv := Qv)
    (fun l => (hCut0 l).1) (fun l => (hCut0 l).2)
    (fun l => (hProp l).2.1) (fun l => (hProp l).2.2.1)
    (fun l => (hProp l).2.2.2.1) (fun l => (hProp l).2.2.2.2.1)
    (fun l => (hProp l).2.2.2.2.2.1) (fun l => (hProp l).2.2.2.2.2.2.1)
    (fun l => (hProp l).2.2.2.2.2.2.2.1) (fun l => (hProp l).2.2.2.2.2.2.2.2.1)
    (fun l => (hProp l).2.2.2.2.2.2.2.2.2.1)
  let r_res : Qv.Q.S.κ → ℝ := fun l => r_unell l / 2
  let ρ_user : Qv.Q.S.κ → ℝ := fun l =>
    min (1 / 4 : ℝ)
      ((1 / 2 : ℝ) * min (min (R_col l) (c_z l / (4 * L_αv l))) (δ_far l / (8 * (1 + L_φ l))))
  let cut_extra : Qv.Q.S.κ → ℝ := fun l => α_cut l / 2
  obtain ⟨oc, probe, ε, S1, sep, Z_res, G, Sel, R, CA_ext, CB_ext, b_clif, hGood⟩ :=
    swFinal_canonical08F2Good_exists hEx r_res hP.hr_pos hP.hr_le ρ_user hP.hρ_pos cut_extra hP.hcut_pos
  have hOff_lt (i : Bool × S2BPuncIdx Sel) :
      (R i.1).num.offset i.2 < α_cut (cdxAstra25_partnerBase Sel i.2) :=
    (hGood.h04A.hCut i).trans_lt (hP.hcut_lt_αcut _)
  refine ⟨r_res, ρ_user, cut_extra, α_cut, r_pole, R_col, r_unell, δ_W, δ_far, c_z, L_φ, L_αv,
    x_l, b_q, b_w_base, φ_cut, oc, probe, ε, S1, sep, Z_res, G, Sel, R, CA_ext, CB_ext, b_clif,
    hP, hGood, fun l => ⟨(hProp l).2.2.2.2.2.2.2.2.2.2.1, (hProp l).2.2.2.2.2.2.2.2.2.2.2.1,
      (hProp l).2.2.2.2.2.2.2.2.2.2.2.2.1⟩, ?_, ?_, ?_⟩
  · intro i
    exact (hProp (cdxAstra25_partnerBase Sel i.2)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      ((R i.1).num.offset i.2) ((R i.1).num.offset_pos i.2) (hOff_lt i)
      ((R i.1).num.offset_bd i.2) ((R i.1).num.width_pos i.2) ((R i.1).num.width_bd i.2)
      ((R i.1).torus i.2) (swFinal03_z_p R i) (swFinal03_z_p_props R i).2.2.2.1
  · intro i j hl
    have haux : ∀ {l₁ l₂ : Qv.Q.S.κ} (heq : l₁ = l₂)
        {α₁ α₂ : ℝ} (hα10 : 0 < α₁) (hα1lt : α₁ < α_cut l₁)
        (hα20 : 0 < α₂) (hα2lt : α₂ < α_cut l₂)
        (hα1 : |α₁| ≤ 1 / 16) (hα2 : |α₂| ≤ 1 / 16)
        {w₁ w₂ : ℝ} (hw10 : 0 < w₁) (hw132 : w₁ ≤ 1 / 32) (hw20 : 0 < w₂) (hw232 : w₂ ≤ 1 / 32)
        (T₁ : SwarmV5.SwarmLiftedParallelTorus Qv l₁ false α₁ w₁ hα1 hw10 hw132)
        (T₂ : SwarmV5.SwarmLiftedParallelTorus Qv l₂ false α₂ w₂ hα2 hw20 hw232)
        (z₁ z₂ : ClosedD2),
        (Qv.Q.S.whitney l₁).core z₁ = T₁.torusMap (torusChordMap 0) →
        (Qv.Q.S.whitney l₂).core z₂ = T₂.torusMap (torusChordMap 0) →
        c_z l₁ * |α₁ - α₂| ≤ ‖z₁.1 - z₂.1‖ := by
      intro l₁ l₂ heq α₁ α₂
      subst heq
      exact (hProp l₁).2.2.2.2.2.2.2.2.2.2.2.2.2.2 α₁ α₂
    exact haux hl ((R i.1).num.offset_pos i.2) (hOff_lt i)
      ((R j.1).num.offset_pos j.2) (hOff_lt j)
      ((R i.1).num.offset_bd i.2) ((R j.1).num.offset_bd j.2)
      ((R i.1).num.width_pos i.2) ((R i.1).num.width_bd i.2)
      ((R j.1).num.width_pos j.2) ((R j.1).num.width_bd j.2)
      ((R i.1).torus i.2) ((R j.1).torus j.2) (swFinal03_z_p R i) (swFinal03_z_p R j)
      (swFinal03_z_p_props R i).2.2.2.1 (swFinal03_z_p_props R j).2.2.2.1
  · intro i flipW b_pole R_in R_sync R_mid d_thin l hRin0 hRis hRsm hRmc hRmid_far hd0 hd1
    have hEq_r : r_res₀ l = r_res l := (hRes0 l).2.2
    have hB := hBuild l ((R i.1).num.offset_pos i.2) (hOff_lt i)
      ((R i.1).num.width_pos i.2) ((R i.1).num.width_le i.2) ((R i.1).num.offset_bd i.2)
      ((R i.1).num.width_bd i.2) ((R i.1).torus i.2) (swFinal03_z_p R i)
      (swFinal03_z_p_props R i).2.2.2.1 flipW b_pole hRin0 hRis hRsm hRmc hRmid_far hd0 hd1
    rwa [hEq_r] at hB

/-- **1-Line `SwFinal_03` + `SwFinal_98` Root Bridge (`swFinal03_hP1A_v3_of_midJ02D_and_instPacks`)**:
Locks all 4 `SwFinal_98` packs onto ONE tightened `SwFinal03MidJ02DQvParams` triple and directly
discharges untouched frozen **`Poincare4DModern.Core.hP1A_v3`**! -/
theorem swFinal03_hP1A_v3_of_midJ02D_and_instPacks
    (hMidJ :
      ∀ (η_fill : ControlRadius)
        {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type}
        {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
        (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
        (hLift : SwarmCliffordModelLiftEq_v5 Qv)
        (_hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift),
        ∃ (r_res ρ_user cut_extra α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ),
          SwFinal03MidJ02DQvParams (Qv := Qv) r_res ρ_user cut_extra α_cut r_pole R_col r_unell
            δ_W δ_far c_z L_φ L_αv ∧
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
              SwFinalInstAPack sep Sel R CA_ext CB_ext C R_src u δ ε_p ∧
              SwFinalInstBPack sep Sel R CA_ext CB_ext C u δ A_in ∧
              SwFinalInstCPack sep Sel R CA_ext CB_ext b_q b_w A_out ∧
              SwFinalInstCrossPack sep Sel C u δ A_in A_out) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine swFinal98_hP1A_v3_of_instPacks ?_
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨r_res, ρ_user, cut_extra, _, _, _, _, _, _, _, _, _, hP, hMk⟩ := hMidJ η_fill Qv hLift hEx
  exact ⟨r_res, ρ_user, cut_extra, hP.hr_pos, hP.hr_le, hP.hρ_pos, hP.hcut_pos, hMk⟩

end ConcreteMidJ02DAndRoot

#print axioms Poincare4DModern.Core.swFinal03_tighten_midJ02D_qvParams
#print axioms Poincare4DModern.Core.swFinal03_z_p_props
#print axioms Poincare4DModern.Core.swFinal03_sameBase_offset_and_pole_ne
#print axioms Poincare4DModern.Core.swFinal03_exists_sameBase_gaps_and_poleRooms
#print axioms Poincare4DModern.Core.swFinal03_shared_poleData_for_wire03B_midJ02D_and_seamBC
#print axioms Poincare4DModern.Core.swFinal03_exists_canonical_midJ02D_qvParams_and_08F2Good
#print axioms Poincare4DModern.Core.swFinal03_hP1A_v3_of_midJ02D_and_instPacks

end Poincare4DModern.Core
