import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_07A_ControlledDistinctBBTransfer4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_41_CarrierOnlyV3Assembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_03_Stage1AndStage2MeridianCaps4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha `V3B` — `Sub24Seal_03`: Multi-Crossing Star Rooms, Pre-Puncture Compression, Local-Patch Gluing & `V0Round1WitnessV2`+`V3B` Assembly
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_03_MultiCrossingV3BAssembly4D`)

Zero-overlap multi-crossing `V3B` assembly toolkit supporting `SwBBPush_01/02/03`, `Sub24_07B`,
`ChildALead_08`, `SwPosGenus_01`, `SwAlphaBody_01/02`, `SwV3BSub32_01`, and `SwRootWire_03`:

1. **Section 1 — Multi-Partner Controlled Star Open Rooms (`extra05E_r1BodyRadius η_fill`)**:
   - `sub24Seal_multiPartner_bodyRoom`: generalizes `Sub25BInj_07A.sub25BInj_bodyRadius_pair_and_stage1_nhd`
     from 1 partner to arbitrary `Fin m` touching partners (mixed A/B, distinct + self-hit!) inside
     ONE open `extra05E_r1BodyRadius η_fill` room `N`.
   - `sub24Seal_multiPartner_bodyRoom_with_donors`: extends the open `extra05E_r1BodyRadius η_fill`
     room `N` to also contain an arbitrary finite family of compact `stage4TwoRoundEta_v4`-small
     donor tori meeting the partner Stage-1 shells!
2. **Section 2 — Pre-Puncture Radial Compression Into `closedBall 0 R₁`**:
   - `sub24Seal_radialCompress_diffeo` & `sub24Seal_radialCompress_cap`: smoothly reparametrizes ANY
     `C : SmoothCap4D b` (fixing `∂D²` and preserving `Set.range framing`, `Set.range core`, `b.map`,
     `hseam_glue`, `hC_inj`, `hFiber_iff`, `hPath_clear`) so ALL punctures `(u j, δ j)` and ALL bad
     `b_B` patches inside `closedBall 0 R₀` (`R₀ < 1`) scale affinely into `closedBall 0 R₁` (e.g.
     `R₁ = 3 / 8 < 1 / 2`, making `{1 / 2 ≤ ‖u‖ < 1}` 100% `K_bB`-clear and satisfying `Sub24_07B`'s
     `‖u' j‖ + δ' j < 1 / 2` precondition unconditionally for any `G.r_col x < 1`!).
3. **Section 3 — Multi-Crossing Local-Patch Gluing for `V3B` `hPath_clear`**:
   - `sub24Seal_convexPatch_rayExit`: elementary 15-line convexity straight-ray exit from any
     point of `closedBall w r \ K` (`Convex ℝ K`) to `sphere w R` inside `closedBall w R \ K`
     (covers both non-separating 1D `b_B`-crossing segments `Γ_±` AND closed interior boxes `U_bad`!).
   - `sub24Seal_puncturedDisk_path_avoiding_disjoint_localPatches` &
     `sub24Seal_puncturedDisk_path_avoiding_convex_patches`: glues `g` punctures `(u, δ)` + `m`
     pairwise-disjoint interior bad patches `(w, r_bad, R_bad)` (each having a local 1-patch exit)
     into global path-connectivity of `{x | ‖x‖ < 1 ∧ (∀ j, δ j < ‖x - u j‖) ∧ x ∉ B_bad}`!
4. **Section 4 — Universal `V3B` Stage Invariant (`Sub24SealV3BStageClear`) & `V0Round1WitnessV2` Assembly**:
   - `Sub24SealV3BStageClear st K_bB ρ_out` (exact 4-field `V3B` invariant parameterized by `ρ_out`,
     matching `SwAlphaBodyV3BStageClear` at `ρ_out = 1 / 2` or `3 / 4`), plus `sub24Seal_v3bStageClear_mono`,
     `sub24Seal_v3bStageClear_of_v3`, and `sub24Seal_v3bStageClear_of_baseReparam` (transporting
     pre-reparam 4-field `V3B` through ANY 2D base reparametrization `ψ` fixing `{ρ_out ≤ ‖z‖}`!).
   - `sub24Seal_round1V2_of_stage2_and_carrier` & `sub24Seal_round1V2_of_carrier_resolution`:
     carrier-only `V0Round1WitnessV2` assembler (**ZERO `hOpen_bB`!**) working with both stock
     `CdxUltra25_40` and `Sub24_07B`'s `R_fix = 1 / 2` Stage-2 handoff, plus unconditional
     `Sub24SealV3BStageClear` on every `.localFill` Stage-2 branch!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private core_meets_stage from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_GuideDiameter4D

/-! ## Section 1: Multi-Partner Controlled Star Open Rooms (`extra05E_r1BodyRadius η_fill`) -/

section MultiPartnerRooms

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

local notation "I_par" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq

/-- Elementary weighted star-union diameter bound for a 1-Lipschitz control radius `R`:
if a hub `C₀` and arms `A j` (each meeting `C₀`) all have diameter `≤ c * R`, then
`C₀ ∪ ⋃ j, A j` has diameter `≤ (c + c * (1 + c) + c * (1 + c) ^ 2) * R`. -/
lemma sub24Seal_star_small_of_oneLip
    {M' : Type*} {r' : M' → HalfLine} {R : ControlRadius}
    (hR_lip : ∀ x y : HalfLine, |R x - R y| ≤ dist x y)
    {c c_out : ℝ} (hc0 : 0 < c) (hcout : 0 < c_out)
    (hbound : c + c * (1 + c) + c * (1 + c) ^ 2 ≤ c_out)
    {ι_a : Type*} {C₀ : Set M'} {A : ι_a → Set M'}
    (hC₀ : HasControlDiameter r' (ControlRadius.scale c hc0 R) C₀)
    (hA : ∀ j, HasControlDiameter r' (ControlRadius.scale c hc0 R) (A j))
    (hMeet : ∀ j, (C₀ ∩ A j).Nonempty) :
    HasControlDiameter r' (ControlRadius.scale c_out hcout R) (C₀ ∪ ⋃ j, A j) := by
  have h1c_pos : 0 < 1 + c := by linarith
  have hLipStep : ∀ a b : M', dist (r' a) (r' b) < c * R (r' a) →
      R (r' b) ≤ (1 + c) * R (r' a) := fun a b hlt => by
    have h1 := hR_lip (r' b) (r' a)
    rw [dist_comm] at h1
    have h2 : R (r' b) - R (r' a) ≤ dist (r' a) (r' b) := (abs_le.mp h1).2
    nlinarith
  have hc_le : c ≤ c_out := by nlinarith [sq_nonneg (1 + c)]
  have h2_le : c + c * (1 + c) ≤ c_out := by nlinarith [sq_nonneg (1 + c)]
  intro x hx y hy
  have hRx : 0 < R (r' x) := R.pos (r' x)
  change dist (r' x) (r' y) < c_out * R (r' x)
  rcases hx with hxC | hxU <;> rcases hy with hyC | hyU
  · have hxy : dist (r' x) (r' y) < c * R (r' x) := hC₀ x hxC y hyC
    nlinarith
  · rcases Set.mem_iUnion.mp hyU with ⟨j, hyj⟩
    rcases hMeet j with ⟨z, hzC, hzA⟩
    have hxz : dist (r' x) (r' z) < c * R (r' x) := hC₀ x hxC z hzC
    have hzy : dist (r' z) (r' y) < c * R (r' z) := hA j z hzA y hyj
    have hRz : R (r' z) ≤ (1 + c) * R (r' x) := hLipStep x z hxz
    have htri : dist (r' x) (r' y) ≤ dist (r' x) (r' z) + dist (r' z) (r' y) := dist_triangle _ _ _
    nlinarith
  · rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
    rcases hMeet i with ⟨z, hzC, hzA⟩
    have hxz : dist (r' x) (r' z) < c * R (r' x) := hA i x hxi z hzA
    have hzy : dist (r' z) (r' y) < c * R (r' z) := hC₀ z hzC y hyC
    have hRz : R (r' z) ≤ (1 + c) * R (r' x) := hLipStep x z hxz
    have htri : dist (r' x) (r' y) ≤ dist (r' x) (r' z) + dist (r' z) (r' y) := dist_triangle _ _ _
    nlinarith
  · rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
    rcases Set.mem_iUnion.mp hyU with ⟨j, hyj⟩
    rcases hMeet i with ⟨z₁, hz₁C, hz₁A⟩
    rcases hMeet j with ⟨z₂, hz₂C, hz₂A⟩
    have hxz₁ : dist (r' x) (r' z₁) < c * R (r' x) := hA i x hxi z₁ hz₁A
    have hRz₁ : R (r' z₁) ≤ (1 + c) * R (r' x) := hLipStep x z₁ hxz₁
    have hz₁₂ : dist (r' z₁) (r' z₂) < c * R (r' z₁) := hC₀ z₁ hz₁C z₂ hz₂C
    have hRz₂ : R (r' z₂) ≤ (1 + c) * R (r' z₁) := hLipStep z₁ z₂ hz₁₂
    have hz₂y : dist (r' z₂) (r' y) < c * R (r' z₂) := hA j z₂ hz₂A y hyj
    have hRz₂' : R (r' z₂) ≤ (1 + c) ^ 2 * R (r' x) := by nlinarith
    have htri : dist (r' x) (r' y) ≤ dist (r' x) (r' z₁) + dist (r' z₁) (r' z₂) + dist (r' z₂) (r' y) := by
      linarith [dist_triangle (r' x) (r' z₁) (r' y), dist_triangle (r' z₁) (r' z₂) (r' y)]
    nlinarith

/-- **Multi-Partner Controlled Star Open Room (`sub24Seal_multiPartner_bodyRoom`)**:
For ANY branch `x` and ANY finite family of touching partner branches `y : Fin m → I_par`
(mixing distinct `y i ≠ x` and self-hit `y i = x`, A and B!), produces ONE open room `N`
with `HasControlDiameter r (extra05E_r1BodyRadius η_fill) N` covering `G.C x`, every `G.C (y i)`
core, and every partner Stage-1 thickening `(S1.T (y i).1)`! -/
theorem sub24Seal_multiPartner_bodyRoom
    (x : I_par) {m : ℕ} (y : Fin m → I_par)
    (hmeet : ∀ i : Fin m, (Set.range (G.C x).disc.framing ∩ Set.range (G.C (y i)).disc.core).Nonempty) :
    ∃ N : Set M, IsOpen N ∧
      Set.range (G.C x).disc.framing ∪
        (⋃ i : Fin m, Set.range (G.C (y i)).disc.core ∪ (S1.T (y i).1).stage.toThickened.thickening) ⊆ N ∧
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) N := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have hInit (w : I_par) : HasControlDiameter r (extra05_r1WhitRadius η_fill)
      (Set.range (s2bInitCap sep w).disc.framing) := by
    rcases w with ⟨k, ⟨j | j, h⟩⟩
    · exact (sep.hCpar_small k j h).1
    · exact (sep.hCpar_small k j h).2
  have hCx : HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range (G.C x).disc.framing) :=
    (hInit x).mono (G.sub x)
  have hDy : ∀ i : Fin m, HasControlDiameter r (extra05_r1WhitRadius η_fill)
      (Set.range (G.C (y i)).disc.core) := fun i =>
    (hInit (y i)).mono ((G.C (y i)).disc.range_core_subset.trans (G.sub (y i)))
  have hStage : ∀ i : Fin m, HasControlDiameter r (stage4TwoRoundEta_v4 η_fill)
      (S1.T (y i).1).stage.toThickened.thickening := fun i =>
    hasControlDiameter_mono_radius (extra05E_capSep_twoRoundEta_le η_fill) (S1.stage1_small_capSep (y i).1)
  have hTot : HasControlDiameter r (extra05E_r1BodyRadius η_fill)
      (Set.range (G.C x).disc.framing ∪
        ⋃ i : Fin m, (Set.range (G.C (y i)).disc.core ∪ (S1.T (y i).1).stage.toThickened.thickening)) :=
    extra05E_sub25_bodyCarrier_small η_fill hCx hDy hStage hmeet
      (fun i => core_meets_stage (G := G) (y i)) Subset.rfl
  have hCpt : IsCompact
      (Set.range (G.C x).disc.framing ∪
        ⋃ i : Fin m, (Set.range (G.C (y i)).disc.core ∪ (S1.T (y i).1).stage.toThickened.thickening)) :=
    (isCompact_range (G.C x).disc.framing.continuous).union <|
      isCompact_iUnion fun i =>
        (isCompact_range (G.C (y i)).disc.core.continuous).union
          (S1.T (y i).1).stage.toThickened.isCompact_thickening
  exact s2b_exists_open_nhd_controlDiam P.continuous_r hCpt hTot

/-- **Multi-Partner + Multi-Donor Controlled Star Open Room (`sub24Seal_multiPartner_bodyRoom_with_donors`)**:
Extends `sub24Seal_multiPartner_bodyRoom` to simultaneously include any finite family of compact
`stage4TwoRoundEta_v4`-small donor sets `D : Fin d → Set M` (e.g. double thinned reserved Prop. 16.2
donors `D_{p,±}` meeting the partner Stage-1 shells `(S1.T (y (arm j)).1)` at their retained poles),
all inside ONE open `extra05E_r1BodyRadius η_fill` room `N`! -/
theorem sub24Seal_multiPartner_bodyRoom_with_donors
    (x : I_par) {m d : ℕ} (y : Fin m → I_par)
    (hmeet : ∀ i : Fin m, (Set.range (G.C x).disc.framing ∩ Set.range (G.C (y i)).disc.core).Nonempty)
    (arm : Fin d → Fin m) (D : Fin d → Set M)
    (hD_cpt : ∀ j : Fin d, IsCompact (D j))
    (hD_small : ∀ j : Fin d, HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (D j))
    (hD_meet : ∀ j : Fin d, ((S1.T (y (arm j)).1).stage.toThickened.thickening ∩ D j).Nonempty) :
    ∃ N : Set M, IsOpen N ∧
      Set.range (G.C x).disc.framing ∪
        (⋃ i : Fin m, Set.range (G.C (y i)).disc.core ∪ (S1.T (y i).1).stage.toThickened.thickening) ∪
        (⋃ j : Fin d, D j) ⊆ N ∧
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) N := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let R_sub : ControlRadius := chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega)
  have hRsub_lip : ∀ a b : HalfLine, |R_sub a - R_sub b| ≤ dist a b :=
    chainControlRadius_one_lipschitz _ (by omega)
  have hInit (w : I_par) : HasControlDiameter r (extra05_r1WhitRadius η_fill)
      (Set.range (s2bInitCap sep w).disc.framing) := by
    rcases w with ⟨k, ⟨j | j, h⟩⟩
    · exact (sep.hCpar_small k j h).1
    · exact (sep.hCpar_small k j h).2
  have hCx : HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range (G.C x).disc.framing) :=
    (hInit x).mono (G.sub x)
  have hCx_sub : HasControlDiameter r R_sub (Set.range (G.C x).disc.framing) :=
    hasControlDiameter_mono_radius (fun t => by
      rw [extra05E_r1Whit_eq_twoThirds_chain3_body η_fill t]; linarith [R_sub.pos t]) hCx
  let S_ext (i : Fin m) : Set M :=
    (S1.T (y i).1).stage.toThickened.thickening ∪ ⋃ j : {j : Fin d // arm j = i}, D j.1
  have hSext_small (i : Fin m) :
      HasControlDiameter r (ControlRadius.scale (1 / 100) (by norm_num) R_sub) (S_ext i) := by
    have hS1_c : HasControlDiameter r (ControlRadius.scale (1 / 1000) (by norm_num) R_sub)
        (S1.T (y i).1).stage.toThickened.thickening :=
      hasControlDiameter_mono_radius
        (fun t => (extra05E_capSep_twoRoundEta_le η_fill t).trans
          (extra05E_twoRoundEta_le_thousandth_chain3_body η_fill t))
        (S1.stage1_small_capSep (y i).1)
    have hDj_c : ∀ j : {j : Fin d // arm j = i},
        HasControlDiameter r (ControlRadius.scale (1 / 1000) (by norm_num) R_sub) (D j.1) := fun j =>
      hasControlDiameter_mono_radius (extra05E_twoRoundEta_le_thousandth_chain3_body η_fill) (hD_small j.1)
    refine sub24Seal_star_small_of_oneLip hRsub_lip (c := 1 / 1000) (c_out := 1 / 100)
      (by norm_num) (by norm_num) (by norm_num) hS1_c hDj_c ?_
    rintro ⟨j, rfl⟩
    exact hD_meet j
  have hArm (i : Fin m) :
      HasControlDiameter r R_sub (Set.range (G.C (y i)).disc.core ∪ S_ext i) :=
    extra05E_hasControlDiameter_union_weighted hRsub_lip (c₁ := 2 / 3) (c₂ := 1 / 100)
      (by norm_num) (by norm_num)
      (fun t => le_of_eq (extra05E_r1Whit_eq_twoThirds_chain3_body η_fill t))
      (fun _ => le_rfl)
      (by norm_num)
      ((hInit (y i)).mono ((G.C (y i)).disc.range_core_subset.trans (G.sub (y i))))
      (hSext_small i)
      (by rcases core_meets_stage (G := G) (y i) with ⟨z, hzC, hzS⟩; exact ⟨z, hzC, Or.inl hzS⟩)
  have hStar : HasControlDiameter r (extra05E_r1BodyRadius η_fill)
      (Set.range (G.C x).disc.framing ∪ ⋃ i : Fin m, (Set.range (G.C (y i)).disc.core ∪ S_ext i)) :=
    hasControlDiameter_star_union hCx_sub hArm fun i => by
      rcases hmeet i with ⟨z, hzC, hzT⟩
      exact ⟨z, hzC, Or.inl hzT⟩
  have hSub :
      Set.range (G.C x).disc.framing ∪
        (⋃ i : Fin m, Set.range (G.C (y i)).disc.core ∪ (S1.T (y i).1).stage.toThickened.thickening) ∪
        (⋃ j : Fin d, D j) ⊆
      Set.range (G.C x).disc.framing ∪ ⋃ i : Fin m, (Set.range (G.C (y i)).disc.core ∪ S_ext i) := by
    refine union_subset (union_subset subset_union_left ?_) ?_
    · refine (iUnion_mono fun i => union_subset_union Subset.rfl subset_union_left).trans subset_union_right
    · refine (iUnion_subset fun j => ?_).trans subset_union_right
      intro z hz
      exact mem_iUnion.mpr ⟨arm j, Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j, rfl⟩, hz⟩))⟩
  have hCpt : IsCompact
      (Set.range (G.C x).disc.framing ∪
        (⋃ i : Fin m, Set.range (G.C (y i)).disc.core ∪ (S1.T (y i).1).stage.toThickened.thickening) ∪
        (⋃ j : Fin d, D j)) :=
    ((isCompact_range (G.C x).disc.framing.continuous).union <|
      isCompact_iUnion fun i =>
        (isCompact_range (G.C (y i)).disc.core.continuous).union
          (S1.T (y i).1).stage.toThickened.isCompact_thickening).union
      (isCompact_iUnion hD_cpt)
  exact s2b_exists_open_nhd_controlDiam P.continuous_r hCpt (hStar.mono hSub)

end MultiPartnerRooms

/-! ## Section 2: Pre-Puncture Radial Compression Into `closedBall 0 R₁` -/

section RadialCompression

/-- **2D Radial Compression Diffeomorphism (`sub24Seal_radialCompress_diffeo`)**:
Given any `0 < R₀ < 1` and `0 < R₁ < 1` (e.g. `R₀ = (1 + G.r_col x) / 2`, `R₁ = 3 / 8 < 1 / 2`),
produces a global `SmoothEucDiffeo 2` fixing `{1 - (1 - max R₀ R₁) / 8 ≤ ‖z‖}` pointwise,
preserving `ClosedD2` and `OpenD2`, and acting as exact affine scaling `z ↦ (R₀ / R₁) • z` on
`closedBall 0 R₁` (mapping `closedBall 0 R₁` onto `closedBall 0 R₀`)! -/
theorem sub24Seal_radialCompress_diffeo
    {R₀ R₁ : ℝ} (hR₀0 : 0 < R₀) (hR₀1 : R₀ < 1) (hR₁0 : 0 < R₁) (hR₁1 : R₁ < 1) :
    ∃ ψ : SmoothEucDiffeo 2,
      (∀ z : Euc 2, 1 - (1 - max R₀ R₁) / 8 ≤ ‖z‖ → ψ.toEquiv z = z) ∧
      (∀ z : Euc 2, ‖ψ.toEquiv z‖ ≤ 1 ↔ ‖z‖ ≤ 1) ∧
      (∀ z : Euc 2, ‖ψ.toEquiv z‖ < 1 ↔ ‖z‖ < 1) ∧
      (∀ z : Euc 2, ‖z‖ ≤ R₁ → ψ.toEquiv z = (R₀ / R₁) • z) ∧
      (∀ y : Euc 2, ‖y‖ ≤ R₀ → ψ.toEquiv.symm y = (R₁ / R₀) • y) ∧
      (∀ z : Euc 2, ‖ψ.toEquiv z‖ ≤ R₀ ↔ ‖z‖ ≤ R₁) ∧
      (∀ z : Euc 2, ‖ψ.toEquiv z‖ < R₀ ↔ ‖z‖ < R₁) := by
  let η : ℝ := (1 - max R₀ R₁) / 2
  have hmax1 : max R₀ R₁ < 1 := max_lt hR₀1 hR₁1
  have hmax0 : 0 < max R₀ R₁ := lt_max_of_lt_left hR₀0
  have hη0 : 0 < η := by dsimp only [η]; linarith
  have hη1 : η < 1 := by dsimp only [η]; linarith
  have hR₀_in : ∀ _ : Fin 1, ‖(0 : Euc 2)‖ + R₀ < 1 - η := fun _ => by
    rw [norm_zero, zero_add]; dsimp only [η]; linarith [le_max_left R₀ R₁]
  have hR₁_in : ∀ _ : Fin 1, ‖(0 : Euc 2)‖ + R₁ < 1 - η := fun _ => by
    rw [norm_zero, zero_add]; dsimp only [η]; linarith [le_max_right R₀ R₁]
  have hEmptyPw : ∀ r : Fin 1 → ℝ, Pairwise fun j₁ j₂ : Fin 1 => r j₁ + r j₂ < ‖(0 : Euc 2) - 0‖ :=
    fun _ j₁ j₂ hne => (hne (Subsingleton.elim j₁ j₂)).elim
  obtain ⟨ψ, hψ_fix, hψ_map⟩ := exists_2d_disc_moving_diffeo (m := 1) hη0 hη1
    (fun _ => 0) (fun _ => 0) (fun _ => R₀) (fun _ => R₁)
    (fun _ => hR₀0) (fun _ => hR₁0) hR₀_in hR₁_in (hEmptyPw _) (hEmptyPw _)
  have hfix' : ∀ z : Euc 2, 1 - (1 - max R₀ R₁) / 8 ≤ ‖z‖ → ψ.toEquiv z = z := fun z hz =>
    hψ_fix z (by dsimp only [η]; linarith)
  have hlin : ∀ z : Euc 2, ‖z‖ ≤ R₁ → ψ.toEquiv z = (R₀ / R₁) • z := fun z hz => by
    let w : Euc 2 := R₁⁻¹ • z
    have hw : ‖w‖ ≤ 1 := by
      dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₁0.le)]
      exact (inv_mul_le_iff₀ hR₁0).mpr (by linarith)
    have hmap := hψ_map 0 w hw
    simp only [zero_add, w, smul_smul] at hmap
    rw [mul_inv_cancel₀ hR₁0.ne', one_smul] at hmap
    rwa [div_eq_mul_inv]
  have hlin_inv : ∀ y : Euc 2, ‖y‖ ≤ R₀ → ψ.toEquiv.symm y = (R₁ / R₀) • y := fun y hy => by
    have hz_le : ‖(R₁ / R₀) • y‖ ≤ R₁ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR₁0.le hR₀0.le),
        div_mul_eq_mul_div, div_le_iff₀ hR₀0]
      nlinarith
    have hfw : ψ.toEquiv ((R₁ / R₀) • y) = y := by
      rw [hlin _ hz_le, smul_smul, div_mul_div_cancel₀ hR₁0.ne', div_self hR₀0.ne', one_smul]
    exact ψ.toEquiv.injective ((ψ.toEquiv.apply_symm_apply y).trans hfw.symm)
  have hle1 : ∀ z : Euc 2, ‖ψ.toEquiv z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := fun z => by
    constructor <;> intro h
    · by_contra hgt; push Not at hgt
      have hf := hfix' z (by linarith); rw [hf] at h; linarith
    · by_contra hgt; push Not at hgt
      have hf := hfix' (ψ.toEquiv z) (by linarith)
      have hz := ψ.toEquiv.injective hf; rw [hz] at hgt; linarith
  have hlt1 : ∀ z : Euc 2, ‖ψ.toEquiv z‖ < 1 ↔ ‖z‖ < 1 := fun z => by
    constructor <;> intro h
    · by_contra hge; push Not at hge
      have hf := hfix' z (by linarith); rw [hf] at h; linarith
    · by_contra hge; push Not at hge
      have hf := hfix' (ψ.toEquiv z) (by linarith)
      have hz := ψ.toEquiv.injective hf; rw [hz] at hge; linarith
  have hleR : ∀ z : Euc 2, ‖ψ.toEquiv z‖ ≤ R₀ ↔ ‖z‖ ≤ R₁ := fun z => by
    constructor
    · intro h
      have hsym := hlin_inv (ψ.toEquiv z) h
      rw [ψ.toEquiv.symm_apply_apply] at hsym
      rw [hsym, norm_smul, Real.norm_of_nonneg (div_nonneg hR₁0.le hR₀0.le),
        div_mul_eq_mul_div, div_le_iff₀ hR₀0]
      nlinarith
    · intro h
      rw [hlin z h, norm_smul, Real.norm_of_nonneg (div_nonneg hR₀0.le hR₁0.le),
        div_mul_eq_mul_div, div_le_iff₀ hR₁0]
      nlinarith
  have hltR : ∀ z : Euc 2, ‖ψ.toEquiv z‖ < R₀ ↔ ‖z‖ < R₁ := fun z => by
    constructor
    · intro h
      have hsym := hlin_inv (ψ.toEquiv z) h.le
      rw [ψ.toEquiv.symm_apply_apply] at hsym
      rw [hsym, norm_smul, Real.norm_of_nonneg (div_nonneg hR₁0.le hR₀0.le),
        div_mul_eq_mul_div, div_lt_iff₀ hR₀0]
      nlinarith
    · intro h
      rw [hlin z h.le, norm_smul, Real.norm_of_nonneg (div_nonneg hR₀0.le hR₁0.le),
        div_mul_eq_mul_div, div_lt_iff₀ hR₁0]
      nlinarith
  exact ⟨ψ, hfix', hle1, hlt1, hlin, hlin_inv, hleR, hltR⟩

/-- **Pre-Puncture Radial Compression of `SmoothCap4D b` (`sub24Seal_radialCompress_cap`)**:
Reparametrizes ANY `C : SmoothCap4D b` by `ψ × id` (`sub24Seal_radialCompress_diffeo`) so that:
- `C'` has identical `Set.range framing`, `Set.range core`, `b.map`, and `openCap` image,
- `C'.disc.extMap (u, v) = C.disc.extMap (ψ u, v)` identically,
- every puncture `closedBall (u j) (δ j) ⊆ closedBall 0 R₀` pulls back to an exact scaled round
  ball `closedBall ((R₁ / R₀) • u j) ((R₁ / R₀) * δ j) ⊆ closedBall 0 R₁` with identical seam map,
- if `C` clears `K_bB` on `{R₀ ≤ ‖y‖ < 1} × ClosedD2`, then `C'` clears `K_bB` on ALL of
  `{R₁ ≤ ‖x‖ < 1} × ClosedD2` (e.g. `{1 / 2 ≤ ‖x‖ < 1}` for `R₁ ≤ 1 / 2`!). -/
theorem sub24Seal_radialCompress_cap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b)
    {R₀ R₁ : ℝ} (hR₀0 : 0 < R₀) (hR₀1 : R₀ < 1) (hR₁0 : 0 < R₁) (hR₁1 : R₁ < 1) :
    ∃ (ψ : SmoothEucDiffeo 2) (C' : SmoothCap4D b),
      (∀ z : Euc4, C'.disc.extMap z =
        C.disc.extMap (euc2ProdToEuc4 (ψ.toEquiv (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))) ∧
      (∀ z : Euc 2, ‖ψ.toEquiv z‖ ≤ 1 ↔ ‖z‖ ≤ 1) ∧
      (∀ z : Euc 2, ‖ψ.toEquiv z‖ < 1 ↔ ‖z‖ < 1) ∧
      (∀ z : Euc 2, ‖z‖ ≤ R₁ → ψ.toEquiv z = (R₀ / R₁) • z) ∧
      (∀ z : Euc 2, ‖ψ.toEquiv z‖ < R₀ ↔ ‖z‖ < R₁) ∧
      Set.range C'.disc.framing = Set.range C.disc.framing ∧
      Set.range C'.disc.core = Set.range C.disc.core ∧
      (∀ (u : Euc 2) (δ : ℝ), 0 < δ → ‖u‖ + δ ≤ R₀ →
        let u' : Euc 2 := (R₁ / R₀) • u
        let δ' : ℝ := (R₁ / R₀) * δ
        ‖u'‖ + δ' ≤ R₁ ∧
        (∀ w : Euc 2, ‖w‖ ≤ 1 → ψ.toEquiv (u' + δ' • w) = u + δ • w) ∧
        (∀ z : Euc 2, ‖ψ.toEquiv z - u‖ < δ ↔ ‖z - u'‖ < δ') ∧
        (∀ z : Euc 2, ‖ψ.toEquiv z - u‖ = δ ↔ ‖z - u'‖ = δ') ∧
        (∀ z : Euc 2, ‖ψ.toEquiv z - u‖ ≤ δ ↔ ‖z - u'‖ ≤ δ')) := by
  obtain ⟨ψ, hfix, hle1, hlt1, hlin, hlin_inv, hleR, hltR⟩ :=
    sub24Seal_radialCompress_diffeo hR₀0 hR₀1 hR₁0 hR₁1
  let Ψ4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (ψ.toEquiv (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let Ψ4Inv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (ψ.toEquiv.symm (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hΨ4_cd : ContDiff ℝ ∞ Ψ4 :=
    euc2ProdToEuc4CLM.contDiff.comp ((ψ.contDiff_toFun.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have hΨ4Inv_cd : ContDiff ℝ ∞ Ψ4Inv :=
    euc2ProdToEuc4CLM.contDiff.comp ((ψ.contDiff_invFun.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have hΨ4_left : ∀ z, Ψ4Inv (Ψ4 z) = z := fun z => by
    dsimp only [Ψ4Inv, Ψ4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, ψ.toEquiv.symm_apply_apply]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hΨ4_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ Ψ4 z) := fun z => by
    have h1 := (hΨ4_cd.differentiable (by simp)) z
    have h2 := (hΨ4Inv_cd.differentiable (by simp)) (Ψ4 z)
    have hcomp : fderiv ℝ Ψ4Inv (Ψ4 z) ∘L fderiv ℝ Ψ4 z = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z h2 h1]
      have hId : (Ψ4Inv ∘ Ψ4) = id := funext hΨ4_left
      rw [hId, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ Ψ4 z) := fun w₁ w₂ hw => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w₁) hcomp
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w₂) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hw, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let hStd : StandardHandle → StandardHandle := fun p =>
    (⟨ψ.toEquiv p.1.1, mem_closedBall_zero_iff.mpr ((hle1 _).mpr (mem_closedBall_zero_iff.mp p.1.2))⟩, p.2)
  let hStdInv : StandardHandle → StandardHandle := fun p =>
    (⟨ψ.toEquiv.symm p.1.1, mem_closedBall_zero_iff.mpr ((hle1 _).mp (by
      rw [ψ.toEquiv.apply_symm_apply]; exact mem_closedBall_zero_iff.mp p.1.2))⟩, p.2)
  have hStd_cont : Continuous hStd :=
    (Continuous.subtype_mk (ψ.contDiff_toFun.continuous.comp (continuous_subtype_val.comp continuous_fst)) _).prodMk
      continuous_snd
  have hStd_inj : Function.Injective hStd := fun p₁ p₂ hEq => by
    apply Prod.ext
    · exact Subtype.ext (ψ.toEquiv.injective (congrArg (fun q : StandardHandle => (q.1 : Euc 2)) hEq))
    · simpa [hStd] using congrArg Prod.snd hEq
  have hStd_right : ∀ q : StandardHandle, hStd (hStdInv q) = q := fun q => by
    apply Prod.ext
    · exact Subtype.ext (ψ.toEquiv.apply_symm_apply q.1.1)
    · rfl
  let hStdC : C(StandardHandle, StandardHandle) := ⟨hStd, hStd_cont⟩
  let W' : CInfFramedDisc b :=
    { framing := C.disc.framing.comp hStdC
      agrees_boundary := fun p => by
        have hp1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
        have hfixp : ψ.toEquiv p.1.1 = p.1.1 := hfix p.1.1 (by linarith [max_lt hR₀1 hR₁1])
        have hEq : hStd p.1 = p.1 := Prod.ext (Subtype.ext hfixp) rfl
        change C.disc.framing (hStd p.1) = b.map p
        rw [hEq, C.disc.agrees_boundary p]
      disjoint_K := C.disc.disjoint_K.mono_left (by
        rintro _ ⟨p, rfl⟩; exact ⟨hStd p, rfl⟩)
      locally_injective := fun p => by
        obtain ⟨U, hU_nhds, hU_inj⟩ := C.disc.locally_injective (hStd p)
        refine ⟨hStd ⁻¹' U, hStd_cont.continuousAt.preimage_mem_nhds hU_nhds,
          fun a ha b hb hEq => hStd_inj (hU_inj ha hb hEq)⟩
      extMap := C.disc.extMap ∘ Ψ4
      contMDiff_extMap := C.disc.contMDiff_extMap.comp hΨ4_cd.contMDiff
      extMap_eq := fun p => by
        change C.disc.extMap (Ψ4 (handleToEuc4 p)) = C.disc.framing (hStd p)
        have hΨp : Ψ4 (handleToEuc4 p) = handleToEuc4 (hStd p) := by
          simp [Ψ4, handleToEuc4, hStd]
        rw [hΨp, C.disc.extMap_eq (hStd p)] }
  have hW'_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (W'.extMap (handleToEuc4 p)) ∘ W'.extMap) (handleToEuc4 p)) := fun p => by
    have hΨp : Ψ4 (handleToEuc4 p) = handleToEuc4 (hStd p) := by
      simp [Ψ4, handleToEuc4, hStd]
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (Ψ4 (handleToEuc4 p))) ∘ C.disc.extMap)
        (Ψ4 (handleToEuc4 p)) := by
      have hcd := C.disc.contMDiff_extMap.contMDiffAt (x := Ψ4 (handleToEuc4 p))
      have hch := (contMDiffAt_iff.mp hcd).2
      simpa [modelWithCornersSelf_coe, Function.comp_def] using
        (hch.differentiableWithinAt (by simp)).differentiableAt (by simp [modelWithCornersSelf_coe])
    have h2 : DifferentiableAt ℝ Ψ4 (handleToEuc4 p) := (hΨ4_cd.differentiable (by simp)) (handleToEuc4 p)
    have hcomp : fderiv ℝ (chartAt Euc4 (W'.extMap (handleToEuc4 p)) ∘ W'.extMap) (handleToEuc4 p) =
        fderiv ℝ (chartAt Euc4 (C.disc.extMap (Ψ4 (handleToEuc4 p))) ∘ C.disc.extMap) (Ψ4 (handleToEuc4 p)) ∘L
          fderiv ℝ Ψ4 (handleToEuc4 p) :=
      fderiv_comp (handleToEuc4 p) h1 h2
    rw [hcomp, hΨp]
    exact (C.bij_fderiv (hStd p)).comp (hΨ4_bij (handleToEuc4 p))
  let C' : SmoothCap4D b :=
    { disc := W'
      bij_fderiv := hW'_bij
      open_disj_bdy := C.open_disj_bdy.mono_left (by
        rintro _ ⟨p, hp, rfl⟩
        exact ⟨hStd p, mem_ball_zero_iff.mpr ((hlt1 _).mpr (mem_ball_zero_iff.mp hp)), rfl⟩) }
  have hRangeFram : Set.range C'.disc.framing = Set.range C.disc.framing := by
    ext y; constructor
    · rintro ⟨p, rfl⟩; exact ⟨hStd p, rfl⟩
    · rintro ⟨q, rfl⟩; exact ⟨hStdInv q, by change C.disc.framing (hStd (hStdInv q)) = _; rw [hStd_right q]⟩
  have hRangeCore : Set.range C'.disc.core = Set.range C.disc.core := by
    ext y; constructor
    · rintro ⟨u, rfl⟩
      exact ⟨⟨ψ.toEquiv u.1, mem_closedBall_zero_iff.mpr ((hle1 _).mpr (mem_closedBall_zero_iff.mp u.2))⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      let u : ClosedD2 := ⟨ψ.toEquiv.symm v.1, mem_closedBall_zero_iff.mpr ((hle1 _).mp (by
        rw [ψ.toEquiv.apply_symm_apply]; exact mem_closedBall_zero_iff.mp v.2))⟩
      refine ⟨u, ?_⟩
      change C.disc.framing (hStd (u, ⟨0, _⟩)) = C.disc.framing (v, ⟨0, _⟩)
      congr 1; apply Prod.ext
      · exact Subtype.ext (ψ.toEquiv.apply_symm_apply v.1)
      · rfl
  refine ⟨ψ, C', fun _ => rfl, hle1, hlt1, hlin, hltR, hRangeFram, hRangeCore, ?_⟩
  intro u δ hδ0 hu_le
  dsimp only
  have hratio_pos : 0 < R₁ / R₀ := div_pos hR₁0 hR₀0
  have hu'_le : ‖(R₁ / R₀) • u‖ + (R₁ / R₀) * δ ≤ R₁ := by
    rw [norm_smul, Real.norm_of_nonneg hratio_pos.le, ← mul_add, div_mul_eq_mul_div, div_le_iff₀ hR₀0]
    nlinarith
  have hmap_ball : ∀ w : Euc 2, ‖w‖ ≤ 1 →
      ψ.toEquiv ((R₁ / R₀) • u + ((R₁ / R₀) * δ) • w) = u + δ • w := fun w hw => by
    have hnorm : ‖(R₁ / R₀) • u + ((R₁ / R₀) * δ) • w‖ ≤ R₁ := by
      have h2 : ‖((R₁ / R₀) * δ) • w‖ = ((R₁ / R₀) * δ) * ‖w‖ := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hratio_pos.le hδ0.le)]
      calc ‖(R₁ / R₀) • u + ((R₁ / R₀) * δ) • w‖
          ≤ ‖(R₁ / R₀) • u‖ + ‖((R₁ / R₀) * δ) • w‖ := norm_add_le _ _
        _ = ‖(R₁ / R₀) • u‖ + ((R₁ / R₀) * δ) * ‖w‖ := by rw [h2]
        _ ≤ ‖(R₁ / R₀) • u‖ + (R₁ / R₀) * δ := by
            nlinarith [mul_nonneg hratio_pos.le hδ0.le]
        _ ≤ R₁ := hu'_le
    rw [hlin _ hnorm, smul_add, smul_smul, smul_smul,
      div_mul_div_cancel₀ hR₁0.ne', div_self hR₀0.ne', one_smul,
      show (R₀ / R₁) * ((R₁ / R₀) * δ) = δ by field_simp [hR₀0.ne', hR₁0.ne']]
  have hlt_ball : ∀ z : Euc 2, ‖ψ.toEquiv z - u‖ < δ ↔ ‖z - (R₁ / R₀) • u‖ < (R₁ / R₀) * δ := fun z => by
    constructor
    · intro h
      have hψz_le : ‖ψ.toEquiv z‖ ≤ R₀ := by
        have htri : ‖ψ.toEquiv z‖ ≤ ‖ψ.toEquiv z - u‖ + ‖u‖ := by
          calc ‖ψ.toEquiv z‖ = ‖(ψ.toEquiv z - u) + u‖ := by abel_nf
            _ ≤ _ := norm_add_le _ _
        linarith
      have hz_eq : z = (R₁ / R₀) • ψ.toEquiv z :=
        (ψ.toEquiv.symm_apply_apply z).symm.trans (hlin_inv _ hψz_le)
      rw [hz_eq, ← smul_sub, norm_smul, Real.norm_of_nonneg hratio_pos.le]
      exact mul_lt_mul_of_pos_left h hratio_pos
    · intro h
      have hz_le : ‖z‖ ≤ R₁ := by
        have htri : ‖z‖ ≤ ‖z - (R₁ / R₀) • u‖ + ‖(R₁ / R₀) • u‖ := by
          calc ‖z‖ = ‖(z - (R₁ / R₀) • u) + (R₁ / R₀) • u‖ := by abel_nf
            _ ≤ _ := norm_add_le _ _
        linarith
      rw [hlin z hz_le]
      have hsub : (R₀ / R₁) • z - u = (R₀ / R₁) • (z - (R₁ / R₀) • u) := by
        rw [smul_sub, smul_smul, div_mul_div_cancel₀ hR₁0.ne', div_self hR₀0.ne', one_smul]
      rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg hR₀0.le hR₁0.le)]
      have hmul := mul_lt_mul_of_pos_left h (div_pos hR₀0 hR₁0)
      rwa [show (R₀ / R₁) * ((R₁ / R₀) * δ) = δ by field_simp [hR₀0.ne', hR₁0.ne']] at hmul
  have heq_ball : ∀ z : Euc 2, ‖ψ.toEquiv z - u‖ = δ ↔ ‖z - (R₁ / R₀) • u‖ = (R₁ / R₀) * δ := fun z => by
    constructor
    · intro h
      have hψz_le : ‖ψ.toEquiv z‖ ≤ R₀ := by
        have htri : ‖ψ.toEquiv z‖ ≤ ‖ψ.toEquiv z - u‖ + ‖u‖ := by
          calc ‖ψ.toEquiv z‖ = ‖(ψ.toEquiv z - u) + u‖ := by abel_nf
            _ ≤ _ := norm_add_le _ _
        linarith
      have hz_eq : z = (R₁ / R₀) • ψ.toEquiv z :=
        (ψ.toEquiv.symm_apply_apply z).symm.trans (hlin_inv _ hψz_le)
      rw [hz_eq, ← smul_sub, norm_smul, Real.norm_of_nonneg hratio_pos.le, h]
    · intro h
      have hz_le : ‖z‖ ≤ R₁ := by
        have htri : ‖z‖ ≤ ‖z - (R₁ / R₀) • u‖ + ‖(R₁ / R₀) • u‖ := by
          calc ‖z‖ = ‖(z - (R₁ / R₀) • u) + (R₁ / R₀) • u‖ := by abel_nf
            _ ≤ _ := norm_add_le _ _
        linarith
      rw [hlin z hz_le]
      have hsub : (R₀ / R₁) • z - u = (R₀ / R₁) • (z - (R₁ / R₀) • u) := by
        rw [smul_sub, smul_smul, div_mul_div_cancel₀ hR₁0.ne', div_self hR₀0.ne', one_smul]
      rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg hR₀0.le hR₁0.le), h]
      field_simp [hR₀0.ne', hR₁0.ne']
  have hle_ball : ∀ z : Euc 2, ‖ψ.toEquiv z - u‖ ≤ δ ↔ ‖z - (R₁ / R₀) • u‖ ≤ (R₁ / R₀) * δ := fun z => by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hlt_ball z, heq_ball z]
  exact ⟨hu'_le, hmap_ball, hlt_ball, heq_ball, hle_ball⟩

end RadialCompression

/-! ## Section 3: Multi-Crossing Local-Patch Gluing for `V3B` `hPath_clear` -/

section MultiCrossingPatchGlue

/-- **Elementary Convex-Patch Straight-Ray Exit (`sub24Seal_convexPatch_rayExit`)**:
For ANY convex set `K ⊆ Euc 2` (in particular a closed 1D `b_B`-crossing segment `Γ_±` OR a
closed interior box `U_bad`) and ANY `0 < r < R`, every point `x ∈ closedBall w r \ K` connects
by a straight segment inside `closedBall w R \ K` to an exit point `x_ex` on `sphere w R`
(`r < ‖x_ex - w‖ ∧ ‖x_ex - w‖ ≤ R`)! -/
theorem sub24Seal_convexPatch_rayExit
    {w : Euc 2} {r R : ℝ} (hr0 : 0 < r) (hrR : r < R)
    {K : Set (Euc 2)} (hK_conv : Convex ℝ K)
    {x : Euc 2} (hx_in : x ∈ Metric.closedBall w r) (hx_not : x ∉ K) :
    ∃ (x_ex : Euc 2) (γ : C(unitInterval, Euc 2)),
      γ 0 = x ∧ γ 1 = x_ex ∧
      r < ‖x_ex - w‖ ∧ ‖x_ex - w‖ ≤ R ∧
      ∀ s : unitInterval, ‖γ s - w‖ ≤ R ∧ γ s ∉ K := by
  have hx_dist : ‖x - w‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx_in
  by_cases hKne : K.Nonempty
  · rcases hKne with ⟨p, hpK⟩
    have hxp : x ≠ p := fun h => hx_not (h ▸ hpK)
    let v : Euc 2 := x - p
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxp)
    let T : ℝ := (R + r) / ‖v‖ + 1
    have hR_pos : 0 < R := lt_trans hr0 hrR
    have hT_pos : 0 < T := by dsimp only [T]; positivity
    let f : ℝ → ℝ := fun t => ‖(x + t • v) - w‖
    have hf_cont : Continuous f :=
      ((continuous_const.add (continuous_id.smul continuous_const)).sub continuous_const).norm
    have hf0 : f 0 ≤ R := by
      change ‖(x + (0 : ℝ) • v) - w‖ ≤ R; simp only [zero_smul, add_zero]; linarith
    have hfT : R ≤ f T := by
      have htri := norm_sub_norm_le (T • v) (w - x)
      have heq : T • v - (w - x) = (x + T • v) - w := by abel
      rw [heq, norm_smul, Real.norm_of_nonneg hT_pos.le, norm_sub_rev w x] at htri
      have hTv : T * ‖v‖ = R + r + ‖v‖ := by dsimp only [T]; field_simp [hv_pos.ne']
      change R ≤ ‖(x + T • v) - w‖; linarith
    obtain ⟨t_ex, ht_mem, hft⟩ := intermediate_value_Icc hT_pos.le hf_cont.continuousOn ⟨hf0, hfT⟩
    let x_ex : Euc 2 := x + t_ex • v
    let γ : C(unitInterval, Euc 2) :=
      ⟨fun s => x + ((s : ℝ) * t_ex) • v,
       continuous_const.add ((continuous_subtype_val.mul continuous_const).smul continuous_const)⟩
    have hx_ex_norm : ‖x_ex - w‖ = R := hft
    refine ⟨x_ex, γ, by change x + ((0 : ℝ) * t_ex) • v = x; simp,
      by change x + ((1 : ℝ) * t_ex) • v = x + t_ex • v; simp, by linarith, hx_ex_norm.le, fun s => ⟨?_, ?_⟩⟩
    · have hcomb : γ s = (1 - (s : ℝ)) • x + (s : ℝ) • x_ex := by
        change x + ((s : ℝ) * t_ex) • v = (1 - (s : ℝ)) • x + (s : ℝ) • (x + t_ex • v)
        rw [smul_add, sub_smul, one_smul, smul_smul]
        abel
      have hmem : γ s ∈ Metric.closedBall w R := by
        rw [hcomb]
        exact (convex_closedBall w R)
          (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith))
          (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hx_ex_norm.le))
          (sub_nonneg.mpr s.2.2) s.2.1 (by ring)
      simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
    · intro hmemK
      let τ : ℝ := (s : ℝ) * t_ex
      have hτ0 : 0 ≤ τ := mul_nonneg s.2.1 ht_mem.1
      have h1τ : 0 < 1 + τ := by linarith
      have hx_comb : (τ / (1 + τ)) • p + (1 / (1 + τ)) • γ s = x := by
        change (τ / (1 + τ)) • p + (1 / (1 + τ)) • (x + τ • (x - p)) = x
        rw [smul_add, smul_smul, smul_sub]
        have hsum : (1 / (1 + τ) + 1 / (1 + τ) * τ) • x = x := by
          rw [show 1 / (1 + τ) + 1 / (1 + τ) * τ = 1 by field_simp [h1τ.ne']]
          exact one_smul ℝ x
        have hzero : (τ / (1 + τ)) • p - (1 / (1 + τ) * τ) • p = 0 := by
          rw [← sub_smul, show τ / (1 + τ) - 1 / (1 + τ) * τ = 0 by field_simp [h1τ.ne']; ring, zero_smul]
        calc (τ / (1 + τ)) • p + ((1 / (1 + τ)) • x + ((1 / (1 + τ) * τ) • x - (1 / (1 + τ) * τ) • p))
            = ((1 / (1 + τ)) • x + (1 / (1 + τ) * τ) • x) + ((τ / (1 + τ)) • p - (1 / (1 + τ) * τ) • p) := by abel
          _ = (1 / (1 + τ) + 1 / (1 + τ) * τ) • x + 0 := by rw [← add_smul, hzero]
          _ = x := by rw [add_zero, hsum]
      exact hx_not (hx_comb ▸ hK_conv hpK hmemK (div_nonneg hτ0 h1τ.le) (div_nonneg zero_le_one h1τ.le)
        (by field_simp [h1τ.ne']; ring))
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    let e₀ : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
    have he₀ : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₀]
      nlinarith [norm_nonneg e₀]
    let x_ex : Euc 2 := w + R • e₀
    have hx_ex_norm : ‖x_ex - w‖ = R := by
      dsimp only [x_ex]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith), he₀, mul_one]
    let γ : C(unitInterval, Euc 2) :=
      ⟨fun s => (1 - (s : ℝ)) • x + (s : ℝ) • x_ex,
       ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
         (continuous_subtype_val.smul continuous_const)⟩
    refine ⟨x_ex, γ, by simp [γ], by simp [γ], by linarith, hx_ex_norm.le, fun s => ⟨?_, by simp [hKne]⟩⟩
    have hmem : γ s ∈ Metric.closedBall w R :=
      (convex_closedBall w R)
        (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith))
        (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hx_ex_norm.le))
        (sub_nonneg.mpr s.2.2) s.2.1 (by ring)
    simpa [Metric.mem_closedBall, dist_eq_norm] using hmem

/-- **Multi-Crossing Local-Patch Path-Connectivity Gluing (`sub24Seal_puncturedDisk_path_avoiding_disjoint_localPatches`)**:
Given `g` punctures `(u, δ)` inside `OpenD2` (`g = 0` allowed!) and `m` pairwise-disjoint interior
bad patches `(w i, r_bad i, R_bad i)` strictly avoiding all punctures and `∂D²`, if every point
inside a patch `closedBall (w i) (r_bad i) \ B_bad` admits a local exit path inside
`closedBall (w i) (R_bad i) \ B_bad` into `closedBall (w i) (R_bad i) \ closedBall (w i) (r_bad i)`,
then `{x : Euc 2 | ‖x‖ < 1 ∧ (∀ j, δ j < ‖x - u j‖) ∧ x ∉ B_bad}` is path-connected! -/
theorem sub24Seal_puncturedDisk_path_avoiding_disjoint_localPatches
    {g m : ℕ}
    (u : Fin g → Euc 2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j)
    (hu_in : ∀ j, ‖u j‖ + δ j < 1)
    (hu_disj : Pairwise fun j₁ j₂ : Fin g => δ j₁ + δ j₂ < ‖u j₁ - u j₂‖)
    (w : Fin m → Euc 2) (r_bad R_bad : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r_bad i) (hrR : ∀ i, r_bad i < R_bad i)
    (hw_in : ∀ i, ‖w i‖ + R_bad i < 1)
    (hw_disj : Pairwise fun i₁ i₂ : Fin m => R_bad i₁ + R_bad i₂ < ‖w i₁ - w i₂‖)
    (hw_avoid_u : ∀ (i : Fin m) (j : Fin g), R_bad i + δ j < ‖w i - u j‖)
    {B_bad : Set (Euc 2)}
    (hB_sub : B_bad ⊆ ⋃ i : Fin m, Metric.closedBall (w i) (r_bad i))
    (hLocalExit : ∀ (i : Fin m) (x : Euc 2),
      x ∈ Metric.closedBall (w i) (r_bad i) → x ∉ B_bad →
      ∃ (x_ex : Euc 2) (γ : C(unitInterval, Euc 2)),
        γ 0 = x ∧ γ 1 = x_ex ∧
        r_bad i < ‖x_ex - w i‖ ∧ ‖x_ex - w i‖ ≤ R_bad i ∧
        ∀ s : unitInterval, ‖γ s - w i‖ ≤ R_bad i ∧ γ s ∉ B_bad)
    {x₀ x₁ : Euc 2}
    (hx₀_lt : ‖x₀‖ < 1) (hx₁_lt : ‖x₁‖ < 1)
    (hx₀_out : ∀ j, δ j < ‖x₀ - u j‖) (hx₁_out : ∀ j, δ j < ‖x₁ - u j‖)
    (hx₀_ok : x₀ ∉ B_bad) (hx₁_ok : x₁ ∉ B_bad) :
    ∃ α : C(unitInterval, Euc 2),
      α 0 = x₀ ∧ α 1 = x₁ ∧
      ∀ s : unitInterval, ‖α s‖ < 1 ∧ (∀ j, δ j < ‖α s - u j‖) ∧ α s ∉ B_bad := by
  classical
  -- Step 1: Exit any point inside `closedBall (w i) (r_bad i)` into the exterior of all `g + m` balls.
  have hToExt : ∀ (x : Euc 2), ‖x‖ < 1 → (∀ j, δ j < ‖x - u j‖) → x ∉ B_bad →
      ∃ (y : Euc 2) (p : Path x y),
        ‖y‖ < 1 ∧ (∀ j, δ j < ‖y - u j‖) ∧ (∀ i, r_bad i < ‖y - w i‖) ∧
        ∀ s : unitInterval, ‖p s‖ < 1 ∧ (∀ j, δ j < ‖p s - u j‖) ∧ p s ∉ B_bad := by
    intro x hx_lt hx_out hx_ok
    by_cases hOut : ∀ i : Fin m, r_bad i < ‖x - w i‖
    · exact ⟨x, Path.refl x, hx_lt, hx_out, hOut, fun _ => ⟨hx_lt, hx_out, hx_ok⟩⟩
    · push Not at hOut
      rcases hOut with ⟨i, hi_le⟩
      obtain ⟨x_ex, γ, hγ0, hγ1, hex_gt, hex_le, hγ_ok⟩ :=
        hLocalExit i x (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hi_le)) hx_ok
      let p : Path x x_ex := ⟨γ, hγ0, hγ1⟩
      have hp_ok : ∀ s : unitInterval, ‖p s‖ < 1 ∧ (∀ j, δ j < ‖p s - u j‖) ∧ p s ∉ B_bad := fun s => by
        obtain ⟨hball, hnb⟩ := hγ_ok s
        refine ⟨?_, fun j => ?_, hnb⟩
        · change ‖γ s‖ < 1
          have htri : ‖γ s‖ ≤ ‖γ s - w i‖ + ‖w i‖ := by
            calc ‖γ s‖ = ‖(γ s - w i) + w i‖ := by abel_nf
              _ ≤ _ := norm_add_le _ _
          linarith [hw_in i]
        · change δ j < ‖γ s - u j‖
          have htri := norm_sub_norm_le (w i - u j) (w i - γ s)
          have heq : (w i - u j) - (w i - γ s) = γ s - u j := by abel
          rw [heq, norm_sub_rev (w i) (γ s)] at htri
          linarith [hw_avoid_u i j]
      refine ⟨x_ex, p, (hp_ok 1).1 |> fun h => by simpa [p, hγ1] using h,
        fun j => (hp_ok 1).2.1 j |> fun h => by simpa [p, hγ1] using h, fun i' => ?_, hp_ok⟩
      by_cases hEq : i' = i
      · subst hEq; exact hex_gt
      · have htri := norm_sub_norm_le (w i - w i') (w i - x_ex)
        have heq : (w i - w i') - (w i - x_ex) = x_ex - w i' := by abel
        rw [heq, norm_sub_rev (w i) x_ex] at htri
        linarith [hw_disj (Ne.symm hEq), hrR i']
  obtain ⟨y₀, p₀, hy₀_lt, hy₀_u, hy₀_w, hp₀_ok⟩ := hToExt x₀ hx₀_lt hx₀_out hx₀_ok
  obtain ⟨y₁, p₁, hy₁_lt, hy₁_u, hy₁_w, hp₁_ok⟩ := hToExt x₁ hx₁_lt hx₁_out hx₁_ok
  -- Step 2: Connect `y₀` to `y₁` in `OpenD2 \ (⋃ j, closedBall (u j) (δ j) ∪ ⋃ i, closedBall (w i) (r_bad i))`.
  let c : Fin (g + m) → Euc 2 := Fin.addCases u w
  let ρ : Fin (g + m) → ℝ := Fin.addCases δ r_bad
  have hρ0 : ∀ k : Fin (g + m), 0 < ρ k :=
    Fin.addCases (fun j => by simpa [ρ] using hδ0 j) (fun i => by simpa [ρ] using hr0 i)
  have hc_in : ∀ k : Fin (g + m), ‖c k‖ + ρ k < 1 :=
    Fin.addCases (fun j => by simpa [c, ρ] using hu_in j)
      (fun i => by dsimp only [c, ρ]; rw [Fin.addCases_right, Fin.addCases_right]; linarith [hrR i, hw_in i])
  have hc_gap : Pairwise fun k₁ k₂ : Fin (g + m) => ρ k₁ + ρ k₂ < ‖c k₁ - c k₂‖ := by
    intro k₁ k₂
    refine Fin.addCases (motive := fun k₁ => k₁ ≠ k₂ → ρ k₁ + ρ k₂ < ‖c k₁ - c k₂‖)
      (fun j₁ => Fin.addCases (motive := fun k₂ => Fin.castAdd m j₁ ≠ k₂ →
          ρ (Fin.castAdd m j₁) + ρ k₂ < ‖c (Fin.castAdd m j₁) - c k₂‖)
        (fun j₂ hne => by
          simp only [c, ρ, Fin.addCases_left]
          exact hu_disj fun h => hne (by subst h; rfl))
        (fun i₂ _ => by
          simp only [c, ρ, Fin.addCases_left, Fin.addCases_right]
          rw [norm_sub_rev]; linarith [hw_avoid_u i₂ j₁, hrR i₂]) k₂)
      (fun i₁ => Fin.addCases (motive := fun k₂ => Fin.natAdd g i₁ ≠ k₂ →
          ρ (Fin.natAdd g i₁) + ρ k₂ < ‖c (Fin.natAdd g i₁) - c k₂‖)
        (fun j₂ _ => by
          simp only [c, ρ, Fin.addCases_left, Fin.addCases_right]
          linarith [hw_avoid_u i₁ j₂, hrR i₁])
        (fun i₂ hne => by
          simp only [c, ρ, Fin.addCases_right]
          have hne_i : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
          linarith [hw_disj hne_i, hrR i₁, hrR i₂]) k₂) k₁
  have hy₀_all : ∀ k : Fin (g + m), ρ k < ‖y₀ - c k‖ :=
    Fin.addCases (fun j => by simpa [c, ρ] using hy₀_u j) (fun i => by simpa [c, ρ] using hy₀_w i)
  have hy₁_all : ∀ k : Fin (g + m), ρ k < ‖y₁ - c k‖ :=
    Fin.addCases (fun j => by simpa [c, ρ] using hy₁_u j) (fun i => by simpa [c, ρ] using hy₁_w i)
  obtain ⟨γ_mid, hmid0, hmid1, hmid_ok⟩ :=
    s32c_puncturedDisk_path_avoiding_balls hρ0 hc_in hc_gap hy₀_lt hy₁_lt hy₀_all hy₁_all
  let p_mid : Path y₀ y₁ := ⟨γ_mid, hmid0, hmid1⟩
  have hpmid_ok : ∀ s : unitInterval, ‖p_mid s‖ < 1 ∧ (∀ j, δ j < ‖p_mid s - u j‖) ∧ p_mid s ∉ B_bad := by
    intro s
    change ‖γ_mid s‖ < 1 ∧ (∀ j, δ j < ‖γ_mid s - u j‖) ∧ γ_mid s ∉ B_bad
    refine ⟨(hmid_ok s).1, fun j => by simpa [c, ρ] using (hmid_ok s).2 (Fin.castAdd m j), fun hbad => ?_⟩
    rcases Set.mem_iUnion.mp (hB_sub hbad) with ⟨i, hi⟩
    have hgt : r_bad i < ‖γ_mid s - w i‖ := by simpa [c, ρ] using (hmid_ok s).2 (Fin.natAdd g i)
    have hle : ‖γ_mid s - w i‖ ≤ r_bad i := by simpa [Metric.mem_closedBall, dist_eq_norm] using hi
    linarith
  -- Step 3: Concatenate `p₀.trans (p_mid.trans p₁.symm)`.
  let p_all : Path x₀ x₁ := p₀.trans (p_mid.trans p₁.symm)
  have hTransRange : ∀ {a b c' : Euc 2} (p : Path a b) (q : Path b c') (t : unitInterval),
      (p.trans q) t ∈ Set.range p ∪ Set.range q := fun p q t => by
    rw [Path.trans_apply]; split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  refine ⟨p_all.toContinuousMap, p_all.source, p_all.target, fun s => ?_⟩
  change ‖p_all s‖ < 1 ∧ (∀ j, δ j < ‖p_all s - u j‖) ∧ p_all s ∉ B_bad
  have hmem : p_all s ∈ Set.range p₀ ∪ (Set.range p_mid ∪ Set.range p₁) := by
    rcases hTransRange p₀ (p_mid.trans p₁.symm) s with h | ⟨t, ht⟩
    · exact Or.inl h
    · rw [← ht]
      rcases hTransRange p_mid p₁.symm t with hm | ⟨t', ht'⟩
      · exact Or.inr (Or.inl hm)
      · rw [← ht', Path.symm_apply]; exact Or.inr (Or.inr ⟨_, rfl⟩)
  rcases hmem with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
  · rw [← ht]; exact hp₀_ok t
  · rw [← ht]; exact hpmid_ok t
  · rw [← ht]; exact hp₁_ok t

/-- **1-Call Corollary for `m` Disjoint Convex Bad Patches (`sub24Seal_puncturedDisk_path_avoiding_convex_patches`)**:
Directly glues `g` punctures `(u, δ)` + `m` pairwise-disjoint closed-ball-contained convex bad sets
`K_bad i ⊆ closedBall (w i) (r_bad i)` (covering e.g. `2m` non-separating 1D `b_B`-crossing arcs
`Γ_{i,±}` or `m` convex boxes `U_bad_i`) into global path-connectivity! -/
theorem sub24Seal_puncturedDisk_path_avoiding_convex_patches
    {g m : ℕ}
    (u : Fin g → Euc 2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j)
    (hu_in : ∀ j, ‖u j‖ + δ j < 1)
    (hu_disj : Pairwise fun j₁ j₂ : Fin g => δ j₁ + δ j₂ < ‖u j₁ - u j₂‖)
    (w : Fin m → Euc 2) (r_bad R_bad : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r_bad i) (hrR : ∀ i, r_bad i < R_bad i)
    (hw_in : ∀ i, ‖w i‖ + R_bad i < 1)
    (hw_disj : Pairwise fun i₁ i₂ : Fin m => R_bad i₁ + R_bad i₂ < ‖w i₁ - w i₂‖)
    (hw_avoid_u : ∀ (i : Fin m) (j : Fin g), R_bad i + δ j < ‖w i - u j‖)
    (K_bad : Fin m → Set (Euc 2))
    (hK_conv : ∀ i, Convex ℝ (K_bad i))
    (hK_sub : ∀ i, K_bad i ⊆ Metric.closedBall (w i) (r_bad i))
    {x₀ x₁ : Euc 2}
    (hx₀_lt : ‖x₀‖ < 1) (hx₁_lt : ‖x₁‖ < 1)
    (hx₀_out : ∀ j, δ j < ‖x₀ - u j‖) (hx₁_out : ∀ j, δ j < ‖x₁ - u j‖)
    (hx₀_ok : ∀ i, x₀ ∉ K_bad i) (hx₁_ok : ∀ i, x₁ ∉ K_bad i) :
    ∃ α : C(unitInterval, Euc 2),
      α 0 = x₀ ∧ α 1 = x₁ ∧
      ∀ s : unitInterval, ‖α s‖ < 1 ∧ (∀ j, δ j < ‖α s - u j‖) ∧ ∀ i, α s ∉ K_bad i := by
  let B_bad : Set (Euc 2) := ⋃ i : Fin m, K_bad i
  have hB_sub : B_bad ⊆ ⋃ i : Fin m, Metric.closedBall (w i) (r_bad i) :=
    Set.iUnion_mono hK_sub
  have hExit : ∀ (i : Fin m) (x : Euc 2),
      x ∈ Metric.closedBall (w i) (r_bad i) → x ∉ B_bad →
      ∃ (x_ex : Euc 2) (γ : C(unitInterval, Euc 2)),
        γ 0 = x ∧ γ 1 = x_ex ∧
        r_bad i < ‖x_ex - w i‖ ∧ ‖x_ex - w i‖ ≤ R_bad i ∧
        ∀ s : unitInterval, ‖γ s - w i‖ ≤ R_bad i ∧ γ s ∉ B_bad := by
    intro i x hxin hxnb
    obtain ⟨x_ex, γ, hγ0, hγ1, hgt, hle, hγok⟩ :=
      sub24Seal_convexPatch_rayExit (hr0 i) (hrR i) (hK_conv i) hxin
        (fun h => hxnb (Set.mem_iUnion.mpr ⟨i, h⟩))
    refine ⟨x_ex, γ, hγ0, hγ1, hgt, hle, fun s => ⟨(hγok s).1, fun hbad => ?_⟩⟩
    rcases Set.mem_iUnion.mp hbad with ⟨i', hi'⟩
    by_cases hEq : i' = i
    · subst hEq; exact (hγok s).2 hi'
    · have hmem' : ‖γ s - w i'‖ ≤ r_bad i' := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hK_sub i' hi'
      have htri := norm_sub_norm_le (w i - w i') (w i - γ s)
      have heq : (w i - w i') - (w i - γ s) = γ s - w i' := by abel
      rw [heq, norm_sub_rev (w i) (γ s)] at htri
      linarith [hw_disj (Ne.symm hEq), hrR i', (hγok s).1]
  obtain ⟨α, h0, h1, hok⟩ :=
    sub24Seal_puncturedDisk_path_avoiding_disjoint_localPatches
      u δ hδ0 hu_in hu_disj w r_bad R_bad hr0 hrR hw_in hw_disj hw_avoid_u
      hB_sub hExit hx₀_lt hx₁_lt hx₀_out hx₁_out
      (fun h => by rcases Set.mem_iUnion.mp h with ⟨i, hi⟩; exact hx₀_ok i hi)
      (fun h => by rcases Set.mem_iUnion.mp h with ⟨i, hi⟩; exact hx₁_ok i hi)
  exact ⟨α, h0, h1, fun s => ⟨(hok s).1, (hok s).2.1, fun i hi => (hok s).2.2 (Set.mem_iUnion.mpr ⟨i, hi⟩)⟩⟩

end MultiCrossingPatchGlue

/-! ## Section 4: Universal `V3B` Stage Invariant & Carrier-Only `V0Round1WitnessV2` Assembler -/

section V3BStageAndRound1V2

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Universal 4-Field `V3B` Stage Clearance Invariant (`Sub24SealV3BStageClear`)**:
Parameterized by the outer-collar inner radius `ρ_out` (`ρ_out = 1 / 2` matches
`SwAlphaBodyV3BStageClear` verbatim; `ρ_out = 3 / 4` matches `#238` verbatim). -/
structure Sub24SealV3BStageClear
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) (K_bB : Set M) (ρ_out : ℝ) : Prop where
  hTor_clear : ∀ j₂ : Fin st.toThickened.genus,
    Disjoint (st.torusMap j₂ '' modelPuncturedTorus4D) K_bB
  hOuter_clear : ∀ (u : Euc 2) (v : ClosedD2), ρ_out ≤ ‖u‖ → ‖u‖ < 1 →
    st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ K_bB
  hFiber_iff : ∀ (u : Euc 2), ‖u‖ < 1 →
    (∀ j₂ : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
    ∀ v : ClosedD2,
      st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ K_bB ↔ st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB
  hPath_clear : ∀ (u₀ u₁ : Euc 2), ‖u₀‖ < 1 → ‖u₁‖ < 1 →
    (∀ j₂ : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j₂‖) →
    (∀ j₂ : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus < ‖u₁ - punctureCenter st.toThickened.genus j₂‖) →
    st.baseMap (euc2ProdToEuc4 (u₀, 0)) ∉ K_bB →
    st.baseMap (euc2ProdToEuc4 (u₁, 0)) ∉ K_bB →
    ∃ α : C(unitInterval, Euc 2), α 0 = u₀ ∧ α 1 = u₁ ∧
      ∀ s : unitInterval, ‖α s‖ < 1 ∧
        (∀ j₂ : Fin st.toThickened.genus,
          punctureRadius st.toThickened.genus < ‖α s - punctureCenter st.toThickened.genus j₂‖) ∧
        st.baseMap (euc2ProdToEuc4 (α s, 0)) ∉ K_bB

lemma sub24Seal_v3bStageClear_mono
    {K' : Set M} {b : FramedDiskBoundary M K'}
    {st : SmoothModelSurfaceStage4D b} {K_bB : Set M} {ρ₁ ρ₂ : ℝ}
    (hρ : ρ₁ ≤ ρ₂) (h : Sub24SealV3BStageClear st K_bB ρ₁) :
    Sub24SealV3BStageClear st K_bB ρ₂ where
  hTor_clear := h.hTor_clear
  hOuter_clear := fun u v hu1 hu2 => h.hOuter_clear u v (hρ.trans hu1) hu2
  hFiber_iff := h.hFiber_iff
  hPath_clear := h.hPath_clear

private lemma sub24Seal_stage_outerQuarter_mem_puncturedDiscBase {g : ℕ} (hg : 1 ≤ g)
    {p : StandardHandle} (hp : (1 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖) :
    p ∈ puncturedDiscBase g hg := fun j₂ => by
  by_contra hlt; push Not at hlt
  linarith [punctureBall_norm_lt_quarter hg j₂ hlt.le]

private lemma sub24Seal_stage_basePt_not_bdry {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) {p : StandardHandle}
    (hp : p ∈ puncturedDiscBase st.toThickened.genus st.genus_pos) (hplt : ‖(p.1 : Euc 2)‖ < 1) :
    st.baseMap (handleToEuc4 p) ∉ Set.range b.map := by
  rintro ⟨q, hq⟩
  have hq_pb : q.1 ∈ puncturedDiscBase st.toThickened.genus st.genus_pos :=
    sub24Seal_stage_outerQuarter_mem_puncturedDiscBase st.genus_pos
      (by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num)
  have hEq := st.injOn_base ⟨p, hp, rfl⟩ ⟨q.1, hq_pb, rfl⟩ (hq.symm.trans (st.agrees_b q).symm)
  have h1 := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hEq
  simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
  rw [mem_sphere_zero_iff_norm.mp q.2] at h1; linarith

private lemma sub24Seal_stage_torusPt_not_bdry {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) (j₂ : Fin st.toThickened.genus)
    {z : Euc4} (hz : z ∈ modelPuncturedTorus4D) :
    st.torusMap j₂ z ∉ Set.range b.map := by
  rintro ⟨q, hq⟩
  have hq_pb : q.1 ∈ puncturedDiscBase st.toThickened.genus st.genus_pos :=
    sub24Seal_stage_outerQuarter_mem_puncturedDiscBase st.genus_pos
      (by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num)
  have hsm : st.torusMap j₂ z ∈
      st.baseMap '' (handleToEuc4 '' punctureSeam st.toThickened.genus j₂) := by
    rw [← st.base_inter_torus j₂]
    exact ⟨⟨handleToEuc4 q.1, ⟨q.1, hq_pb, rfl⟩, (st.agrees_b q).trans hq⟩, ⟨z, hz, rfl⟩⟩
  rcases hsm with ⟨_, ⟨p, hps, rfl⟩, hpe⟩
  have hp_pb := punctureSeam_subset_puncturedDiscBase st.genus_pos j₂ hps
  have hEq := st.injOn_base ⟨p, hp_pb, rfl⟩ ⟨q.1, hq_pb, rfl⟩
    (hpe.trans (hq.symm.trans (st.agrees_b q).symm))
  have h1 := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hEq
  simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
  have hlt := punctureBall_norm_lt_quarter st.genus_pos j₂ (le_of_eq hps)
  rw [h1, mem_sphere_zero_iff_norm.mp q.2] at hlt; linarith

/-- **V3-to-V3B Automatic Adapter (`sub24Seal_v3bStageClear_of_v3`)**:
Any Stage-2 surface `st` whose open thickening avoids `K_bB` (e.g. EVERY `.localFill` branch and
EVERY `K_bB`-clear `.embedded` branch!) satisfies `Sub24SealV3BStageClear st K_bB ρ_out` for
EVERY `1 / 4 ≤ ρ_out` (including `ρ_out = 1 / 2` and `ρ_out = 3 / 4`!). -/
theorem sub24Seal_v3bStageClear_of_v3
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) {K_bB : Set M} {ρ_out : ℝ}
    (hρ : (1 / 4 : ℝ) ≤ ρ_out)
    (hV3 : Disjoint (st.toThickened.thickening \ Set.range b.map) K_bB) :
    Sub24SealV3BStageClear st K_bB ρ_out := by
  have hBase_not : ∀ (u : Euc 2) (v : ClosedD2), ‖u‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ K_bB := fun u v hu_lt hu_p => by
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_lt.le⟩, v)
    have hp_pb : p ∈ puncturedDiscBase st.toThickened.genus st.genus_pos := hu_p
    have hth : st.baseMap (handleToEuc4 p) ∈ st.toThickened.thickening := by
      rw [st.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hp_pb, rfl⟩, rfl⟩
    exact Set.disjoint_left.mp hV3 ⟨hth, sub24Seal_stage_basePt_not_bdry st hp_pb hu_lt⟩
  refine ⟨fun j₂ => ?_, fun u v hu_ge hu_lt => ?_, fun u hu_lt hu_p v => ?_,
    fun u₀ u₁ hu₀ hu₁ hu₀_p hu₁_p _ _ => ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hk
    have hth : st.torusMap j₂ z ∈ st.toThickened.thickening := by
      rw [st.thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, z, hz, rfl⟩)
    exact Set.disjoint_left.mp hV3 ⟨hth, sub24Seal_stage_torusPt_not_bdry st j₂ hz⟩ hk
  · refine hBase_not u v hu_lt fun j₂ => ?_
    by_contra hlt; push Not at hlt
    linarith [punctureBall_norm_lt_quarter st.genus_pos j₂ hlt.le]
  · constructor
    · intro h; exact (hBase_not u v hu_lt hu_p h).elim
    · intro h; exact (hBase_not u ⟨0, mem_closedBall_self zero_le_one⟩ hu_lt hu_p h).elim
  · have hrad0 : ∀ _ : Fin st.toThickened.genus, 0 < punctureRadius st.toThickened.genus :=
      fun _ => punctureRadius_pos st.genus_pos
    have hin : ∀ j : Fin st.toThickened.genus,
        ‖punctureCenter st.toThickened.genus j‖ + punctureRadius st.toThickened.genus < 1 := fun j =>
      lt_trans (punctureCenter_norm_add_radius_lt_quarter st.genus_pos j) (by norm_num)
    have hgap : Pairwise fun j₁ j₂ : Fin st.toThickened.genus =>
        punctureRadius st.toThickened.genus + punctureRadius st.toThickened.genus <
          ‖punctureCenter st.toThickened.genus j₁ - punctureCenter st.toThickened.genus j₂‖ := fun j₁ j₂ hne => by
      have hsep := punctureCenter_sep st.genus_pos hne
      have hrad : punctureRadius st.toThickened.genus = 1 / (16 * (st.toThickened.genus : ℝ)) := rfl
      have hpos : (0 : ℝ) < 1 / (16 * (st.toThickened.genus : ℝ)) := by
        have : (0 : ℝ) < (st.toThickened.genus : ℝ) := Nat.cast_pos.mpr st.genus_pos; positivity
      rw [hrad] at hsep ⊢; linarith
    obtain ⟨α, h0, h1, hok⟩ :=
      s32c_puncturedDisk_path_avoiding_balls hrad0 hin hgap hu₀ hu₁ hu₀_p hu₁_p
    exact ⟨α, h0, h1, fun s => ⟨(hok s).1, (hok s).2,
      hBase_not (α s) ⟨0, mem_closedBall_self zero_le_one⟩ (hok s).1 (fun j => ((hok s).2 j).le)⟩⟩

/-- **Universal Base-Reparametrization Transport of `Sub24SealV3BStageClear`**:
Works uniformly for BOTH `Sub24_07B`'s `R_fix = 1 / 2` constructor (`ρ_out = 1 / 2`) AND stock
`ofMultiPuncturedBase` (`ρ_out = 15 / 16` or `1 - η / 4`): whenever `st.baseMap (u, v) = F (ψ u, v)`
for a 2D diffeomorphism `ψ : SmoothEucDiffeo 2` fixing `{ρ_out ≤ ‖u‖}` and mapping canonical punctures
onto `(u_p, δ_p)`, all 4 `V3B` fields transport verbatim from `(F, u_p, δ_p)` onto `st`! -/
theorem sub24Seal_v3bStageClear_of_baseReparam
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) {K_bB : Set M} {ρ_out : ℝ}
    (F : Euc4 → M) (ψ : SmoothEucDiffeo 2)
    (u_p : Fin st.toThickened.genus → Euc 2) (δ_p : Fin st.toThickened.genus → ℝ)
    (hbase_eq : ∀ (u : Euc 2) (v : Euc 2),
      st.baseMap (euc2ProdToEuc4 (u, v)) = F (euc2ProdToEuc4 (ψ.toEquiv u, v)))
    (hψ_fix : ∀ z : Euc 2, ρ_out ≤ ‖z‖ → ψ.toEquiv z = z)
    (hψ_lt1 : ∀ z : Euc 2, ‖ψ.toEquiv z‖ < 1 ↔ ‖z‖ < 1)
    (hψ_out_lt : ∀ (j : Fin st.toThickened.genus) (z : Euc 2),
      δ_p j < ‖ψ.toEquiv z - u_p j‖ ↔
        punctureRadius st.toThickened.genus < ‖z - punctureCenter st.toThickened.genus j‖)
    (hψ_out_le : ∀ (j : Fin st.toThickened.genus) (z : Euc 2),
      δ_p j ≤ ‖ψ.toEquiv z - u_p j‖ ↔
        punctureRadius st.toThickened.genus ≤ ‖z - punctureCenter st.toThickened.genus j‖)
    (hTor : ∀ j₂ : Fin st.toThickened.genus, Disjoint (st.torusMap j₂ '' modelPuncturedTorus4D) K_bB)
    (hOuter : ∀ (w : Euc 2) (v : ClosedD2), ρ_out ≤ ‖w‖ → ‖w‖ < 1 →
      F (euc2ProdToEuc4 (w, v.1)) ∉ K_bB)
    (hFiber : ∀ (w : Euc 2), ‖w‖ < 1 → (∀ j, δ_p j ≤ ‖w - u_p j‖) →
      ∀ v : ClosedD2, F (euc2ProdToEuc4 (w, v.1)) ∈ K_bB ↔ F (euc2ProdToEuc4 (w, 0)) ∈ K_bB)
    (hPath : ∀ (w₀ w₁ : Euc 2), ‖w₀‖ < 1 → ‖w₁‖ < 1 →
      (∀ j, δ_p j < ‖w₀ - u_p j‖) → (∀ j, δ_p j < ‖w₁ - u_p j‖) →
      F (euc2ProdToEuc4 (w₀, 0)) ∉ K_bB → F (euc2ProdToEuc4 (w₁, 0)) ∉ K_bB →
      ∃ γ : C(unitInterval, Euc 2), γ 0 = w₀ ∧ γ 1 = w₁ ∧
        ∀ s : unitInterval, ‖γ s‖ < 1 ∧ (∀ j, δ_p j < ‖γ s - u_p j‖) ∧
          F (euc2ProdToEuc4 (γ s, 0)) ∉ K_bB) :
    Sub24SealV3BStageClear st K_bB ρ_out := by
  refine ⟨hTor, ?_, ?_, ?_⟩
  · intro u v hu_ge hu_lt
    rw [hbase_eq u v.1, hψ_fix u hu_ge]
    exact hOuter u v hu_ge hu_lt
  · intro u hu_lt hu_p v
    rw [hbase_eq u v.1, hbase_eq u 0]
    exact hFiber (ψ.toEquiv u) ((hψ_lt1 u).mpr hu_lt) (fun j => (hψ_out_le j u).mpr (hu_p j)) v
  · intro u₀ u₁ hu₀ hu₁ hu₀_p hu₁_p h0_ok h1_ok
    rw [hbase_eq u₀ 0] at h0_ok
    rw [hbase_eq u₁ 0] at h1_ok
    obtain ⟨γ, hγ0, hγ1, hγ_ok⟩ := hPath (ψ.toEquiv u₀) (ψ.toEquiv u₁)
      ((hψ_lt1 u₀).mpr hu₀) ((hψ_lt1 u₁).mpr hu₁)
      (fun j => (hψ_out_lt j u₀).mpr (hu₀_p j))
      (fun j => (hψ_out_lt j u₁).mpr (hu₁_p j))
      h0_ok h1_ok
    let α : C(unitInterval, Euc 2) :=
      ⟨fun s => ψ.toEquiv.symm (γ s), ψ.contDiff_invFun.continuous.comp γ.continuous⟩
    refine ⟨α, by change ψ.toEquiv.symm (γ 0) = u₀; rw [hγ0, ψ.toEquiv.symm_apply_apply],
      by change ψ.toEquiv.symm (γ 1) = u₁; rw [hγ1, ψ.toEquiv.symm_apply_apply], fun s => ?_⟩
    have hfw : ψ.toEquiv (α s) = γ s := ψ.toEquiv.apply_symm_apply (γ s)
    refine ⟨(hψ_lt1 (α s)).mp (hfw.symm ▸ (hγ_ok s).1),
      fun j => (hψ_out_lt j (α s)).mp (hfw.symm ▸ (hγ_ok s).2.1 j), ?_⟩
    rw [hbase_eq (α s) 0, hfw]
    exact (hγ_ok s).2.2

section Round1V2Assembler

variable [SecondCountableTopology M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

set_option maxHeartbeats 4000000 in
/-- **Carrier-Only `V0Round1WitnessV2` + `.localFill` `V3B` Assembler (ZERO `hOpen_bB`!)**:
Given ANY `R : CdxUltra25CarrierBranchResolution` and ANY `S2_r1` matching `R`'s body/openCaps
envelopes and children (compatible with BOTH stock `CdxUltra25_40` AND `Sub24_07B`'s `R_fix = 1 / 2`
Stage-2 handoff!), produces:
1. A literal **`V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1`** (with ZERO `hOpen_bB` assumption!), AND
2. Unconditional **`Sub24SealV3BStageClear`** on EVERY `.localFill` Stage-2 branch `(S2_r1.GA/GB l j).stage`
   at EVERY `1 / 4 ≤ ρ_out` (including `1 / 2` and `3 / 4`!). -/
theorem sub24Seal_round1V2_of_stage2_and_carrier
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (R : CdxUltra25CarrierBranchResolution S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (hGA_body : ∀ k j, (S2_r1.GA k j).bodyCarrier ⊆ R.totalBodyEnv k (.inl j))
    (hGB_body : ∀ k j, (S2_r1.GB k j).bodyCarrier ⊆ R.totalBodyEnv k (.inr j))
    (hGA_open : ∀ k j, (S2_r1.GA k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inl j))
    (hGB_open : ∀ k j, (S2_r1.GB k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inr j))
    (hChildren : ∀ k j (h : S1.isParTorus k (j.cast (R.hG_eq k))),
      Extra05EBranchChildrenMatch (R.branchA k j h) (S2_r1.GA k j) ∧
      Extra05EBranchChildrenMatch (R.branchB k j h) (S2_r1.GB k j))
    (hBody_diam : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) (cdxUltra25_carrierPush (sep := sep) R x).bodyEnv)
    (hExact : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ),
      Disjoint (cdxUltra25_carrierPush (sep := sep) R x).bodyEnv
        (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (hCresc : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ),
      Disjoint (cdxUltra25_carrierPush (sep := sep) R x).bodyEnv
        ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent))
    (hParTop : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (G_br : SmoothModelGrope4D (extra05E_sub25_parBdry x) 1),
      Extra05EBranchChildrenMatch (cdxUltra25_carrierPush (sep := sep) R x) G_br →
      G_br.openCapsCarrier ⊆ (cdxUltra25_carrierPush (sep := sep) R x).openCapsEnv →
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G_br.childA i)) ∧
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G_br.childB i))) :
    Nonempty (V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1) ∧
    (∀ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
      ¬ S1.isParTorus l (j.cast (sep.hG_eq l)) →
      ∀ ρ_out : ℝ, (1 / 4 : ℝ) ≤ ρ_out →
        Sub24SealV3BStageClear (S2_r1.GA l j).stage (v6StepDKbB Qv) ρ_out ∧
        Sub24SealV3BStageClear (S2_r1.GB l j).stage (v6StepDKbB Qv) ρ_out) := by
  classical
  let B_push := cdxUltra25_carrierPush (sep := sep) R
  have hLocBall_diam (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus)
      (hnp : ¬ S1.isParTorus l (j.cast (sep.hG_eq l))) :
      HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill))
        ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
          (p.2 : Euc 2) ∈ OpenD2})) := by
    cases hk : S1.kind l (j.cast (sep.hG_eq l)) with
    | parallelTorus => exact False.elim (hnp (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
    | localFill _ _ _ _ _ _ _ hsm => exact hsm
  have hLoop_le_body : ∀ t, stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      extra05E_r1BodyRadius η_fill t := fun t =>
    (extra05E_loopFill_twoRoundEta_le η_fill t).trans <|
      (extra05E_twoRoundEta_le_thousandth_chain3_body η_fill t).trans <|
      (show (1 / 1000 : ℝ) * chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega) t ≤
        chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega) t by
        linarith [(chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega)).pos t]).trans
        (chainControlRadius_le_self _ (by omega) t)
  have hLoop_le_r1Cap : ∀ t, stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      extra05_r1CapRadius η_fill t := fun t =>
    (extra05E_loopFill_twoRoundEta_le η_fill t).trans <|
      (extra05E_twoRoundEta_le_thousandth_r1Whit η_fill t).trans <|
      (show (1 / 1000 : ℝ) * extra05_r1WhitRadius η_fill t ≤ extra05_r1WhitRadius η_fill t by
        linarith [(extra05_r1WhitRadius η_fill).pos t]).trans <| by
        rw [extra05E_r1Whit_eq_twelfth_r1Cap η_fill t]
        linarith [(extra05_r1CapRadius η_fill).pos t]
  have hLocBall_clear_Zextra (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus)
      (hnp : ¬ S1.isParTorus l (j.cast (sep.hG_eq l))) :
      Disjoint
        ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
          (p.2 : Euc 2) ∈ OpenD2}))
        (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) := by
    have hkj := hClear.2.2.2.1 l (j.cast (sep.hG_eq l))
    cases hk : S1.kind l (j.cast (sep.hG_eq l)) with
    | parallelTorus => exact False.elim (hnp (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
    | localFill =>
      rw [hk] at hkj
      exact hkj.1.mono (Set.image_mono (Set.image_mono (by exact fun p hp => hp.1.le)))
        (subset_union_left.trans subset_union_left)
  have hLocBall_clear_exact (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus)
      (hnp : ¬ S1.isParTorus l (j.cast (sep.hG_eq l))) (m : Qv.Q.S.κ) :
      Disjoint
        ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
          (p.2 : Euc 2) ∈ OpenD2}))
        (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
    (sep.hM1_clear_localFill_closed m l (j.cast (sep.hG_eq l)) hnp).mono
      (Set.image_mono (Set.image_mono (by exact fun p hp => hp.1.le))) subset_union_right
  have hCapBdy_sub_outCaps (m : Qv.Q.S.κ) :
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
        outCaps.toF3S2.clean.carrierUnion := by
    have hA : Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ⊆
        Set.range (outCaps.toF3S2.clean.capA m).disc.framing := by
      rintro _ ⟨p, rfl⟩; exact ⟨p.1, (outCaps.toF3S2.clean.capA m).disc.agrees_boundary p⟩
    have hB : Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
        Set.range (outCaps.toF3S2.clean.capB m).disc.framing := by
      rintro _ ⟨p, rfl⟩; exact ⟨p.1, (outCaps.toF3S2.clean.capB m).disc.agrees_boundary p⟩
    exact (union_subset_union hA hB).trans
      (Set.subset_iUnion (fun k =>
        Set.range (outCaps.toF3S2.clean.capA k).disc.framing ∪
        Set.range (outCaps.toF3S2.clean.capB k).disc.framing) m)
  have hTop_all (t : Extra05TopCapIdx S2_r1) :
      HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range (extra05_topCap S2_r1 t).disc.framing) ∧
      (∀ m, Disjoint ((extra05_topCap S2_r1 t).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)) ∧
      (∀ m, Disjoint (Set.range (extra05_topCap S2_r1 t).disc.core)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
      (∀ m (u v : ClosedD2), (extra05_topCap S2_r1 t).disc.core u = (sep.M_B1 m).disc.core v →
        ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
      (∀ m (u v : ClosedD2), (extra05_topCap S2_r1 t).disc.core u = (sep.M_B1 m).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D (extra05_topCap S2_r1 t).disc)
          (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
      (∀ m, Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
        (extra05_topCap S2_r1 t).disc.core (sep.M_B1 m).disc.core
        {p : ClosedD2 × ClosedD2 | (extra05_topCap S2_r1 t).disc.core p.1 = (sep.M_B1 m).disc.core p.2}
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D (extra05_topCap S2_r1 t).disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1))) := by
    have hDisj_trivial {b' : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
        (C' : SmoothCap4D b') (m : Qv.Q.S.κ)
        (hD : Disjoint (Set.range C'.disc.core) (Set.range (sep.M_B1 m).disc.core)) :
        (∀ u v : ClosedD2, C'.disc.core u = (sep.M_B1 m).disc.core v →
          ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
        (∀ u v : ClosedD2, C'.disc.core u = (sep.M_B1 m).disc.core v →
          IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
        Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
          C'.disc.core (sep.M_B1 m).disc.core
          {p : ClosedD2 × ClosedD2 | C'.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D C'.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1)) := by
      have hNe : ∀ u v : ClosedD2, C'.disc.core u ≠ (sep.M_B1 m).disc.core v := fun u v hEq =>
        Set.disjoint_left.mp hD ⟨u, rfl⟩ ⟨v, hEq.symm⟩
      exact ⟨fun u v h => (hNe u v h).elim, fun u v h => (hNe u v h).elim,
        ⟨(extra05E_capPairInZ_of_disjoint P.orient (extra05_r1CapRadius η_fill)
          (v0Stage4Obs Qv) ∅ C' (sep.M_B1 m) hD).choose⟩⟩
    have hExact_sub_MB (m : Qv.Q.S.κ) :
        Set.range (sep.M_B1 m).disc.core ⊆ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) :=
      subset_union_right
    have hExact_sub_NS (m : Qv.Q.S.κ) :
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆
          SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) := by
      rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)]
      exact subset_union_left
    have hPar_oneBranch
        (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
        (G_br : SmoothModelGrope4D (extra05E_sub25_parBdry x) 1)
        (hCh : Extra05EBranchChildrenMatch (B_push x) G_br)
        (hOpen_br : G_br.openCapsCarrier ⊆ (B_push x).openCapsEnv)
        (capIsB : Bool) (i : Fin G_br.stage.toThickened.genus) :
        let C_top : SmoothCap4D (if capIsB then G_br.stage.toThickened.basisB i
                                 else G_br.stage.toThickened.basisA i) :=
          match capIsB with | false => G_br.childA i | true => G_br.childB i
        HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range C_top.disc.framing) ∧
        (∀ m, Disjoint (C_top.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
          (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
           Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)) ∧
        (∀ m, Disjoint (Set.range C_top.disc.core)
          (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
        (∀ m (u v : ClosedD2), C_top.disc.core u = (sep.M_B1 m).disc.core v →
          ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
        (∀ m (u v : ClosedD2), C_top.disc.core u = (sep.M_B1 m).disc.core v →
          IsManifoldTransverseAt 4 (discCoreMap4D C_top.disc)
            (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
        (∀ m, Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
          C_top.disc.core (sep.M_B1 m).disc.core
          {p : ClosedD2 × ClosedD2 | C_top.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D C_top.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1))) := by
      cases capIsB
      · exact (hParTop x G_br hCh hOpen_br).1 i
      · exact (hParTop x G_br hCh hOpen_br).2 i
    rcases t with ⟨l, j, branchIsB, capIsB, i⟩
    by_cases hpar : S1.isParTorus l (j.cast (sep.hG_eq l))
    · cases branchIsB
      · have hOpen_br : (S2_r1.GA l j).openCapsCarrier ⊆ (B_push ⟨l, ⟨.inl j, hpar⟩⟩).openCapsEnv := by
          have h := hGA_open l j; unfold CdxUltra25CarrierBranchResolution.totalOpenCapsEnv at h
          dsimp only at h; split_ifs at h with hp; exact h; exact (hp hpar).elim
        have hRes := hPar_oneBranch ⟨l, ⟨.inl j, hpar⟩⟩ (S2_r1.GA l j) (hChildren l j hpar).1 hOpen_br capIsB i
        cases capIsB <;> exact hRes
      · have hOpen_br : (S2_r1.GB l j).openCapsCarrier ⊆ (B_push ⟨l, ⟨.inr j, hpar⟩⟩).openCapsEnv := by
          have h := hGB_open l j; unfold CdxUltra25CarrierBranchResolution.totalOpenCapsEnv at h
          dsimp only at h; split_ifs at h with hp; exact h; exact (hp hpar).elim
        have hRes := hPar_oneBranch ⟨l, ⟨.inr j, hpar⟩⟩ (S2_r1.GB l j) (hChildren l j hpar).2 hOpen_br capIsB i
        cases capIsB <;> exact hRes
    · let LB : Set M := (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
        (p.2 : Euc 2) ∈ OpenD2})
      have hFram_sub : Set.range (extra05_topCap S2_r1 ⟨l, j, branchIsB, capIsB, i⟩).disc.framing ⊆ LB := by
        have hBA : (S2_r1.GA l j).bodyCarrier ⊆ LB := by
          have h := hGA_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
          simpa [hpar, LB] using h
        have hBB : (S2_r1.GB l j).bodyCarrier ⊆ LB := by
          have h := hGB_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
          simpa [hpar, LB] using h
        have hOA : (S2_r1.GA l j).openCapsCarrier ⊆ LB := by
          have h := hGA_open l j; unfold CdxUltra25CarrierBranchResolution.totalOpenCapsEnv at h
          simpa [hpar, LB] using h
        have hOB : (S2_r1.GB l j).openCapsCarrier ⊆ LB := by
          have h := hGB_open l j; unfold CdxUltra25CarrierBranchResolution.totalOpenCapsEnv at h
          simpa [hpar, LB] using h
        cases branchIsB <;> cases capIsB
        · exact ((extra05_height1_childFraming_sub (S2_r1.GA l j)).1 i).trans (union_subset hBA hOA)
        · exact ((extra05_height1_childFraming_sub (S2_r1.GA l j)).2 i).trans (union_subset hBA hOA)
        · exact ((extra05_height1_childFraming_sub (S2_r1.GB l j)).1 i).trans (union_subset hBB hOB)
        · exact ((extra05_height1_childFraming_sub (S2_r1.GB l j)).2 i).trans (union_subset hBB hOB)
      have hCore_sub : Set.range (extra05_topCap S2_r1 ⟨l, j, branchIsB, capIsB, i⟩).disc.core ⊆ LB :=
        ((extra05_topCap S2_r1 _).disc.range_core_subset).trans hFram_sub
      refine ⟨(hasControlDiameter_mono_radius hLoop_le_r1Cap (hLocBall_diam l j hpar)).mono hFram_sub,
        fun m => (hLocBall_clear_Zextra l j hpar).mono
          ((Set.image_subset_range _ _).trans hCore_sub)
          ((hCapBdy_sub_outCaps m).trans (subset_union_left.trans subset_union_left)),
        fun m => (hLocBall_clear_exact l j hpar m).mono hCore_sub (hExact_sub_NS m),
        fun m => (hDisj_trivial _ m ((hLocBall_clear_exact l j hpar m).mono hCore_sub (hExact_sub_MB m))).1,
        fun m => (hDisj_trivial _ m ((hLocBall_clear_exact l j hpar m).mono hCore_sub (hExact_sub_MB m))).2.1,
        fun m => (hDisj_trivial _ m ((hLocBall_clear_exact l j hpar m).mono hCore_sub (hExact_sub_MB m))).2.2⟩
  have hTop_lf : LocallyFinite fun t : Extra05TopCapIdx S2_r1 =>
      Set.range (extra05_topCap S2_r1 t).disc.core := by
    let a₀ : attachingRegion := extra05E_baseAttPt
    let brCar (t : Extra05TopCapIdx S2_r1) : Set M :=
      match t with
      | ⟨l, j, false, _, _⟩ => (S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GA l j).openCapsCarrier
      | ⟨l, j, true, _, _⟩ => (S2_r1.GB l j).bodyCarrier ∪ (S2_r1.GB l j).openCapsCarrier
    have hBr_lf : LocallyFinite brCar := by
      refine extra05E_lf_of_finite_fiber_and_control (η := SwarmV5.swarmGuidePieceRadius η_fill) P.continuous_r P.proper_r
        (fun t : Extra05TopCapIdx S2_r1 => t.1) (fun l => ?_)
        (extra05E_stage1_thickening_lf S1) (fun t => ?_) (fun t => ?_)
      · let Fib := Σ (j : Fin (S1.T l).stage.toThickened.genus) (branchIsB : Bool) (_capIsB : Bool),
          Fin (if branchIsB then (S2_r1.GB l j).stage.toThickened.genus
               else (S2_r1.GA l j).stage.toThickened.genus)
        let f : Fib → Extra05TopCapIdx S2_r1 := fun q => ⟨l, q⟩
        have : Finite Fib := inferInstance
        refine (Set.finite_range f).subset ?_
        rintro ⟨l', q⟩ hl'
        change l' = l at hl'; subst hl'; exact ⟨q, rfl⟩
      · rcases t with ⟨l, j, false | true, capIsB, i⟩
        · exact ⟨((S1.T l).stage.toThickened.basisA j).map a₀,
            Or.inl (((S2_r1.GA l j).stage.toThickened.bdry_subset.trans
              (subset_union_left.trans subset_union_left)) ⟨a₀, rfl⟩),
            (S1.T l).stage.toThickened.basisA_subset j ⟨a₀, rfl⟩⟩
        · exact ⟨((S1.T l).stage.toThickened.basisB j).map a₀,
            Or.inl (((S2_r1.GB l j).stage.toThickened.bdry_subset.trans
              (subset_union_left.trans subset_union_left)) ⟨a₀, rfl⟩),
            (S1.T l).stage.toThickened.basisB_subset j ⟨a₀, rfl⟩⟩
      · rcases t with ⟨l, j, false | true, capIsB, i⟩
        · exact S2_r1.branchSmall l (.inl j)
        · exact S2_r1.branchSmall l (.inr j)
    refine hBr_lf.subset fun t => ?_
    rcases t with ⟨l, j, false | true, false | true, i⟩
    · exact ((S2_r1.GA l j).childA i).disc.range_core_subset.trans
        ((extra05_height1_childFraming_sub (S2_r1.GA l j)).1 i)
    · exact ((S2_r1.GA l j).childB i).disc.range_core_subset.trans
        ((extra05_height1_childFraming_sub (S2_r1.GA l j)).2 i)
    · exact ((S2_r1.GB l j).childA i).disc.range_core_subset.trans
        ((extra05_height1_childFraming_sub (S2_r1.GB l j)).1 i)
    · exact ((S2_r1.GB l j).childB i).disc.range_core_subset.trans
        ((extra05_height1_childFraming_sub (S2_r1.GB l j)).2 i)
  have hMB_core_lf : LocallyFinite fun m : Qv.Q.S.κ => Set.range (sep.M_B1 m).disc.core :=
    (extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset
  obtain ⟨Z_fill_r2, hZfill_cl, hZfill_disj, hTop_pair⟩ :=
    extra05E_closed_Zfill_of_pairings (extra05_topCap S2_r1) sep.M_B1 P.orient
      P.continuous_r P.proper_r (extra05_r1CapRadius η_fill)
      hTop_lf hMB_core_lf (fun t m => (hTop_all t).2.2.2.2.2 m)
  have hWhit_le_r1Cap : ∀ t, extra05_r1WhitRadius η_fill t ≤ extra05_r1CapRadius η_fill t := fun t => by
    rw [extra05E_r1Whit_eq_twelfth_r1Cap η_fill t]
    linarith [(extra05_r1CapRadius η_fill).pos t]
  have hRetBase_outCaps : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) outCaps.toF3S2.clean.carrierUnion :=
    fun l => (hClear.2.2.2.2.1 l).mono_right (subset_union_left.trans subset_union_left)
  have hRetBase_probe : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) probe.Z_probe :=
    fun l => (hClear.2.2.2.2.1 l).mono_right (subset_union_right.trans subset_union_left)
  have hBody_props (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) :
      (∀ k, Disjoint (S2_r1.GA l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k)) ∧
            Disjoint (S2_r1.GB l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))) ∧
      (∀ m, Disjoint ((S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GB l j).bodyCarrier)
        ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)) ∧
      (HasControlDiameter r (extra05E_r1BodyRadius η_fill) (S2_r1.GA l j).bodyCarrier ∧
       HasControlDiameter r (extra05E_r1BodyRadius η_fill) (S2_r1.GB l j).bodyCarrier) := by
    by_cases hpar : S1.isParTorus l (j.cast (sep.hG_eq l))
    · let xA : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨l, ⟨.inl j, hpar⟩⟩
      let xB : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨l, ⟨.inr j, hpar⟩⟩
      have hSubA : (S2_r1.GA l j).bodyCarrier ⊆ (B_push xA).bodyEnv := by
        have h := hGA_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
        dsimp only at h; split_ifs at h with hp
        · exact h
        · exact (hp hpar).elim
      have hSubB : (S2_r1.GB l j).bodyCarrier ⊆ (B_push xB).bodyEnv := by
        have h := hGB_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
        dsimp only at h; split_ifs at h with hp
        · exact h
        · exact (hp hpar).elim
      refine ⟨fun k => ⟨(hExact xA k).mono_left hSubA, (hExact xB k).mono_left hSubB⟩,
        fun m => Disjoint.union_left ((hCresc xA m).mono_left hSubA) ((hCresc xB m).mono_left hSubB),
        ⟨(hBody_diam xA).mono hSubA, (hBody_diam xB).mono hSubB⟩⟩
    · let LB : Set M := (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
        (p.2 : Euc 2) ∈ OpenD2})
      have hSubA : (S2_r1.GA l j).bodyCarrier ⊆ LB := by
        have h := hGA_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
        simpa [hpar, LB] using h
      have hSubB : (S2_r1.GB l j).bodyCarrier ⊆ LB := by
        have h := hGB_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
        simpa [hpar, LB] using h
      have hLB_diam : HasControlDiameter r (extra05E_r1BodyRadius η_fill) LB :=
        hasControlDiameter_mono_radius hLoop_le_body (hLocBall_diam l j hpar)
      refine ⟨fun k => ⟨(hLocBall_clear_exact l j hpar k).mono_left hSubA,
          (hLocBall_clear_exact l j hpar k).mono_left hSubB⟩,
        fun m => (hLocBall_clear_Zextra l j hpar).mono (union_subset hSubA hSubB)
          ((Set.subset_iUnion (fun k => (Qv.Q.cornerChart k).chart.scaledEmbed '' v0ModelArchedCrescent) m).trans
            subset_union_right),
        ⟨hLB_diam.mono hSubA, hLB_diam.mono hSubB⟩⟩
  refine ⟨⟨{
      M_B := sep.M_B1
      validMB := extra05E_validCapBV2_mono hWhit_le_r1Cap sep.validMB1
      hTor_clear_exact := fun k l j => (sep.hM1_clear_stage1Tor k l j).mono_right subset_union_right
      hRetBase_clear_MB := fun k l => (sep.hM1_clear_retBase k l).mono_right subset_union_right
      hRetBase_clear_foreignNeckSlab := fun m l hml =>
        extra05E_retBase_clear_foreignNeckSlab_of_probe probe hRetBase_probe m l hml
      hRetBase_clear_capBdy := fun m l =>
        extra05E_retBase_clear_capBdy_of_outCaps outCaps.toF3S2 hRetBase_outCaps m l
      hS2Body_clear_exact := fun k l j => (hBody_props l j).1 k
      hS2Body_clear_crescent := fun m l j => (hBody_props l j).2.1 m
      hMB_inner_clear_crescent := sep.hMB1_inner_clear_crescent
      hMB_inner_clear_capBdy := sep.hMB1_inner_clear_capBdy
      hTop_inner_clear_capBdy := fun t m => (hTop_all t).2.1 m
      hMB_finDP := sep.hMB1_finDP
      hMB_dp_inner := sep.hMB1_dp_inner
      hMB_finCross := sep.hMB1_finCross
      hMB_cross_inner := sep.hMB1_cross_inner
      hBody_small := fun l j => (hBody_props l j).2.2
      hTop_small := fun t => (hTop_all t).1
      hTop_clear_neckSlab := fun k t => (hTop_all t).2.2.1 k
      hTop_hit_inner := fun k t => (hTop_all t).2.2.2.1 k
      hTop_hit_transv := fun k t => (hTop_all t).2.2.2.2.1 k
      Z_fill_r2 := Z_fill_r2
      hZfill_closed := hZfill_cl
      hZfill_disj := hZfill_disj
      hTop_pair := fun k t => hTop_pair t k }⟩, fun l j hnp ρ_out hρ => ?_⟩
  let LB : Set M := (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
    ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
    (p.2 : Euc 2) ∈ OpenD2})
  have hSubA : (S2_r1.GA l j).stage.toThickened.thickening ⊆ LB := by
    rw [← SwarmV5.swarmGuide_height1_bodyCarrier_eq]
    have h := hGA_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
    simpa [hnp, LB] using h
  have hSubB : (S2_r1.GB l j).stage.toThickened.thickening ⊆ LB := by
    rw [← SwarmV5.swarmGuide_height1_bodyCarrier_eq]
    have h := hGB_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
    simpa [hnp, LB] using h
  have hLB_disj_bB : Disjoint LB (v6StepDKbB Qv) :=
    (hLocBall_clear_Zextra l j hnp).mono_right (Set.iUnion_subset fun m =>
      (subset_union_right.trans (hCapBdy_sub_outCaps m)).trans (subset_union_left.trans subset_union_left))
  exact ⟨sub24Seal_v3bStageClear_of_v3 (S2_r1.GA l j).stage hρ
      (hLB_disj_bB.mono_left (sdiff_subset.trans hSubA)),
    sub24Seal_v3bStageClear_of_v3 (S2_r1.GB l j).stage hρ
      (hLB_disj_bB.mono_left (sdiff_subset.trans hSubB))⟩

/-- **1-Call Corollary (`sub24Seal_round1V2_of_carrier_resolution`)**:
Directly builds `(S2_r1, Nonempty (V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1))` from
`CdxUltra25CarrierBranchResolution` via `CdxUltra25_40`, with ZERO `hOpen_bB`! -/
theorem sub24Seal_round1V2_of_carrier_resolution
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (R : CdxUltra25CarrierBranchResolution S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (hBody_diam : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) (cdxUltra25_carrierPush (sep := sep) R x).bodyEnv)
    (hExact : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ),
      Disjoint (cdxUltra25_carrierPush (sep := sep) R x).bodyEnv
        (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (hCresc : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ),
      Disjoint (cdxUltra25_carrierPush (sep := sep) R x).bodyEnv
        ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent))
    (hParTop : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (G_br : SmoothModelGrope4D (extra05E_sub25_parBdry x) 1),
      Extra05EBranchChildrenMatch (cdxUltra25_carrierPush (sep := sep) R x) G_br →
      G_br.openCapsCarrier ⊆ (cdxUltra25_carrierPush (sep := sep) R x).openCapsEnv →
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G_br.childA i)) ∧
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G_br.childB i))) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1) ∧
      (∀ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
        ¬ S1.isParTorus l (j.cast (sep.hG_eq l)) →
        ∀ ρ_out : ℝ, (1 / 4 : ℝ) ≤ ρ_out →
          Sub24SealV3BStageClear (S2_r1.GA l j).stage (v6StepDKbB Qv) ρ_out ∧
          Sub24SealV3BStageClear (S2_r1.GB l j).stage (v6StepDKbB Qv) ρ_out) := by
  have hLoopLe : ∀ t, stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      SwarmV5.swarmGuidePieceRadius η_fill t := fun t =>
    (extra05E_loopFill_twoRoundEta_le η_fill t).trans <|
      (extra05E_twoRoundEta_le_thousandth_r1Whit η_fill t).trans <|
      (show (1 / 1000 : ℝ) * extra05_r1WhitRadius η_fill t ≤ extra05_r1WhitRadius η_fill t by
        linarith [(extra05_r1WhitRadius η_fill).pos t]).trans <|
      (show extra05_r1WhitRadius η_fill t ≤ extra05_r1CapRadius η_fill t by
        rw [extra05E_r1Whit_eq_twelfth_r1Cap η_fill t]
        linarith [(extra05_r1CapRadius η_fill).pos t]).trans <|
      (extra05E_r1Cap_le_topCapRadius η_fill t).trans <|
      (extra05_topCap_le_branchSub η_fill t).trans
        (SwarmV5.swarmTwoRoundBranchSubRadius_le (SwarmV5.swarmGuidePieceRadius η_fill) t)
  obtain ⟨S2_r1, hGA_body, hGB_body, hGA_open, hGB_open, hChildren⟩ :=
    cdxUltra25_stage2_of_carrier_branches_with_children S1 hLoopLe R
  exact ⟨S2_r1, sub24Seal_round1V2_of_stage2_and_carrier (sep := sep) probe hClear R S2_r1
    hGA_body hGB_body hGA_open hGB_open hChildren hBody_diam hExact hCresc hParTop⟩

end Round1V2Assembler

end V3BStageAndRound1V2

#print axioms sub24Seal_star_small_of_oneLip
#print axioms sub24Seal_multiPartner_bodyRoom
#print axioms sub24Seal_multiPartner_bodyRoom_with_donors
#print axioms sub24Seal_radialCompress_diffeo
#print axioms sub24Seal_radialCompress_cap
#print axioms sub24Seal_convexPatch_rayExit
#print axioms sub24Seal_puncturedDisk_path_avoiding_disjoint_localPatches
#print axioms sub24Seal_puncturedDisk_path_avoiding_convex_patches
#print axioms sub24Seal_v3bStageClear_mono
#print axioms sub24Seal_v3bStageClear_of_v3
#print axioms sub24Seal_v3bStageClear_of_baseReparam
#print axioms sub24Seal_round1V2_of_stage2_and_carrier
#print axioms sub24Seal_round1V2_of_carrier_resolution

end Poincare4DModern.Core
