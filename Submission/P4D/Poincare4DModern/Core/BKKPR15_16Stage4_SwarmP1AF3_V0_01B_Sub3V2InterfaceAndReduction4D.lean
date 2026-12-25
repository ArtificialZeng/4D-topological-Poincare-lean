import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05C_Sub3Reduction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub3` V2 — Obstruction-Free Interface & End-to-End Reduction
(`BKKPR15_16Stage4_SwarmP1AF3_V0_01B_Sub3V2InterfaceAndReduction4D`)

Provides the corrected V2 `Sub3` decomposition inside `SwarmP1AF3_V0_*` without modifying any
frozen `SwarmP1AExtra_05*` file, resolving ALL FOUR audited `05C` seam obstructions while
reusing frozen `05A`'s `SwarmP1AExtraCanonicalInv2` and frozen `05C`'s
`Extra05Round2SeparatedCores` + unconditionally closed `Sub3.4` (`swarmP1AExtra_sub3_4_coreUpdatePackaging_uncond`)
verbatim:

1. **Sub3.1 4D-thickening vs 2D-core fix** (audited in `V0_00_Sub31ObstructionAudit4D`):
   `V0SecondSphereFamilyGen` replaces `05C`'s provably empty 4D-thickening uniqueness
   (`(sphere m).core y ∈ S1.B.swarmRetainedBase S1.ρ m → y = u_hit m`) with the mathematically
   exact **2D-core uniqueness**
   `(sphere m).core y ∈ Set.range (Qv.Q.S.whitney m).core → y = u_hit m`
   plus `hDisj_foreignWhitney` (all foreign 2D Whitney cores avoided, unconditional under both
   `ExtraCorePred` and `ExtraFullPred`), alongside `V0SecondSphereFamilyForeignBaseGen` for the
   foreign-retained-base variant.
2. **Sub3.2/Sub3.3 Obstruction 11A + coord-swap + strip-homeo fix** (audited in
   `SwarmP1AF3_R2B_01_Sub32Obstructions4D` & board #15):
   `V0Round2TubedWhitneyFamilyGen`:
   - carries perturbed clean `M_B0` AND `topCap0` (eliminating all 4 triple-point and
     self-double-point `IsEmpty` obstructions of Obstruction 11A!),
   - uses literal `parabSheetF` / `parabSheetG` (fixing `05C`'s `0 ↔ 3` coordinate swap),
   - carries explicit smooth strip homeos `φ_F, φ_G : Idx → (Euc 2 ≃ₜ Euc 2)` with `δ_strip < ρ_c / 4`,
     strip cleanliness, and all general-position invariants consumed by `03C1`/`03C2`/`03C3A`.
3. **Obstruction 11B (`144×` Stage-2 body scale-gap) fix** (audited in
   `SwarmP1AF3_R2B_01_Sub32Obstructions4D`):
   Defines `V0CanonicalInv2TightBody : P1AStage4Round1InvPred` = `SwarmP1AExtraCanonicalRound1Witness`
   plus `HasControlDiameter r (chainControlRadius (extra05_r2WhitRadius η_fill) 2 _) (S2_r1.GA/GB l j).bodyCarrier`
   (50% slack above `Sub2.4`'s `C_par` at `r2Whit / 12`, and 13% slack below `r2Whit` after
   push-down + tubing along `S'_m`!), while keeping `P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_For`
   fully parametric over ANY `Inv2 : P1AStage4Round1InvPred` implying `SwarmP1AExtraCanonicalInv2`.
4. **End-to-End Wiring → Untouched Frozen `hP1A_v3`**:
   Exports `swarmP1AF3_V0_sub3_of_v2_sublemmas_forInv`, `swarmP1AF3_V0_sub3_of_v2_123_tightBody`,
   and `swarmP1AF3_V0_hP1A_v3_of_sub2_sub3V2_extraCore` / `_extraFull` landing directly on
   untouched frozen `Poincare4DModern.Core.hP1A_v3`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section V2Sub3Structures

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Corrected 2D-core-unique BKKPR Fig. 16.13 second transverse sphere family `S'_m`
(generic free-radius version). Replaces `05C`'s provably empty 4D-thickening uniqueness
with exact 2D-core uniqueness against `Set.range (Qv.Q.S.whitney m).core` and foreign
2D Whitney core disjointness `hDisj_foreignWhitney`. -/
structure V0SecondSphereFamilyGen
    {η η_branch : ControlRadius} (η_r1 : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch) : Type where
  sphere : Qv.Q.S.κ → CInfFramedSphere M (stage3WhitneyObstacle P Qv.Q.S.F')
  hBij : ∀ m (y : SphereS2) (v : ClosedD2), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((sphere m).framing (y, v)) ∘ sphereLocalFramedMap4D (sphere m) y)
      (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))
  hSmall : ∀ m, HasControlDiameter r η_r1 (Set.range (sphere m).framing)
  hDisj_tor : ∀ m l j,
    Disjoint (Set.range (sphere m).core) ((S1.t l).torusMap j '' modelPuncturedTorus4D)
  hDisj_foreignWhitney : ∀ m l, m ≠ l →
    Disjoint (Set.range (sphere m).core) (Set.range (Qv.Q.S.whitney l).core)
  hDisj_s2Body : ∀ m l j,
    Disjoint (Set.range (sphere m).core)
      ((S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GB l j).bodyCarrier)
  hDisj_neckSlab : ∀ m k,
    Disjoint (Set.range (sphere m).core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)
  hDisj_collar : ∀ m l,
    Disjoint (Set.range (sphere m).core) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  u_hit : Qv.Q.S.κ → SphereS2
  x_hit : Qv.Q.S.κ → ClosedD2
  hx_open : ∀ m, (x_hit m : Euc 2) ∈ OpenD2
  hx_inner : ∀ m, ‖(x_hit m : Euc 2)‖ < 1 / 2
  hx_retained : ∀ m (j : Fin (S1.C m).g), (S1.δ m).1 j < ‖(x_hit m : Euc 2) - (S1.C m).u j‖
  hHit_eq : ∀ m, (sphere m).core (u_hit m) = (Qv.Q.S.whitney m).core (x_hit m)
  hHit_mem_base : ∀ m, (sphere m).core (u_hit m) ∈ S1.B.swarmRetainedBase S1.ρ m
  hHit_unique : ∀ m (y : SphereS2),
    (sphere m).core y ∈ Set.range (Qv.Q.S.whitney m).core → y = u_hit m
  hHit_transv : ∀ m,
    manifoldTransverseSign4D P.orient (discCoreMap4D (Qv.Q.S.whitney m))
      (sphereLocalCoreMap4D (sphere m) (u_hit m)) (x_hit m).1 (sphereLocalCoord4D (u_hit m)) ≠ 0

/-- Canonical-radius alias for `V0SecondSphereFamilyGen` at
`chainControlRadius (extra05_r2WhitRadius η_fill) 2` (`= extra05_r2WhitRadius / 8`). -/
abbrev V0SecondSphereFamily
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)) : Type :=
  V0SecondSphereFamilyGen (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega))
    Qv hLift S1 S2_r1

/-- Strengthened second sphere family additionally certifying foreign 4D retained-base
disjointness `hDisj_foreignBase` (resolves board #23 & Obstruction 13 `#69`: Round-2 Whitney discs
tubed into `S'_m` avoid all foreign `S1.T l`; `hDisj_MB` dropped per `#69`/`#70`/`#73` as
`γ_neck ∪ γ_short` links `PlaneB ⊆ stage3WhitneyObstacle`, while `Sub3.2` Step C discharges
`hDisc_open_slope_off_capBdy` via the `w₀`-detour past `|w₀| = 1` at `basisB j`). -/
structure V0SecondSphereFamilyForeignBaseGen
    {η η_branch : ControlRadius} (η_r1 : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (M_B : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))) : Type
    extends V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1 where
  hDisj_foreignBase : ∀ m l, m ≠ l →
    Disjoint (Set.range (sphere m).core) (S1.B.swarmRetainedBase S1.ρ l)

/-- Canonical-radius alias for `V0SecondSphereFamilyForeignBaseGen`. -/
abbrev V0SecondSphereFamilyForeignBase
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (M_B : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))) : Type :=
  V0SecondSphereFamilyForeignBaseGen (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega))
    Qv hLift S1 S2_r1 M_B

/-- Compact straight-line crescent in `C_m` model coordinates (`v0ModelArchedCrescent`, board #59):
linearly connects `(63/64, 63/64)` (`b_B m`) to `(swarmR1 s, 1 - swarmBeta s * (1 - swarmG s))`
(`v0ModelExactNeck`) for `|s| ≤ 1 / 2`, `τ ∈ [0, 1]`, and `z₂`-direction `u 0 ≤ -1 / 2`.
Every point lies in `body.thickening ∪ range torusPuncture.framing` (`cliffRhoSq ≤ 2 / 64²`,
`63 / 64 ≤ ‖fst‖ ≤ ‖snd‖ ≤ 1`, `z 2 ≤ -63 / 128`) AND satisfies EITHER `‖snd‖ < 1` OR
`euc4FstCLM z = swarmR1 s • rotAngle2D (swarmShiftAngle (swarmThetaPreLong s)) torusBaseE0`
(`‖snd‖ = 1`), making it 100% algebraically disjoint from EVERY Round-1 `v0Scale1 δ_r1 '' D_m`
(`0 < δ_r1 < 1`), EVERY `swarmLiftParTorus` (`‖snd‖ < ‖fst‖`), `ModelWhitneyQuarter` (`z 2 ≥ 0`),
and `Sub2.4`'s `outCaps`, `M_B1 '' {‖u‖ < 1/2}`, `C_parA/B`, and `S2_r1.GA/GB`! -/
def v0ModelArchedCrescent : Set Euc4 :=
  {z : Euc4 | ∃ (s τ : ℝ) (u : Euc 2),
    |s| ≤ 1 / 2 ∧ τ ∈ Set.Icc (0 : ℝ) 1 ∧ ‖u‖ = 1 ∧ u 0 ≤ -(1 / 2 : ℝ) ∧
    z = euc2ProdToEuc4
      (((1 - τ) * (63 / 64 : ℝ) + τ * swarmR1 s) •
        rotAngle2D (swarmShiftAngle (swarmThetaPreLong s)) torusBaseE0,
       ((1 - τ) * (63 / 64 : ℝ) + τ * (1 - swarmBeta s * (1 - swarmG s))) • u)}

lemma isCompact_v0ModelArchedCrescent : IsCompact v0ModelArchedCrescent := by
  let S : Set (ℝ × ℝ × Euc 2) :=
    Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ
      (Metric.sphere (0 : Euc 2) 1 ∩ {u : Euc 2 | u 0 ≤ -(1 / 2 : ℝ)}))
  have hS_cpt : IsCompact S :=
    isCompact_Icc.prod (isCompact_Icc.prod
      ((isCompact_sphere (0 : Euc 2) 1).inter_right
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const)))
  let F : ℝ × ℝ × Euc 2 → Euc4 := fun p =>
    euc2ProdToEuc4
      (((1 - p.2.1) * (63 / 64 : ℝ) + p.2.1 * swarmR1 p.1) •
        rotAngle2D (swarmShiftAngle (swarmThetaPreLong p.1)) torusBaseE0,
       ((1 - p.2.1) * (63 / 64 : ℝ) + p.2.1 * (1 - swarmBeta p.1 * (1 - swarmG p.1))) • p.2.2)
  have hF_cont : ContinuousOn F S := by
    have hrot_cont : Continuous (fun t : ℝ => rotAngle2D t torusBaseE0) := by
      have hEq : (fun t : ℝ => rotAngle2D t torusBaseE0) = fun t =>
          (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => match i with | ⟨0, _⟩ => Real.cos t | ⟨1, _⟩ => Real.sin t) := by
        funext t; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
      rw [hEq]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact Real.continuous_cos
      · exact Real.continuous_sin
    have h1 : Continuous (fun p : ℝ × ℝ × Euc 2 =>
        ((1 - p.2.1) * (63 / 64 : ℝ) + p.2.1 * swarmR1 p.1) •
          rotAngle2D (swarmShiftAngle (swarmThetaPreLong p.1)) torusBaseE0) :=
      (((continuous_const.sub (continuous_fst.comp continuous_snd)).mul continuous_const).add
        ((continuous_fst.comp continuous_snd).mul (contDiff_swarmR1.continuous.comp continuous_fst))).smul
        (hrot_cont.comp (contDiff_swarmShiftAngle.continuous.comp
            (contDiff_swarmThetaPreLong.continuous.comp continuous_fst)))
    have h2 : ContinuousOn (fun p : ℝ × ℝ × Euc 2 =>
        ((1 - p.2.1) * (63 / 64 : ℝ) + p.2.1 * (1 - swarmBeta p.1 * (1 - swarmG p.1))) • p.2.2) S := by
      have hg : ContinuousOn (fun p : ℝ × ℝ × Euc 2 => swarmG p.1) S := by
        unfold swarmG
        exact ((continuous_const.mul ((continuous_const.sub (continuous_fst.pow 2)).sqrt))).continuousOn
      exact ((((continuous_const.sub (continuous_fst.comp continuous_snd)).mul continuous_const).continuousOn.add
        ((continuous_fst.comp continuous_snd).continuousOn.mul
          (continuousOn_const.sub ((contDiff_swarmBeta.continuous.comp continuous_fst).continuousOn.mul
            (continuousOn_const.sub hg)))))).smul (continuous_snd.comp continuous_snd).continuousOn
    exact euc2ProdToEuc4CLM.continuous.comp_continuousOn (h1.continuousOn.prodMk h2)
  have hEq : v0ModelArchedCrescent = F '' S := by
    ext z; constructor
    · rintro ⟨s, τ, u, hs, hτ, hu, hu0, rfl⟩
      exact ⟨(s, τ, u), ⟨abs_le.mp hs, hτ, mem_sphere_zero_iff_norm.mpr hu, hu0⟩, rfl⟩
    · rintro ⟨⟨s, τ, u⟩, ⟨hs, hτ, hu, hu0⟩, rfl⟩
      exact ⟨s, τ, u, abs_le.mpr hs, hτ, mem_sphere_zero_iff_norm.mp hu, hu0, rfl⟩
  rw [hEq]
  exact hS_cpt.image_of_continuousOn hF_cont

lemma v0ModelArchedCrescent_bounds {z : Euc4} (hz : z ∈ v0ModelArchedCrescent) :
    (63 / 64 : ℝ) ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ ‖euc4SndCLM z‖ ∧ ‖euc4SndCLM z‖ ≤ 1 ∧
    (1 - ‖euc4FstCLM z‖) ^ 2 + (1 - ‖euc4SndCLM z‖) ^ 2 ≤ 2 / 64 ^ 2 ∧
    z 2 ≤ -(63 / 128 : ℝ) ∧ z ∈ Metric.ball (0 : Euc4) 2 ∧
    (‖euc4SndCLM z‖ < 1 ∨
      ∃ s : ℝ, |s| ≤ 1 / 2 ∧
        euc4FstCLM z = swarmR1 s • rotAngle2D (swarmShiftAngle (swarmThetaPreLong s)) torusBaseE0 ∧
        ‖euc4SndCLM z‖ = 1) := by
  rcases hz with ⟨s, τ, u, hs, hτ, hu, hu0, rfl⟩
  have hs_sq : s ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
  have hr1b := swarmR1_bounds s
  have hbb := swarmBeta_bounds s
  have hge := swarmG_ge_63_64_of_sq_le hs_sq
  have hr2_ge : (63 / 64 : ℝ) ≤ 1 - swarmBeta s * (1 - swarmG s) := by
    by_cases hlo : (235 / 1000 : ℝ) < s ^ 2
    · have hlt := swarmG_lt_one_of_sq_gt hlo (by linarith)
      nlinarith
    · rw [swarmBeta_eq_zero (not_lt.mp hlo)]; norm_num
  have hr2_le : 1 - swarmBeta s * (1 - swarmG s) ≤ 1 := by
    by_cases hlo : (235 / 1000 : ℝ) < s ^ 2
    · have hlt := swarmG_lt_one_of_sq_gt hlo (by linarith)
      nlinarith
    · rw [swarmBeta_eq_zero (not_lt.mp hlo)]; norm_num
  have hr1_le_r2 : swarmR1 s ≤ 1 - swarmBeta s * (1 - swarmG s) := by
    by_cases hlo : (235 / 1000 : ℝ) < s ^ 2
    · rw [swarmR1_eq_63_64 (by linarith)]; exact hr2_ge
    · rw [swarmBeta_eq_zero (not_lt.mp hlo)]; linarith [hr1b.2]
  set R1 := (1 - τ) * (63 / 64 : ℝ) + τ * swarmR1 s
  set R2 := (1 - τ) * (63 / 64 : ℝ) + τ * (1 - swarmBeta s * (1 - swarmG s))
  have hR1_ge : (63 / 64 : ℝ) ≤ R1 := by dsimp only [R1]; nlinarith [hτ.1, hτ.2, hr1b.1]
  have hR1_le_R2 : R1 ≤ R2 := by dsimp only [R1, R2]; nlinarith [hτ.1, hτ.2, hr1_le_r2]
  have hR2_le : R2 ≤ 1 := by dsimp only [R2]; nlinarith [hτ.1, hτ.2, hr2_le]
  have hrot1 : ‖rotAngle2D (swarmShiftAngle (swarmThetaPreLong s)) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
  have hf_eq : euc4FstCLM (euc2ProdToEuc4 (R1 • rotAngle2D (swarmShiftAngle (swarmThetaPreLong s)) torusBaseE0, R2 • u)) =
      R1 • rotAngle2D (swarmShiftAngle (swarmThetaPreLong s)) torusBaseE0 := by
    simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hs_eq : euc4SndCLM (euc2ProdToEuc4 (R1 • rotAngle2D (swarmShiftAngle (swarmThetaPreLong s)) torusBaseE0, R2 • u)) =
      R2 • u := by
    simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hnf : ‖euc4FstCLM (euc2ProdToEuc4 (R1 • rotAngle2D (swarmShiftAngle (swarmThetaPreLong s)) torusBaseE0, R2 • u))‖ = R1 := by
    rw [hf_eq, norm_smul, Real.norm_of_nonneg (by linarith), hrot1, mul_one]
  have hns : ‖euc4SndCLM (euc2ProdToEuc4 (R1 • rotAngle2D (swarmShiftAngle (swarmThetaPreLong s)) torusBaseE0, R2 • u))‖ = R2 := by
    rw [hs_eq, norm_smul, Real.norm_of_nonneg (by linarith), hu, mul_one]
  have hz2 : (euc2ProdToEuc4 (R1 • rotAngle2D (swarmShiftAngle (swarmThetaPreLong s)) torusBaseE0, R2 • u)) 2 ≤ -(63 / 128 : ℝ) := by
    have h2 : (euc2ProdToEuc4 (R1 • rotAngle2D (swarmShiftAngle (swarmThetaPreLong s)) torusBaseE0, R2 • u)) 2 = R2 * u 0 := by
      simp [euc2ProdToEuc4]
    rw [h2]; nlinarith
  have hb2 : euc2ProdToEuc4 (R1 • rotAngle2D (swarmShiftAngle (swarmThetaPreLong s)) torusBaseE0, R2 • u) ∈ Metric.ball (0 : Euc4) 2 := by
    rw [mem_ball_zero_iff]
    set a : Euc 2 := R1 • rotAngle2D (swarmShiftAngle (swarmThetaPreLong s)) torusBaseE0
    set b : Euc 2 := R2 • u
    have ha : ‖a‖ = R1 := by
      dsimp only [a]; rw [norm_smul, Real.norm_of_nonneg (by linarith), hrot1, mul_one]
    have hb : ‖b‖ = R2 := by
      dsimp only [b]; rw [norm_smul, Real.norm_of_nonneg (by linarith), hu, mul_one]
    have hsq : ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = R1 ^ 2 + R2 ^ 2 := by
      rw [← ha, ← hb, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      ring
    nlinarith [norm_nonneg (euc2ProdToEuc4 (a, b))]
  refine ⟨by rw [hnf]; exact hR1_ge, by rw [hnf, hns]; exact hR1_le_R2, by rw [hns]; exact hR2_le, ?_, hz2, hb2, ?_⟩
  · rw [hnf, hns]; nlinarith
  · rw [hns]
    by_cases hlt : R2 < 1
    · exact Or.inl hlt
    · right
      have hR2_eq1 : R2 = 1 := le_antisymm hR2_le (not_lt.mp hlt)
      have hτ1 : τ = 1 := by
        dsimp only [R2] at hR2_eq1
        nlinarith [hτ.1, hτ.2, hr2_le]
      refine ⟨s, hs, ?_, hR2_eq1⟩
      rw [hf_eq]; simp [R1, hτ1]

/-- Stage-4 obstacle excluding `body.thickening ∪ torusPuncture` interior while retaining all
Stage-3 A/B cap attaching boundaries `b_A m ∪ b_B m` (used for pre-tubing fill `Z_fill_r2`, so
raw Round-2 Whitney discs avoid `b_A ∪ b_B`). Strictly a subset of `extra05_bodyAndNeckSlabObs Qv`
and closed. -/
def v0Stage4Obs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : Set M :=
  stage3WhitneyObstacle P Qv.Q.S.F' ∪
    (⋃ m : Qv.Q.S.κ, (Qv.Q.S.outerCollar m).collarMap '' outerCollarClosedHalf) ∪
    (⋃ m : Qv.Q.S.κ,
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) ∪
    (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)

/-- Stage-4 post-tubing obstacle (`v0Stage4Obs_noCapBdy Qv`, board #45 & #50): drops `b_A ∪ b_B`
(which tubes pushing down `GA/GB` across `basisA/B` onto `S1.t` necessarily cross), retaining
`stage3WhitneyObstacle ∪ outerCollarClosedHalf ∪ exactNeckAndSlab`. -/
def v0Stage4Obs_noCapBdy
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : Set M :=
  stage3WhitneyObstacle P Qv.Q.S.F' ∪
    (⋃ m : Qv.Q.S.κ, (Qv.Q.S.outerCollar m).collarMap '' outerCollarClosedHalf) ∪
    (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)

lemma v0Stage4Obs_noCapBdy_subset_v0Stage4Obs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) :
    v0Stage4Obs_noCapBdy Qv ⊆ v0Stage4Obs Qv := by
  rintro x ((hW | hCol) | hNS)
  · exact Or.inl (Or.inl (Or.inl hW))
  · exact Or.inl (Or.inl (Or.inr hCol))
  · exact Or.inr hNS

lemma v0Stage4Obs_noCapBdy_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv) :
    IsClosed (v0Stage4Obs_noCapBdy Qv) := by
  refine (Qv.Q.S.isClosed_obstacleW.union ?_).union
    (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1
  refine (Qv.Q.S.outerCollar_lf.subset fun m => Set.image_subset_range _ _).isClosed_iUnion fun m => ?_
  exact (isCompact_outerCollarClosedHalf.image (Qv.Q.S.outerCollar m).isEmbedding.continuous).isClosed

lemma v0Stage4Obs_subset_extra05
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) :
    v0Stage4Obs Qv ⊆ extra05_bodyAndNeckSlabObs Qv := by
  rintro x (((hW | hCol) | hBdy) | hNS)
  · exact Or.inl (Or.inl (Or.inl hW))
  · exact Or.inl (Or.inl (Or.inr hCol))
  · rcases Set.mem_iUnion.mp hBdy with ⟨m, hA | hB⟩
    · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inl ((Qv.Q.transverseSurface m).body.basisA_subset _ hA)⟩))
    · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inl ((Qv.Q.transverseSurface m).body.basisB_subset _ hB)⟩))
  · exact Or.inr hNS

lemma v0Stage4Obs_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv) :
    IsClosed (v0Stage4Obs Qv) := by
  have hAtt_cpt : CompactSpace attachingRegion := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    have hcl : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
      isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  refine ((Qv.Q.S.isClosed_obstacleW.union ?_).union ?_).union
    (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1
  · refine (Qv.Q.S.outerCollar_lf.subset fun m => Set.image_subset_range _ _).isClosed_iUnion fun m => ?_
    exact (isCompact_outerCollarClosedHalf.image (Qv.Q.S.outerCollar m).isEmbedding.continuous).isClosed
  · refine (Qv.Q.transverse_lf.subset fun m => Set.union_subset
      (((Qv.Q.transverseSurface m).body.basisA_subset _).trans (Set.subset_union_left.trans Set.subset_union_left))
      (((Qv.Q.transverseSurface m).body.basisB_subset _).trans (Set.subset_union_left.trans Set.subset_union_left))).isClosed_iUnion
        fun m => ?_
    exact (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).isEmbedding.continuous).isClosed.union
      (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).isEmbedding.continuous).isClosed

/-- Valid Round-1 B-cap bundle dropping unused `hInnerOwnBody` (board #23: fingers pushed off
Round-1 contraction spheres enter `body.thickening m`, while `Sub3.1`–`Sub3.4` only need
collar/radius/outerCollar/Whitney/inner-neckSlab/parallel-torus clearances). -/
structure V0ValidCapBV2
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (η_cap : ControlRadius)
    (M_B : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))) : Prop where
  hCollar : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (M_B k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)
  hSmall : ∀ k, HasControlDiameter r η_cap (Set.range (M_B k).disc.framing)
  hOuterCollarCore : ∀ k l,
    Disjoint (Set.range (M_B k).disc.core) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hWhitneyCore : ∀ k l,
    Disjoint (Set.range (M_B k).disc.core) (Set.range (Qv.Q.S.whitney l).core)
  hInner_clear_neckSlab : ∀ k m,
    Disjoint ((M_B k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)
  hCoreDisjPar : ∀ k l (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
    Disjoint (Set.range (M_B k).disc.core)
      ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
        (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
        swarmFullThickTorus4D)

lemma V0ValidCapBV2.ofValidCapB
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {η_cap : ControlRadius}
    {M_B : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))}
    (h : SwarmP1AExtraValidCapB Qv hLift η_cap M_B) :
    V0ValidCapBV2 Qv hLift η_cap M_B where
  hCollar := h.hCollar
  hSmall := h.hSmall
  hOuterCollarCore := h.hOuterCollarCore
  hWhitneyCore := h.hWhitneyCore
  hInner_clear_neckSlab := h.hInner_clear_neckSlab
  hCoreDisjPar := h.hCoreDisjPar

/-- Obstruction-11B-free, `hFreePar`-free, AND `body.thickening`-free Round-1→Round-2 witness
structure (generic free-radius version). Uses `V0ValidCapBV2`, `v0Stage4Obs Qv`, tight
`bodyCarrier ≤ η_body`, and `hRetBase_clear_foreignNeckSlab` (discharged by `Sub2.4`'s 1-pt-per-`l`
probe in `Z_extra`, enabling `V0SecondSphereFamilyForeignBase` in `Sub3.1`!). -/
structure V0Round1WitnessV2Gen
    {η η_branch : ControlRadius} (η_r1 η_body : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch) : Type where
  M_B : ∀ k : Qv.Q.S.κ,
    SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))
  validMB : V0ValidCapBV2 Qv hLift η_r1 M_B
  hTor_clear_exact : ∀ k l j,
    Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k))
  hRetBase_clear_MB : ∀ k l : Qv.Q.S.κ,
    Disjoint (S1.B.swarmRetainedBase S1.ρ l) (Set.range (M_B k).disc.core)
  hRetBase_clear_foreignNeckSlab : ∀ m l : Qv.Q.S.κ, m ≠ l →
    Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)
  hRetBase_clear_capBdy : ∀ m l : Qv.Q.S.κ,
    Disjoint (S1.B.swarmRetainedBase S1.ρ l)
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  hS2Body_clear_exact : ∀ k l j,
    Disjoint (S2_r1.GA l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)) ∧
    Disjoint (S2_r1.GB l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k))
  hS2Body_clear_crescent : ∀ m l j,
    Disjoint ((S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GB l j).bodyCarrier)
      ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)
  hMB_inner_clear_crescent : ∀ k m : Qv.Q.S.κ,
    Disjoint ((M_B k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)
  hMB_inner_clear_capBdy : ∀ k m : Qv.Q.S.κ,
    Disjoint ((M_B k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  hTop_inner_clear_capBdy : ∀ (t : Extra05TopCapIdx S2_r1) (m : Qv.Q.S.κ),
    Disjoint ((extra05_topCap S2_r1 t).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  hMB_finDP : ∀ k, (M_B k).disc.doublePoints.Finite
  hMB_dp_inner : ∀ k (u v : ClosedD2), u ≠ v →
    (M_B k).disc.core u = (M_B k).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hMB_finCross : ∀ k l, k ≠ l →
    {uv : ClosedD2 × ClosedD2 | (M_B k).disc.core uv.1 = (M_B l).disc.core uv.2}.Finite
  hMB_cross_inner : ∀ k l, k ≠ l → ∀ u v : ClosedD2,
    (M_B k).disc.core u = (M_B l).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hBody_small : ∀ l j,
    HasControlDiameter r η_body (S2_r1.GA l j).bodyCarrier ∧
    HasControlDiameter r η_body (S2_r1.GB l j).bodyCarrier
  hTop_small : ∀ t : Extra05TopCapIdx S2_r1,
    HasControlDiameter r η_r1 (Set.range (extra05_topCap S2_r1 t).disc.framing)
  hTop_clear_neckSlab : ∀ k (t : Extra05TopCapIdx S2_r1),
    Disjoint (Set.range (extra05_topCap S2_r1 t).disc.core)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)
  hTop_hit_inner : ∀ k (t : Extra05TopCapIdx S2_r1) (u v : ClosedD2),
    (extra05_topCap S2_r1 t).disc.core u = (M_B k).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hTop_hit_transv : ∀ k (t : Extra05TopCapIdx S2_r1) (u v : ClosedD2),
    (extra05_topCap S2_r1 t).disc.core u = (M_B k).disc.core v →
      IsManifoldTransverseAt 4
        (discCoreMap4D (extra05_topCap S2_r1 t).disc) (discCoreMap4D (M_B k).disc) u.1 v.1
  Z_fill_r2 : Set M
  hZfill_closed : IsClosed Z_fill_r2
  hZfill_disj : Disjoint Z_fill_r2 (v0Stage4Obs Qv)
  hTop_pair : ∀ k (t : Extra05TopCapIdx S2_r1),
    Extra05CapPairInZ (r := r) P.orient η_r1
      (v0Stage4Obs Qv) Z_fill_r2 (extra05_topCap S2_r1 t) (M_B k)

/-- A witness for a radius is a witness for every larger radius. -/
def V0Round1WitnessV2Gen.widen
    {η η_branch η_r1 η_r1' η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (hle : ∀ t : HalfLine, η_r1 t ≤ η_r1' t)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1) :
    V0Round1WitnessV2Gen η_r1' η_body Qv hLift S1 S2_r1 :=
  { W with
    validMB := { W.validMB with
      hSmall := fun k => hasControlDiameter_mono_radius hle (W.validMB.hSmall k) }
    hTop_small := fun t => hasControlDiameter_mono_radius hle (W.hTop_small t)
    hTop_pair := fun k t =>
      let ⟨pair, hfill⟩ := W.hTop_pair k t
      ⟨{ pair with fill := fun p =>
          let ⟨D, hb, hd, hs⟩ := pair.fill p
          ⟨D, hb, hd, hasControlDiameter_mono_radius hle hs⟩ },
       fun p =>
        let ⟨D, hb, hz, hs⟩ := hfill p
        ⟨D, hb, hz, hasControlDiameter_mono_radius hle hs⟩⟩ }

/-- Stated for arbitrary radii: for two concrete radii the kernel would first compare them by computation. -/
lemma V0Round1WitnessV2Gen.widen_M_B
    {η η_branch η_r1 η_r1' η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (hle : ∀ t : HalfLine, η_r1 t ≤ η_r1' t)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1) :
    (W.widen hle).M_B = W.M_B := rfl

/-- Canonical V2 Round-1→Round-2 witness (no `hFreePar`, tight `bodyCarrier ≤ r2Whit / 8`). -/
abbrev V0Round1WitnessV2
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)) : Type :=
  V0Round1WitnessV2Gen (extra05_r1CapRadius η_fill)
    (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega))
    Qv hLift S1 S2_r1

/-- **Authoritative Obstruction-Free V2 `Inv2` Predicate (`V0CanonicalInv2V2`)**:
removes unused/obstructed `hFreePar` (board #20) AND enforces tight `bodyCarrier ≤ r2Whit / 8`
(fixing Obstruction 11B from #18). -/
def V0CanonicalInv2V2 : P1AStage4Round1InvPred :=
  fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift S1 S2_r1 =>
    Nonempty (V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)

/-- Any `V0CanonicalInv2TightBody` witness immediately yields a `V0Round1WitnessV2` (forgetting `hFreePar`). -/
def V0Round1WitnessV2.ofCanonicalTight
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    (W : SwarmP1AExtraCanonicalRound1Witness η_fill Qv hLift S1 S2_r1)
    (hBody : ∀ l j,
      HasControlDiameter r (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega))
        (S2_r1.GA l j).bodyCarrier ∧
      HasControlDiameter r (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega))
        (S2_r1.GB l j).bodyCarrier)
    (hRetNS : ∀ m l : Qv.Q.S.κ, m ≠ l →
      Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (hRetBdy : ∀ m l : Qv.Q.S.κ,
      Disjoint (S1.B.swarmRetainedBase S1.ρ l)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map))
    (hS2Cresc : ∀ m l j,
      Disjoint ((S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GB l j).bodyCarrier)
        ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent))
    (hMBCresc : ∀ k m : Qv.Q.S.κ,
      Disjoint ((W.M_B k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
        ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent))
    (hMBBdy : ∀ k m : Qv.Q.S.κ,
      Disjoint ((W.M_B k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map))
    (hTopBdy : ∀ (t : Extra05TopCapIdx S2_r1) (m : Qv.Q.S.κ),
      Disjoint ((extra05_topCap S2_r1 t).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map))
    (hMB_finDP : ∀ k, (W.M_B k).disc.doublePoints.Finite)
    (hMB_dp_inner : ∀ k (u v : ClosedD2), u ≠ v →
      (W.M_B k).disc.core u = (W.M_B k).disc.core v →
        ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2)
    (hMB_finCross : ∀ k l, k ≠ l →
      {uv : ClosedD2 × ClosedD2 | (W.M_B k).disc.core uv.1 = (W.M_B l).disc.core uv.2}.Finite)
    (hMB_cross_inner : ∀ k l, k ≠ l → ∀ u v : ClosedD2,
      (W.M_B k).disc.core u = (W.M_B l).disc.core v →
        ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) :
    V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1 where
  M_B := W.M_B
  validMB := V0ValidCapBV2.ofValidCapB W.validMB
  hTor_clear_exact := W.hTor_clear_exact
  hRetBase_clear_MB := W.hRetBase_clear_MB
  hRetBase_clear_foreignNeckSlab := hRetNS
  hRetBase_clear_capBdy := hRetBdy
  hS2Body_clear_exact := W.hS2Body_clear_exact
  hS2Body_clear_crescent := hS2Cresc
  hMB_inner_clear_crescent := hMBCresc
  hMB_inner_clear_capBdy := hMBBdy
  hTop_inner_clear_capBdy := hTopBdy
  hMB_finDP := hMB_finDP
  hMB_dp_inner := hMB_dp_inner
  hMB_finCross := hMB_finCross
  hMB_cross_inner := hMB_cross_inner
  hBody_small := hBody
  hTop_small := W.hTop_small
  hTop_clear_neckSlab := W.hTop_clear_neckSlab
  hTop_hit_inner := W.hTop_hit_inner
  hTop_hit_transv := W.hTop_hit_transv
  Z_fill_r2 := W.Z_fill_r2
  hZfill_closed := W.hZfill_closed
  hZfill_disj := W.hZfill_disj.mono_right (v0Stage4Obs_subset_extra05 Qv)
  hTop_pair := fun k t =>
    let ⟨pair, hfill⟩ := W.hTop_pair k t
    ⟨{ finite := pair.finite
       inv := pair.inv
       involutive := pair.involutive
       no_fixed := pair.no_fixed
       sign_abs := pair.sign_abs
       opposite := pair.opposite
       hit := pair.hit
       fill := fun p =>
         let ⟨D, h1, h2, h3⟩ := pair.fill p
         ⟨D, h1, h2.mono_right (v0Stage4Obs_subset_extra05 Qv), h3⟩ }, hfill⟩

/-- Obstruction-11B-free witness-chain invariant strengthening `SwarmP1AExtraCanonicalInv2`
by ONE conjunct: every Round-1 Stage-2 branch `bodyCarrier` has diameter
`chainControlRadius (extra05_r2WhitRadius η_fill) 2` (`= extra05_r2WhitRadius / 8`), giving 50%
slack above `Sub2.4`'s `C_par` (`r2Whit / 12`) and 13% slack below `extra05_r2WhitRadius` after
pushing Round-2 Whitney discs down along `bodyCarrier` and tubing into `S'_m`. -/
def V0CanonicalInv2TightBody : P1AStage4Round1InvPred :=
  fun η_fill _ _ _ _ _ r' _ _ _ Qv hLift S1 S2_r1 =>
    ∃ _W : SwarmP1AExtraCanonicalRound1Witness η_fill Qv hLift S1 S2_r1,
      ∀ l j,
        HasControlDiameter r' (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega))
          (S2_r1.GA l j).bodyCarrier ∧
        HasControlDiameter r' (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega))
          (S2_r1.GB l j).bodyCarrier

/-- `V0CanonicalInv2TightBody` strictly strengthens frozen `SwarmP1AExtraCanonicalInv2`. -/
theorem swarmP1AF3_V0_tightBodyInv2_implies_canonicalInv2
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    (hInv : V0CanonicalInv2TightBody η_fill Qv hLift S1 S2_r1) :
    SwarmP1AExtraCanonicalInv2 η_fill Qv hLift S1 S2_r1 :=
  let ⟨W, _⟩ := hInv
  ⟨W⟩

/-- Obstruction-11A-free, `parabSheetF`/`parabSheetG`-aligned Round-2 tubed Whitney family
(generic free-radius version, completely decoupled from `W` / `Inv2`).
Carries perturbed clean `M_B0` and `topCap0`, explicit smooth strip homeos `φ_F`/`φ_G`,
strip cleanliness, and every general-position invariant required by `03C1`/`03C2`/`03C3A`. -/
structure V0Round2TubedWhitneyFamilyGen
    {η η_branch : ControlRadius} (η_r1 η_r2W : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch) : Type 1 where
  /-- Perturbed clean B-caps `M_B0` (preserves outer half-collar & all clearances). -/
  M_B0 : ∀ k : Qv.Q.S.κ,
    SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))
  hMB0_collar : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (M_B0 k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)
  hMB0_small : ∀ k, HasControlDiameter r η_r1 (Set.range (M_B0 k).disc.framing)
  hMB0_outerCollar : ∀ k l,
    Disjoint (Set.range (M_B0 k).disc.core) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hMB0_whitney : ∀ k l,
    Disjoint (Set.range (M_B0 k).disc.core) (Set.range (Qv.Q.S.whitney l).core)
  hMB0_tor : ∀ k l j,
    Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ExactDualCore Qv k (M_B0 k))
  hMB0_s2Body : ∀ k l j,
    Disjoint (S2_r1.GA l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B0 k)) ∧
    Disjoint (S2_r1.GB l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B0 k))
  /-- Perturbed clean Stage-2 top caps `topCap0` (eliminates Obstruction 11A triple points &
  self-double-point hits; may be taken equal to `extra05_topCap S2_r1` when already clean). -/
  topCap0 : ∀ t : Extra05TopCapIdx S2_r1, SmoothCap4D (extra05_topCapBdry S2_r1 t)
  hTop0_finDP : ∀ t, (topCap0 t).disc.doublePoints.Finite
  hTop0_small : ∀ t, HasControlDiameter r η_r1 (Set.range (topCap0 t).disc.framing)
  hTop0_ownBranch : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (b1 b2 : Bool)
    (i : Fin (if b1 then (S2_r1.GB k j).stage.toThickened.genus else (S2_r1.GA k j).stage.toThickened.genus)),
    Disjoint (swarmTwoRoundOpenCap (topCap0 ⟨k, j, b1, b2, i⟩))
      ((S1.T k).stage.toThickened.thickening ∪
        if b1 then (S2_r1.GB k j).bodyCarrier else (S2_r1.GA k j).bodyCarrier)
  hTop0_otherOwn : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (b1 b2 : Bool)
    (i : Fin (if b1 then (S2_r1.GB k j).stage.toThickened.genus else (S2_r1.GA k j).stage.toThickened.genus)),
    Disjoint (Set.range (topCap0 ⟨k, j, b1, b2, i⟩).disc.core)
      (if b1 then
        (⋃ j', (S2_r1.GA k j').bodyCarrier) ∪ (⋃ j' : {j' // j' ≠ j}, (S2_r1.GB k j'.1).bodyCarrier)
      else
        (⋃ j' : {j' // j' ≠ j}, (S2_r1.GA k j'.1).bodyCarrier) ∪ (⋃ j', (S2_r1.GB k j').bodyCarrier))
  hTop0_foreignBody : ∀ (t : Extra05TopCapIdx S2_r1) (m : Qv.Q.S.κ), m ≠ t.1 →
    Disjoint (Set.range (topCap0 t).disc.core)
      ((S1.T m).stage.toThickened.thickening ∪
        (⋃ j', (S2_r1.GA m j').bodyCarrier) ∪ (⋃ j', (S2_r1.GB m j').bodyCarrier))
  hTop0_ownCollar : ∀ t : Extra05TopCapIdx S2_r1,
    Disjoint (Set.range (topCap0 t).disc.core)
      ((Qv.Q.S.outerCollar t.1).collarMap '' outerCollarClosedHalf)
  hTop0_foreignCollar : ∀ (t : Extra05TopCapIdx S2_r1) (m : Qv.Q.S.κ), m ≠ t.1 →
    Disjoint (Set.range (topCap0 t).disc.core) (Set.range (Qv.Q.S.outerCollar m).collarMap)
  hTop0_clear_neckSlab : ∀ k (t : Extra05TopCapIdx S2_r1),
    Disjoint (Set.range (topCap0 t).disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)
  /-- Paired intersection indexing between `topCap0` and `M_B0`. -/
  Idx : Type
  topIdx : Idx → Extra05TopCapIdx S2_r1
  capBIdx : Idx → Qv.Q.S.κ
  uPos : Idx → ClosedD2
  uNeg : Idx → ClosedD2
  vPos : Idx → ClosedD2
  vNeg : Idx → ClosedD2
  hHitPos : ∀ i, (topCap0 (topIdx i)).disc.core (uPos i) = (M_B0 (capBIdx i)).disc.core (vPos i)
  hHitNeg : ∀ i, (topCap0 (topIdx i)).disc.core (uNeg i) = (M_B0 (capBIdx i)).disc.core (vNeg i)
  hOppSign : ∀ i,
    manifoldTransverseSign4D P.orient
      (discCoreMap4D (topCap0 (topIdx i)).disc)
      (discCoreMap4D (M_B0 (capBIdx i)).disc) (uPos i).1 (vPos i).1 =
    - manifoldTransverseSign4D P.orient
      (discCoreMap4D (topCap0 (topIdx i)).disc)
      (discCoreMap4D (M_B0 (capBIdx i)).disc) (uNeg i).1 (vNeg i).1
  hCoverHits : ∀ (k : Qv.Q.S.κ) (t : Extra05TopCapIdx S2_r1) (u v : ClosedD2),
    (topCap0 t).disc.core u = (M_B0 k).disc.core v →
      ∃ i : Idx, topIdx i = t ∧ capBIdx i = k ∧
        ((u = uPos i ∧ v = vPos i) ∨ (u = uNeg i ∧ v = vNeg i))
  /-- Smooth collar charts `Φ_col` and explicit strip homeos `φ_F, φ_G` matching literal
  `parabSheetF` and `parabSheetG` (exact output of `close3_pair_collar_and_filled_whitney`). -/
  ρ_c : Idx → ℝ
  hρc0 : ∀ i, 0 < ρ_c i
  hρc1 : ∀ i, ρ_c i < 1 / 4
  Φ_col : Idx → Euc4 → M
  hΦ_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_col i)
    (Metric.thickening (ρ_c i) parabLensBdry4D)
  hΦ_inj : ∀ i, Set.InjOn (Φ_col i) (Metric.thickening (ρ_c i) parabLensBdry4D)
  hΦ_bij : ∀ i, ∀ z ∈ Metric.thickening (ρ_c i) parabLensBdry4D,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col i z) ∘ Φ_col i) z)
  φ_F : Idx → (Euc 2 ≃ₜ Euc 2)
  φ_G : Idx → (Euc 2 ≃ₜ Euc 2)
  hφF_cd : ∀ i, ContDiff ℝ ∞ (φ_F i)
  hφF_inv : ∀ i, ContDiff ℝ ∞ (φ_F i).symm
  hφG_cd : ∀ i, ContDiff ℝ ∞ (φ_G i)
  hφG_inv : ∀ i, ContDiff ℝ ∞ (φ_G i).symm
  δ_strip : Idx → ℝ
  hδs0 : ∀ i, 0 < δ_strip i
  hδs_lt : ∀ i, δ_strip i < ρ_c i / 4
  hφF_pts : ∀ i,
    φ_F i (WithLp.toLp 2 ![(1 : ℝ), 0]) = (vPos i).1 ∧
    φ_F i (WithLp.toLp 2 ![(-1 : ℝ), 0]) = (vNeg i).1
  hφG_pts : ∀ i,
    φ_G i (WithLp.toLp 2 ![(0 : ℝ), 1]) = (uPos i).1 ∧
    φ_G i (WithLp.toLp 2 ![(0 : ℝ), -1]) = (uNeg i).1
  hφF_ball : ∀ i,
    φ_F i '' {p : Euc 2 | |p 0| ≤ 1 + δ_strip i ∧ |p 1| ≤ δ_strip i} ⊆ Metric.ball (0 : Euc 2) (1 / 2)
  hφG_ball : ∀ i,
    φ_G i '' {p : Euc 2 | |p 0| ≤ δ_strip i ∧ |p 1| ≤ 1 + δ_strip i} ⊆ Metric.ball (0 : Euc 2) (1 / 2)
  hΦ_sheetF : ∀ i, ∀ s t : ℝ, |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
    Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t])) =
      discCoreMap4D (M_B0 (capBIdx i)).disc (φ_F i (WithLp.toLp 2 ![s, t]))
  hΦ_sheetG : ∀ i, ∀ t s : ℝ, |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
    Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) =
      discCoreMap4D (topCap0 (topIdx i)).disc (φ_G i (WithLp.toLp 2 ![t, s]))
  /-- Strip cleanliness (prevents sheet-jumping at double points). -/
  hF_strip_clean : ∀ i k (v : ClosedD2), ∀ s t : ℝ, |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
    (M_B0 k).disc.core v = Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t])) →
      k = capBIdx i ∧ v.1 = φ_F i (WithLp.toLp 2 ![s, t])
  hG_strip_clean : ∀ i (u : ClosedD2), ∀ t s : ℝ, |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
    (topCap0 (topIdx i)).disc.core u = Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) →
      u.1 = φ_G i (WithLp.toLp 2 ![t, s])
  /-- Smooth framed immersed Whitney discs `disc i`, locally finite & obstacle-clear
  (uses `v0Stage4Obs_noCapBdy Qv`, dropping `b_A ∪ b_B` per board #45 & #50 while retaining
  `hDisc_open_slope_off_capBdy` so `Sub3.3` push-off of `M_B0` preserves `open_disj_bdy`). -/
  disc : ∀ i, FramedWhitneyDiscOnCollar4D r η_r2W
    (v0Stage4Obs_noCapBdy Qv) (ρ_c i) (Φ_col i)
  hDisc_open_slope_off_capBdy : ∀ (i : Idx) (k : Qv.Q.S.κ) (p_q : Euc 2) (v : ClosedD2),
    p_q ∈ parabLensInt2D → (disc i).wCore p_q = (M_B0 k).disc.core v →
    ∃ c : ℝ, |p_q 0 + c| < 1 ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        (disc i).wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉
          Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map
  hCol_lf : LocallyFinite fun i : Idx => (disc i).wCore '' parabLens2D
  hCol_bdry_pw : Pairwise fun i j : Idx =>
    Disjoint (Φ_col i '' Metric.thickening (ρ_c i) parabLensBdry4D)
      (Φ_col j '' Metric.thickening (ρ_c j) parabLensBdry4D)
  hDisj_stage1 : ∀ i l,
    Disjoint ((disc i).wCore '' parabLens2D) (S1.T l).stage.toThickened.thickening
  hDisj_s2Body : ∀ i l j,
    Disjoint ((disc i).wCore '' parabLens2D)
      ((S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GB l j).bodyCarrier)
  hDisj_collar : ∀ i l,
    Disjoint ((disc i).wCore '' parabLens2D) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hDisj_whitney : ∀ i l,
    Disjoint ((disc i).wCore '' parabLens2D) (Set.range (Qv.Q.S.whitney l).core)
  hSmall : ∀ i, HasControlDiameter r η_r2W ((disc i).wCore '' parabLens2D)
  /-- General-position fields directly discharged by `close3_pair_collar_and_filled_whitney`
  (`surf`/`P_pts`/`curve`) and consumed by `03C1`/`03C2`/`03C3A`. -/
  hDisc_fin_MB : ∀ i k,
    {pv : Euc 2 × ClosedD2 | pv.1 ∈ parabLensInt2D ∧ (disc i).wCore pv.1 = (M_B0 k).disc.core pv.2}.Finite
  hDisc_fin_top : ∀ i (t : Extra05TopCapIdx S2_r1),
    {pu : Euc 2 × ClosedD2 | pu.1 ∈ parabLensInt2D ∧
      (disc i).wCore pu.1 = (topCap0 t).disc.core pu.2}.Finite
  hDisc_fin_cross : ∀ i j, i ≠ j →
    {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
      (disc i).wCore pq.1 = (disc j).wCore pq.2}.Finite
  hDisc_cross_int : ∀ i j, i ≠ j → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
    (disc i).wCore p = (disc j).wCore q → p ∈ parabLensInt2D ∧ q ∈ parabLensInt2D
  hDisc_transv_MB : ∀ i k (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (disc i).wCore p = (M_B0 k).disc.core v →
      ‖(v : Euc 2)‖ < 1 / 2 ∧
      IsManifoldTransverseAt 4 (disc i).wCore (discCoreMap4D (M_B0 k).disc) p v.1
  hDisc_transv_top : ∀ i (t : Extra05TopCapIdx S2_r1) (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
    (disc i).wCore p = (topCap0 t).disc.core u →
      ‖(u : Euc 2)‖ < 1 / 2 ∧
      IsManifoldTransverseAt 4 (disc i).wCore (discCoreMap4D (topCap0 t).disc) p u.1
  hDisc_transv_cross : ∀ i j, i ≠ j → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
    IsManifoldTransverseAt 4 (disc i).wCore (disc j).wCore p q
  hDisc_MB_no_dp_W : ∀ i k (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (disc i).wCore p = (M_B0 k).disc.core v →
      ∀ p' ∈ parabLens2D, p' ≠ p → (disc i).wCore p' ≠ (disc i).wCore p
  hDisc_MB_no_dp_MB : ∀ i k (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (disc i).wCore p = (M_B0 k).disc.core v →
      ∀ v' : ClosedD2, (M_B0 k).disc.core v' = (disc i).wCore p → v' = v
  hDisc_MB_no_cross : ∀ i j, i ≠ j → ∀ k (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (disc i).wCore p = (M_B0 k).disc.core v → (disc i).wCore p ∉ (disc j).wCore '' parabLens2D
  hDisc_MB_no_top : ∀ i k (t : Extra05TopCapIdx S2_r1) (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (disc i).wCore p = (M_B0 k).disc.core v → (disc i).wCore p ∉ Set.range (topCap0 t).disc.core
  hDisc_int_disj_Fstrip : ∀ i j, ∀ p ∈ parabLensInt2D, ∀ s t : ℝ,
    |s| ≤ 1 + δ_strip j → |t| ≤ δ_strip j →
    (disc i).wCore p ≠ Φ_col j (parabSheetF (WithLp.toLp 2 ![s, t]))
  hDisc_int_disj_Garc_self : ∀ i, ∀ p ∈ parabLensInt2D, ∀ s : ℝ,
    |s| ≤ 1 + δ_strip i →
    (disc i).wCore p ≠ Φ_col i (parabSheetG (WithLp.toLp 2 ![0, s]))
  hDisc_int_disj_Gstrip_ne : ∀ i j, i ≠ j → ∀ p ∈ parabLensInt2D, ∀ t s : ℝ,
    |s| ≤ 1 + δ_strip j → |t| ≤ δ_strip j →
    (disc i).wCore p ≠ Φ_col j (parabSheetG (WithLp.toLp 2 ![t, s]))
  hDisc_top_no_dp_W : ∀ i (t : Extra05TopCapIdx S2_r1) (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
    (disc i).wCore p = (topCap0 t).disc.core u →
      ∀ p' ∈ parabLens2D, p' ≠ p → (disc i).wCore p' ≠ (disc i).wCore p
  hDisc_top_no_dp_top : ∀ i (t : Extra05TopCapIdx S2_r1) (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
    (disc i).wCore p = (topCap0 t).disc.core u →
      ∀ u' : ClosedD2, (topCap0 t).disc.core u' = (disc i).wCore p → u' = u
  hDisc_top_no_cross : ∀ i j, i ≠ j → ∀ (t : Extra05TopCapIdx S2_r1) (p : Euc 2) (u : ClosedD2),
    p ∈ parabLensInt2D → (disc i).wCore p = (topCap0 t).disc.core u →
    (disc i).wCore p ∉ (disc j).wCore '' parabLens2D
  hDisc_cross_uniq : ∀ i, ∀ p ∈ parabLens2D, ∀ j₁ q₁ j₂ q₂,
    j₁ ≠ i → j₂ ≠ i → q₁ ∈ parabLens2D → q₂ ∈ parabLens2D →
    (disc i).wCore p = (disc j₁).wCore q₁ → (disc i).wCore p = (disc j₂).wCore q₂ →
    j₁ = j₂ ∧ q₁ = q₂
  hDisc_cross_no_dp : ∀ i j, i ≠ j → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
    (disc i).wCore p = (disc j).wCore q →
      ∀ p' ∈ parabLens2D, p' ≠ p → (disc i).wCore p' ≠ (disc i).wCore p
  hDisc_cross_no_top : ∀ i j, i ≠ j → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
    (disc i).wCore p = (disc j).wCore q → ∀ t, (disc i).wCore p ∉ Set.range (topCap0 t).disc.core

/-- Canonical-radius alias for `V0Round2TubedWhitneyFamilyGen` at
`(extra05_r1CapRadius η_fill, extra05_r2WhitRadius η_fill)`. -/
abbrev V0Round2TubedWhitneyFamily
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)) : Type 1 :=
  V0Round2TubedWhitneyFamilyGen (extra05_r1CapRadius η_fill) (extra05_r2WhitRadius η_fill)
    Qv hLift S1 S2_r1

end V2Sub3Structures

section NamedV2Sub3Sublemmas

/-- **V2 Sublemma `Sub3.1` (`V0Round1WitnessV2`, no `hFreePar`, with foreign-base clearance)**:
unconditional 2D-core-unique + foreign-retained-base-clear BKKPR Fig. 16.13 second transverse
sphere factory against `V0CanonicalInv2V2`. -/
def P1AExtraSub3_1_SecondSphereFactoryV2_V2 (Extra : P1AStage3ExtraPred) : Prop :=
  ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
      SwarmV5.SwarmOblig2BStage1KindClear S1 →
      ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
        (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1),
        Nonempty (V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W.M_B)

/-- **V2 Sublemma `Sub3.1`** (against frozen `SwarmP1AExtraCanonicalInv2` (`05A`)). -/
def P1AExtraSub3_1_SecondSphereFactoryV2 (Extra : P1AStage3ExtraPred) : Prop :=
  ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
      SwarmV5.SwarmOblig2BStage1KindClear S1 →
      ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
        SwarmP1AExtraCanonicalRound1Witness η_fill Qv hLift S1 S2_r1 →
        Nonempty (V0SecondSphereFamily η_fill Qv hLift S1 S2_r1)

/-- **Parametric V2 Sublemma `Sub3.2`**: constructs `V0Round2TubedWhitneyFamily` from
any Round-1 invariant `Inv2` and `V0SecondSphereFamily`. -/
def P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_For
    (Extra : P1AStage3ExtraPred) (Inv2 : P1AStage4Round1InvPred) : Prop :=
  ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
      SwarmV5.SwarmOblig2BStage1KindClear S1 →
      ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
        Inv2 η_fill Qv hLift S1 S2_r1 →
        V0SecondSphereFamily η_fill Qv hLift S1 S2_r1 →
        Nonempty (V0Round2TubedWhitneyFamily η_fill Qv hLift S1 S2_r1)

/-- **Authoritative Obstruction-Free V2 Sublemma `Sub3.2`** against `V0CanonicalInv2V2`
(receives `V0SecondSphereFamilyForeignBase` so tubing off `S1.T m` avoids all foreign `S1.T l`!). -/
def P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_V2 (Extra : P1AStage3ExtraPred) : Prop :=
  ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
      SwarmV5.SwarmOblig2BStage1KindClear S1 →
      ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
        (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1),
        V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W.M_B →
        Nonempty (V0Round2TubedWhitneyFamily η_fill Qv hLift S1 S2_r1)

/-- **Default Obstruction-11B-free V2 Sublemma `Sub3.2`** against `V0CanonicalInv2TightBody`. -/
abbrev P1AExtraSub3_2_Round2TubedWhitneyDiscsV2 (Extra : P1AStage3ExtraPred) : Prop :=
  P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_For Extra V0CanonicalInv2TightBody

/-- **V2 Sublemma `Sub3.3`** (completely independent of `Inv2`!): simultaneous Fig. 15.9
push-off of `M_B0` + sequential Whitney move of `topCap0` across `V0Round2TubedWhitneyFamily`,
outputting frozen `05C`'s `Extra05Round2SeparatedCores`. -/
def P1AExtraSub3_3_SimultaneousPushOffAndMoveV2 (Extra : P1AStage3ExtraPred) : Prop :=
  ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
      V0Round2TubedWhitneyFamily η_fill Qv hLift S1 S2_r1 →
      Nonempty (Extra05Round2SeparatedCores η_fill Qv hLift S1 S2_r1)

/-- Complete 4-sublemma V2 bundle for **Stage-4 `Sub3`** parametric over `(Extra, Inv2)`. -/
structure P1AExtraSub3V2SublemmasOf
    (Extra : P1AStage3ExtraPred) (Inv2 : P1AStage4Round1InvPred) : Prop where
  sub3_1_secondSpheres : P1AExtraSub3_1_SecondSphereFactoryV2 Extra
  sub3_2_tubedWhitney : P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_For Extra Inv2
  sub3_3_pushAndMove : P1AExtraSub3_3_SimultaneousPushOffAndMoveV2 Extra
  sub3_4_packaging : P1AExtraSub3_4_CoreUpdatePackaging

end NamedV2Sub3Sublemmas

section V2Sub3Reductions

private lemma v0_branch_star_small
    {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {η_branch : ControlRadius} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (G : SmoothModelGrope4D b 1)
    (CA : ∀ i : Fin G.stage.toThickened.genus, SmoothCap4D (G.stage.toThickened.basisA i))
    (CB : ∀ i : Fin G.stage.toThickened.genus, SmoothCap4D (G.stage.toThickened.basisB i))
    (hBody : HasControlDiameter r (SwarmV5.swarmTwoRoundBranchSubRadius η_branch) G.bodyCarrier)
    (hCA : ∀ i, HasControlDiameter r (SwarmV5.swarmTwoRoundTopCapRadius η_branch)
      (Set.range (CA i).disc.framing))
    (hCB : ∀ i, HasControlDiameter r (SwarmV5.swarmTwoRoundTopCapRadius η_branch)
      (Set.range (CB i).disc.framing)) :
    HasControlDiameter r η_branch
      (G.bodyCarrier ∪ ((⋃ i, swarmTwoRoundOpenCap (CA i)) ∪ (⋃ i, swarmTwoRoundOpenCap (CB i)))) := by
  let a₀ : attachingRegion :=
    ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
  have hsub_le (t : HalfLine) :
      SwarmV5.swarmTwoRoundTopCapRadius η_branch t ≤
        SwarmV5.swarmTwoRoundBranchSubRadius η_branch t :=
    chainControlRadius_le_self _ (by omega) t
  have hRel (x : M) (hx : x ∈ G.bodyCarrier ∪
      ((⋃ i, swarmTwoRoundOpenCap (CA i)) ∪ (⋃ i, swarmTwoRoundOpenCap (CB i)))) :
      ∃ y ∈ G.bodyCarrier, x = y ∨
        ∃ S : Set M, x ∈ S ∧ y ∈ S ∧
          HasControlDiameter r (SwarmV5.swarmTwoRoundBranchSubRadius η_branch) S := by
    rcases hx with hxB | (hA | hB)
    · exact ⟨x, hxB, Or.inl rfl⟩
    · rcases Set.mem_iUnion.mp hA with ⟨i, hi⟩
      refine ⟨(G.stage.toThickened.basisA i).map a₀,
        Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨a₀, rfl⟩⟩)),
        Or.inr ⟨Set.range (CA i).disc.framing, Set.image_subset_range _ _ hi,
          ⟨a₀.1, (CA i).disc.agrees_boundary a₀⟩,
          hasControlDiameter_mono_radius hsub_le (hCA i)⟩⟩
    · rcases Set.mem_iUnion.mp hB with ⟨i, hi⟩
      refine ⟨(G.stage.toThickened.basisB i).map a₀,
        Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨a₀, rfl⟩⟩),
        Or.inr ⟨Set.range (CB i).disc.framing, Set.image_subset_range _ _ hi,
          ⟨a₀.1, (CB i).disc.agrees_boundary a₀⟩,
          hasControlDiameter_mono_radius hsub_le (hCB i)⟩⟩
  intro x hx y hy
  obtain ⟨x', hx'B, hxRel⟩ := hRel x hx
  obtain ⟨y', hy'B, hyRel⟩ := hRel y hy
  let p : Fin 4 → HalfLine := ![r x, r x', r y', r y]
  have hstep : ∀ i : Fin 3,
      dist (p i.castSucc) (p i.succ) < chainControlRadius η_branch 3 (by omega) (p i.castSucc) := by
    intro i; fin_cases i
    · change dist (r x) (r x') < SwarmV5.swarmTwoRoundBranchSubRadius η_branch (r x)
      rcases hxRel with rfl | ⟨S, hxS, hx'S, hS⟩
      · rw [dist_self]; exact (SwarmV5.swarmTwoRoundBranchSubRadius η_branch).pos _
      · exact hS x hxS x' hx'S
    · exact hBody x' hx'B y' hy'B
    · change dist (r y') (r y) < SwarmV5.swarmTwoRoundBranchSubRadius η_branch (r y')
      rcases hyRel with rfl | ⟨S, hyS, hy'S, hS⟩
      · rw [dist_self]; exact (SwarmV5.swarmTwoRoundBranchSubRadius η_branch).pos _
      · exact hS y' hy'S y hyS
  exact (chainControlRadius_step_bound η_branch (by omega) le_rfl p hstep).trans_lt
    (chainControlRadius_mul_lt η_branch (by omega) (p 0))

/-- **Unconditional `Sub3.4` Packaging (`hFreePar`-free!)**: packages `Extra05Round2SeparatedCores`
+ `hBody_small` directly into `Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData S2_r1)`. -/
theorem swarmP1AF3_V0_sub3_4_coreUpdatePackaging_v2
    {η_fill : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (hBody_small : ∀ k j,
      HasControlDiameter r
        (SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill))
        (S2_r1.GA k j).bodyCarrier ∧
      HasControlDiameter r
        (SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill))
        (S2_r1.GB k j).bodyCarrier)
    (sep : Extra05Round2SeparatedCores η_fill Qv hLift S1 S2_r1) :
    Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData
      (η_branch := SwarmV5.swarmGuidePieceRadius η_fill)
      (η_capB := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
      S2_r1) :=
  ⟨{
    AA' := fun k j i => sep.topCap' ⟨k, j, false, false, i⟩
    AB' := fun k j i => sep.topCap' ⟨k, j, false, true, i⟩
    BA' := fun k j i => sep.topCap' ⟨k, j, true, false, i⟩
    BB' := fun k j i => sep.topCap' ⟨k, j, true, true, i⟩
    hFinAA := fun k j i => sep.hTopFinDP ⟨k, j, false, false, i⟩
    hFinAB := fun k j i => sep.hTopFinDP ⟨k, j, false, true, i⟩
    hFinBA := fun k j i => sep.hTopFinDP ⟨k, j, true, false, i⟩
    hFinBB := fun k j i => sep.hTopFinDP ⟨k, j, true, true, i⟩
    hOwnBranch := fun k j =>
      ⟨fun i => sep.hTopOwnBranch k j false false i,
       fun i => sep.hTopOwnBranch k j false true i,
       fun i => sep.hTopOwnBranch k j true false i,
       fun i => sep.hTopOwnBranch k j true true i⟩
    hOtherOwnBranchCore := fun k j =>
      ⟨fun i => sep.hTopOtherOwn k j false false i,
       fun i => sep.hTopOtherOwn k j false true i,
       fun i => sep.hTopOtherOwn k j true false i,
       fun i => sep.hTopOtherOwn k j true true i⟩
    hForeignBodyCore := fun k m hmk j =>
      ⟨fun i => sep.hTopForeignBody ⟨k, j, false, false, i⟩ m hmk,
       fun i => sep.hTopForeignBody ⟨k, j, false, true, i⟩ m hmk,
       fun i => sep.hTopForeignBody ⟨k, j, true, false, i⟩ m hmk,
       fun i => sep.hTopForeignBody ⟨k, j, true, true, i⟩ m hmk⟩
    hOwnCollarCore := fun k j =>
      ⟨fun i => sep.hTopOwnCollar ⟨k, j, false, false, i⟩,
       fun i => sep.hTopOwnCollar ⟨k, j, false, true, i⟩,
       fun i => sep.hTopOwnCollar ⟨k, j, true, false, i⟩,
       fun i => sep.hTopOwnCollar ⟨k, j, true, true, i⟩⟩
    hForeignCollarCore := fun k m hmk j =>
      ⟨fun i => sep.hTopForeignCollar ⟨k, j, false, false, i⟩ m hmk,
       fun i => sep.hTopForeignCollar ⟨k, j, false, true, i⟩ m hmk,
       fun i => sep.hTopForeignCollar ⟨k, j, true, false, i⟩ m hmk,
       fun i => sep.hTopForeignCollar ⟨k, j, true, true, i⟩ m hmk⟩
    hSmallA := fun k j =>
      v0_branch_star_small (S2_r1.GA k j)
        (fun i => sep.topCap' ⟨k, j, false, false, i⟩)
        (fun i => sep.topCap' ⟨k, j, false, true, i⟩)
        (hBody_small k j).1
        (fun i => sep.hTopSmall ⟨k, j, false, false, i⟩)
        (fun i => sep.hTopSmall ⟨k, j, false, true, i⟩)
    hSmallB := fun k j =>
      v0_branch_star_small (S2_r1.GB k j)
        (fun i => sep.topCap' ⟨k, j, true, false, i⟩)
        (fun i => sep.topCap' ⟨k, j, true, true, i⟩)
        (hBody_small k j).2
        (fun i => sep.hTopSmall ⟨k, j, true, false, i⟩)
        (fun i => sep.hTopSmall ⟨k, j, true, true, i⟩)
    M_B := sep.M_B'
    hMB_collar := sep.hMB'_collar
    hMB_small := fun k =>
      hasControlDiameter_mono_radius
        (fun t => (extra05_topCapRadius_eq_chain3_dualCore η_fill t).le)
        (sep.hMB'_small k)
    hMB_collar_core := sep.hMB'_outerCollar
    hMB_whitney_core := sep.hMB'_whitney
    hTor_clear_exact := sep.hTor_clear
    hS2Body_clear_exact := sep.hS2Body_clear
    hTopCore_clear_exact := fun k l j =>
      ⟨fun i => sep.hTopCore_clear k ⟨l, j, false, false, i⟩,
       fun i => sep.hTopCore_clear k ⟨l, j, false, true, i⟩,
       fun i => sep.hTopCore_clear k ⟨l, j, true, false, i⟩,
       fun i => sep.hTopCore_clear k ⟨l, j, true, true, i⟩⟩
  }⟩

/-- **Authoritative 3-Sublemma V2 Reduction against `V0CanonicalInv2V2`** (`hFreePar`-free,
Obstruction-11A/11B-free, substituting unconditionally closed `Sub3.4`). -/
theorem swarmP1AF3_V0_sub3_of_v2_123_v2
    {Extra : P1AStage3ExtraPred}
    (h1 : P1AExtraSub3_1_SecondSphereFactoryV2_V2 Extra)
    (h2 : P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_V2 Extra)
    (h3 : P1AExtraSub3_3_SimultaneousPushOffAndMoveV2 Extra) :
    P1AStage4Sub3_Round2ExactCoreUpdate Extra V0CanonicalInv2V2 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx S1 hTorNS hKind S2_r1 hInv
  obtain ⟨W⟩ := hInv
  obtain ⟨S'⟩ := h1 η_fill Qv hLift hEx S1 hTorNS hKind S2_r1 W
  obtain ⟨D'⟩ := h2 η_fill Qv hLift hEx S1 hTorNS hKind S2_r1 W S'
  obtain ⟨sep⟩ := h3 η_fill Qv hLift hEx S1 S2_r1 D'
  have hle : ∀ t : HalfLine,
      chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega) t ≤
        SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill) t := fun t =>
    (chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (chainControlRadius_le_self _ (by omega) t))
  exact swarmP1AF3_V0_sub3_4_coreUpdatePackaging_v2 S2_r1
    (fun k j => ⟨hasControlDiameter_mono_radius hle (W.hBody_small k j).1,
      hasControlDiameter_mono_radius hle (W.hBody_small k j).2⟩) sep

/-- **Authoritative End-to-End V2 Reduction (`ExtraCore`, `V0CanonicalInv2V2`) → Untouched Frozen `hP1A_v3`**. -/
theorem swarmP1AF3_V0_hP1A_v3_of_sub2_sub3V2_v2_extraCore
    (hSub2 : P1AStage4Sub2_Round1BranchHandoff SwarmP1AStage3ExtraCorePred V0CanonicalInv2V2)
    (h1 : P1AExtraSub3_1_SecondSphereFactoryV2_V2 SwarmP1AStage3ExtraCorePred)
    (h2 : P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_V2 SwarmP1AStage3ExtraCorePred)
    (h3 : P1AExtraSub3_3_SimultaneousPushOffAndMoveV2 SwarmP1AStage3ExtraCorePred) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AExtra_hP1A_v3_of_sub2_sub3_extraCore hSub2
    (swarmP1AF3_V0_sub3_of_v2_123_v2 h1 h2 h3)

/-- **Authoritative End-to-End V2 Reduction (`ExtraFull`, `V0CanonicalInv2V2`) → Untouched Frozen `hP1A_v3`**. -/
theorem swarmP1AF3_V0_hP1A_v3_of_sub2_sub3V2_v2_extraFull
    (hSub2 : P1AStage4Sub2_Round1BranchHandoff SwarmP1AStage3ExtraFullPred V0CanonicalInv2V2)
    (h1 : P1AExtraSub3_1_SecondSphereFactoryV2_V2 SwarmP1AStage3ExtraFullPred)
    (h2 : P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_V2 SwarmP1AStage3ExtraFullPred)
    (h3 : P1AExtraSub3_3_SimultaneousPushOffAndMoveV2 SwarmP1AStage3ExtraFullPred) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AExtra_hP1A_v3_of_sub2_sub3_extraFull hSub2
    (swarmP1AF3_V0_sub3_of_v2_123_v2 h1 h2 h3)

/-- **Parametric V2 `Sub3` Master Reduction**: for ANY Round-1 invariant `Inv2` strengthening
`SwarmP1AExtraCanonicalInv2`, reduces `P1AStage4Sub3_Round2ExactCoreUpdate Extra Inv2`
to `P1AExtraSub3V2SublemmasOf Extra Inv2`. -/
theorem swarmP1AF3_V0_sub3_of_v2_sublemmas_forInv
    {Extra : P1AStage3ExtraPred} {Inv2 : P1AStage4Round1InvPred}
    (hInv_to_canon : ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
      Inv2 η_fill Qv hLift S1 S2_r1 →
      SwarmP1AExtraCanonicalInv2 η_fill Qv hLift S1 S2_r1)
    (h : P1AExtraSub3V2SublemmasOf Extra Inv2) :
    P1AStage4Sub3_Round2ExactCoreUpdate Extra Inv2 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx S1 hTorNS hKind S2_r1 hInv
  obtain ⟨W⟩ := hInv_to_canon η_fill Qv hLift S1 S2_r1 hInv
  obtain ⟨S'⟩ := h.sub3_1_secondSpheres η_fill Qv hLift hEx S1 hTorNS hKind S2_r1 W
  obtain ⟨D'⟩ := h.sub3_2_tubedWhitney η_fill Qv hLift hEx S1 hTorNS hKind S2_r1 hInv S'
  obtain ⟨sep⟩ := h.sub3_3_pushAndMove η_fill Qv hLift hEx S1 S2_r1 D'
  exact h.sub3_4_packaging η_fill S2_r1 W sep

/-- **3-Sublemma V2 Reduction against `V0CanonicalInv2TightBody`** (substituting frozen
unconditionally closed `05C` `Sub3.4`). -/
theorem swarmP1AF3_V0_sub3_of_v2_123_tightBody
    {Extra : P1AStage3ExtraPred}
    (h1 : P1AExtraSub3_1_SecondSphereFactoryV2 Extra)
    (h2 : P1AExtraSub3_2_Round2TubedWhitneyDiscsV2 Extra)
    (h3 : P1AExtraSub3_3_SimultaneousPushOffAndMoveV2 Extra) :
    P1AStage4Sub3_Round2ExactCoreUpdate Extra V0CanonicalInv2TightBody :=
  swarmP1AF3_V0_sub3_of_v2_sublemmas_forInv
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hInv => swarmP1AF3_V0_tightBodyInv2_implies_canonicalInv2 hInv)
    ⟨h1, h2, h3, swarmP1AExtra_sub3_4_coreUpdatePackaging_uncond⟩

/-- **3-Sublemma V2 Reduction against frozen `SwarmP1AExtraCanonicalInv2`** (substituting frozen
unconditionally closed `05C` `Sub3.4`). -/
theorem swarmP1AF3_V0_sub3_of_v2_123_canon
    {Extra : P1AStage3ExtraPred}
    (h1 : P1AExtraSub3_1_SecondSphereFactoryV2 Extra)
    (h2 : P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_For Extra SwarmP1AExtraCanonicalInv2)
    (h3 : P1AExtraSub3_3_SimultaneousPushOffAndMoveV2 Extra) :
    P1AStage4Sub3_Round2ExactCoreUpdate Extra SwarmP1AExtraCanonicalInv2 :=
  swarmP1AF3_V0_sub3_of_v2_sublemmas_forInv
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hInv => hInv)
    ⟨h1, h2, h3, swarmP1AExtra_sub3_4_coreUpdatePackaging_uncond⟩

/-- **Joint End-to-End V2 Reduction (`ExtraCore`, `V0CanonicalInv2TightBody`) → Untouched Frozen `hP1A_v3`**. -/
theorem swarmP1AF3_V0_hP1A_v3_of_sub2_sub3V2_extraCore
    (hSub2 : P1AStage4Sub2_Round1BranchHandoff SwarmP1AStage3ExtraCorePred V0CanonicalInv2TightBody)
    (h1 : P1AExtraSub3_1_SecondSphereFactoryV2 SwarmP1AStage3ExtraCorePred)
    (h2 : P1AExtraSub3_2_Round2TubedWhitneyDiscsV2 SwarmP1AStage3ExtraCorePred)
    (h3 : P1AExtraSub3_3_SimultaneousPushOffAndMoveV2 SwarmP1AStage3ExtraCorePred) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AExtra_hP1A_v3_of_sub2_sub3_extraCore hSub2
    (swarmP1AF3_V0_sub3_of_v2_123_tightBody h1 h2 h3)

/-- **Joint End-to-End V2 Reduction (`ExtraFull`, `V0CanonicalInv2TightBody`) → Untouched Frozen `hP1A_v3`**. -/
theorem swarmP1AF3_V0_hP1A_v3_of_sub2_sub3V2_extraFull
    (hSub2 : P1AStage4Sub2_Round1BranchHandoff SwarmP1AStage3ExtraFullPred V0CanonicalInv2TightBody)
    (h1 : P1AExtraSub3_1_SecondSphereFactoryV2 SwarmP1AStage3ExtraFullPred)
    (h2 : P1AExtraSub3_2_Round2TubedWhitneyDiscsV2 SwarmP1AStage3ExtraFullPred)
    (h3 : P1AExtraSub3_3_SimultaneousPushOffAndMoveV2 SwarmP1AStage3ExtraFullPred) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AExtra_hP1A_v3_of_sub2_sub3_extraFull hSub2
    (swarmP1AF3_V0_sub3_of_v2_123_tightBody h1 h2 h3)

end V2Sub3Reductions

#print axioms swarmP1AF3_V0_sub3_4_coreUpdatePackaging_v2
#print axioms swarmP1AF3_V0_sub3_of_v2_123_v2
#print axioms swarmP1AF3_V0_hP1A_v3_of_sub2_sub3V2_v2_extraCore
#print axioms swarmP1AF3_V0_hP1A_v3_of_sub2_sub3V2_v2_extraFull
#print axioms swarmP1AF3_V0_tightBodyInv2_implies_canonicalInv2
#print axioms swarmP1AF3_V0_sub3_of_v2_sublemmas_forInv
#print axioms swarmP1AF3_V0_sub3_of_v2_123_tightBody
#print axioms swarmP1AF3_V0_sub3_of_v2_123_canon
#print axioms swarmP1AF3_V0_hP1A_v3_of_sub2_sub3V2_extraCore
#print axioms swarmP1AF3_V0_hP1A_v3_of_sub2_sub3V2_extraFull

end Poincare4DModern.Core
