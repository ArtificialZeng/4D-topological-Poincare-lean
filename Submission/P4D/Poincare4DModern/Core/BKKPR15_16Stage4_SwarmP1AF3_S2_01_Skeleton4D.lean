import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_01_AuditAndObstructions4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_01D_WideShellClosersV5
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStage2Integration4D_V5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 Sub2 — Module 01: Obstruction-9-Free Top-Down Reduction Skeleton
(`BKKPR15_16Stage4_SwarmP1AF3_S2_01_Skeleton4D`)

Second-level top-down reduction for the repaired Round-1 Stage-2 Branch Handoff
(`SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)`) directly at
native `stage4TwoRoundEta_v4 η_fill`, avoiding every obstruction proved in
`SwarmP1AV6Attack_01_AuditAndObstructions4D`:

- **No 54× scale overflow (`v6attack_scale_loopFill_eq_54_mul_topCap`)**: Uses
  `f3s2NativeFillRadius η_fill := chainControlRadius (SwarmV5.swarmTwoRoundTopCapRadius
  (SwarmV5.swarmGuidePieceRadius η_fill)) 3` directly via `v6attack_scale_twoRoundEta_le_chain3_topCap`
  (never routing through weakened `stage4LoopFillRadius_A3 η_fill`).
- **No Obstruction 9A (`v6attack_obs9A_*`)**: Never routes through vacuous
  `SwarmV5Geom.v5geom_wideShellRoute_of_guideChart_4d`; uses a **centerline-isolation** guide-chart
  route builder (`F3S2CenterlineGuideChart` → `F3S2WideShellRoute` with shrunk `R_cap, ε_cap > 0`
  chosen *after* `r_H` is fixed by 4D IFT).
- **No Obstructions 9B & 9C (`v6attack_obs9B_*`, `v6attack_obs9C_*`)**: Operates over outward-repaired
  clean A/B caps (`F3S2CleanOutwardCaps`) whose open discs avoid own/foreign Stage-1 bodies and all
  parallel tori, with `S1` constructed avoiding `outCaps.carrierUnion` (`Z_extra`) and post-`y_min` /
  post-`r_punc` punctured compact envelopes.
- **No Obstruction 9D (`v6attack_obs9D_*`)**: Exports exact neck-and-slab clearance
  (`SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k`) strictly on the **post-puncture** `bodyCarrier`
  and `openCapsCarrier` of `S2_r1`, never on unpunctured `coarseBodyEnv`, ready for `f3-r2`.

## Named Second-Level Sublemmas
1. `F3S2Sub1_NativeScaleFillBudget` — native-scale simultaneous `SwarmFilledPairing` + closed `Z_fill`
   at `f3s2NativeFillRadius η_fill`.
2. `F3S2Sub2_CenterlineGuideRouteEngine` — Obstruction-9A-free 4D IFT guide-tube route builder from
   1D centerline isolation.
3. `F3S2Sub3_PuncturedEnvelopeAssembler` — Obstruction-9B/9C/9D-free 3-phase locally-finite
   punctured-envelope assembler into `SwarmV5.SwarmOblig2BBranchResolution` with post-puncture exact
   neck-and-slab clearance.
4. `F3S2Sub4_BranchChoiceConstruction` — 4D geometric construction of `F3S2GlobalBranchSpec` (Whitney
   cancellation / piping into fresh parallel tori + open-caps clearance from `bodyCarrier`).
5. `F3S2Sub5_Round1BranchHandoffAssembly` — final assembly of literal
   `SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)` + post-puncture
   exact neck-and-slab clearance (`F3S2Round1Stage2Output`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section NativeRadiiAndInterfaces

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Native Stage-4 Round-1 filling radius: one full `chainControlRadius _ 3` step below
`SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill)` so that even a 3-link
star-union (e.g. after `Slab(k)` retraction or guide-tube assembly) lands strictly inside
`swarmTwoRoundTopCapRadius`, eliminating the 54× `stage4LoopFillRadius_A3` overflow. -/
def f3s2NativeFillRadius (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius
    (SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill)) 3 (by omega)

/-- Clean outward-repaired A/B cap package on `(Qv, hLift)`: preserves inner `{‖u‖ ≤ 1/2}` 2D cores
verbatim while bending outer collars strictly off own `body.thickening` and all lifted parallel
tori, and clearing all foreign bodies, punctures, Whitney cores, outer collars, and fixed exact
contraction necks/slabs (with parallel B-subcaps clearing `Slab(l)` for all `l`). -/
structure F3S2CleanOutwardCaps
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv) where
  capA : ∀ k : Qv.Q.S.κ,
    SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)))
  capB : ∀ k : Qv.Q.S.κ,
    SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)))
  capA_inner_core_eq : ∀ k (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 →
    (capA k).disc.core u =
      (Qv.capSmooth k (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.core u
  capB_inner_core_eq : ∀ k (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 →
    (capB k).disc.core u =
      (Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.core u
  capB_outer_eq : ∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
    (capB k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)
  capA_range_sub : ∀ k, Set.range (capA k).disc.framing ⊆
    Set.range (Qv.capSmooth k (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing ∪
      (Qv.Q.cornerChart k).chart.imgBall
  capB_range_sub : ∀ k, Set.range (capB k).disc.framing ⊆
    Set.range (Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing ∪
      (Qv.Q.cornerChart k).chart.imgBall
  capA_open_disj_own_body : ∀ k,
    Disjoint ((capA k).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Qv.Q.transverseSurface k).body.thickening
  capB_open_disj_own_body : ∀ k,
    Disjoint ((capB k).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Qv.Q.transverseSurface k).body.thickening
  capA_open_disj_own_par : ∀ k (sgn : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
    Disjoint ((capA k).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      ((SwarmV5.swarmLiftParTorus Qv hLift k sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D)
  capB_open_disj_own_par : ∀ k (sgn : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
    Disjoint ((capB k).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      ((SwarmV5.swarmLiftParTorus Qv hLift k sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D)
  capA_disj_foreign_body : ∀ k l, k ≠ l →
    Disjoint (Set.range (capA k).disc.framing) (Qv.Q.transverseSurface l).body.thickening
  capB_disj_foreign_body : ∀ k l, k ≠ l →
    Disjoint (Set.range (capB k).disc.framing) (Qv.Q.transverseSurface l).body.thickening
  capA_disj_punc : ∀ k l,
    Disjoint (Set.range (capA k).disc.framing) (Set.range (Qv.Q.torusPuncture l).framing)
  capB_disj_punc : ∀ k l,
    Disjoint (Set.range (capB k).disc.framing) (Set.range (Qv.Q.torusPuncture l).framing)
  capA_disj_whitney : ∀ k l,
    Disjoint (Set.range (capA k).disc.framing) (Set.range (Qv.Q.S.whitney l).core)
  capB_disj_whitney : ∀ k l,
    Disjoint (Set.range (capB k).disc.framing) (Set.range (Qv.Q.S.whitney l).core)
  capA_disj_collar : ∀ k l,
    Disjoint (Set.range (capA k).disc.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  capB_disj_collar : ∀ k l,
    Disjoint (Set.range (capB k).disc.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  capA_open_disj_exactNeckAndSlab : ∀ k l,
    Disjoint ((capA k).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)
  capB_parSubCap_disj_exactNeckAndSlab : ∀ k l (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
    let ho : |-(8 * α)| ≤ 1 / 2 := by
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hα0]; linarith
    Disjoint
      (Set.range ((capB k).swarmParSubCap sgn ho hρ0 (by linarith)).disc.framing)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)

/-- Global union of all clean outward-repaired A and B cap framings (used as `Z_extra` before
building `S1` so Stage-1 retained bases, `.localFill` balls, and neck compacta avoid all caps). -/
def F3S2CleanOutwardCaps.carrierUnion
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : F3S2CleanOutwardCaps Qv hLift) : Set M :=
  ⋃ k : Qv.Q.S.κ, Set.range (outCaps.capA k).disc.framing ∪ Set.range (outCaps.capB k).disc.framing

/-- Stage-1 clearance bundle for an outward-cap-aware `S1 : SwarmV5.SwarmTorusStage1NeckHandoff`
with parallel-torus offsets strictly within a native fill threshold `ε`. -/
structure F3S2Stage1ClearHyp
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : F3S2CleanOutwardCaps Qv hLift)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Prop where
  par_bounds : ∀ x : SwarmV5.SwarmStage1ParPunctureIdx S1,
    let l := S1.parTorusLabel x.1 x.2.1 x.2.2
    let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
    let ρ := S1.parTorusRho x.1 x.2.1 x.2.2
    0 < α ∧ α ≤ 1 / 200 ∧ ρ ≤ α / 8 ∧
    |8 * α| < ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩ ∧
    |-(8 * α)| < ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩
  tor_exact_clear : ∀ k l j,
    Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)
  kind_clear : SwarmV5.SwarmOblig2BStage1KindClear S1
  extra_clear : SwarmV5Geom.SwarmV5GeomStage1ExtraClear S1 outCaps.carrierUnion
  retained_disj_outCaps : ∀ k, Disjoint (S1.B.swarmRetainedBase S1.ρ k) outCaps.carrierUnion
  retained_disj_origCaps : ∀ k m c,
    Disjoint (S1.B.swarmRetainedBase S1.ρ k) (Set.range (Qv.capSmooth m c).disc.framing)

/-- **Obstruction-9A-Free Centerline Guide Chart (`F3S2CenterlineGuideChart`)**:
Replaces vacuous `v5geom_wideShellRoute_of_guideChart_4d` (whose `∀ r_far > 0` at fixed `R_cap, ε_cap`
was proved unconditionally `False` in Obstructions 9A-1/9A-2) with **1D centerline isolation**:
the compact guide arc `t ↦ E (0, (t, 0))` (`t ∈ [0, L]`) meets `C.disc.core` only at `t = 0`,
meets `T_par` only at `t = L`, and avoids a closed obstacle `Z_avoid`. Shrinking `(R_cap, ε_cap)`
*after* fixing `r_H` via 4D IFT yields a non-vacuous `SwarmV5Close.SwarmV5CloseTransversePunctureRoute`! -/
structure F3S2CenterlineGuideChart
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (C : SmoothCap4D b) (Z_avoid : Set M) where
  l_t : Qv.Q.S.κ
  α : ℝ
  ρ_par : ℝ
  hα0 : 0 < α
  hα : α ≤ 1 / 200
  hρ0 : 0 < ρ_par
  hρ : ρ_par ≤ α / 8
  U_E : Set Euc4
  E : Euc4 → M
  hUE_open : IsOpen U_E
  hE_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E U_E
  hE_bij : ∀ p ∈ U_E, Function.Bijective (fderiv ℝ (chartAt Euc4 (E p) ∘ E) p)
  hE_inj : Set.InjOn E U_E
  L : ℝ
  R₀ : ℝ
  ε₀ : ℝ
  r_start_max : ℝ
  ρ_max_in : ℝ
  hL : 0 < L
  hR₀ : 0 < R₀
  hε₀ : 0 < ε₀
  hrs_max : 0 < r_start_max
  hρ_max_in : 0 < ρ_max_in
  hBox_sub : SwarmV5.close3GuideBox L R₀ ε₀ ⊆ U_E
  u_s : Euc 2
  hu_s_open : ‖u_s‖ < 1
  hHit_start : E 0 = discCoreMap4D C.disc u_s
  hTr_start : IsManifoldTransverseAt 4
    (fun s : Euc 2 => E (euc2ProdToEuc4 (0, s)))
    (fun u : Euc 2 => discCoreMap4D C.disc (u_s + u)) 0 0
  hHit_end : E (euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0])) =
    (SwarmV5.swarmLiftParTorus Qv hLift l_t false
      (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap
      (torusChordMap 0)
  hTr_end : IsManifoldTransverseAt 4
    (fun s : Euc 2 => E (euc2ProdToEuc4 (0, s)))
    (fun u : Euc 2 => (SwarmV5.swarmLiftParTorus Qv hLift l_t false
      (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap
      (torusChordMap (euc2ProdToEuc4 (u, 0))))
    (WithLp.toLp 2 ![L, 0]) 0
  hArc_start_iso : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ u : ClosedD2,
    E (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])) = C.disc.core u → t = 0 ∧ (u : Euc 2) = u_s
  hArc_end_iso : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ z ∈ swarmFullThickTorus4D,
    E (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])) =
      (SwarmV5.swarmLiftParTorus Qv hLift l_t false
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap z →
      t = L ∧ z = torusChordMap 0
  hArc_avoid : ∀ t ∈ Set.Icc (0 : ℝ) L,
    E (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])) ∉ Z_avoid
  hTorus_disj_core : Disjoint (Set.range C.disc.core)
    ((SwarmV5.swarmLiftParTorus Qv hLift l_t false
      (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
        SwarmV5Close.swarmV5ClosePuncturedFullTorus)

/-- Combined Stage-1 external obstacle and all fixed Round-2 exact contraction necks & B-cap outer
`w 1 = 0` slabs (`v5cStage1ExtObstacle S1 k ∪ ⋃ m, swarmRound2ModelExactNeckAndSlab Qv m`). -/
def f3s2ExtAndExactObstacle
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) : Set M :=
  SwarmV5Close.v5cStage1ExtObstacle S1 k ∪
    ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m

/-- Open-caps clearance predicate for a `SwarmV5Close.SwarmV5CloseWideShellSpec` over the
augmented external + exact-neck/slab obstacle `f3s2ExtAndExactObstacle S1`. -/
structure F3S2OpenCapsClear
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sp : SwarmV5Close.SwarmV5CloseWideShellSpec S1
      (fun k => (S1.T k).stage.toThickened.thickening)
      (f3s2ExtAndExactObstacle S1)
      η_branch) : Prop where
  hOpen_S1 : ∀ k l (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (sp.hG_eq k))),
    Disjoint (sp.choiceA k j h).openCapsEnv (S1.T l).stage.toThickened.thickening ∧
    Disjoint (sp.choiceB k j h).openCapsEnv (S1.T l).stage.toThickened.thickening
  hOpen_Zext : ∀ k (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (sp.hG_eq k))),
    Disjoint (sp.choiceA k j h).openCapsEnv (f3s2ExtAndExactObstacle S1 k) ∧
    Disjoint (sp.choiceB k j h).openCapsEnv (f3s2ExtAndExactObstacle S1 k)
  hOpen_other :
    ∀ (k₁ : Qv.Q.S.κ) (j₁ : Fin (S1.T k₁).stage.toThickened.genus)
      (h₁ : S1.isParTorus k₁ (j₁.cast (sp.hG_eq k₁)))
      (k₂ : Qv.Q.S.κ) (j₂ : Fin (S1.T k₂).stage.toThickened.genus)
      (h₂ : S1.isParTorus k₂ (j₂.cast (sp.hG_eq k₂))),
      Disjoint (sp.choiceA k₁ j₁ h₁).openCapsEnv (sp.choiceB k₂ j₂ h₂).coarseBodyEnv ∧
      Disjoint (sp.choiceB k₁ j₁ h₁).openCapsEnv (sp.choiceA k₂ j₂ h₂).coarseBodyEnv ∧
      ((⟨k₁, j₁⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) ≠ ⟨k₂, j₂⟩ →
        Disjoint (sp.choiceA k₁ j₁ h₁).openCapsEnv (sp.choiceA k₂ j₂ h₂).coarseBodyEnv ∧
        Disjoint (sp.choiceB k₁ j₁ h₁).openCapsEnv (sp.choiceB k₂ j₂ h₂).coarseBodyEnv)

/-- **Obstruction-9B/9C/9D-Free Global Branch Specification (`F3S2GlobalBranchSpec`)**:
Packages a `SwarmV5Close.SwarmV5CloseWideShellSpec` over the **augmented closed external obstacle**
`f3s2ExtAndExactObstacle S1 k` together with `F3S2OpenCapsClear`, so the 3-phase locally-finite
assembler automatically enforces post-puncture exact neck-and-slab clearance on every assembled
`bodyEnv` (eliminating Obstruction 9D's unpunctured `coarseBodyEnv` trap!). -/
structure F3S2GlobalBranchSpec
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) where
  wideSpec : SwarmV5Close.SwarmV5CloseWideShellSpec S1
    (fun k => (S1.T k).stage.toThickened.thickening)
    (f3s2ExtAndExactObstacle S1)
    η_branch
  openClear : F3S2OpenCapsClear wideSpec

/-- **Repaired Round-1 Stage-2 Branch Handoff Output (`F3S2Round1Stage2Output`)**:
Our unique named target output for `f3-s2`: delivers a literal
`S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch` (instantiated at
`η_branch := SwarmV5.swarmGuidePieceRadius η_fill`) together with post-puncture clearance of every
Stage-2 `bodyCarrier` and `openCapsCarrier` from all fixed Round-2 contraction necks and B-cap
outer `w 1 = 0` slabs (`swarmRound2ModelExactNeckAndSlab Qv k`), ready for `f3-r2` without
Obstruction 9D! -/
structure F3S2Round1Stage2Output
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (η_branch : ControlRadius) where
  S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch
  bodyA_exact_clear : ∀ (k l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
    Disjoint (S2_r1.GA l j).bodyCarrier (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)
  bodyB_exact_clear : ∀ (k l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
    Disjoint (S2_r1.GB l j).bodyCarrier (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)
  openCapsA_exact_clear : ∀ (k l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
    Disjoint (S2_r1.GA l j).openCapsCarrier (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)
  openCapsB_exact_clear : ∀ (k l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
    Disjoint (S2_r1.GB l j).openCapsCarrier (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)

end NativeRadiiAndInterfaces

/-! ## Section 2: Named Second-Level Sublemmas & Target Proposition -/

section SecondLevelSublemmas

/-- **Unique Named Target (`F3S2Round1Stage2HandoffHyp`)**:
From closed Frontier #2 (`Qv, hLift, hEx : V6AttackFrontier2Extra Qv`) and clean outward A/B caps
`outCaps`, supplies a native-scale offset threshold `ε` so that EVERY outward-clear Stage-1 neck
handoff `S1` within `ε` admits `F3S2Round1Stage2Output S1 η_fill` (a literal
`SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)` with exact
neck-and-slab clearance for `f3-r2`). -/
def F3S2Round1Stage2HandoffHyp : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (_hEx : V6AttackFrontier2Extra Qv)
    (outCaps : F3S2CleanOutwardCaps Qv hLift),
    ∃ ε : SwarmV5.SwarmV4CapLabel Qv → ℝ,
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) ∧
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        F3S2Stage1ClearHyp outCaps ε S1 →
        Nonempty (F3S2Round1Stage2Output S1 (SwarmV5.swarmGuidePieceRadius η_fill))

/-- **Sublemma 1 (`F3S2Sub1_NativeScaleFillBudget`)**:
Native `stage4TwoRoundEta_v4 η_fill` simultaneous `SwarmFilledPairing` and closed `Z_fill` extraction
strictly at `f3s2NativeFillRadius η_fill` (`≤ chainControlRadius topCap 3`), completely bypassing the
54× `stage4LoopFillRadius_A3` overflow! -/
def F3S2Sub1_NativeScaleFillBudget : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P),
    ∃ ε : SwarmV5.SwarmV4CapLabel Qv → ℝ,
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) ∧
      ∀ {hLift : SwarmCliffordModelLiftEq_v5 Qv}
        (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        (∀ x : SwarmV5.SwarmStage1ParPunctureIdx S1,
          let l := S1.parTorusLabel x.1 x.2.1 x.2.2
          let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
          |8 * α| < ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩ ∧
          |-(8 * α)| < ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) →
        ∃ (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε),
          F.Idx = SwarmV5.SwarmCombinedCapIdx S1 ∧
          ∃ (pair : ∀ a b : F.Idx,
              SwarmV5.SwarmFilledPairing r (f3s2NativeFillRadius η_fill) Qv.Q.bodyObstacle_v4
                (F.cap a).disc.core (F.cap b).disc.core
                {p : ClosedD2 × ClosedD2 |
                  (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                  (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
                (fun p => manifoldTransverseSign4D P.orient
                  (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
            (Z_fill : Set M),
            IsClosed Z_fill ∧
            Disjoint Z_fill Qv.Q.bodyObstacle_v4 ∧
            (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
                (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
              ∃ D : C(ClosedD2, M),
                (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
                  whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
                    p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
                    ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
                Set.range D ⊆ Z_fill ∧
                HasControlDiameter r (f3s2NativeFillRadius η_fill) (Set.range D)) ∧
            (∀ (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
                (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
              Disjoint
                ((SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap ''
                  swarmFullThickTorus4D) Z_fill)

/-- **Sublemma 2 (`F3S2Sub2_CenterlineGuideRouteEngine`)**:
Obstruction-9A-free 4D IFT punctured guide-tube route builder: converts ANY
`G : F3S2CenterlineGuideChart Qv hLift C Z_avoid` (with `IsClosed Z_avoid`) into a genuine
`R : SwarmV5Close.SwarmV5CloseTransversePunctureRoute Qv hLift C` with shrunk `R_cap ≤ G.R₀`,
`ε_cap ≤ G.ε₀`, preserving `(l_t, α, ρ_par, E, L, u_s, r_start_max)` and satisfying closed-box
obstacle avoidance `Disjoint (R.E '' close3GuideBox R.L R.R_cap R.ε_cap) Z_avoid`. -/
def F3S2Sub2_CenterlineGuideRouteEngine : Prop :=
  ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} (C : SmoothCap4D b)
    {Z_avoid : Set M} (_hZ_cl : IsClosed Z_avoid)
    (G : F3S2CenterlineGuideChart Qv hLift C Z_avoid),
    ∃ R : SwarmV5Close.SwarmV5CloseTransversePunctureRoute Qv hLift C,
      R.l_t = G.l_t ∧ R.α = G.α ∧ R.ρ_par = G.ρ_par ∧ R.E = G.E ∧ R.L = G.L ∧
      R.R_cap ≤ G.R₀ ∧ R.ε_cap ≤ G.ε₀ ∧ R.u_s = G.u_s ∧ R.r_start_max = G.r_start_max ∧
      Disjoint (R.E '' SwarmV5.close3GuideBox R.L R.R_cap R.ε_cap) Z_avoid

/-- **Sublemma 3 (`F3S2Sub3_PuncturedEnvelopeAssembler`)**:
Obstruction-9B/9C/9D-free global punctured-envelope assembler: converts any
`sp : F3S2GlobalBranchSpec S1` into a literal
`R : SwarmV5.SwarmOblig2BBranchResolution S1 (SwarmV5.swarmGuidePieceRadius η_fill)` whose actual
post-puncture `bodyEnv` and `openCapsEnv` for every `.parallelTorus` branch avoid every
`SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m`. -/
def F3S2Sub3_PuncturedEnvelopeAssembler : Prop :=
  ∀ {η_fill : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (_sp : F3S2GlobalBranchSpec (η_branch := SwarmV5.swarmGuidePieceRadius η_fill) S1),
    ∃ R : SwarmV5.SwarmOblig2BBranchResolution S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      ∀ (m k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
        (h : S1.isParTorus k (j.cast (R.hG_eq k))),
        Disjoint ((R.branchA k j h).bodyEnv ∪ (R.branchA k j h).openCapsEnv)
          (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) ∧
        Disjoint ((R.branchB k j h).bodyEnv ∪ (R.branchB k j h).openCapsEnv)
          (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)

/-- **Sublemma 4 (`F3S2Sub4_BranchChoiceConstruction`)**:
4D geometric construction (Whitney cancellation / finger moves / piping into fresh parallel tori via
`F3S2Sub2_CenterlineGuideRouteEngine` + open-caps clearance from `bodyCarrier`) producing
`F3S2GlobalBranchSpec S1` from `outCaps`, `S1`, native-scale `(F, pair, Z_fill)`, and fresh parallel
tori strictly below `S1`. -/
def F3S2Sub4_BranchChoiceConstruction : Prop :=
  F3S2Sub2_CenterlineGuideRouteEngine →
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (_hEx : V6AttackFrontier2Extra Qv)
    (outCaps : F3S2CleanOutwardCaps Qv hLift)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (_hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (_hS1 : F3S2Stage1ClearHyp outCaps ε S1)
    (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε)
    (_hIdx : F.Idx = SwarmV5.SwarmCombinedCapIdx S1)
    (_pair : ∀ a b : F.Idx,
      SwarmV5.SwarmFilledPairing r (f3s2NativeFillRadius η_fill) Qv.Q.bodyObstacle_v4
        (F.cap a).disc.core (F.cap b).disc.core
        {p : ClosedD2 × ClosedD2 |
          (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
          (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
    (Z_fill : Set M),
    IsClosed Z_fill →
    Disjoint Z_fill Qv.Q.bodyObstacle_v4 →
    (∀ (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
        (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
      Disjoint ((SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap ''
        swarmFullThickTorus4D) Z_fill) →
    (∀ (n : Qv.Q.S.κ → ℕ) (a_cap : Qv.Q.S.κ → ℝ), (∀ l, 0 < a_cap l) →
      ∃ (α : ∀ l, Fin (n l) → ℝ) (w : Qv.Q.S.κ → ℝ),
        (∀ l, 0 < w l) ∧
        (∀ l i, 0 < α l i ∧ α l i ≤ a_cap l ∧ α l i ≤ 1 / 200 ∧ w l ≤ α l i / 8) ∧
        ∀ (sgn : ∀ l, Fin (n l) → Bool) (ρ : ∀ l, Fin (n l) → ℝ)
          (hρ0 : ∀ l i, 0 < ρ l i), (∀ l i, ρ l i ≤ w l) →
          ∃ (hα : ∀ l i, |α l i| ≤ 1 / 16) (hρ : ∀ l i, ρ l i ≤ 1 / 32)
            (t : ∀ l i, SwarmV5.SwarmLiftedParallelTorus Qv l (sgn l i) (α l i) (ρ l i)
              (hα l i) (hρ0 l i) (hρ l i)),
            Pairwise (fun a b : Σ l, Fin (n l) =>
              Disjoint ((t a.1 a.2).torusMap '' swarmFullThickTorus4D)
                ((t b.1 b.2).torusMap '' swarmFullThickTorus4D)) ∧
            (∀ l i (x : SwarmV5.SwarmStage1ParPunctureIdx S1)
                (hαx : |S1.parTorusAlpha x.1 x.2.1 x.2.2| ≤ 1 / 16)
                (hρx0 : 0 < S1.parTorusRho x.1 x.2.1 x.2.2)
                (hρx : S1.parTorusRho x.1 x.2.1 x.2.2 ≤ 1 / 32),
              Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
                ((SwarmV5.swarmLiftParTorus Qv hLift (S1.parTorusLabel x.1 x.2.1 x.2.2)
                  (S1.parTorusSgn x.1 x.2.1 x.2.2) hαx hρx0 hρx).torusMap ''
                    swarmFullThickTorus4D)) ∧
            (∀ l i (η_n : ℝ),
              Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
                ((fun u : SphereS2 => (Qv.Q.cornerChart l).chart.scaledEmbed
                  (swarmBlendNeckShifted η_n (u.1, 0))) '' swarmContractionNeck)) ∧
            (∀ l i, Disjoint ((t l i).torusMap '' swarmFullThickTorus4D) Z_fill)) →
    Nonempty (F3S2GlobalBranchSpec (η_branch := SwarmV5.swarmGuidePieceRadius η_fill) S1)

/-- **Sublemma 5 (`F3S2Sub5_Round1BranchHandoffAssembly`)**:
Assembles any exact-neck/slab-clear `SwarmV5.SwarmOblig2BBranchResolution S1
(SwarmV5.swarmGuidePieceRadius η_fill)` together with `SwarmV5.SwarmOblig2BStage1KindClear S1` into
literal `F3S2Round1Stage2Output S1 η_fill` (producing `S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff`
with exact neck-and-slab clearance on actual `bodyCarrier` and `openCapsCarrier`). -/
def F3S2Sub5_Round1BranchHandoffAssembly : Prop :=
  ∀ {η_fill : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift},
    SwarmV5.SwarmOblig2BStage1KindClear S1 →
    ∀ (R : SwarmV5.SwarmOblig2BBranchResolution S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
      (∀ (m k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
          (h : S1.isParTorus k (j.cast (R.hG_eq k))),
        Disjoint ((R.branchA k j h).bodyEnv ∪ (R.branchA k j h).openCapsEnv)
          (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) ∧
        Disjoint ((R.branchB k j h).bodyEnv ∪ (R.branchB k j h).openCapsEnv)
          (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) →
      Nonempty (F3S2Round1Stage2Output S1 (SwarmV5.swarmGuidePieceRadius η_fill))

end SecondLevelSublemmas

/-! ## Section 3: Master Top-Down Reduction (`f3s2_round1Stage2Handoff_of_sublemmas`) -/

section TopDownReduction

/-- **Master Second-Level Top-Down Reduction (`f3s2_round1Stage2Handoff_of_sublemmas`)**:
Reduces `F3S2Round1Stage2HandoffHyp` (producing literal
`SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)` + exact
neck-and-slab clearance at native `stage4TwoRoundEta_v4 η_fill`) cleanly to the 5 named
second-level sublemmas `F3S2Sub1..F3S2Sub5`, automatically supplying fresh parallel tori strictly
below Stage 1 via `SwarmV5.swarm_twoRound_exists_fresh_parallel_tori_below_stage1`. -/
theorem f3s2_round1Stage2Handoff_of_sublemmas
    (hSub1 : F3S2Sub1_NativeScaleFillBudget)
    (hSub2 : F3S2Sub2_CenterlineGuideRouteEngine)
    (hSub3 : F3S2Sub3_PuncturedEnvelopeAssembler)
    (hSub4 : F3S2Sub4_BranchChoiceConstruction)
    (hSub5 : F3S2Sub5_Round1BranchHandoffAssembly) :
    F3S2Round1Stage2HandoffHyp := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx outCaps
  obtain ⟨ε, hε, hFill⟩ := hSub1 η_fill Qv
  refine ⟨ε, hε, fun S1 hS1 => ?_⟩
  obtain ⟨F, hIdx, pair, Z_fill, hZ_cl, hZ_disj, _, hPar_Zfill⟩ :=
    hFill S1 (fun x => ⟨(hS1.par_bounds x).2.2.2.1, (hS1.par_bounds x).2.2.2.2⟩)
  have hFresh :
      ∀ (n : Qv.Q.S.κ → ℕ) (a_cap : Qv.Q.S.κ → ℝ), (∀ l, 0 < a_cap l) →
        ∃ (α : ∀ l, Fin (n l) → ℝ) (w : Qv.Q.S.κ → ℝ),
          (∀ l, 0 < w l) ∧
          (∀ l i, 0 < α l i ∧ α l i ≤ a_cap l ∧ α l i ≤ 1 / 200 ∧ w l ≤ α l i / 8) ∧
          ∀ (sgn : ∀ l, Fin (n l) → Bool) (ρ : ∀ l, Fin (n l) → ℝ)
            (hρ0 : ∀ l i, 0 < ρ l i), (∀ l i, ρ l i ≤ w l) →
            ∃ (hα : ∀ l i, |α l i| ≤ 1 / 16) (hρ : ∀ l i, ρ l i ≤ 1 / 32)
              (t : ∀ l i, SwarmV5.SwarmLiftedParallelTorus Qv l (sgn l i) (α l i) (ρ l i)
                (hα l i) (hρ0 l i) (hρ l i)),
              Pairwise (fun a b : Σ l, Fin (n l) =>
                Disjoint ((t a.1 a.2).torusMap '' swarmFullThickTorus4D)
                  ((t b.1 b.2).torusMap '' swarmFullThickTorus4D)) ∧
              (∀ l i (x : SwarmV5.SwarmStage1ParPunctureIdx S1)
                  (hαx : |S1.parTorusAlpha x.1 x.2.1 x.2.2| ≤ 1 / 16)
                  (hρx0 : 0 < S1.parTorusRho x.1 x.2.1 x.2.2)
                  (hρx : S1.parTorusRho x.1 x.2.1 x.2.2 ≤ 1 / 32),
                Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
                  ((SwarmV5.swarmLiftParTorus Qv hLift (S1.parTorusLabel x.1 x.2.1 x.2.2)
                    (S1.parTorusSgn x.1 x.2.1 x.2.2) hαx hρx0 hρx).torusMap ''
                      swarmFullThickTorus4D)) ∧
              (∀ l i (η_n : ℝ),
                Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
                  ((fun u : SphereS2 => (Qv.Q.cornerChart l).chart.scaledEmbed
                    (swarmBlendNeckShifted η_n (u.1, 0))) '' swarmContractionNeck)) ∧
              (∀ l i, Disjoint ((t l i).torusMap '' swarmFullThickTorus4D) Z_fill) := by
    intro n a_cap ha_cap
    obtain ⟨α, w, hw0, hαw, hBuild⟩ :=
      SwarmV5.swarm_twoRound_exists_fresh_parallel_tori_below_stage1 S1
        (fun x => ⟨(hS1.par_bounds x).1, (hS1.par_bounds x).2.1, (hS1.par_bounds x).2.2.1⟩)
        n a_cap ha_cap
    refine ⟨α, w, hw0, hαw, fun sgn ρ hρ0 hρle => ?_⟩
    obtain ⟨hα, hρ, t, hPw, hDisjS1, hDisjNeck⟩ := hBuild sgn ρ hρ0 hρle
    refine ⟨hα, hρ, t, hPw, hDisjS1, hDisjNeck, fun l i => ?_⟩
    exact hZ_disj.symm.mono_left
      ((t l i).subset_body_union_puncture.trans
        ((Set.subset_iUnion (fun m => (Qv.Q.transverseSurface m).body.thickening ∪
          Set.range (Qv.Q.torusPuncture m).framing) l).trans Set.subset_union_right))
  obtain ⟨sp⟩ := hSub4 hSub2 η_fill Qv hLift hEx outCaps ε hε S1 hS1 F hIdx pair Z_fill
    hZ_cl hZ_disj hPar_Zfill hFresh
  obtain ⟨R, hR_exact⟩ := hSub3 sp
  exact hSub5 hS1.kind_clear R hR_exact

end TopDownReduction

#print axioms f3s2_round1Stage2Handoff_of_sublemmas

end Poincare4DModern.Core
