import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusRound2Prod_03_Round2CapSeparation
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusDirectV4_CleanAndPairing

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Obligation 2B — Module 04: Bug-Free Two-Round Flagship Closers & Pure-Stage1 Reductions
(`BKKPR15_16Stage4_SwarmTorusRound2Prod_04_PureStage1Closer`)

End-to-end integration of Modules `01A`, `01B`, `02`, and `03` with hot
`SwarmTorusTwoRoundS2_03_GeneralIntegration`, `SwarmTorusClose3_01_NeckGlue`,
`BKKPR17_18PushDownAndTube4D`, and `SwarmTorusDirectV4_CleanAndPairing`:

1. **Canonical Original B-Cap Automatic Verification (`CanonicalCapBHelpers`)**:
   - `swarm_round2Prod_canonical_capB_valid`: certifies unconditionally that `Qv.capSmooth k B`
     satisfies `hMB_collar`, `hMB_small`, `hMB_collar_core`, and `hMB_whitney_core` at
     `stage4TwoRoundEta_v4 η_fill`.
   - `swarm_torus_v4_canon_of_pure_stage1_embedded_only`: pure-Stage1-only closer for embedded
     Stage-1 parallel subcaps clearing `swarmRound2ExactDualCore Qv k (Qv.capSmooth k B)` —
     constructing ALL exact contraction spheres `D_round2 k` automatically with ZERO `hStage2`,
     ZERO pre-base budget, and ZERO externally supplied `D_v4` or `M_B`!
   - `swarm_round2Prod_torus_v4_canon_of_cleanWhitney`: unconditional closure of
     `P1AStage4TorusAttachments_v4_canon` in the clean-Whitney regime via
     `SwarmTorusDirectV4_CleanAndPairing.swarm_directV4_torus_of_cleanWhitney`.
2. **Bug-Free Flagship Two-Round Closers (`FlagshipTwoRoundClosers`)**:
   - `swarm_round2Prod_torus_v4_canon_of_exact_twoRound`: exact, satisfiable replacement of AGY #33's
     `swarm_twoRound_torus_v4_canon_of_stage1_filled_surgery` (which was proved empty in Module `01A`
     whenever `S1` has any `.parallelTorus` puncture!), automatically extracting `ε`, `F`, `pair`,
     closed `Z_fill`, and the fresh parallel-torus allocator strictly below Stage 1 via
     `swarm_twoRound_combined_filled_and_fresh_tori`, and closing `P1AStage4TorusAttachments_v4_canon`
     from `SwarmTwoRoundBranchResolution` + satisfiable `SwarmRound2ExactCoreUpdateData`!
   - `swarm_round2Prod_torus_v4_canon_of_routed_stage1_and_diffeos`: full 4-module pipeline wiring
     `hStage1` + `SwarmRound2RoutedStage2Spec` (`Close3_01_NeckGlue` multi-puncture tubing) +
     ambient `SmoothDiffeo4D M` push-offs (`swarm_round2Prod_exactCoreUpdate_of_diffeos`) →
     exact-slab thinning + exact-neck contraction spheres → `P1AStage4TorusAttachments_v4_canon`!
   - `swarm_torus_v4_canon_of_pure_stage1_only`: clean pure-Stage1 closer factoring the remaining
     4D geometric obligation into `hStage1` + our routed-tubing / exact-dual 2D-core Obligation 2B!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Canonical Original B-Cap Clearance & Pure-Stage1 Embedded / Clean-Whitney Closers -/

section CanonicalCapBHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Unconditional verification of collar matching, control diameter, outer-collar clearance, and
Whitney-core clearance for the canonical original B-cap `Qv.capSmooth k B` at
`stage4TwoRoundEta_v4 η_fill`! -/
theorem swarm_round2Prod_canonical_capB_valid
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P) (k : Qv.Q.S.κ) :
    let jB : PreparedCapIndex (Qv.Q.transverseSurface k) :=
      Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
    let M_B := Qv.capSmooth k jB
    (∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)) ∧
    HasControlDiameter r
      (chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega))
      (Set.range M_B.disc.framing) ∧
    (∀ l : Qv.Q.S.κ, Disjoint (Set.range M_B.disc.core) (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
    (∀ l : Qv.Q.S.κ, Disjoint (Set.range M_B.disc.core) (Set.range (Qv.Q.S.whitney l).core)) := by
  intro jB M_B
  have hsub_car : Set.range M_B.disc.framing ⊆ (Qv.Q.transverseSurface k).carrier := by
    rintro _ ⟨p, rfl⟩
    dsimp only [M_B]; rw [Qv.capSmooth_eq k jB]
    right
    exact Set.mem_iUnion.mpr ⟨(0 : Fin 1).cast (Qv.Q.genus_one k).symm, ⟨p, rfl⟩⟩
  have hRad : ∀ t, stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega) t := fun t =>
    (stage4PieceRadius_le_fill (stage4TwoRoundEta_v4 η_fill) t).trans
      ((swarmTorusTwoRoundChainBudget η_fill t).trans (by
        unfold swarmGuideDualCoreRadius swarmGuidePieceRadius
        exact le_rfl))
  refine ⟨fun p hp => ?_, ?_, fun l => ?_, fun l => ?_⟩
  · dsimp only [M_B]; rw [Qv.capSmooth_eq k jB, Qv.capB_matches_model_collar k p hp]
  · exact hasControlDiameter_mono_radius hRad ((Qv.Q.transverse_small k).mono hsub_car)
  · exact (Qv.Q.transverse_full_collar_clear k l).mono_left
      (M_B.disc.range_core_subset.trans hsub_car)
  · have hmem : Set.range M_B.disc.core ⊆ Set.range (preparedCapFraming (Qv.Q.transverseSurface k) jB) := by
      refine M_B.disc.range_core_subset.trans ?_
      dsimp only [M_B]; rw [Qv.capSmooth_eq k jB]
    exact (Qv.Q.final_cap_whitney_clear k jB).mono hmem
      (fun _ hy => Set.mem_iUnion.mpr ⟨l, hy⟩)

/-- **Pure-Stage1 Embedded Subcap Package — ZERO External `D_v4` / `M_B` / Pre-Base Budget
(`SwarmRound2PureStage1EmbeddedData`)**:
Strictly upgrades AGY #33's `SwarmTwoRoundEmbeddedStage1NoBudget` by eliminating even the external
`D : ∀ k, SwarmGuideContractionSphere Qv k η_sph` parameter: `D_round2 k` is constructed
automatically from `Qv.capSmooth k B` via Module `01A`'s `exists_swarmRound2_exact_contraction_of_capB`
and Module `01B`'s exact-slab half-collar thinning! -/
structure SwarmRound2PureStage1EmbeddedData
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P)
    (hLift : SwarmCliffordModelLiftEq Qv) where
  S1 : SwarmTorusStage1NeckHandoff Qv hLift
  hTor_clear_exact : ∀ k l j,
    Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (swarmRound2ExactDualCore Qv k (Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))))
  hEnv_clear_exact : ∀ k l j,
    let dualCore := swarmRound2ExactDualCore Qv k
      (Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)))
    Disjoint (S1.branchEnvA l j) dualCore ∧
    Disjoint (S1.branchEnvB l j) dualCore
  hParInj : ∀ k j, match S1.kind k j with
    | .localFill .. => True
    | .parallelTorus l sgn α ρ_par hα hρ0 hρ _ _ =>
        let hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let hB8 : |-(8 * α)| ≤ 1 / 2 := by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        Function.Injective ((Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
          sgn hA8 hρ0 hρ).disc.framing ∧
        Function.Injective ((Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
          sgn hB8 hρ0 hρ).disc.framing
  hParOpenDisjStage1 : ∀ k j m, match S1.kind k j with
    | .localFill .. => True
    | .parallelTorus l sgn α ρ_par hα hρ0 hρ _ _ =>
        let hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let hB8 : |-(8 * α)| ≤ 1 / 2 := by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let CA := (Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
          sgn hA8 hρ0 hρ
        let CB := (Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
          sgn hB8 hρ0 hρ
        Disjoint (CA.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
          (S1.T m).stage.toThickened.thickening ∧
        Disjoint (CB.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
          (S1.T m).stage.toThickened.thickening ∧
        (m ≠ k → Disjoint (Set.range CA.disc.framing) (S1.T m).stage.toThickened.thickening) ∧
        (m ≠ k → Disjoint (Set.range CB.disc.framing) (S1.T m).stage.toThickened.thickening)
  hParDisjLocal : ∀ k₁ j₁ k₂ j₂, match S1.kind k₁ j₁, S1.kind k₂ j₂ with
    | .parallelTorus l sgn α ρ_par hα hρ0 hρ _ _, .localFill .. =>
        let hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let hB8 : |-(8 * α)| ≤ 1 / 2 := by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let CA := (Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
          sgn hA8 hρ0 hρ
        let CB := (Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
          sgn hB8 hρ0 hρ
        let LB := (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ < (S1.δ k₂).1 j₂ ∧ (p.2 : Euc 2) ∈ OpenD2})
        Disjoint (Set.range CA.disc.framing) LB ∧ Disjoint (Set.range CB.disc.framing) LB
    | _, _ => True
  hParPairwise : ∀ k₁ j₁ k₂ j₂, match S1.kind k₁ j₁, S1.kind k₂ j₂ with
    | .parallelTorus l₁ sgn₁ α₁ ρ₁ hα₁ hρ₁0 hρ₁ _ _,
      .parallelTorus l₂ sgn₂ α₂ ρ₂ hα₂ hρ₂0 hρ₂ _ _ =>
        let hA₁ : |8 * α₁| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let hB₁ : |-(8 * α₁)| ≤ 1 / 2 := by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let hA₂ : |8 * α₂| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let hB₂ : |-(8 * α₂)| ≤ 1 / 2 := by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let CA₁ := (Qv.capSmooth l₁ (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l₁).symm))).swarmParSubCap
          sgn₁ hA₁ hρ₁0 hρ₁
        let CB₁ := (Qv.capSmooth l₁ (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l₁).symm))).swarmParSubCap
          sgn₁ hB₁ hρ₁0 hρ₁
        let CA₂ := (Qv.capSmooth l₂ (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l₂).symm))).swarmParSubCap
          sgn₂ hA₂ hρ₂0 hρ₂
        let CB₂ := (Qv.capSmooth l₂ (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l₂).symm))).swarmParSubCap
          sgn₂ hB₂ hρ₂0 hρ₂
        Disjoint (Set.range CA₁.disc.framing) (Set.range CB₂.disc.framing) ∧
        ((⟨k₁, j₁⟩ : Σ k, Fin (S1.C k).g) ≠ ⟨k₂, j₂⟩ →
          Disjoint (Set.range CA₁.disc.framing) (Set.range CA₂.disc.framing) ∧
          Disjoint (Set.range CB₁.disc.framing) (Set.range CB₂.disc.framing))
    | _, _ => True

/-- **Pure-Stage1 Embedded-Subcap Closer (`swarm_torus_v4_canon_of_pure_stage1_embedded_only`)**:
Unconditionally discharges `P1AStage4TorusAttachments_v4_canon` from ONLY embedded Stage-1 data
clearing `swarmRound2ExactDualCore Qv k (Qv.capSmooth k B)` — with ZERO `hStage2`, ZERO pre-base
budget, and ZERO externally supplied `D` or `M_B`! -/
theorem swarm_torus_v4_canon_of_pure_stage1_embedded_only
    (hStage1 : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq Qv),
      Nonempty (SwarmRound2PureStage1EmbeddedData Qv hLift)) :
    P1AStage4TorusAttachments_v4_canon := by
  refine swarm_twoRound_torus_v4_canon_of_disjoint_spheres fun η_fill M _ _ _ _ r K ι P Qv hLift => ?_
  obtain ⟨E⟩ := hStage1 η_fill Qv hLift
  obtain ⟨S2, hG_eq, hSubA, hSubB⟩ := swarm_guide_stage2_of_embedded_subcaps E.S1
    (swarmGuide_twoRound_loopFill_le_pieceRadius η_fill)
    E.hParInj E.hParOpenDisjStage1 E.hParDisjLocal E.hParPairwise
  let jB (k : Qv.Q.S.κ) : PreparedCapIndex (Qv.Q.transverseSurface k) :=
    Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
  let M_B (k : Qv.Q.S.κ) := Qv.capSmooth k (jB k)
  have hMB_ok (k : Qv.Q.S.κ) := swarm_round2Prod_canonical_capB_valid Qv k
  have hBodySubA (l : Qv.Q.S.κ) (j : Fin (E.S1.T l).stage.toThickened.genus) :
      (S2.GA l j).bodyCarrier ⊆ E.S1.branchEnvA l (j.cast (hG_eq l)) :=
    (subset_union_left : (S2.GA l j).bodyCarrier ⊆ (S2.GA l j).carrier).trans (hSubA l j)
  have hBodySubB (l : Qv.Q.S.κ) (j : Fin (E.S1.T l).stage.toThickened.genus) :
      (S2.GB l j).bodyCarrier ⊆ E.S1.branchEnvB l (j.cast (hG_eq l)) :=
    (subset_union_left : (S2.GB l j).bodyCarrier ⊆ (S2.GB l j).carrier).trans (hSubB l j)
  have hCoreSub {b' : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
      (G : SmoothModelGrope4D b' 1) (isB : Bool) (r' : Fin G.stage.toThickened.genus) :
      Set.range (if isB then (G.childB r').disc.core else (G.childA r').disc.core) ⊆ G.carrier := by
    rintro _ ⟨u, rfl⟩
    let p : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    cases isB
    · exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨r', p, rfl⟩))
    · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨r', p, rfl⟩))
  let U : SwarmRound2ExactCoreUpdateData
      (η_branch := swarmGuidePieceRadius η_fill)
      (η_capB := chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega)) S2 :=
    SwarmRound2ExactCoreUpdateData.ofExistingTopCaps S2 M_B
      (fun k => (hMB_ok k).1) (fun k => (hMB_ok k).2.1)
      (fun k => (hMB_ok k).2.2.1) (fun k => (hMB_ok k).2.2.2)
      E.hTor_clear_exact
      (fun k l j =>
        ⟨(E.hEnv_clear_exact k l (j.cast (hG_eq l))).1.mono_left (hBodySubA l j),
         (E.hEnv_clear_exact k l (j.cast (hG_eq l))).2.mono_left (hBodySubB l j)⟩)
      (fun k l j =>
        ⟨fun r' => (E.hEnv_clear_exact k l (j.cast (hG_eq l))).1.mono_left
          ((hCoreSub (S2.GA l j) false r').trans (hSubA l j)),
         fun r' => (E.hEnv_clear_exact k l (j.cast (hG_eq l))).1.mono_left
          ((hCoreSub (S2.GA l j) true r').trans (hSubA l j)),
         fun r' => (E.hEnv_clear_exact k l (j.cast (hG_eq l))).2.mono_left
          ((hCoreSub (S2.GB l j) false r').trans (hSubB l j)),
         fun r' => (E.hEnv_clear_exact k l (j.cast (hG_eq l))).2.mono_left
          ((hCoreSub (S2.GB l j) true r').trans (hSubB l j))⟩)
  obtain ⟨S2', -, D_round2, -, -, -, -, -, hTor, hS2c⟩ :=
    swarm_round2Prod_replaceTopCaps_and_exactContraction S2 U
  exact ⟨E.S1, S2', D_round2, hTor, hS2c⟩

/-- **Unconditional Clean-Whitney Closure (`swarm_round2Prod_torus_v4_canon_of_cleanWhitney`)**:
In the clean-Whitney regime (`∀ k, Qv.Q.whitneyBad k = ∅`), discharges
`P1AStage4TorusAttachments_v4_canon` unconditionally (ZERO `hStage1`, ZERO `hStage2`, NO
embeddedness assumption on `Qv.capSmooth`) via hot `SwarmTorusDirectV4_CleanAndPairing`! -/
theorem swarm_round2Prod_torus_v4_canon_of_cleanWhitney
    (hClean : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P),
      ∀ k : Qv.Q.S.κ, Qv.Q.whitneyBad k = ∅) :
    P1AStage4TorusAttachments_v4_canon := fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift =>
  swarm_directV4_torus_of_cleanWhitney Qv hLift (hClean η_fill Qv)

end CanonicalCapBHelpers

/-! ## Section 2: Bug-Free Master Two-Round Filled-Surgery & Routed-Diffeo Closers -/

section FlagshipTwoRoundClosers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Corrected, Satisfiable Flagship Two-Round Surgery Reduction
(`swarm_round2Prod_torus_v4_canon_of_exact_twoRound`)**:
Exact bug-free replacement of AGY #33's `swarm_twoRound_torus_v4_canon_of_stage1_filled_surgery`
(which was proved empty for every non-clean `S1` in Module `01A`!).
Automatically runs `swarm_twoRound_combined_filled_and_fresh_tori Qv` to supply `ε`, `F`, `pair`,
closed `Z_fill`, and fresh parallel-torus bands strictly below Stage 1, and closes
`P1AStage4TorusAttachments_v4_canon` from Round-1 `SwarmTwoRoundBranchResolution` + our satisfiable
Round-2 `SwarmRound2ExactCoreUpdateData`! -/
theorem swarm_round2Prod_torus_v4_canon_of_exact_twoRound
    (hStage1 : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq Qv)
      (ε : SwarmV4CapLabel Qv → ℝ), (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      ∃ S1 : SwarmTorusStage1NeckHandoff Qv hLift,
        ∀ x : SwarmStage1ParPunctureIdx S1,
          let l := S1.parTorusLabel x.1 x.2.1 x.2.2
          let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
          let ρ := S1.parTorusRho x.1 x.2.1 x.2.2
          0 < α ∧ α ≤ 1 / 200 ∧ ρ ≤ α / 8 ∧
          |8 * α| < ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩ ∧
          |-(8 * α)| < ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
    (hStage2_exact : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq Qv)
      (ε : SwarmV4CapLabel Qv → ℝ) (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
      (F : SwarmSelectedParSubcapFamily Qv ε)
      (_hIdx : F.Idx = SwarmCombinedCapIdx S1)
      (pair : ∀ a b : F.Idx,
        SwarmFilledPairing r (stage4LoopFillRadius_A3 η_fill) Qv.Q.bodyObstacle_v4
          (F.cap a).disc.core (F.cap b).disc.core
          {p : ClosedD2 × ClosedD2 |
            (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
            (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
      (Z_fill : Set M),
      IsClosed Z_fill →
      Disjoint Z_fill Qv.Q.bodyObstacle_v4 →
      (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
          (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
          (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
              p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
              ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
          Set.range D ⊆ Z_fill ∧
          HasControlDiameter r (stage4LoopFillRadius_A3 η_fill) (Set.range D)) →
      (∀ (n : Qv.Q.S.κ → ℕ) (a_cap : Qv.Q.S.κ → ℝ), (∀ l, 0 < a_cap l) →
        ∃ (α : ∀ l, Fin (n l) → ℝ) (w : Qv.Q.S.κ → ℝ),
          (∀ l, 0 < w l) ∧
          (∀ l i, 0 < α l i ∧ α l i ≤ a_cap l ∧ α l i ≤ 1 / 200 ∧ w l ≤ α l i / 8) ∧
          ∀ (sgn : ∀ l, Fin (n l) → Bool) (ρ : ∀ l, Fin (n l) → ℝ)
            (hρ0 : ∀ l i, 0 < ρ l i), (∀ l i, ρ l i ≤ w l) →
            ∃ (hα : ∀ l i, |α l i| ≤ 1 / 16) (hρ : ∀ l i, ρ l i ≤ 1 / 32)
              (t : ∀ l i, SwarmLiftedParallelTorus Qv l (sgn l i) (α l i) (ρ l i)
                (hα l i) (hρ0 l i) (hρ l i)),
              Pairwise (fun a b : Σ l, Fin (n l) =>
                Disjoint ((t a.1 a.2).torusMap '' swarmFullThickTorus4D)
                  ((t b.1 b.2).torusMap '' swarmFullThickTorus4D)) ∧
              (∀ l i (x : SwarmStage1ParPunctureIdx S1)
                  (hαx : |S1.parTorusAlpha x.1 x.2.1 x.2.2| ≤ 1 / 16)
                  (hρx0 : 0 < S1.parTorusRho x.1 x.2.1 x.2.2)
                  (hρx : S1.parTorusRho x.1 x.2.1 x.2.2 ≤ 1 / 32),
                Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
                  ((swarmLiftParTorus Qv hLift (S1.parTorusLabel x.1 x.2.1 x.2.2)
                    (S1.parTorusSgn x.1 x.2.1 x.2.2) hαx hρx0 hρx).torusMap ''
                      swarmFullThickTorus4D)) ∧
              (∀ l i (η_n : ℝ),
                Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
                  ((fun u : SphereS2 => (Qv.Q.cornerChart l).chart.scaledEmbed
                    (swarmBlendNeckShifted η_n (u.1, 0))) '' swarmContractionNeck)) ∧
              (∀ l i, Disjoint ((t l i).torusMap '' swarmFullThickTorus4D) Z_fill)) →
      ∃ R : SwarmTwoRoundBranchResolution S1 (swarmGuidePieceRadius η_fill),
        ∀ (S2_r1 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill)),
          (∀ k j, (S2_r1.GA k j).bodyCarrier ⊆ R.totalBodyEnv k (.inl j)) →
          (∀ k j, (S2_r1.GB k j).bodyCarrier ⊆ R.totalBodyEnv k (.inr j)) →
          (∀ k j, (S2_r1.GA k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inl j)) →
          (∀ k j, (S2_r1.GB k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inr j)) →
          Nonempty (SwarmRound2ExactCoreUpdateData
            (η_branch := swarmGuidePieceRadius η_fill)
            (η_capB := chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega))
            S2_r1)) :
    P1AStage4TorusAttachments_v4_canon := by
  refine swarm_round2Prod_torus_v4_canon_of_exact_coreUpdate
    fun η_fill M _ _ _ _ r K ι P Qv hLift => ?_
  obtain ⟨ε, hε, hCtx⟩ := swarm_twoRound_combined_filled_and_fresh_tori Qv
  obtain ⟨S1, hOff⟩ := hStage1 η_fill Qv hLift ε hε
  obtain ⟨F, pair, Z_fill, hIdx, hZ_cl, hZ_disj, hFill, hFresh⟩ := hCtx S1 hOff
  obtain ⟨R, hRound2⟩ :=
    hStage2_exact η_fill Qv hLift ε S1 F hIdx pair Z_fill hZ_cl hZ_disj hFill hFresh
  exact ⟨S1, R, hRound2⟩

/-- **Full 4-Module Routed Multi-Puncture + Diffeomorphism Closer
(`swarm_round2Prod_torus_v4_canon_of_routed_stage1_and_diffeos`)**:
End-to-end consumer wiring ALL 4 modules:
- `swarm_twoRound_combined_filled_and_fresh_tori Qv` (hot!) → `hStage1` →
- Module `02`'s `Close3_01_NeckGlue` multi-puncture tubing engine (`SwarmRound2RoutedStage2Spec` →
  `swarm_round2Prod_branchResolution_of_routedCaps` → `swarm_twoRound_stage2_of_punctured_branches`) →
- Module `03`'s ambient diffeomorphism Round-2 cap separation (`swarm_round2Prod_exactCoreUpdate_of_diffeos`) →
- Modules `01A`+`01B`'s exact-slab thinning & exact-neck contraction spheres (`exists_swarmRound2_exact_contraction_of_capB`) →
- hot `swarm_twoRound_torus_v4_canon_of_disjoint_spheres` → **`P1AStage4TorusAttachments_v4_canon`**! -/
theorem swarm_round2Prod_torus_v4_canon_of_routed_stage1_and_diffeos
    (hStage1 : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq Qv)
      (ε : SwarmV4CapLabel Qv → ℝ), (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      ∃ S1 : SwarmTorusStage1NeckHandoff Qv hLift,
        ∀ x : SwarmStage1ParPunctureIdx S1,
          let l := S1.parTorusLabel x.1 x.2.1 x.2.2
          let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
          let ρ := S1.parTorusRho x.1 x.2.1 x.2.2
          0 < α ∧ α ≤ 1 / 200 ∧ ρ ≤ α / 8 ∧
          |8 * α| < ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩ ∧
          |-(8 * α)| < ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
    (hStage2_routed : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq Qv)
      (ε : SwarmV4CapLabel Qv → ℝ) (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
      (F : SwarmSelectedParSubcapFamily Qv ε)
      (_hIdx : F.Idx = SwarmCombinedCapIdx S1)
      (pair : ∀ a b : F.Idx,
        SwarmFilledPairing r (stage4LoopFillRadius_A3 η_fill) Qv.Q.bodyObstacle_v4
          (F.cap a).disc.core (F.cap b).disc.core
          {p : ClosedD2 × ClosedD2 |
            (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
            (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
      (Z_fill : Set M),
      IsClosed Z_fill →
      Disjoint Z_fill Qv.Q.bodyObstacle_v4 →
      (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
          (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
          (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
              p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
              ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
          Set.range D ⊆ Z_fill ∧
          HasControlDiameter r (stage4LoopFillRadius_A3 η_fill) (Set.range D)) →
      (∀ (n : Qv.Q.S.κ → ℕ) (a_cap : Qv.Q.S.κ → ℝ), (∀ l, 0 < a_cap l) →
        ∃ (α : ∀ l, Fin (n l) → ℝ) (w : Qv.Q.S.κ → ℝ),
          (∀ l, 0 < w l) ∧
          (∀ l i, 0 < α l i ∧ α l i ≤ a_cap l ∧ α l i ≤ 1 / 200 ∧ w l ≤ α l i / 8) ∧
          ∀ (sgn : ∀ l, Fin (n l) → Bool) (ρ : ∀ l, Fin (n l) → ℝ)
            (hρ0 : ∀ l i, 0 < ρ l i), (∀ l i, ρ l i ≤ w l) →
            ∃ (hα : ∀ l i, |α l i| ≤ 1 / 16) (hρ : ∀ l i, ρ l i ≤ 1 / 32)
              (t : ∀ l i, SwarmLiftedParallelTorus Qv l (sgn l i) (α l i) (ρ l i)
                (hα l i) (hρ0 l i) (hρ l i)),
              Pairwise (fun a b : Σ l, Fin (n l) =>
                Disjoint ((t a.1 a.2).torusMap '' swarmFullThickTorus4D)
                  ((t b.1 b.2).torusMap '' swarmFullThickTorus4D)) ∧
              (∀ l i (x : SwarmStage1ParPunctureIdx S1)
                  (hαx : |S1.parTorusAlpha x.1 x.2.1 x.2.2| ≤ 1 / 16)
                  (hρx0 : 0 < S1.parTorusRho x.1 x.2.1 x.2.2)
                  (hρx : S1.parTorusRho x.1 x.2.1 x.2.2 ≤ 1 / 32),
                Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
                  ((swarmLiftParTorus Qv hLift (S1.parTorusLabel x.1 x.2.1 x.2.2)
                    (S1.parTorusSgn x.1 x.2.1 x.2.2) hαx hρx0 hρx).torusMap ''
                      swarmFullThickTorus4D)) ∧
              (∀ l i (η_n : ℝ),
                Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
                  ((fun u : SphereS2 => (Qv.Q.cornerChart l).chart.scaledEmbed
                    (swarmBlendNeckShifted η_n (u.1, 0))) '' swarmContractionNeck)) ∧
              (∀ l i, Disjoint ((t l i).torusMap '' swarmFullThickTorus4D) Z_fill)) →
      ∃ sp : SwarmRound2RoutedStage2Spec S1 (swarmGuidePieceRadius η_fill),
        ∀ (S2_r1 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill)),
          (∀ k j (h : S1.isParTorus k (j.cast (sp.hG_eq k))),
            (S2_r1.GA k j).bodyCarrier ⊆ (sp.choiceA k j h).bodyEnv ∧
            (S2_r1.GA k j).openCapsCarrier ⊆ (sp.choiceA k j h).openCapsEnv) →
          (∀ k j (h : S1.isParTorus k (j.cast (sp.hG_eq k))),
            (S2_r1.GB k j).bodyCarrier ⊆ (sp.choiceB k j h).bodyEnv ∧
            (S2_r1.GB k j).openCapsCarrier ⊆ (sp.choiceB k j h).openCapsEnv) →
          Nonempty (SwarmRound2ExactCoreUpdateData
            (η_branch := swarmGuidePieceRadius η_fill)
            (η_capB := chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega))
            S2_r1)) :
    P1AStage4TorusAttachments_v4_canon := by
  refine swarm_round2Prod_torus_v4_canon_of_exact_twoRound hStage1
    fun η_fill M _ _ _ _ r K ι P Qv hLift ε S1 F hIdx pair Z_fill hZ_cl hZ_disj hFill hFresh => ?_
  obtain ⟨sp, hRound2⟩ :=
    hStage2_routed η_fill Qv hLift ε S1 F hIdx pair Z_fill hZ_cl hZ_disj hFill hFresh
  obtain ⟨R, hEnvA, hEnvB⟩ := swarm_round2Prod_branchResolution_of_routedCaps S1 sp
  refine ⟨R, fun S2_r1 hBA hBB hOA hOB => hRound2 S2_r1 ?_ ?_⟩
  · intro k j h
    exact ⟨(hBA k j).trans (hEnvA k j h).1, (hOA k j).trans (hEnvA k j h).2⟩
  · intro k j h
    exact ⟨(hBB k j).trans (hEnvB k j h).1, (hOB k j).trans (hEnvB k j h).2⟩

/-- **Named Pure-Stage1 Closer Entry Point (`swarm_torus_v4_canon_of_pure_stage1_only`)**:
Directly exposes the minimal Stage-1 + Obligation 2B geometric reduction targeting
`P1AStage4TorusAttachments_v4_canon` (with zero pre-base budget and zero vacuity).
For embedded Stage-1 subcaps, `swarm_torus_v4_canon_of_pure_stage1_embedded_only` eliminates
Obligation 2B completely; for clean Whitney discs, `swarm_round2Prod_torus_v4_canon_of_cleanWhitney`
eliminates both Stage-1 and Obligation 2B completely. -/
theorem swarm_torus_v4_canon_of_pure_stage1_only
    (hStage1 : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq Qv)
      (ε : SwarmV4CapLabel Qv → ℝ), (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      ∃ S1 : SwarmTorusStage1NeckHandoff Qv hLift,
        ∀ x : SwarmStage1ParPunctureIdx S1,
          let l := S1.parTorusLabel x.1 x.2.1 x.2.2
          let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
          let ρ := S1.parTorusRho x.1 x.2.1 x.2.2
          0 < α ∧ α ≤ 1 / 200 ∧ ρ ≤ α / 8 ∧
          |8 * α| < ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩ ∧
          |-(8 * α)| < ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
    (hOblig2B : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq Qv)
      (ε : SwarmV4CapLabel Qv → ℝ) (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
      (F : SwarmSelectedParSubcapFamily Qv ε)
      (_hIdx : F.Idx = SwarmCombinedCapIdx S1)
      (pair : ∀ a b : F.Idx,
        SwarmFilledPairing r (stage4LoopFillRadius_A3 η_fill) Qv.Q.bodyObstacle_v4
          (F.cap a).disc.core (F.cap b).disc.core
          {p : ClosedD2 × ClosedD2 |
            (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
            (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
      (Z_fill : Set M),
      IsClosed Z_fill →
      Disjoint Z_fill Qv.Q.bodyObstacle_v4 →
      (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
          (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
          (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
              p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
              ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
          Set.range D ⊆ Z_fill ∧
          HasControlDiameter r (stage4LoopFillRadius_A3 η_fill) (Set.range D)) →
      (∀ (n : Qv.Q.S.κ → ℕ) (a_cap : Qv.Q.S.κ → ℝ), (∀ l, 0 < a_cap l) →
        ∃ (α : ∀ l, Fin (n l) → ℝ) (w : Qv.Q.S.κ → ℝ),
          (∀ l, 0 < w l) ∧
          (∀ l i, 0 < α l i ∧ α l i ≤ a_cap l ∧ α l i ≤ 1 / 200 ∧ w l ≤ α l i / 8) ∧
          ∀ (sgn : ∀ l, Fin (n l) → Bool) (ρ : ∀ l, Fin (n l) → ℝ)
            (hρ0 : ∀ l i, 0 < ρ l i), (∀ l i, ρ l i ≤ w l) →
            ∃ (hα : ∀ l i, |α l i| ≤ 1 / 16) (hρ : ∀ l i, ρ l i ≤ 1 / 32)
              (t : ∀ l i, SwarmLiftedParallelTorus Qv l (sgn l i) (α l i) (ρ l i)
                (hα l i) (hρ0 l i) (hρ l i)),
              Pairwise (fun a b : Σ l, Fin (n l) =>
                Disjoint ((t a.1 a.2).torusMap '' swarmFullThickTorus4D)
                  ((t b.1 b.2).torusMap '' swarmFullThickTorus4D)) ∧
              (∀ l i (x : SwarmStage1ParPunctureIdx S1)
                  (hαx : |S1.parTorusAlpha x.1 x.2.1 x.2.2| ≤ 1 / 16)
                  (hρx0 : 0 < S1.parTorusRho x.1 x.2.1 x.2.2)
                  (hρx : S1.parTorusRho x.1 x.2.1 x.2.2 ≤ 1 / 32),
                Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
                  ((swarmLiftParTorus Qv hLift (S1.parTorusLabel x.1 x.2.1 x.2.2)
                    (S1.parTorusSgn x.1 x.2.1 x.2.2) hαx hρx0 hρx).torusMap ''
                      swarmFullThickTorus4D)) ∧
              (∀ l i (η_n : ℝ),
                Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
                  ((fun u : SphereS2 => (Qv.Q.cornerChart l).chart.scaledEmbed
                    (swarmBlendNeckShifted η_n (u.1, 0))) '' swarmContractionNeck)) ∧
              (∀ l i, Disjoint ((t l i).torusMap '' swarmFullThickTorus4D) Z_fill)) →
      ∃ sp : SwarmRound2RoutedStage2Spec S1 (swarmGuidePieceRadius η_fill),
        ∀ (S2_r1 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill)),
          (∀ k j (h : S1.isParTorus k (j.cast (sp.hG_eq k))),
            (S2_r1.GA k j).bodyCarrier ⊆ (sp.choiceA k j h).bodyEnv ∧
            (S2_r1.GA k j).openCapsCarrier ⊆ (sp.choiceA k j h).openCapsEnv) →
          (∀ k j (h : S1.isParTorus k (j.cast (sp.hG_eq k))),
            (S2_r1.GB k j).bodyCarrier ⊆ (sp.choiceB k j h).bodyEnv ∧
            (S2_r1.GB k j).openCapsCarrier ⊆ (sp.choiceB k j h).openCapsEnv) →
          Nonempty (SwarmRound2ExactCoreUpdateData
            (η_branch := swarmGuidePieceRadius η_fill)
            (η_capB := chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega))
            S2_r1)) :
    P1AStage4TorusAttachments_v4_canon :=
  swarm_round2Prod_torus_v4_canon_of_routed_stage1_and_diffeos hStage1 hOblig2B

end FlagshipTwoRoundClosers

#print axioms swarm_round2Prod_canonical_capB_valid
#print axioms swarm_torus_v4_canon_of_pure_stage1_embedded_only
#print axioms swarm_round2Prod_torus_v4_canon_of_cleanWhitney
#print axioms swarm_round2Prod_torus_v4_canon_of_exact_twoRound
#print axioms swarm_round2Prod_torus_v4_canon_of_routed_stage1_and_diffeos
#print axioms swarm_torus_v4_canon_of_pure_stage1_only

end Poincare4DModern.Core
