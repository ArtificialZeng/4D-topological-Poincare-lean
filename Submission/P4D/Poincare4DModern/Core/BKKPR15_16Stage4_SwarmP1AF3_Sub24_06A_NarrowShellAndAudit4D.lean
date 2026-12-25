import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_40_GuardedSweepExactAssembly4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` — Module 06A: Narrow Closed Shell Protection, Exact Narrow-Shell Residual Equivalence & Slot-1 Structural Audits
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_06A_NarrowShellAndAudit4D`)

Establishes two clean, zero-edit results under the exclusive `Sub24_*` prefix:

1. **Unconditional Narrow Closed Shell Protection (`sub24NarrowClosedShellUnion`)**:
   Defines the compact closed subshell
   `sub24ModelNarrowClosedShell := {z ∈ s24cModelParTorusShell | ‖fst z‖ - ‖snd z‖ ≤ 1 / 256}`
   and its locally finite closed union `sub24NarrowClosedShellUnion Qv ⊆ s24cParTorusShellUnion Qv`.
   - Unlike `cdx24ParFarQuarterUnion`, `sub24NarrowClosedShellUnion Qv` satisfies
     **`Cdx24FullTorProtected S1 (sub24NarrowClosedShellUnion Qv)` UNCONDITIONALLY**
     for EVERY `S1` (zero `hQ` / `hOff` puncture assumptions!).
   - Unlike `extra05_bodyAndNeckSlabObs Qv` (`Cdx24_35`), avoiding
     `s24cBaseObs Qv (sub24NarrowClosedShellUnion Qv)` **STILL PERMITS** entering both `‖x‖ < ‖y‖`
     (near `x_hit l` / Round-1 contraction spheres `sph l`) AND the upper shell buffer
     `1 / 256 < ‖x‖ - ‖y‖ ≤ 1 / 32`, while STILL collapsing full narrow-shell Step-C avoidance to
     `cdx24BodyClearResidual S1` (`sub24_narrowShell_bodyClear_iff_residual`).
   - Wires `Sub24NarrowShellStepC` directly into `V0Sub2_4_Round1CapSeparation_V3_ClosedLoc` and
     untouched frozen `Poincare4DModern.Core.hP1A_v3` via `Cdx24_37.cdx24_exact_sep_of_protected_stepC`
     and `V0_03D_02B.v0d_hP1A_v3_of_sub24ClosedLoc_sub25V3_extraFull` (ZERO `Cdx24RestoreSeparatedCaps`,
     ZERO `NormalFaceForce`, ZERO edits to frozen `V0CanonicalInv2V3`!).

2. **Exact Slot-1 Structural Audit Lemmas**:
   - `sub24_cdx24_37_stage1Obs_eq_fullShell`: any `K_par ⊆ s24cParTorusShellUnion Qv` satisfying
     `s24cParTorusShellUnion Qv ⊆ s24cStage1Obs Qv hLift S1 ∅ ∪ K_par` (as produced by
     `Cdx24_37.cdx24_shell_covered_by_interior_and_trim`) has the **exact set equality**
     `s24cStage1Obs Qv hLift S1 K_par = s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)`.
   - `sub24_cdx24_40_predeclared_fullTorProtected_obstruction`: for ANY closed Whitney-clear
     predeclared `Z_extra` and ANY `K_par ⊆ Z_extra`, `Z_extra` has a positive quarter-defect
     margin `d l > 0` (`Cdx24_23`), so `Cdx24FullTorProtected S1 K_par` FAILS whenever `S1` leaves
     any permitted full-torus point in `{cdx24QuarterDefect < d l}` uncovered by `s24cStage1Obs S1 ∅`
     (e.g. for any `S1` whose thinning radius `S1.ρ l` is small relative to `d l`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

/-! ## Section 1: Compact Narrow Closed Shell (`0 ≤ ‖fst‖ - ‖snd‖ ≤ 1 / 256`) -/

/-- Compact closed narrow subshell of `s24cModelParTorusShell` retaining a generous upper buffer
(`1 / 256 < ‖fst‖ - ‖snd‖ ≤ 1 / 32`) while containing every permitted full parallel torus
(`0 < ‖fst‖ - ‖snd‖ ≤ 1 / 5120 ≤ 1 / 256`). -/
def sub24ModelNarrowClosedShell : Set Euc4 :=
  {z ∈ s24cModelParTorusShell | ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ (1 / 256 : ℝ)}

lemma isCompact_sub24ModelNarrowClosedShell : IsCompact sub24ModelNarrowClosedShell :=
  isCompact_s24cModelParTorusShell.inter_right
    (isClosed_le (euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm) continuous_const)

lemma sub24_narrowParShell_subset_narrowClosedShell :
    cdx24NarrowParShell ⊆ sub24ModelNarrowClosedShell := by
  intro z hz
  exact ⟨hz.1, hz.2.2.trans (by norm_num)⟩

lemma sub24_parTorus_subset_narrowClosedShell (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) :
    swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D ⊆ sub24ModelNarrowClosedShell :=
  (cdx24_parTorus_subset_narrowShell sgn hα0 hα hρ0 hρ).trans
    sub24_narrowParShell_subset_narrowClosedShell

section NarrowShellManifold

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Global locally finite union of the narrow closed parallel-torus shells across all corners. -/
def sub24NarrowClosedShellUnion
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : Set M :=
  ⋃ l : Qv.Q.S.κ, (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24ModelNarrowClosedShell

lemma sub24_narrowClosedShellUnion_sub_shell
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) :
    sub24NarrowClosedShellUnion Qv ⊆ s24cParTorusShellUnion Qv := by
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨l, z, hz, rfl⟩
  exact Set.mem_iUnion.mpr ⟨l, z, hz.1, rfl⟩

lemma sub24_narrowClosedShellUnion_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLF : LocallyFinite fun k : Qv.Q.S.κ => (Qv.Q.cornerChart k).chart.imgBall) :
    IsClosed (sub24NarrowClosedShellUnion Qv) := by
  have hball (m : Qv.Q.S.κ) {z : Euc4} (hz : z ∈ sub24ModelNarrowClosedShell) :
      z ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (s24cModelParTorusShell_subset_ball2 hz.1))
  refine (hLF.subset fun m => ?_).isClosed_iUnion fun m => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨z, hball m hz, rfl⟩
  · exact (isCompact_sub24ModelNarrowClosedShell.image_of_continuousOn
      ((Qv.Q.cornerChart m).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le
        |>.mono fun _ hz => hball m hz)).isClosed

lemma sub24_lifted_parTorus_subset_narrowClosedShellUnion
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) :
    ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
      swarmFullThickTorus4D) ⊆ sub24NarrowClosedShellUnion Qv := by
  rintro _ ⟨z, hz, rfl⟩
  rw [(SwarmV5.swarmLiftParTorus Qv hLift l sgn
    (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap_eq]
  exact Set.mem_iUnion.mpr ⟨l, swarmParTorusMap sgn α ρ z,
    sub24_parTorus_subset_narrowClosedShell sgn hα0 hα hρ0 hρ ⟨z, hz, rfl⟩, rfl⟩

/-- **Unconditional `Cdx24FullTorProtected` for `sub24NarrowClosedShellUnion Qv`**:
Requires ZERO puncture/quarter-coverage hypotheses on `S1`! -/
theorem sub24_fullTorProtected_narrowClosedShell
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    Cdx24FullTorProtected S1 (sub24NarrowClosedShellUnion Qv) := by
  intro l sgn α ρ hα0 hα hρ0 hρ y hy
  exact Or.inl (Or.inl (Or.inr
    (sub24_lifted_parTorus_subset_narrowClosedShellUnion Qv hLift l sgn hα0 hα hρ0 hρ hy)))

/-- **Narrow-Shell Residual Equivalence (`s24cBaseObs Qv narrowShell` ONLY — allows `Y < 0` & upper buffer!)**:
Unlike `Cdx24_35.cdx24_bodyClear_fullShell_iff_residual`, `X` does NOT need to avoid all of
`extra05_bodyAndNeckSlabObs Qv`; avoiding `s24cBaseObs Qv (sub24NarrowClosedShellUnion Qv)` already
forces every `.parallelTorus` contact into the strict `< 5/16` chord-radius neck `cdx24Neck516Domain`! -/
theorem sub24_narrowShell_bodyClear_iff_residual
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) {Z_extra X : Set M}
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (hX : Disjoint X (s24cBaseObs Qv (sub24NarrowClosedShellUnion Qv))) :
    Disjoint X (s24cStage1Obs Qv hLift S1 (sub24NarrowClosedShellUnion Qv)) ↔
      Disjoint X (cdx24BodyClearResidual S1) := by
  refine ⟨fun h => h.mono_right (cdx24_bodyClearResidual_sub_stage1Obs S1 _), ?_⟩
  intro hR
  rw [Set.disjoint_left]
  rintro y hy ((hBase | hT) | hLoc)
  · exact Set.disjoint_left.mp hX hy hBase
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hT
    rw [S1.stage1_thickening_eq k] at hk
    rcases hk with hRet | hTor
    · exact Set.disjoint_left.mp hR hy (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hRet⟩)))
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hTor
      by_cases hp : S1.isParTorus k j
      · obtain ⟨z, hz, rfl⟩ := hj
        have hSp := hSplit k j
        have hKd := hKind k j
        cases hk' : S1.kind k j with
        | localFill =>
            simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk'] at hp
        | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
            rw [hk'] at hSp hKd
            obtain ⟨_, _, _, hc⟩ := hSp
            by_cases hNeck : z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16
            · exact Set.disjoint_left.mp hR hy
                (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, ⟨j, hp⟩⟩, z, ⟨hz, hNeck⟩, rfl⟩))
            · have hFullTor := (hc z hz).2 hNeck
              have hNarrow := sub24_lifted_parTorus_subset_narrowClosedShellUnion
                Qv hLift l sgn hKd.1 hKd.2.1 hρ0 hKd.2.2.1 hFullTor
              exact Set.disjoint_left.mp hX hy (Or.inr hNarrow)
      · have hb := cdx24_localFill_torus_sub_closedBall S1 k j hp hj
        have hLocMem : y ∈ s24cLocalFillUnion S1 := by
          refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
          cases hk' : S1.kind k j with
          | parallelTorus =>
              simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk'] at hp
          | localFill => exact hb
        exact Set.disjoint_left.mp hR hy (Or.inl (Or.inl hLocMem))
  · exact Set.disjoint_left.mp hR hy (Or.inl (Or.inl hLoc))

/-- Narrow-shell Step-C filling immediately upgrades to literal exact `Extra05Round1SeparatedCapsV2`
(with full `V0ValidCapBV2.hCoreDisjPar`) via `Cdx24_37.cdx24_exact_sep_of_protected_stepC`. -/
theorem sub24_exact_sep_of_narrowShell_stepC
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    {Z_slab : Set M}
    (hZsl_cl : IsClosed Z_slab) (hZsl_disj : Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv))
    {C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab}
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    (SC : S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B
      (sub24NarrowClosedShellUnion Qv)) :
    Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) :=
  cdx24_exact_sep_of_protected_stepC hFull hClear hZsl_cl hZsl_disj B
    (sub24_narrowClosedShellUnion_isClosed Qv hFull.cornerChart_lf)
    (sub24_narrowClosedShellUnion_sub_shell Qv)
    (sub24_fullTorProtected_narrowClosedShell Qv hLift S1) SC

/-- Residual narrow-shell repair directly yields `S24CStepCClearedFills ... (sub24NarrowClosedShellUnion Qv)`. -/
theorem sub24_stepC_narrowShell_of_residual_repair
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {Z_slab : Set M}
    {C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab}
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    {Z_extra : Set M}
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (hRepair : ∀ i : B.Idx,
      ¬ Disjoint (B.f_raw i '' parabLens2D) (cdx24BodyClearResidual S1) →
      ∃ f : Euc 2 → M, ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f '' parabLens2D) (s24cBaseObs Qv (sub24NarrowClosedShellUnion Qv)) ∧
        Disjoint (f '' parabLens2D) (cdx24BodyClearResidual S1) ∧
        (∀ p ∈ parabLens2D,
          dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f p)) <
            (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill
              (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))))) :
    Nonempty (S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B
      (sub24NarrowClosedShellUnion Qv)) := by
  have H : ∀ i : B.Idx, ∃ f : Euc 2 → M, ContinuousOn f parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f '' parabLens2D) (s24cStage1Obs Qv hLift S1 (sub24NarrowClosedShellUnion Qv)) ∧
      (∀ p ∈ parabLens2D,
        dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f p)) <
          (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := by
    intro i
    by_cases h : Disjoint (B.f_raw i '' parabLens2D) (cdx24BodyClearResidual S1)
    · have hBaseRaw : Disjoint (B.f_raw i '' parabLens2D)
          (s24cBaseObs Qv (sub24NarrowClosedShellUnion Qv)) :=
        (B.hf_raw_disj_bodyNeckSlab i).mono_right
          (s24cBaseObs_subset_bodyAndNeckSlab Qv hLift (sub24_narrowClosedShellUnion_sub_shell Qv))
      refine ⟨B.f_raw i, B.hf_raw_cont i, B.hf_raw_bdry i,
        (sub24_narrowShell_bodyClear_iff_residual Qv hLift S1 hKind hSplit hBaseRaw).2 h, ?_⟩
      intro p hp
      have hR := (extra05_r1SlabClearRadius η_fill).pos
        (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))
      exact (B.hf_raw_shell i p hp).trans (by linarith)
    · obtain ⟨f, hc, hb, hbase, hr, hs⟩ := hRepair i h
      exact ⟨f, hc, hb,
        (sub24_narrowShell_bodyClear_iff_residual Qv hLift S1 hKind hSplit hbase).2 hr, hs⟩
  choose f hc hb hd hs using H
  exact ⟨{ f_core := f, hf_cont := hc, hf_bdry := hb, hf_disj := hd, hf_shell := hs }⟩

end NarrowShellManifold

/-! ## Section 2: Direct Narrow-Shell Endpoint to `V0Sub2_4_ClosedLoc` & Frozen `hP1A_v3` -/

/-- Narrow-shell Step-C sufficient leaf under `V0Stage1ClearV3_ClosedLoc` (no `NormalFaceForce`,
no `Cdx24RestoreSeparatedCaps`, no `extra05_bodyAndNeckSlabObs` restriction!). -/
def Sub24NarrowShellStepC_ClosedLoc : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift),
      ∃ Z_sub24 : Set M,
        IsClosed Z_sub24 ∧
        (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_sub24) ∧
        (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_sub24) ∧
        ∀ {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
          (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4),
          (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
          ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
            (hClearV3 : V0Stage1ClearV3_ClosedLoc ε
              (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
                extra05E_crescentUnion Qv ∪ Z_sub24) S1),
            let F := extra05E_combinedCapFamily hε S1
              (fun x => ⟨(hClearV3.1.1.1 x).2.2.2.1, (hClearV3.1.1.1 x).2.2.2.2⟩)
            ∀ (pair : ∀ a b : F.Idx,
                SwarmV5.SwarmFilledPairing r (sub24_r1PreSlabQuarter η_fill) Qv.Q.bodyObstacle_v4
                  (F.cap a).disc.core (F.cap b).disc.core
                  {p : ClosedD2 × ClosedD2 |
                    (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                    (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
                  (fun p => manifoldTransverseSign4D P.orient
                    (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
              (Z_slab : Set M),
              IsClosed Z_slab →
              Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv) →
              (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
                  (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                  (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
                ∃ D' : C(ClosedD2, M),
                  (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) =
                    whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
                      p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
                      ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
                  Set.range D' ⊆ Z_slab ∧
                  HasControlDiameter r (sub24_r1SlabQuarter η_fill) (Set.range D')) →
              ∃ (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
                (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0),
                Nonempty (S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B
                  (sub24NarrowClosedShellUnion Qv))

theorem sub24_v3_closedLoc_of_narrowShellStepC
    (hStep : Sub24NarrowShellStepC_ClosedLoc) :
    V0Sub2_4_Round1CapSeparation_V3_ClosedLoc := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe
  obtain ⟨Z, hZcl, hZw, hZc, hBuild⟩ := hStep η_fill Qv hLift hFull oc probe
  refine ⟨Z, hZcl, hZw, hZc, ?_⟩
  intro ε hε hεA S1 hClearCL F pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨C0, B, ⟨SC⟩⟩ := hBuild hε hεA S1 hClearCL pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  have hCar_sub : oc.toF3S2.clean.carrierUnion ⊆
      oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv ∪ Z :=
    Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)
  exact sub24_exact_sep_of_narrowShell_stepC hFull
    (extra05E_stage1Clear_mono_Z hCar_sub hClearCL.1.1) hZsl_cl hZsl_disj B SC

theorem sub24_hP1A_v3_of_narrowShellStepC_and_sub25
    (hStep : Sub24NarrowShellStepC_ClosedLoc)
    (h25 : V0Sub2_5_Stage2GropeResolution_V3) :
    Poincare4DModern.Core.hP1A_v3 :=
  v0d_hP1A_v3_of_sub24ClosedLoc_sub25V3_extraFull
    (sub24_v3_closedLoc_of_narrowShellStepC hStep) h25

/-! ## Section 3: Exact Slot-1 Structural Audit Lemmas (`Cdx24_37` & `Cdx24_40`) -/

section Slot1StructuralAudits

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **`Cdx24_37` Set-Collapse Audit**: whenever `K_par ⊆ s24cParTorusShellUnion Qv` covers
`s24cParTorusShellUnion Qv` jointly with `s24cStage1Obs Qv hLift S1 ∅` (the exact output of
`cdx24_shell_covered_by_interior_and_trim`), the resulting Step-C obstacle is LITERALLY identical
to the full-shell Step-C obstacle `s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)`. -/
theorem sub24_cdx24_37_stage1Obs_eq_fullShell
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {K_par : Set M}
    (hKsub : K_par ⊆ s24cParTorusShellUnion Qv)
    (hCover : s24cParTorusShellUnion Qv ⊆ s24cStage1Obs Qv hLift S1 ∅ ∪ K_par) :
    s24cStage1Obs Qv hLift S1 K_par = s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) := by
  ext y
  constructor
  · rintro ((hBase | hT) | hLoc)
    · exact Or.inl (Or.inl (hBase.imp_right fun hp => hKsub hp))
    · exact Or.inl (Or.inr hT)
    · exact Or.inr hLoc
  · rintro ((hBase | hT) | hLoc)
    · rcases hBase with hBase0 | hShell
      · exact Or.inl (Or.inl (Or.inl hBase0))
      · rcases hCover hShell with ((hb0 | hT0) | hLoc0) | hK
        · exact Or.inl (Or.inl (hb0.imp_right False.elim))
        · exact Or.inl (Or.inr hT0)
        · exact Or.inr hLoc0
        · exact Or.inl (Or.inl (Or.inr hK))
    · exact Or.inl (Or.inr hT)
    · exact Or.inr hLoc

/-- **`Cdx24_40` Predeclared-Guard Obstruction**: for ANY closed Whitney-clear predeclared
`Z_extra` and ANY `K_par ⊆ Z_extra`, `Z_extra` has a uniform positive quarter-defect margin
`d l > 0` (`Cdx24_23`), so `Cdx24FullTorProtected S1 K_par` FAILS for any `S1` that leaves even
one permitted full-torus point in `{cdx24QuarterDefect < d l}` uncovered by `s24cStage1Obs S1 ∅`
(which occurs whenever `S1.ρ l` is small relative to `d l`). -/
theorem sub24_cdx24_40_predeclared_fullTorProtected_obstruction
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {Z_extra K_par : Set M}
    (hZ_cl : IsClosed Z_extra)
    (hZ_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra)
    (hK_sub : K_par ⊆ Z_extra) :
    ∃ d : Qv.Q.S.κ → ℝ, (∀ l, 0 < d l) ∧
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        (∃ (l : Qv.Q.S.κ) (sgn : Bool) (α ρ : ℝ)
          (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
          (z : Euc4),
          z ∈ swarmFullThickTorus4D ∧
          cdx24QuarterDefect (swarmParTorusMap sgn α ρ z) < d l ∧
          (SwarmV5.swarmLiftParTorus Qv hLift l sgn
            (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap z ∉
            s24cStage1Obs Qv hLift S1 ∅) →
        ¬ Cdx24FullTorProtected S1 K_par := by
  obtain ⟨d, hd, hm⟩ := cdx24_closed_whitney_clear_has_shell_margin Qv hLift hZ_cl hZ_whit
  refine ⟨d, hd, ?_⟩
  intro S1 ⟨l, sgn, α, ρ, hα0, hα, hρ0, hρ, z, hz, hlt, hNotObs⟩ hProt
  have hMem := hProt l sgn hα0 hα hρ0 hρ ⟨z, hz, rfl⟩
  rcases hMem with ((hBase | hT) | hLoc)
  · rcases hBase with hBase0 | hK
    · exact hNotObs (Or.inl (Or.inl (Or.inl hBase0)))
    · have hShell : swarmParTorusMap sgn α ρ z ∈ s24cModelParTorusShell :=
        s24c_parTorus_subset_modelParTorusShell sgn hα0 hα hρ0 hρ ⟨z, hz, rfl⟩
      rw [(SwarmV5.swarmLiftParTorus Qv hLift l sgn
        (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap_eq] at hK
      have hge := hm l _ hShell (hK_sub hK)
      linarith
  · exact hNotObs (Or.inl (Or.inr hT))
  · exact hNotObs (Or.inr hLoc)

set_option maxHeartbeats 1000000 in
/-- Every permitted full parallel torus contains points with arbitrarily small positive
`cdx24QuarterDefect` (confirming the `{0 < cdx24QuarterDefect < d l}` gap in
`sub24_cdx24_40_predeclared_fullTorProtected_obstruction` is always nonempty!). -/
theorem sub24_parTorus_has_arbitrarily_small_pos_quarterDefect
    (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    {d : ℝ} (hd : 0 < d) :
    ∃ z : Euc4, z ∈ swarmFullThickTorus4D ∧
      0 < cdx24QuarterDefect (swarmParTorusMap sgn α ρ z) ∧
      cdx24QuarterDefect (swarmParTorusMap sgn α ρ z) < d := by
  have hα16 := extra05_abs_le_16_of_le hα0 hα
  have hρ32 := extra05_rho_le_32_of_le hα hρ
  let z : ℝ → Euc4 := fun t => torusThickMap (rotAngle2D t torusBaseE0) torusBaseE0 0
  have hzfull (t : ℝ) : z t ∈ swarmFullThickTorus4D :=
    ⟨rotAngle2D t torusBaseE0, torusBaseE0, 0,
      by rw [norm_rotAngle2D, norm_torusBaseE0], norm_torusBaseE0, by simp, rfl⟩
  have hrot : Continuous (fun t : ℝ => rotAngle2D t torusBaseE0) := by
    simp only [rotAngle2D_torusBaseE0]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin
  have hzc : Continuous z := by
    have heq : z = fun t : ℝ => euc2ProdToEuc4 (rotAngle2D t torusBaseE0, torusBaseE0) := by
      funext t; simp [z, torusThickMap]
    rw [heq]
    exact euc2ProdToEuc4CLM.continuous.comp (hrot.prodMk continuous_const)
  let g : ℝ → ℝ := fun t => cdx24QuarterDefect (swarmParTorusMap sgn α ρ (z t))
  have hgc : Continuous g := by
    have hpar_c : ContinuousOn (swarmParTorusMap sgn α ρ) swarmFullThickTorus4D :=
      (contDiffOn_swarmParTorusMap sgn hα16 hρ0 hρ32).continuousOn.mono
        (fun _ ⟨θ, φ, v, hθ, hφ, hv, hEq⟩ => hEq ▸ torusThickMap_mem_swarmParTorusOpenDom hθ hφ hv)
    rw [← continuousOn_univ]
    exact cdx24QuarterDefect_continuous.continuousOn.comp
      (hpar_c.comp hzc.continuousOn fun t _ => hzfull t) (Set.mapsTo_univ _ _)
  have hg0 : g 0 = 0 := by
    have hz0 : z 0 = torusThickMap torusBaseE0 torusBaseE0 0 := by
      change torusThickMap (rotAngle2D 0 torusBaseE0) torusBaseE0 0 = _
      rw [rotAngle2D_zero]
    change cdx24QuarterDefect (swarmParTorusMap sgn α ρ (z 0)) = 0
    rw [hz0]
    apply cdx24QuarterDefect_eq_zero_of_mem
    exact (swarmParTorusMap_mem_whitneyQuarter_iff sgn hα16 hρ0 hρ32 norm_torusBaseE0 norm_torusBaseE0
      (show ‖(0 : Euc 2)‖ ≤ 1 by simp)).2 ⟨rfl, rfl⟩
  have hEv : ∀ᶠ t in 𝓝 (0 : ℝ), g t < d :=
    hgc.continuousAt.eventually (Iio_mem_nhds (hg0.symm ▸ hd))
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp hEv
  let t₀ : ℝ := min (δ / 2) (1 / 2)
  have ht0_pos : 0 < t₀ := lt_min (half_pos hδ0) (by norm_num)
  have ht0_lt_δ : dist t₀ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ0)
  have ht0_lt_1 : t₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨z t₀, hzfull t₀, ?_, hδ ht0_lt_δ⟩
  refine lt_of_le_of_ne (cdx24QuarterDefect_nonneg _) ?_
  intro heq
  have hQ := (cdx24QuarterDefect_eq_zero_iff _).mp heq.symm
  have hzt : z t₀ = torusThickMap (rotAngle2D t₀ torusBaseE0) torusBaseE0 0 := rfl
  rw [hzt] at hQ
  have hθ : ‖rotAngle2D t₀ torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hrot_eq := ((swarmParTorusMap_mem_whitneyQuarter_iff sgn hα16 hρ0 hρ32
    hθ norm_torusBaseE0 (show ‖(0 : Euc 2)‖ ≤ 1 by simp)).1 hQ).1
  rw [rotAngle2D_torusBaseE0] at hrot_eq
  have hc := congrArg (fun a : Euc 2 => a 1) hrot_eq
  simp [torusBaseE0] at hc
  exact (Real.sin_pos_of_pos_of_lt_pi ht0_pos (by linarith [ht0_lt_1, Real.two_le_pi])).ne' hc

end Slot1StructuralAudits

#print axioms isCompact_sub24ModelNarrowClosedShell
#print axioms sub24_narrowClosedShellUnion_isClosed
#print axioms sub24_fullTorProtected_narrowClosedShell
#print axioms sub24_narrowShell_bodyClear_iff_residual
#print axioms sub24_exact_sep_of_narrowShell_stepC
#print axioms sub24_stepC_narrowShell_of_residual_repair
#print axioms sub24_v3_closedLoc_of_narrowShellStepC
#print axioms sub24_hP1A_v3_of_narrowShellStepC_and_sub25
#print axioms sub24_cdx24_37_stage1Obs_eq_fullShell
#print axioms sub24_cdx24_40_predeclared_fullTorProtected_obstruction
#print axioms sub24_parTorus_has_arbitrarily_small_pos_quarterDefect

end Poincare4DModern.Core
