import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25Seal_01_ConcreteSub25Assembly4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25Seal_02A_NoParWitnessAndSeam4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_13_MovedCapProtection4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_15_ExactParRadialGuard4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_22_SelectedHandoffExactOutput4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_F3Sub3V3Close4D

/-!
# Frontier #3 `Sub2.5` Direct Seal — Module 02: Direct `hF3_sub2` & `hP1A_v3` Bridges from `NoPar` `Sub2.4` + Concrete `Sub2.5`
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25Seal_02_HF3Sub2NoParBridge4D`)

Provides clean, 10-line-ready direct bridges closing:
- literal untouched **`hF3_sub2 : V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`**
  (matching `Frontier_Swarm_V10.poincare_4d_topological_of_two_atomic_open_sublemmas_SwarmV10` verbatim!),
- literal untouched frozen **`Poincare4DModern.Core.hP1A_v3`** (completely bypassing
  `Cdx24Stage1ClosedLocForce` via unconditionally closed
  `V0_03D_02B.v0d_hP1A_v3_of_sub24ClosedLoc_sub25V3_extraFull`!),
- together with the `NoPar` witness seam & pure `K_par = ∅` handoff re-exported from
  `Sub25Seal_02A_NoParWitnessAndSeam4D`.

Exports:
1. **Guarded `NoPar` `Sub2.4` Upgrades (`Section 1`)**:
   - `Sub25SealSepGuardPred`, `Sub25SealNoParWithGuard`, `Sub25SealNoParMovedOffShell`,
     `Sub25SealNoParMovedOffCarrier` (`Cdx24_13`), `Sub25SealNoParMovedOffNarrowShell` (`Cdx24_15`),
   - `sub25Seal_sub24ClosedLoc_of_noParMovedOffShell`, `sub25Seal_sub24ClosedLoc_of_noParMovedOffCarrier`,
     `sub25Seal_sub24ClosedLoc_of_noParMovedOffNarrowShell`,
     `sub25Seal_sub24ClosedLoc_of_noPar_and_restore`, and `sub25Seal_sub24V3_of_closedLoc_and_force`.
2. **Direct Bridges to Literal Untouched `hF3_sub2` (`Section 2`)**:
   - **Unconditional-`Sub2.4(NoPar)` (`Cdx24_21` + `Cdx24_17`)**:
     `sub25Seal_hF3_sub2_of_normalFaces_restore_concreteSpec`,
     `sub25Seal_hF3_sub2_of_normalFaces_restore_s31cConcrete`,
     `sub25Seal_hF3_sub2_of_normalFaces_restore_outCorAnnulus` (**ZERO `h24NoPar` hypothesis!**),
   - **Parametric & Guarded**: `sub25Seal_hF3_sub2_of_sub24V3_concreteSpec`,
     `sub25Seal_hF3_sub2_of_sub24V3_s31cConcreteShell`,
     `sub25Seal_hF3_sub2_of_noPar_and_concreteSpec`,
     `sub25Seal_hF3_sub2_of_parTorStepExact_and_s31cConcrete`,
     `sub25Seal_hF3_sub2_of_noParMovedOffShell_concreteSpec`,
     `sub25Seal_hF3_sub2_of_noParMovedOffCarrier_concreteSpec`,
     `sub25Seal_hF3_sub2_of_noParMovedOffNarrowShell_concreteSpec`.
3. **Direct Bridges to Untouched Frozen `Poincare4DModern.Core.hP1A_v3` — Zero `ClosedLocForce` (`Section 3`)**:
   - **Unconditional-`Sub2.4(NoPar)` (`Cdx24_21` + `Cdx24_22` — ZERO `h24NoPar` AND ZERO `NormalFaceForce`/`ClosedLocForce`!)**:
     `sub25Seal_hP1A_v3_of_restore_concreteSpec`, `sub25Seal_hP1A_v3_of_restore_s31cConcreteShell`,
     `sub25Seal_hP1A_v3_of_restore_outCorAnnulus`, `sub25Seal_hP1A_v3_of_restore_s31cV2Annulus`,
   - **Parametric & Guarded**: `sub25Seal_hP1A_v3_of_noPar_restore_concreteSpec`,
     `sub25Seal_hP1A_v3_of_noParMovedOffShell_concreteSpec`,
     `sub25Seal_hP1A_v3_of_noParMovedOffCarrier_concreteSpec`,
     `sub25Seal_hP1A_v3_of_noParMovedOffNarrowShell_concreteSpec`,
     `sub25Seal_hP1A_v3_of_parTorStepExact_restore_s31cConcrete`,
     `sub25Seal_hP1A_v3_of_hF3_sub2_exactMatch`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Guarded `NoPar` `Sub2.4` Upgrades (`Cdx24_13` Moved-Cap Protection) -/

section GuardedNoParSub24

/-- A pointwise side condition on a `NoPar` separated-cap family `sep` (such as moved-cap
clearance off `s24cParTorusShellUnion Qv` or off original body/puncture carriers). -/
abbrev Sub25SealSepGuardPred : Type 1 :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
    Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift outCaps S1 → Prop

/-- Parametric guarded `NoPar` `Sub2.4` leaf returning `sep : Extra05Round1SeparatedCapsV2_NoPar`
certified by `Guard ... sep`. -/
def Sub25SealNoParWithGuard (Guard : Sub25SealSepGuardPred) : Prop :=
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
              ∃ sep : Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift outCaps S1,
                Guard η_fill Qv hLift outCaps S1 sep

/-- Localized `NoPar` `Sub2.4` leaf certifying that only moved `M_B1` core points avoid
`s24cParTorusShellUnion Qv` (feeding `Cdx24_13.cdx24_restore_sep_of_moved_MB_off_shell`). -/
abbrev Sub25SealNoParMovedOffShell : Prop :=
  Sub25SealNoParWithGuard fun _ _ _ _ _ _ _ _ _ _ Qv _ outCaps _ sep =>
    ∀ k (u : ClosedD2),
      (sep.M_B1 k).disc.core u = (outCaps.toF3S2.clean.capB k).disc.core u ∨
      (sep.M_B1 k).disc.core u ∉ s24cParTorusShellUnion Qv

/-- Alternative localized `NoPar` `Sub2.4` leaf certifying that only moved `M_B1` core points avoid
original body/puncture carriers (feeding `Cdx24_13.cdx24_restore_sep_of_moved_MB_off_carrier`). -/
abbrev Sub25SealNoParMovedOffCarrier : Prop :=
  Sub25SealNoParWithGuard fun _ _ _ _ _ _ _ _ _ _ Qv _ outCaps _ sep =>
    ∀ k (u : ClosedD2),
      (sep.M_B1 k).disc.core u = (outCaps.toF3S2.clean.capB k).disc.core u ∨
      ∀ l, (sep.M_B1 k).disc.core u ∉
        (Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing

/-- Weakest localized `NoPar` `Sub2.4` leaf certifying that only moved `M_B1` core points avoid the
thin positive-radial-imbalance strip `cdx24NarrowParShell` (`0 < ‖fst‖ - ‖snd‖ ≤ 1/5120`, feeding
`Cdx24_15.cdx24_restore_sep_of_moved_MB_off_narrowShell`). -/
abbrev Sub25SealNoParMovedOffNarrowShell : Prop :=
  Sub25SealNoParWithGuard fun _ _ _ _ _ _ _ _ _ _ Qv _ outCaps _ sep =>
    ∀ k (u : ClosedD2),
      (sep.M_B1 k).disc.core u = (outCaps.toF3S2.clean.capB k).disc.core u ∨
      ∀ l, (sep.M_B1 k).disc.core u ∉
        (Qv.Q.cornerChart l).chart.scaledEmbed '' cdx24NarrowParShell

/-- Upgrade `Sub25SealNoParMovedOffShell` directly to `V0Sub2_4_Round1CapSeparation_V3_ClosedLoc`
via `Cdx24_13.cdx24_restore_sep_of_moved_MB_off_shell` (zero `Cdx24Stage1ClosedLocForce`!). -/
theorem sub25Seal_sub24ClosedLoc_of_noParMovedOffShell
    (h24 : Sub25SealNoParMovedOffShell) :
    V0Sub2_4_Round1CapSeparation_V3_ClosedLoc := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe
  obtain ⟨Z_sub24, hZ_cl, hZ_w, hZ_c, hBuild⟩ := h24 η_fill Qv hLift hFull oc probe
  refine ⟨Z_sub24, hZ_cl, hZ_w, hZ_c, ?_⟩
  intro ε hε hεA S1 hClearCL F pair Z_slab hZs_cl hZs_disj hZs_disc
  obtain ⟨sep, hMoved⟩ := hBuild hε hεA S1 hClearCL pair Z_slab hZs_cl hZs_disj hZs_disc
  exact cdx24_restore_sep_of_moved_MB_off_shell sep hMoved

/-- Upgrade `Sub25SealNoParMovedOffCarrier` directly to `V0Sub2_4_Round1CapSeparation_V3_ClosedLoc`
via `Cdx24_13.cdx24_restore_sep_of_moved_MB_off_carrier` (zero `Cdx24Stage1ClosedLocForce`!). -/
theorem sub25Seal_sub24ClosedLoc_of_noParMovedOffCarrier
    (h24 : Sub25SealNoParMovedOffCarrier) :
    V0Sub2_4_Round1CapSeparation_V3_ClosedLoc := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe
  obtain ⟨Z_sub24, hZ_cl, hZ_w, hZ_c, hBuild⟩ := h24 η_fill Qv hLift hFull oc probe
  refine ⟨Z_sub24, hZ_cl, hZ_w, hZ_c, ?_⟩
  intro ε hε hεA S1 hClearCL F pair Z_slab hZs_cl hZs_disj hZs_disc
  obtain ⟨sep, hMoved⟩ := hBuild hε hεA S1 hClearCL pair Z_slab hZs_cl hZs_disj hZs_disc
  exact cdx24_restore_sep_of_moved_MB_off_carrier sep hMoved

/-- Upgrade `Sub25SealNoParMovedOffNarrowShell` directly to `V0Sub2_4_Round1CapSeparation_V3_ClosedLoc`
via `Cdx24_15.cdx24_restore_sep_of_moved_MB_off_narrowShell` (zero `Cdx24Stage1ClosedLocForce`!). -/
theorem sub25Seal_sub24ClosedLoc_of_noParMovedOffNarrowShell
    (h24 : Sub25SealNoParMovedOffNarrowShell) :
    V0Sub2_4_Round1CapSeparation_V3_ClosedLoc := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe
  obtain ⟨Z_sub24, hZ_cl, hZ_w, hZ_c, hBuild⟩ := h24 η_fill Qv hLift hFull oc probe
  refine ⟨Z_sub24, hZ_cl, hZ_w, hZ_c, ?_⟩
  intro ε hε hεA S1 hClearCL F pair Z_slab hZs_cl hZs_disj hZs_disc
  obtain ⟨sep, hMoved⟩ := hBuild hε hεA S1 hClearCL pair Z_slab hZs_cl hZs_disj hZs_disc
  exact cdx24_restore_sep_of_moved_MB_off_narrowShell sep hMoved

/-- Upgrade `V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar` + `Cdx24RestoreSeparatedCaps` directly
to `V0Sub2_4_Round1CapSeparation_V3_ClosedLoc` (**zero `Cdx24Stage1ClosedLocForce` needed!**). -/
theorem sub25Seal_sub24ClosedLoc_of_noPar_and_restore
    (h24NoPar : V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar)
    (hRestore : Cdx24RestoreSeparatedCaps) :
    V0Sub2_4_Round1CapSeparation_V3_ClosedLoc := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe
  obtain ⟨Z_sub24, hZ_cl, hZ_w, hZ_c, hBuild⟩ := h24NoPar η_fill Qv hLift hFull oc probe
  refine ⟨Z_sub24, hZ_cl, hZ_w, hZ_c, ?_⟩
  intro ε hε hεA S1 hClearCL F pair Z_slab hZs_cl hZs_disj hZs_disc
  obtain ⟨sep⟩ := hBuild hε hεA S1 hClearCL pair Z_slab hZs_cl hZs_disj hZs_disc
  exact hRestore η_fill Qv hLift hFull oc S1 sep

/-- Upgrade `V0Sub2_4_Round1CapSeparation_V3_ClosedLoc` + `Cdx24Stage1ClosedLocForce` to literal
`V0Sub2_4_Round1CapSeparation_V3`. -/
theorem sub25Seal_sub24V3_of_closedLoc_and_force
    (h24 : V0Sub2_4_Round1CapSeparation_V3_ClosedLoc)
    (hClosedLoc : Cdx24Stage1ClosedLocForce) :
    V0Sub2_4_Round1CapSeparation_V3 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe
  obtain ⟨Z₀, hZ₀_cl, hZ₀_w, hZ₀_c, hBuild⟩ := h24 η_fill Qv hLift hFull oc probe
  obtain ⟨Z₁, hZ₁_cl, hZ₁_w, hZ₁_c, hForce⟩ := hClosedLoc η_fill Qv hLift hFull
  refine ⟨Z₀ ∪ Z₁, hZ₀_cl.union hZ₁_cl, fun k => (hZ₀_w k).union_right (hZ₁_w k),
    fun k => (hZ₀_c k).union_right (hZ₁_c k), ?_⟩
  intro ε hε hεA S1 hClear F pair Z_slab hZs_cl hZs_disj hZs_disc
  have hClear₀ : V0Stage1ClearV3 ε
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv ∪ Z₀) S1 :=
    v0Stage1ClearV3_mono_Z (Set.union_subset_union_right _ Set.subset_union_left) hClear
  have hClear₁ : V0Stage1ClearV3 ε Z₁ S1 :=
    v0Stage1ClearV3_mono_Z (Set.subset_union_right.trans Set.subset_union_right) hClear
  exact hBuild hε hεA S1 ⟨hClear₀, hForce ε S1 hClear₁⟩ pair Z_slab hZs_cl hZs_disj hZs_disc

end GuardedNoParSub24

/-! ## Section 2: Direct Bridges to Literal Untouched `hF3_sub2` -/

section DirectHF3Sub2Bridges

/-- **Direct Bridge to Literal Untouched `hF3_sub2` (Universal Concrete `Spec`)**:
Closes `V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3` (matching
`Frontier_Swarm_V10.poincare_4d_topological_of_two_atomic_open_sublemmas_SwarmV10` verbatim!)
from `V0Sub2_4_Round1CapSeparation_V3` + concrete-body `Sub2.5`. -/
theorem sub25Seal_hF3_sub2_of_sub24V3_concreteSpec
    {Spec : Sub25SealBodySpecFamily}
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hBody : Sub25SealConcreteBodyFactory Spec)
    (hChildA : Sub25SealConcreteChildAFactory Spec)
    (hChildB : Sub25SealConcreteChildBFactory Spec) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  v0_sub2V3_extraFull_of_sub24V3_sub25V3 h24
    (sub25Seal_v3_of_concreteSpec hBody hChildA hChildB)

/-- **Direct Bridge to Literal Untouched `hF3_sub2` (`S31C` Concrete Shell)**:
Closes literal `hF3_sub2` directly from `V0Sub2_4_Round1CapSeparation_V3` + concrete `S31C` body
+ concrete `ChildA` on THAT body + `S31CSub25DualSpherePiece` + `S31CSub25MeridianTubePiece`. -/
theorem sub25Seal_hF3_sub2_of_sub24V3_s31cConcreteShell
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hBody : Sub25SealConcreteBodyFactory sub25SealS31CSpec)
    (hChildA : Sub25SealConcreteChildAFactory sub25SealS31CSpec)
    (hDual : S31CSub25DualSpherePiece)
    (hTube : S31CSub25MeridianTubePiece) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  v0_sub2V3_extraFull_of_sub24V3_sub25V3 h24
    (sub25Seal_v3_of_s31cConcreteShell hBody hChildA hDual hTube)

/-- **Direct Bridge to Literal Untouched `hF3_sub2` (`NoPar` `Sub2.4` + Frozen-Seam Repairs + Concrete `Sub2.5`)**:
Exposes the exact two frozen-seam bridges (`Cdx24Stage1ClosedLocForce` and `Cdx24RestoreSeparatedCaps`)
needed to land `NoPar` `Sub2.4` + concrete `Sub2.5` onto literal untouched `hF3_sub2`. -/
theorem sub25Seal_hF3_sub2_of_noPar_and_concreteSpec
    {Spec : Sub25SealBodySpecFamily}
    (h24NoPar : V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar)
    (hClosedLoc : Cdx24Stage1ClosedLocForce)
    (hRestore : Cdx24RestoreSeparatedCaps)
    (hBody : Sub25SealConcreteBodyFactory Spec)
    (hChildA : Sub25SealConcreteChildAFactory Spec)
    (hChildB : Sub25SealConcreteChildBFactory Spec) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  sub25Seal_hF3_sub2_of_sub24V3_concreteSpec
    (cdx24_sub24_v3_of_noPar_and_repairs h24NoPar hClosedLoc hRestore)
    hBody hChildA hChildB

/-- **Direct Bridge to Literal Untouched `hF3_sub2` (`Sub24ParTorStepEmptyExact` + `S31C` Concrete Shell)**:
Wires `Sub24_05D3.sub24_v3_closedLoc_noPar_of_parTorStepEmptyExact` + frozen-seam repairs +
`Sub25Seal_01.sub25Seal_v3_of_s31cConcreteShell` directly into literal untouched `hF3_sub2`. -/
theorem sub25Seal_hF3_sub2_of_parTorStepExact_and_s31cConcrete
    (hParTor : Sub25SealParTorStepExactHyp)
    (hClosedLoc : Cdx24Stage1ClosedLocForce)
    (hRestore : Cdx24RestoreSeparatedCaps)
    (hBody : Sub25SealConcreteBodyFactory sub25SealS31CSpec)
    (hChildA : Sub25SealConcreteChildAFactory sub25SealS31CSpec)
    (hDual : S31CSub25DualSpherePiece)
    (hTube : S31CSub25MeridianTubePiece) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  sub25Seal_hF3_sub2_of_sub24V3_s31cConcreteShell
    (cdx24_sub24_v3_of_noPar_and_repairs
      (sub24_v3_closedLoc_noPar_of_parTorStepEmptyExact hParTor) hClosedLoc hRestore)
    hBody hChildA hDual hTube

/-- **Direct Bridge to Literal Untouched `hF3_sub2` via Moved-Cap Shell Protection (`Cdx24_13`)**. -/
theorem sub25Seal_hF3_sub2_of_noParMovedOffShell_concreteSpec
    {Spec : Sub25SealBodySpecFamily}
    (h24 : Sub25SealNoParMovedOffShell)
    (hClosedLoc : Cdx24Stage1ClosedLocForce)
    (hBody : Sub25SealConcreteBodyFactory Spec)
    (hChildA : Sub25SealConcreteChildAFactory Spec)
    (hChildB : Sub25SealConcreteChildBFactory Spec) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  sub25Seal_hF3_sub2_of_sub24V3_concreteSpec
    (sub25Seal_sub24V3_of_closedLoc_and_force
      (sub25Seal_sub24ClosedLoc_of_noParMovedOffShell h24) hClosedLoc)
    hBody hChildA hChildB

/-- **Direct Bridge to Literal Untouched `hF3_sub2` via Moved-Cap Carrier Protection (`Cdx24_13`)**. -/
theorem sub25Seal_hF3_sub2_of_noParMovedOffCarrier_concreteSpec
    {Spec : Sub25SealBodySpecFamily}
    (h24 : Sub25SealNoParMovedOffCarrier)
    (hClosedLoc : Cdx24Stage1ClosedLocForce)
    (hBody : Sub25SealConcreteBodyFactory Spec)
    (hChildA : Sub25SealConcreteChildAFactory Spec)
    (hChildB : Sub25SealConcreteChildBFactory Spec) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  sub25Seal_hF3_sub2_of_sub24V3_concreteSpec
    (sub25Seal_sub24V3_of_closedLoc_and_force
      (sub25Seal_sub24ClosedLoc_of_noParMovedOffCarrier h24) hClosedLoc)
    hBody hChildA hChildB

/-- **Direct Bridge to Literal Untouched `hF3_sub2` via Narrow-Shell Moved-Cap Protection (`Cdx24_15`)**. -/
theorem sub25Seal_hF3_sub2_of_noParMovedOffNarrowShell_concreteSpec
    {Spec : Sub25SealBodySpecFamily}
    (h24 : Sub25SealNoParMovedOffNarrowShell)
    (hFace : Cdx24Stage1NormalFaceForce)
    (hBody : Sub25SealConcreteBodyFactory Spec)
    (hChildA : Sub25SealConcreteChildAFactory Spec)
    (hChildB : Sub25SealConcreteChildBFactory Spec) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  sub25Seal_hF3_sub2_of_sub24V3_concreteSpec
    (sub25Seal_sub24V3_of_closedLoc_and_force
      (sub25Seal_sub24ClosedLoc_of_noParMovedOffNarrowShell h24)
      (cdx24_closedLocForce_iff_normalFaceForce.mpr hFace))
    hBody hChildA hChildB

/-- **Unconditional-`Sub2.4 (NoPar)` Direct Bridge to Literal Untouched `hF3_sub2` (`Cdx24_21` + `Cdx24_17`)**:
Plugs unconditionally closed `cdx24_sub24_v3_closedLoc_noPar_uncond` (ZERO `h24NoPar` hypothesis!) +
`Cdx24Stage1NormalFaceForce` + `Cdx24RestoreSeparatedCaps` + concrete-body `Sub2.5` directly into
literal untouched `hF3_sub2` (matching `Frontier_Swarm_V10` verbatim)! -/
theorem sub25Seal_hF3_sub2_of_normalFaces_restore_concreteSpec
    {Spec : Sub25SealBodySpecFamily}
    (hFace : Cdx24Stage1NormalFaceForce)
    (hRestore : Cdx24RestoreSeparatedCaps)
    (hBody : Sub25SealConcreteBodyFactory Spec)
    (hChildA : Sub25SealConcreteChildAFactory Spec)
    (hChildB : Sub25SealConcreteChildBFactory Spec) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  sub25Seal_hF3_sub2_of_sub24V3_concreteSpec
    (cdx24_sub24_v3_of_normalFaces_and_restore hFace hRestore)
    hBody hChildA hChildB

/-- **Unconditional-`Sub2.4 (NoPar)` Direct Bridge to Literal `hF3_sub2` (`S31C` Concrete Shell)**. -/
theorem sub25Seal_hF3_sub2_of_normalFaces_restore_s31cConcrete
    (hFace : Cdx24Stage1NormalFaceForce)
    (hRestore : Cdx24RestoreSeparatedCaps)
    (hBody : Sub25SealConcreteBodyFactory sub25SealS31CSpec)
    (hChildA : Sub25SealConcreteChildAFactory sub25SealS31CSpec)
    (hDual : S31CSub25DualSpherePiece)
    (hTube : S31CSub25MeridianTubePiece) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  sub25Seal_hF3_sub2_of_sub24V3_s31cConcreteShell
    (cdx24_sub24_v3_of_normalFaces_and_restore hFace hRestore)
    hBody hChildA hDual hTube

/-- **Unconditional-`Sub2.4 (NoPar)` Direct Bridge to Literal `hF3_sub2` (`OutCor` Concrete Body + Exterior Annulus)**. -/
theorem sub25Seal_hF3_sub2_of_normalFaces_restore_outCorAnnulus
    (hFace : Cdx24Stage1NormalFaceForce)
    (hRestore : Cdx24RestoreSeparatedCaps)
    (hBody : Sub25SealConcreteBodyFactory sub25SealOutCorSpec)
    (hChildA : Sub25SealConcreteChildAFactory sub25SealOutCorSpec)
    (hDualV2 : S31CSub25DualSpherePieceV2)
    (hAnn : Sub25SealConcreteExteriorAnnulusPiece sub25SealOutCorSpec) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  v0_sub2V3_extraFull_of_sub24V3_sub25V3
    (cdx24_sub24_v3_of_normalFaces_and_restore hFace hRestore)
    (sub25Seal_v3_of_outCorConcreteBody_annulus hBody hChildA hDualV2 hAnn)

end DirectHF3Sub2Bridges

/-! ## Section 3: Direct Bridges to Untouched Frozen `Poincare4DModern.Core.hP1A_v3` (Zero `ClosedLocForce`!) -/

section DirectHP1ABridges

/-- **Direct Bridge to Untouched Frozen `Poincare4DModern.Core.hP1A_v3` (Zero `Cdx24Stage1ClosedLocForce`!)**:
Plugs unconditionally closed `V0_03D_02B.v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond` and
`V0_03D.v0_f3_sub3_v3_uncond` so `Cdx24Stage1ClosedLocForce` is completely eliminated! -/
theorem sub25Seal_hP1A_v3_of_noPar_restore_concreteSpec
    {Spec : Sub25SealBodySpecFamily}
    (h24NoPar : V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar)
    (hRestore : Cdx24RestoreSeparatedCaps)
    (hBody : Sub25SealConcreteBodyFactory Spec)
    (hChildA : Sub25SealConcreteChildAFactory Spec)
    (hChildB : Sub25SealConcreteChildBFactory Spec) :
    Poincare4DModern.Core.hP1A_v3 :=
  v0d_hP1A_v3_of_sub24ClosedLoc_sub25V3_extraFull
    (sub25Seal_sub24ClosedLoc_of_noPar_and_restore h24NoPar hRestore)
    (sub25Seal_v3_of_concreteSpec hBody hChildA hChildB)

/-- **Direct Bridge to Untouched Frozen `Poincare4DModern.Core.hP1A_v3` via Moved-Cap Shell Protection**:
Eliminates BOTH `Cdx24Stage1ClosedLocForce` AND global `Cdx24RestoreSeparatedCaps`! -/
theorem sub25Seal_hP1A_v3_of_noParMovedOffShell_concreteSpec
    {Spec : Sub25SealBodySpecFamily}
    (h24 : Sub25SealNoParMovedOffShell)
    (hBody : Sub25SealConcreteBodyFactory Spec)
    (hChildA : Sub25SealConcreteChildAFactory Spec)
    (hChildB : Sub25SealConcreteChildBFactory Spec) :
    Poincare4DModern.Core.hP1A_v3 :=
  v0d_hP1A_v3_of_sub24ClosedLoc_sub25V3_extraFull
    (sub25Seal_sub24ClosedLoc_of_noParMovedOffShell h24)
    (sub25Seal_v3_of_concreteSpec hBody hChildA hChildB)

/-- **Direct Bridge to Untouched Frozen `Poincare4DModern.Core.hP1A_v3` via Moved-Cap Carrier Protection**:
Eliminates BOTH `Cdx24Stage1ClosedLocForce` AND global `Cdx24RestoreSeparatedCaps`! -/
theorem sub25Seal_hP1A_v3_of_noParMovedOffCarrier_concreteSpec
    {Spec : Sub25SealBodySpecFamily}
    (h24 : Sub25SealNoParMovedOffCarrier)
    (hBody : Sub25SealConcreteBodyFactory Spec)
    (hChildA : Sub25SealConcreteChildAFactory Spec)
    (hChildB : Sub25SealConcreteChildBFactory Spec) :
    Poincare4DModern.Core.hP1A_v3 :=
  v0d_hP1A_v3_of_sub24ClosedLoc_sub25V3_extraFull
    (sub25Seal_sub24ClosedLoc_of_noParMovedOffCarrier h24)
    (sub25Seal_v3_of_concreteSpec hBody hChildA hChildB)

/-- **Direct Bridge to Untouched Frozen `Poincare4DModern.Core.hP1A_v3` (`Sub24ParTorStepEmptyExact` +
`S31C` Concrete Shell, Zero `Cdx24Stage1ClosedLocForce`!)**. -/
theorem sub25Seal_hP1A_v3_of_parTorStepExact_restore_s31cConcrete
    (hParTor : Sub25SealParTorStepExactHyp)
    (hRestore : Cdx24RestoreSeparatedCaps)
    (hBody : Sub25SealConcreteBodyFactory sub25SealS31CSpec)
    (hChildA : Sub25SealConcreteChildAFactory sub25SealS31CSpec)
    (hDual : S31CSub25DualSpherePiece)
    (hTube : S31CSub25MeridianTubePiece) :
    Poincare4DModern.Core.hP1A_v3 :=
  v0d_hP1A_v3_of_sub24ClosedLoc_sub25V3_extraFull
    (sub25Seal_sub24ClosedLoc_of_noPar_and_restore
      (sub24_v3_closedLoc_noPar_of_parTorStepEmptyExact hParTor) hRestore)
    (sub25Seal_v3_of_s31cConcreteShell hBody hChildA hDual hTube)

/-- **Direct Bridge to Untouched Frozen `Poincare4DModern.Core.hP1A_v3` via Narrow-Shell Moved-Cap Protection**:
Eliminates BOTH `Cdx24Stage1ClosedLocForce` AND global `Cdx24RestoreSeparatedCaps`! -/
theorem sub25Seal_hP1A_v3_of_noParMovedOffNarrowShell_concreteSpec
    {Spec : Sub25SealBodySpecFamily}
    (h24 : Sub25SealNoParMovedOffNarrowShell)
    (hBody : Sub25SealConcreteBodyFactory Spec)
    (hChildA : Sub25SealConcreteChildAFactory Spec)
    (hChildB : Sub25SealConcreteChildBFactory Spec) :
    Poincare4DModern.Core.hP1A_v3 :=
  v0d_hP1A_v3_of_sub24ClosedLoc_sub25V3_extraFull
    (sub25Seal_sub24ClosedLoc_of_noParMovedOffNarrowShell h24)
    (sub25Seal_v3_of_concreteSpec hBody hChildA hChildB)

/-- **Unconditional-`Sub2.4 (NoPar)` Direct Bridge to Untouched Frozen `Poincare4DModern.Core.hP1A_v3`**:
Plugs unconditionally closed `cdx24_sub24_v3_closedLoc_noPar_uncond` (`Cdx24_21` + `Cdx24_22`),
`v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond`, and `v0_f3_sub3_v3_uncond`: eliminates BOTH
`Sub2.4 (NoPar)` AND `Cdx24Stage1ClosedLocForce` / `Cdx24Stage1NormalFaceForce`! -/
theorem sub25Seal_hP1A_v3_of_restore_concreteSpec
    {Spec : Sub25SealBodySpecFamily}
    (hRestore : Cdx24RestoreSeparatedCaps)
    (hBody : Sub25SealConcreteBodyFactory Spec)
    (hChildA : Sub25SealConcreteChildAFactory Spec)
    (hChildB : Sub25SealConcreteChildBFactory Spec) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdx24_hP1A_v3_of_restore_and_sub25 hRestore
    (sub25Seal_v3_of_concreteSpec hBody hChildA hChildB)

/-- **Unconditional-`Sub2.4 (NoPar)` Direct Bridge to Untouched Frozen `hP1A_v3` (`S31C` Concrete Shell)**. -/
theorem sub25Seal_hP1A_v3_of_restore_s31cConcreteShell
    (hRestore : Cdx24RestoreSeparatedCaps)
    (hBody : Sub25SealConcreteBodyFactory sub25SealS31CSpec)
    (hChildA : Sub25SealConcreteChildAFactory sub25SealS31CSpec)
    (hDual : S31CSub25DualSpherePiece)
    (hTube : S31CSub25MeridianTubePiece) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdx24_hP1A_v3_of_restore_and_sub25 hRestore
    (sub25Seal_v3_of_s31cConcreteShell hBody hChildA hDual hTube)

/-- **Unconditional-`Sub2.4 (NoPar)` Direct Bridge to Untouched Frozen `hP1A_v3` (`OutCor` + Exterior Annulus)**. -/
theorem sub25Seal_hP1A_v3_of_restore_outCorAnnulus
    (hRestore : Cdx24RestoreSeparatedCaps)
    (hBody : Sub25SealConcreteBodyFactory sub25SealOutCorSpec)
    (hChildA : Sub25SealConcreteChildAFactory sub25SealOutCorSpec)
    (hDualV2 : S31CSub25DualSpherePieceV2)
    (hAnn : Sub25SealConcreteExteriorAnnulusPiece sub25SealOutCorSpec) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdx24_hP1A_v3_of_restore_and_sub25 hRestore
    (sub25Seal_v3_of_outCorConcreteBody_annulus hBody hChildA hDualV2 hAnn)

/-- **Unconditional-`Sub2.4 (NoPar)` Direct Bridge to Untouched Frozen `hP1A_v3` (`S31C-V2` + Exterior Annulus)**. -/
theorem sub25Seal_hP1A_v3_of_restore_s31cV2Annulus
    (hRestore : Cdx24RestoreSeparatedCaps)
    (hBody : Sub25SealConcreteBodyFactory sub25SealS31CV2Spec)
    (hChildA : Sub25SealConcreteChildAFactory sub25SealS31CV2Spec)
    (hDualV2 : S31CSub25DualSpherePieceV2)
    (hAnnV2 : Cdx25BMeridianAnnulusPieceV2) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdx24_hP1A_v3_of_restore_and_sub25 hRestore
    (sub25Seal_v3_of_s31cV2ConcreteShell_annulus hBody hChildA hDualV2 hAnnV2)

/-- Compile-time exact-type verification that our literal `hF3_sub2` output plugs straight into
`V0_03D.v0_hP1A_v3_of_sub2V3_extraFull` (and verbatim into
`Frontier_Swarm_V10.poincare_4d_topological_of_two_atomic_open_sublemmas_SwarmV10`). -/
theorem sub25Seal_hP1A_v3_of_hF3_sub2_exactMatch
    (hF3_sub2 : V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3) :
    Poincare4DModern.Core.hP1A_v3 :=
  v0_hP1A_v3_of_sub2V3_extraFull hF3_sub2

end DirectHP1ABridges

#print axioms sub25Seal_sub24ClosedLoc_of_noParMovedOffShell
#print axioms sub25Seal_sub24ClosedLoc_of_noParMovedOffCarrier
#print axioms sub25Seal_sub24ClosedLoc_of_noParMovedOffNarrowShell
#print axioms sub25Seal_sub24ClosedLoc_of_noPar_and_restore
#print axioms sub25Seal_sub24V3_of_closedLoc_and_force
#print axioms sub25Seal_hF3_sub2_of_sub24V3_concreteSpec
#print axioms sub25Seal_hF3_sub2_of_sub24V3_s31cConcreteShell
#print axioms sub25Seal_hF3_sub2_of_noPar_and_concreteSpec
#print axioms sub25Seal_hF3_sub2_of_parTorStepExact_and_s31cConcrete
#print axioms sub25Seal_hF3_sub2_of_noParMovedOffShell_concreteSpec
#print axioms sub25Seal_hF3_sub2_of_noParMovedOffCarrier_concreteSpec
#print axioms sub25Seal_hF3_sub2_of_noParMovedOffNarrowShell_concreteSpec
#print axioms sub25Seal_hF3_sub2_of_normalFaces_restore_concreteSpec
#print axioms sub25Seal_hF3_sub2_of_normalFaces_restore_s31cConcrete
#print axioms sub25Seal_hF3_sub2_of_normalFaces_restore_outCorAnnulus
#print axioms sub25Seal_hP1A_v3_of_noPar_restore_concreteSpec
#print axioms sub25Seal_hP1A_v3_of_noParMovedOffShell_concreteSpec
#print axioms sub25Seal_hP1A_v3_of_noParMovedOffCarrier_concreteSpec
#print axioms sub25Seal_hP1A_v3_of_noParMovedOffNarrowShell_concreteSpec
#print axioms sub25Seal_hP1A_v3_of_parTorStepExact_restore_s31cConcrete
#print axioms sub25Seal_hP1A_v3_of_restore_concreteSpec
#print axioms sub25Seal_hP1A_v3_of_restore_s31cConcreteShell
#print axioms sub25Seal_hP1A_v3_of_restore_outCorAnnulus
#print axioms sub25Seal_hP1A_v3_of_restore_s31cV2Annulus
#print axioms sub25Seal_hP1A_v3_of_hF3_sub2_exactMatch

end Poincare4DModern.Core
