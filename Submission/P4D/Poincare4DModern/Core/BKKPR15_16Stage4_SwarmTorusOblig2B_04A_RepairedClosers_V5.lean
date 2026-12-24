-- AUTO-GENERATED W4 V5 PORT from `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_04A_RepairedClosers.lean`
-- by AGY #60 (`../tmp/port_torus_v5.py`). Targets `P1AStage4TorusAttachments_v5_canon`.

import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusOblig2B_03B_RepairedAssembler_V5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Obligation 2B — Module 04A: Unconditional Stage-1 Wired Repaired Closers
(`BKKPR15_16Stage4_SwarmTorusOblig2B_04A_RepairedClosers`)

Wires AGY #13 v2's settled unconditional exact-dual-clear Stage-1 handoff
(`exists_swarmTorusStage1NeckHandoff_exactDual_clear`) + `swarm_twoRound_combined_filled_and_fresh_tori`
+ Modules `02`/`03A`/`03B`'s repaired non-vacuous pushed-down tubing engine + AGY #46's exact-slab
Round-2 contraction closer (`swarm_round2Prod_replaceTopCaps_and_exactContraction`) into
`P1AStage4TorusAttachments_v5_canon`:

1. **`swarm_oblig2B_stage1_exactClear_within_eps`**:
   Unconditionally produces `S1 : SwarmTorusStage1NeckHandoff Qv hLift` within `ε` satisfying exact
   contraction-neck, outer-slab, and original-cap clearances (`SwarmOblig2BStage1KindClear S1`).
2. **`swarm_oblig2B_torus_v4_canon_of_repaired_oblig2B`**:
   - **ZERO `hStage1` hypothesis** (Obligation 1 completely discharged!).
   - **Eliminates Obstructions 2, 3, and 4**: hands exact-dual-clear `S1` + `(F, pair, Z_fill, hFill, hFresh)`
     directly to the repaired, provably non-vacuous `SwarmOblig2BBranchResolution` +
     `SwarmRound2ExactCoreUpdateData`.
3. **`swarm_oblig2B_torus_v4_canon_of_repaired_routed_oblig2B`**:
   - **ZERO `hStage1` hypothesis** and **eliminates ALL FOUR Obstructions 1, 2, 3, and 4** simultaneously
     using the hollow-shell `SwarmOblig2BPushedRoutedSpec` + `SwarmRound2ExactCoreUpdateData`,
     including the `.localFill` branch envelope bounds on `¬ S1.isParTorus`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section RepairedClosers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Per-puncture exact-neck, outer-slab, and original-cap clearance predicate for Stage-1
handoff `S1` (eliminating Obstruction 4 cleanly without match-auxiliary duplication). -/
def SwarmOblig2BStage1KindClear
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift) : Prop :=
  let Z_exact : Set M := ⋃ m : Qv.Q.S.κ, swarmRound2ModelExactNeckAndSlab Qv m
  let Z_caps : Set M := ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
    Set.range (Qv.capSmooth m c).disc.framing
  ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), match S1.kind k j with
    | .localFill .. =>
        Disjoint
          ((S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (S1.C k).u j‖ ≤ (S1.δ k).1 j}))
          (Z_exact ∪ Z_caps) ∧
        Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (Z_exact ∪ Z_caps)
    | .parallelTorus l sgn α ρ_par hα hρ0 hρ _ _ =>
        0 < α ∧ α ≤ 1 / 200 ∧ ρ_par ≤ α / 8 ∧
        (∃ K_n : Set M, IsCompact K_n ∧
          (S1.t k).torusMap j '' modelPuncturedTorus4D ⊆
            K_n ∪ (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D ∧
          Disjoint K_n (Z_exact ∪ Z_caps)) ∧
        (∀ m (c : PreparedCapIndex (Qv.Q.transverseSurface m)), m ≠ l →
          Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D)
            (Set.range (Qv.capSmooth m c).disc.framing))

/-- Helper: unpacks `exists_swarmTorusStage1NeckHandoff_exactDual_clear` within `ε` to supply
Stage-1 `S1` satisfying BOTH the `ε`-offset bounds for `swarm_twoRound_combined_filled_and_fresh_tori`
AND global exact-neck / outer-slab / original-cap clearance (fixing Obstruction 4!). -/
theorem swarm_oblig2B_stage1_exactClear_within_eps
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (ε : SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ S1 : SwarmTorusStage1NeckHandoff Qv hLift,
      (∀ x : SwarmStage1ParPunctureIdx S1,
        let l := S1.parTorusLabel x.1 x.2.1 x.2.2
        let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
        let ρ := S1.parTorusRho x.1 x.2.1 x.2.2
        0 < α ∧ α ≤ 1 / 200 ∧ ρ ≤ α / 8 ∧
        |8 * α| < ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩ ∧
        |-(8 * α)| < ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) ∧
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (swarmRound2ModelExactNeckAndSlab Qv k)) ∧
      SwarmOblig2BStage1KindClear S1 ∧
      (∀ k m c, Disjoint (S1.B.swarmRetainedBase S1.ρ k)
        (Set.range (Qv.capSmooth m c).disc.framing)) := by
  let Z_exact : Set M := ⋃ m : Qv.Q.S.κ, swarmRound2ModelExactNeckAndSlab Qv m
  let Z_caps : Set M := ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
    Set.range (Qv.capSmooth m c).disc.framing
  let α_cap (l : Qv.Q.S.κ) : ℝ :=
    min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
        (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) / 16
  have hα_pos : ∀ l, 0 < α_cap l := fun l => div_pos (lt_min (hε _) (hε _)) (by norm_num)
  obtain ⟨S1, _, _, hkind, hBase⟩ := exists_swarmTorusStage1NeckHandoff_exactDual_clear Qv hLift
    α_cap (fun _ => 1 / 32) hα_pos (fun _ => by norm_num)
    (fun _ => 0) (fun _ => by norm_num) (fun _ => 1) (fun _ => zero_lt_one)
    isClosed_empty (fun _ _ _ _ h => h)
  have hEmptyU : ∅ ∪ Z_exact ∪ Z_caps = Z_exact ∪ Z_caps := by rw [empty_union]
  refine ⟨S1, ?_, ?_, ?_, hBase⟩
  · intro x
    have hk := hkind x.1 x.2.1
    cases h : S1.kind x.1 x.2.1 with
    | localFill =>
      have hx := x.2.2
      simp [SwarmTorusStage1NeckHandoff.isParTorus, h] at hx
    | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
      rw [h] at hk
      obtain ⟨hα0, hαle, hα200, _, hρ8, _, _, _⟩ := hk
      obtain ⟨hl, _, hαe, hρe⟩ := S1.parTorus_eq_of_kind x.1 x.2.1 h x.2.2
      dsimp only
      rw [hl, hαe, hρe]
      have hmin : 0 < min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
          (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) := lt_min (hε _) (hε _)
      have h8 : 8 * α < min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
          (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) := by
        dsimp only [α_cap] at hαle; linarith
      refine ⟨hα0, hα200, hρ8, ?_, ?_⟩
      · rw [abs_of_pos (by linarith)]; exact h8.trans_le (min_le_left _ _)
      · rw [abs_neg, abs_of_pos (by linarith)]; exact h8.trans_le (min_le_right _ _)
  · intro k l j
    have hk := hkind l j
    cases h : S1.kind l j with
    | localFill =>
      rw [h, hEmptyU] at hk
      exact hk.2.mono_right ((subset_iUnion (fun m => swarmRound2ModelExactNeckAndSlab Qv m) k).trans subset_union_left)
    | parallelTorus =>
      rw [h] at hk
      exact hk.2.2.2.2.2.2.1.mono_right (subset_iUnion (fun m => swarmRound2ModelExactNeckAndSlab Qv m) k)
  · intro k j
    have hk := hkind k j
    cases h : S1.kind k j with
    | localFill => rw [h, hEmptyU] at hk; exact hk
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [h, hEmptyU] at hk
      obtain ⟨hα0, _, hα200, _, hρ8, hKn, _, hFor⟩ := hk
      exact ⟨hα0, hα200, hρ8, hKn, hFor⟩

/-- **Flagship Repaired Obligation-2B Closer (`swarm_oblig2B_torus_v4_canon_of_repaired_oblig2B`)**:
Completely discharges `hStage1` (via exact-dual-clear `swarm_oblig2B_stage1_exactClear_within_eps`),
repairs **Obstructions 2, 3, and 4**, and closes `P1AStage4TorusAttachments_v5_canon` strictly from
a single repaired, provably non-vacuous Obligation-2B producer (`SwarmOblig2BBranchResolution` +
`SwarmRound2ExactCoreUpdateData`)! -/
theorem swarm_oblig2B_torus_v4_canon_of_repaired_oblig2B
    (hOblig2B_repaired : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv)
      (ε : SwarmV4CapLabel Qv → ℝ) (S1 : SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (swarmRound2ModelExactNeckAndSlab Qv k)) →
      SwarmOblig2BStage1KindClear S1 →
      (∀ k m c, Disjoint (S1.B.swarmRetainedBase S1.ρ k)
        (Set.range (Qv.capSmooth m c).disc.framing)) →
      ∀ (F : SwarmSelectedParSubcapFamily Qv ε)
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
        ∃ R : SwarmOblig2BBranchResolution S1 (swarmGuidePieceRadius η_fill),
          ∀ (S2_r1 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill)),
            (∀ k j, (S2_r1.GA k j).bodyCarrier ⊆ R.totalBodyEnv k (.inl j)) →
            (∀ k j, (S2_r1.GB k j).bodyCarrier ⊆ R.totalBodyEnv k (.inr j)) →
            (∀ k j, (S2_r1.GA k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inl j)) →
            (∀ k j, (S2_r1.GB k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inr j)) →
            Nonempty (SwarmRound2ExactCoreUpdateData
              (η_branch := swarmGuidePieceRadius η_fill)
              (η_capB := chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega))
              S2_r1)) :
    P1AStage4TorusAttachments_v5_canon := by
  refine swarm_twoRound_torus_v4_canon_of_disjoint_spheres fun η_fill M _ _ _ _ r K ι P Qv hLift => ?_
  obtain ⟨ε, hε, hCtx⟩ := swarm_twoRound_combined_filled_and_fresh_tori Qv
  obtain ⟨S1, hOff, hExactClear, hKindClear, hRetClear⟩ :=
    swarm_oblig2B_stage1_exactClear_within_eps Qv hLift ε (fun i => (hε i).1)
  obtain ⟨F, pair, Z_fill, hIdx, hZ_cl, hZ_disj, hFill, hFresh⟩ := hCtx S1 hOff
  obtain ⟨R, hRound2⟩ := hOblig2B_repaired η_fill Qv hLift ε S1
    hExactClear hKindClear hRetClear F hIdx pair Z_fill hZ_cl hZ_disj hFill hFresh
  obtain ⟨S2_r1, hBA, hBB, hOA, hOB⟩ :=
    swarm_oblig2B_stage2_of_pushedDown_branches S1 (swarmGuide_twoRound_loopFill_le_pieceRadius η_fill) R
  obtain ⟨U⟩ := hRound2 S2_r1 hBA hBB hOA hOB
  obtain ⟨S2', -, D_round2, -, -, -, -, -, hTor, hS2c⟩ :=
    swarm_round2Prod_replaceTopCaps_and_exactContraction S2_r1 U
  exact ⟨S1, S2', D_round2, hTor, hS2c⟩

/-- **Flagship Repaired Hollow-Shell Routed Closer (`swarm_oblig2B_torus_v4_canon_of_repaired_routed_oblig2B`)**:
Completely discharges `hStage1` AND eliminates ALL FOUR Obstructions 1, 2, 3, and 4 simultaneously
(plus supplies `.localFill` branch envelope bounds on `¬ S1.isParTorus`), closing
`P1AStage4TorusAttachments_v5_canon` from our repaired hollow-shell
`SwarmOblig2BPushedRoutedSpec` + `SwarmRound2ExactCoreUpdateData`! -/
theorem swarm_oblig2B_torus_v4_canon_of_repaired_routed_oblig2B
    (hOblig2B_routed : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv)
      (ε : SwarmV4CapLabel Qv → ℝ) (S1 : SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (swarmRound2ModelExactNeckAndSlab Qv k)) →
      SwarmOblig2BStage1KindClear S1 →
      (∀ k m c, Disjoint (S1.B.swarmRetainedBase S1.ρ k)
        (Set.range (Qv.capSmooth m c).disc.framing)) →
      ∀ (F : SwarmSelectedParSubcapFamily Qv ε)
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
        ∃ sp : SwarmOblig2BPushedRoutedSpec S1 (swarmGuidePieceRadius η_fill),
          ∀ (S2_r1 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill)),
            (∀ k j (h : S1.isParTorus k (j.cast (sp.hG_eq k))),
              (S2_r1.GA k j).bodyCarrier ⊆ (sp.choiceA k j h).bodyEnv ∧
              (S2_r1.GA k j).openCapsCarrier ⊆ (sp.choiceA k j h).openCapsEnv ∧
              (S2_r1.GB k j).bodyCarrier ⊆ (sp.choiceB k j h).bodyEnv ∧
              (S2_r1.GB k j).openCapsCarrier ⊆ (sp.choiceB k j h).openCapsEnv) →
            (∀ k j, ¬ S1.isParTorus k (j.cast (sp.hG_eq k)) →
              (S2_r1.GA k j).bodyCarrier ⊆ S1.branchEnvA k (j.cast (sp.hG_eq k)) ∧
              (S2_r1.GA k j).openCapsCarrier ⊆ S1.branchEnvA k (j.cast (sp.hG_eq k)) ∧
              (S2_r1.GB k j).bodyCarrier ⊆ S1.branchEnvB k (j.cast (sp.hG_eq k)) ∧
              (S2_r1.GB k j).openCapsCarrier ⊆ S1.branchEnvB k (j.cast (sp.hG_eq k))) →
            Nonempty (SwarmRound2ExactCoreUpdateData
              (η_branch := swarmGuidePieceRadius η_fill)
              (η_capB := chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega))
              S2_r1)) :
    P1AStage4TorusAttachments_v5_canon := by
  refine swarm_oblig2B_torus_v4_canon_of_repaired_oblig2B
    fun η_fill M _ _ _ _ r K ι P Qv hLift ε S1 hEx hKi hRe F hIdx pair Z_fill hZ_cl hZ_disj hFill hFresh => ?_
  obtain ⟨sp, hRound2⟩ :=
    hOblig2B_routed η_fill Qv hLift ε S1 hEx hKi hRe F hIdx pair Z_fill hZ_cl hZ_disj hFill hFresh
  obtain ⟨R, hG_eq, hEnvA, hEnvB⟩ := swarm_oblig2B_branchResolution_of_pushedRoutes sp
  refine ⟨R, fun S2_r1 hBA hBB hOA hOB => hRound2 S2_r1 ?_ ?_⟩
  · intro k j h
    have hBA' := hBA k j; have hOA' := hOA k j; have hBB' := hBB k j; have hOB' := hOB k j
    unfold SwarmOblig2BBranchResolution.totalBodyEnv at hBA' hBB'
    unfold SwarmOblig2BBranchResolution.totalOpenCapsEnv at hOA' hOB'
    dsimp only at hBA' hOA' hBB' hOB'
    have hR : S1.isParTorus k (j.cast (R.hG_eq k)) := by rw [hG_eq]; exact h
    simp only [hR, ↓reduceDIte] at hBA' hOA' hBB' hOB'
    exact ⟨hBA'.trans (hEnvA k j h).1, hOA'.trans (hEnvA k j h).2,
           hBB'.trans (hEnvB k j h).1, hOB'.trans (hEnvB k j h).2⟩
  · intro k j hnp
    have hBA' := hBA k j; have hOA' := hOA k j; have hBB' := hBB k j; have hOB' := hOB k j
    unfold SwarmOblig2BBranchResolution.totalBodyEnv at hBA' hBB'
    unfold SwarmOblig2BBranchResolution.totalOpenCapsEnv at hOA' hOB'
    dsimp only at hBA' hOA' hBB' hOB'
    have hR : ¬ S1.isParTorus k (j.cast (R.hG_eq k)) := by rw [hG_eq]; exact hnp
    simp only [hR, ↓reduceDIte] at hBA' hOA' hBB' hOB'
    cases hk : S1.kind k (j.cast (sp.hG_eq k)) with
    | parallelTorus => exact False.elim (hnp (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk]))
    | localFill =>
      unfold SwarmTorusStage1NeckHandoff.branchEnvA SwarmTorusStage1NeckHandoff.branchEnvB
      simp only [hk]
      have hcast : j.cast (R.hG_eq k) = j.cast (sp.hG_eq k) := Fin.ext rfl
      rw [hcast] at hBA' hOA' hBB' hOB'
      exact ⟨hBA', hOA', hBB', hOB'⟩

end RepairedClosers



/-- W4 canonical `v5` export of `swarm_oblig2B_torus_v4_canon_of_repaired_routed_oblig2B` directly in `Poincare4DModern.Core`. -/
theorem _root_.Poincare4DModern.Core.swarmV5_oblig2B_torus_v5_canon_of_repaired_routed_oblig2B
    (hOblig2B_routed : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv)
      (ε : SwarmV4CapLabel Qv → ℝ) (S1 : SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (swarmRound2ModelExactNeckAndSlab Qv k)) →
      SwarmOblig2BStage1KindClear S1 →
      (∀ k m c, Disjoint (S1.B.swarmRetainedBase S1.ρ k)
        (Set.range (Qv.capSmooth m c).disc.framing)) →
      ∀ (F : SwarmSelectedParSubcapFamily Qv ε)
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
        ∃ sp : SwarmOblig2BPushedRoutedSpec S1 (swarmGuidePieceRadius η_fill),
          ∀ (S2_r1 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill)),
            (∀ k j (h : S1.isParTorus k (j.cast (sp.hG_eq k))),
              (S2_r1.GA k j).bodyCarrier ⊆ (sp.choiceA k j h).bodyEnv ∧
              (S2_r1.GA k j).openCapsCarrier ⊆ (sp.choiceA k j h).openCapsEnv ∧
              (S2_r1.GB k j).bodyCarrier ⊆ (sp.choiceB k j h).bodyEnv ∧
              (S2_r1.GB k j).openCapsCarrier ⊆ (sp.choiceB k j h).openCapsEnv) →
            (∀ k j, ¬ S1.isParTorus k (j.cast (sp.hG_eq k)) →
              (S2_r1.GA k j).bodyCarrier ⊆ S1.branchEnvA k (j.cast (sp.hG_eq k)) ∧
              (S2_r1.GA k j).openCapsCarrier ⊆ S1.branchEnvA k (j.cast (sp.hG_eq k)) ∧
              (S2_r1.GB k j).bodyCarrier ⊆ S1.branchEnvB k (j.cast (sp.hG_eq k)) ∧
              (S2_r1.GB k j).openCapsCarrier ⊆ S1.branchEnvB k (j.cast (sp.hG_eq k))) →
            Nonempty (SwarmRound2ExactCoreUpdateData
              (η_branch := swarmGuidePieceRadius η_fill)
              (η_capB := chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega))
              S2_r1)) :
    P1AStage4TorusAttachments_v5_canon :=
  swarm_oblig2B_torus_v4_canon_of_repaired_routed_oblig2B hOblig2B_routed

end SwarmV5

end Poincare4DModern.Core
