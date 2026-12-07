import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2_03_PuncturedBodyDualClear4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_02_WideShellGuideAndSlabClear4D

/-!
# AGY_F3_R2 — Frontier #3 Stage-4 Sub3: Round-2 Exact Core Update Existence & Slab Avoidance
Module 04: Unconditional Continuous 5-Face `Slab(k)` Retraction & `SwarmFilledPairing` Upgrade
(`BKKPR15_16Stage4_SwarmP1AF3_R2_04_SlabRetraction4D`)

**UNCONDITIONALLY DISCHARGES** 2nd-level Sublemma **R2.1** (`SwarmP1AF3R2Sub1_SlabRetraction`),
strictly obeying every requirement of Claude Msg 09 §2.3:
1. **Zero smooth/Lipschitz regularity assumption**: operates on raw continuous filling discs
   `D : C(ClosedD2, M)` via the 5-face model cup retraction in `SwarmP1AV6Attack_02`.
2. **Explicit `HasControlDiameter` budget**: moves points ONLY inside pairwise-disjoint locally
   finite `(Qv.Q.cornerChart k).chart.imgBall`s (diameter `≤ stage4PieceRadius_A3 η`), losing at
   most one `chainControlRadius _ 3` step — completely absorbed by native `stage4TwoRoundEta_v4`
   via `v6attack_scale_twoRoundEta_le_chain3_chain3_topCap`.
3. **Full obstacle preservation**: preserves `BoundaryS1` verbatim and keeps `Set.range D'`
   disjoint from `Z_obs` (`Qv.Q.bodyObstacle_v4`, `v6attack_stdStage3Obstacle Qv`, all Whitney cores,
   all full outer collars, and every lifted parallel Clifford torus `swarmLiftParTorus`).

## Main Theorems (All Unconditional, Standard Axioms Only)
1. **`swarmP1AF3R2_sub1_slabRetraction_uncond`**:
   Unconditional proof of `SwarmP1AF3R2Sub1_SlabRetraction` (2nd-level Sublemma **R2.1**).
2. **`swarmP1AF3R2_disc_clear_all_exactNeckAndSlab_std`**:
   Clears any raw continuous disc `D : C(ClosedD2, M)` off ALL `swarmRound2ModelExactNeckAndSlab Qv k`
   while preserving `v6attack_stdStage3Obstacle Qv` (bodies, punctures, Whitney cores, outer collars,
   and all lifted parallel Clifford tori).
3. **`swarmP1AF3R2_disc_clear_all_exactNeckAndSlab_topCapScale`**:
   Native Stage-4 scale specialization at `stage4TwoRoundEta_v4 η_fill` upgrading a disc of diameter
   `chainControlRadius topCap 3` to an exact-neck-and-slab-free disc of diameter
   `SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill)`.
4. **`swarmP1AF3R2_filledPairing_upgrade_exactNeckAndSlab`**:
   Upgrades an ENTIRE `SwarmV5.SwarmFilledPairing` of continuous Whitney filling discs into a
   `SwarmV5.SwarmFilledPairing` avoiding `Z_obs ∪ ⋃ k, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k`.
5. **`swarmP1AF3R2_capCore_filledPairing_upgrade_topCapScale`**:
   Automatic Whitney-loop boundary slab-clearance + full `SwarmFilledPairing` upgrade at native
   Stage-4 top-cap scale for any pair of cap cores `(f, g)` avoiding `v6attack_capBOuterSlab Qv k`
   (e.g., all parallel A/B subcaps under `V6AttackFrontier2Extra`).
6. **`swarmP1AF3R2_innerCore_filledPairing_upgrade_topCapScale`**:
   Automatic convex inner-half (`{‖u‖ < 1/2}`) Whitney-loop slab-clearance + full
   `SwarmFilledPairing` upgrade at native Stage-4 top-cap scale — works even for offset-`0`
   canonical `capB`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section SlabRetractionAndFilledPairingUpgrade

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **UNCONDITIONAL DISCHARGE OF 2ND-LEVEL SUBLEMMA R2.1 (`swarmP1AF3R2_sub1_slabRetraction_uncond`)**:
Proves `SwarmP1AF3R2Sub1_SlabRetraction` unconditionally via the continuous 5-face cup retraction
`v6attack_disc_clear_all_neckAndSlabs` (zero smooth/Lipschitz assumption on `D : C(ClosedD2, M)`). -/
theorem swarmP1AF3R2_sub1_slabRetraction_uncond :
    SwarmP1AF3R2Sub1_SlabRetraction := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx Z_obs hZ_cl hBody_sub hSlab_obs
    η_in η_out hη_in hη_ball D hD_obs hD_bdry hD_small
  exact v6attack_disc_clear_all_neckAndSlabs Qv hLift hEx hZ_cl hBody_sub hSlab_obs
    hη_in hη_ball D hD_obs hD_bdry hD_small

/-- **Standard-Obstacle Exact Neck-and-Slab Retraction (`swarmP1AF3R2_disc_clear_all_exactNeckAndSlab_std`)**:
Retracts any raw continuous disc `D : C(ClosedD2, M)` rel `BoundaryS1` off EVERY
`SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k` while preserving `v6attack_stdStage3Obstacle Qv`
(`bodyObstacle_v4`, all Whitney cores, all outer collars, and every `swarmLiftParTorus`). -/
theorem swarmP1AF3R2_disc_clear_all_exactNeckAndSlab_std
    {η η_in η_out : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : V6AttackFrontier2Extra Qv)
    (hη_in : ∀ t, η_in t ≤ chainControlRadius η_out 3 (by omega) t)
    (hη_ball : ∀ t, stage4PieceRadius_A3 η t ≤ chainControlRadius η_out 3 (by omega) t)
    (D : C(ClosedD2, M))
    (hD_obs : Disjoint (Set.range D) (v6attack_stdStage3Obstacle Qv))
    (hD_small : HasControlDiameter r η_in (Set.range D))
    (hD_bdry : ∀ k : Qv.Q.S.κ,
      Disjoint (Set.range (D ∘ boundaryS1ToD2)) (v6attack_capBOuterSlab Qv k)) :
    ∃ D' : C(ClosedD2, M),
      (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) = D (boundaryS1ToD2 z)) ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range D') (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) ∧
      Disjoint (Set.range D') (v6attack_stdStage3Obstacle Qv) ∧
      (∀ (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
        Disjoint ((SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D)
          (Set.range D')) ∧
      HasControlDiameter r η_out (Set.range D') := by
  obtain ⟨D', hbd, hclr_slab, hobs, hsm⟩ :=
    v6attack_disc_clear_all_slabs_std (hLift := hLift) hEx hη_in hη_ball D hD_obs hD_small hD_bdry
  have hBP_sub (k : Qv.Q.S.κ) :
      (Qv.Q.transverseSurface k).body.thickening ∪ Set.range (Qv.Q.torusPuncture k).framing ⊆
        v6attack_stdStage3Obstacle Qv :=
    (((Set.subset_iUnion
      (fun m => (Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing) k).trans
      subset_union_right).trans subset_union_left).trans subset_union_left
  refine ⟨D', hbd, fun k => ?_, hobs, fun l sgn α ρ hα hρ0 hρ => ?_, hsm⟩
  · rw [swarmP1AF3R2_modelExactNeckAndSlab_eq_union_v6Slab]
    exact Disjoint.union_right
      (hobs.mono_right ((swarmP1AF3R2_exactContractionNeck_subset_body_union_punc Qv hLift k (1 / 16)).trans (hBP_sub k)))
      (hclr_slab k)
  · exact hobs.symm.mono_left
      ((SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).subset_body_union_puncture.trans (hBP_sub l))

/-- **Native Stage-4 Top-Cap-Scale Neck-and-Slab Retraction (`swarmP1AF3R2_disc_clear_all_exactNeckAndSlab_topCapScale`)**:
Uses `v6attack_scale_twoRoundEta_le_chain3_chain3_topCap` at native `stage4TwoRoundEta_v4 η_fill`
to retract any raw continuous disc `D` with `HasControlDiameter r (chain3 topCap)` (or smaller,
such as `stage4TwoRoundEta_v4`) off ALL `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k` directly
into `HasControlDiameter r (SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill))`! -/
theorem swarmP1AF3R2_disc_clear_all_exactNeckAndSlab_topCapScale
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : V6AttackFrontier2Extra Qv)
    (D : C(ClosedD2, M))
    (hD_obs : Disjoint (Set.range D) Qv.Q.bodyObstacle_v4)
    (hD_small : HasControlDiameter r
      (chainControlRadius
        (SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill)) 3 (by omega))
      (Set.range D))
    (hD_bdry : ∀ k : Qv.Q.S.κ,
      Disjoint (Set.range (D ∘ boundaryS1ToD2)) (v6attack_capBOuterSlab Qv k)) :
    ∃ D' : C(ClosedD2, M),
      (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) = D (boundaryS1ToD2 z)) ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range D') (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) ∧
      Disjoint (Set.range D') Qv.Q.bodyObstacle_v4 ∧
      (∀ (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
        Disjoint ((SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D)
          (Set.range D')) ∧
      HasControlDiameter r
        (SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill))
        (Set.range D') := by
  have hBall (t : HalfLine) := (v6attack_scale_twoRoundEta_le_chain3_chain3_topCap η_fill t).2
  obtain ⟨D', hbd, hclr_slab, hobs, hPar, hsm⟩ :=
    v6attack_disc_clear_all_slabs_bodyObs (hLift := hLift) hEx (fun _ => le_rfl) hBall
      D hD_obs hD_small hD_bdry
  have hBP_sub (k : Qv.Q.S.κ) :
      (Qv.Q.transverseSurface k).body.thickening ∪ Set.range (Qv.Q.torusPuncture k).framing ⊆
        Qv.Q.bodyObstacle_v4 :=
    (Set.subset_iUnion
      (fun m => (Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing) k).trans
      subset_union_right
  refine ⟨D', hbd, fun k => ?_, hobs, hPar, hsm⟩
  rw [swarmP1AF3R2_modelExactNeckAndSlab_eq_union_v6Slab]
  exact Disjoint.union_right
    (hobs.mono_right ((swarmP1AF3R2_exactContractionNeck_subset_body_union_punc Qv hLift k (1 / 16)).trans (hBP_sub k)))
    (hclr_slab k)

/-- **Full `SwarmFilledPairing` Upgrade Off All Exact Necks and Slabs (`swarmP1AF3R2_filledPairing_upgrade_exactNeckAndSlab`)**:
Upgrades an ENTIRE `SwarmV5.SwarmFilledPairing r η_in Z_obs f g S sgn` of raw continuous Whitney
filling discs (zero smoothness assumption!) into a `SwarmV5.SwarmFilledPairing` avoiding
`Z_obs ∪ ⋃ k, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k` at `η_out`! -/
theorem swarmP1AF3R2_filledPairing_upgrade_exactNeckAndSlab
    {η η_in η_out : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : V6AttackFrontier2Extra Qv)
    {Z_obs : Set M} (hZ_cl : IsClosed Z_obs)
    (hBody_sub : Qv.Q.bodyObstacle_v4 ⊆ Z_obs)
    (hSlab_obs : ∀ k : Qv.Q.S.κ,
      Disjoint (v6attack_capBOuterSlab Qv k \ (Qv.Q.transverseSurface k).body.thickening) Z_obs)
    (hη_in : ∀ t, η_in t ≤ chainControlRadius η_out 3 (by omega) t)
    (hη_ball : ∀ t, stage4PieceRadius_A3 η t ≤ chainControlRadius η_out 3 (by omega) t)
    {f g : C(ClosedD2, M)} {S : Set (ClosedD2 × ClosedD2)} {sgn : ClosedD2 × ClosedD2 → ℤ}
    (A : SwarmV5.SwarmFilledPairing r η_in Z_obs f g S sgn)
    (hLoops_slab : ∀ (p : S) (k : Qv.Q.S.κ),
      Disjoint (Set.range (whitneySegLoop f g p.1.1 (A.inv p).1.1 p.1.2 (A.inv p).1.2
        (A.hit p) (A.hit (A.inv p)))) (v6attack_capBOuterSlab Qv k)) :
    Nonempty (SwarmV5.SwarmFilledPairing r η_out
      (Z_obs ∪ ⋃ k : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) f g S sgn) := by
  refine ⟨{ toSwarmFiniteOppositePairing := A.toSwarmFiniteOppositePairing, hit := A.hit, fill := fun p => ?_ }⟩
  obtain ⟨D, hD_bdry, hD_obs, hD_small⟩ := A.fill p
  have hBdry_slab : ∀ k : Qv.Q.S.κ,
      Disjoint (Set.range (D ∘ boundaryS1ToD2)) (v6attack_capBOuterSlab Qv k) := by
    intro k
    have hEq : (D ∘ boundaryS1ToD2) =
        whitneySegLoop f g p.1.1 (A.inv p).1.1 p.1.2 (A.inv p).1.2 (A.hit p) (A.hit (A.inv p)) :=
      funext hD_bdry
    rw [hEq]
    exact hLoops_slab p k
  obtain ⟨D', hD'_bdry, hD'_neckSlab, hD'_obs, hD'_small⟩ :=
    v6attack_disc_clear_all_neckAndSlabs Qv hLift hEx hZ_cl hBody_sub hSlab_obs
      hη_in hη_ball D hD_obs hBdry_slab hD_small
  exact ⟨D', fun z => (hD'_bdry z).trans (hD_bdry z),
    Disjoint.union_right hD'_obs (disjoint_iUnion_right.mpr hD'_neckSlab), hD'_small⟩

/-- **Automatic Cap-Core `SwarmFilledPairing` Upgrade at Native Top-Cap Scale**:
For ANY two cap cores `f, g : C(ClosedD2, M)` avoiding `v6attack_capBOuterSlab Qv k` (automatic
for all A-caps and all nonzero-offset parallel B-subcaps under `V6AttackFrontier2Extra`!), upgrades
ANY `SwarmV5.SwarmFilledPairing r (chain3 topCap) Qv.Q.bodyObstacle_v4 f g S sgn` directly to
`SwarmV5.SwarmFilledPairing r topCap (Qv.Q.bodyObstacle_v4 ∪ ⋃ k, exactNeckAndSlab k) f g S sgn`! -/
theorem swarmP1AF3R2_capCore_filledPairing_upgrade_topCapScale
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : V6AttackFrontier2Extra Qv)
    {f g : C(ClosedD2, M)} {S : Set (ClosedD2 × ClosedD2)} {sgn : ClosedD2 × ClosedD2 → ℤ}
    (hf_slab : ∀ k : Qv.Q.S.κ, Disjoint (Set.range f) (v6attack_capBOuterSlab Qv k))
    (hg_slab : ∀ k : Qv.Q.S.κ, Disjoint (Set.range g) (v6attack_capBOuterSlab Qv k))
    (A : SwarmV5.SwarmFilledPairing r
      (chainControlRadius
        (SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill)) 3 (by omega))
      Qv.Q.bodyObstacle_v4 f g S sgn) :
    Nonempty (SwarmV5.SwarmFilledPairing r
      (SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill))
      (Qv.Q.bodyObstacle_v4 ∪ ⋃ k : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)
      f g S sgn) := by
  refine ⟨{ toSwarmFiniteOppositePairing := A.toSwarmFiniteOppositePairing, hit := A.hit, fill := fun p => ?_ }⟩
  obtain ⟨D, hD_bdry, hD_obs, hD_small⟩ := A.fill p
  have hBdry_slab : ∀ k : Qv.Q.S.κ,
      Disjoint (Set.range (D ∘ boundaryS1ToD2)) (v6attack_capBOuterSlab Qv k) := by
    intro k
    have hEq : (D ∘ boundaryS1ToD2) =
        whitneySegLoop f g p.1.1 (A.inv p).1.1 p.1.2 (A.inv p).1.2 (A.hit p) (A.hit (A.inv p)) :=
      funext hD_bdry
    rw [hEq]
    exact swarmP1AF3R2_whitneySegLoop_disj_capBOuterSlab Qv k (A.hit p) (A.hit (A.inv p))
      (hf_slab k) (hg_slab k)
  obtain ⟨D', hD'_bdry, hD'_neckSlab, hD'_obs, -, hD'_small⟩ :=
    swarmP1AF3R2_disc_clear_all_exactNeckAndSlab_topCapScale Qv hLift hEx D hD_obs hD_small hBdry_slab
  exact ⟨D', fun z => (hD'_bdry z).trans (hD_bdry z),
    Disjoint.union_right hD'_obs (disjoint_iUnion_right.mpr hD'_neckSlab), hD'_small⟩

/-- **Automatic Convex Inner-Core `SwarmFilledPairing` Upgrade at Native Top-Cap Scale**:
Even when `f` or `g` is an offset-`0` canonical B-cap `Qv.capSmooth m B`, as long as all paired
coincidences `p ∈ S` lie in `{‖u‖ < 1/2} × {‖v‖ < 1/2}` (automatic under `V6AttackFrontier2Extra`!),
convexity keeps every `whitneySegLoop` off `v6attack_capBOuterSlab Qv k` via
`swarmP1AF3R2_whitneySegLoop_inner_disj_capBOuterSlab`, upgrading the ENTIRE `SwarmFilledPairing`
off ALL `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k` at native Stage-4 top-cap scale! -/
theorem swarmP1AF3R2_innerCore_filledPairing_upgrade_topCapScale
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : V6AttackFrontier2Extra Qv)
    {f g : C(ClosedD2, M)} {S : Set (ClosedD2 × ClosedD2)} {sgn : ClosedD2 × ClosedD2 → ℤ}
    (hS_inner : ∀ p : S, ‖(p.1.1 : Euc 2)‖ < 1 / 2 ∧ ‖(p.1.2 : Euc 2)‖ < 1 / 2)
    (hf_inner : ∀ k : Qv.Q.S.κ,
      Disjoint (f '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2}) (v6attack_capBOuterSlab Qv k))
    (hg_inner : ∀ k : Qv.Q.S.κ,
      Disjoint (g '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2}) (v6attack_capBOuterSlab Qv k))
    (A : SwarmV5.SwarmFilledPairing r
      (chainControlRadius
        (SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill)) 3 (by omega))
      Qv.Q.bodyObstacle_v4 f g S sgn) :
    Nonempty (SwarmV5.SwarmFilledPairing r
      (SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill))
      (Qv.Q.bodyObstacle_v4 ∪ ⋃ k : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)
      f g S sgn) := by
  refine ⟨{ toSwarmFiniteOppositePairing := A.toSwarmFiniteOppositePairing, hit := A.hit, fill := fun p => ?_ }⟩
  obtain ⟨D, hD_bdry, hD_obs, hD_small⟩ := A.fill p
  have hBdry_slab : ∀ k : Qv.Q.S.κ,
      Disjoint (Set.range (D ∘ boundaryS1ToD2)) (v6attack_capBOuterSlab Qv k) := by
    intro k
    have hEq : (D ∘ boundaryS1ToD2) =
        whitneySegLoop f g p.1.1 (A.inv p).1.1 p.1.2 (A.inv p).1.2 (A.hit p) (A.hit (A.inv p)) :=
      funext hD_bdry
    rw [hEq]
    exact swarmP1AF3R2_whitneySegLoop_inner_disj_capBOuterSlab Qv k (A.hit p) (A.hit (A.inv p))
      (hS_inner p).1 (hS_inner (A.inv p)).1 (hS_inner p).2 (hS_inner (A.inv p)).2
      (hf_inner k) (hg_inner k)
  obtain ⟨D', hD'_bdry, hD'_neckSlab, hD'_obs, -, hD'_small⟩ :=
    swarmP1AF3R2_disc_clear_all_exactNeckAndSlab_topCapScale Qv hLift hEx D hD_obs hD_small hBdry_slab
  exact ⟨D', fun z => (hD'_bdry z).trans (hD_bdry z),
    Disjoint.union_right hD'_obs (disjoint_iUnion_right.mpr hD'_neckSlab), hD'_small⟩

end SlabRetractionAndFilledPairingUpgrade

#print axioms swarmP1AF3R2_sub1_slabRetraction_uncond
#print axioms swarmP1AF3R2_disc_clear_all_exactNeckAndSlab_std
#print axioms swarmP1AF3R2_disc_clear_all_exactNeckAndSlab_topCapScale
#print axioms swarmP1AF3R2_filledPairing_upgrade_exactNeckAndSlab
#print axioms swarmP1AF3R2_capCore_filledPairing_upgrade_topCapScale
#print axioms swarmP1AF3R2_innerCore_filledPairing_upgrade_topCapScale

end Poincare4DModern.Core
