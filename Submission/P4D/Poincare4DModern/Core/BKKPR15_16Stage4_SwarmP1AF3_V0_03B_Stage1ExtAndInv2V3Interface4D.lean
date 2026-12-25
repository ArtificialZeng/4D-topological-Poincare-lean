import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03A_OnePassCorridorStepC4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_02_Sub33FinWhitney4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 V3 Interface — Module 03B: `V0Stage1ExtClear`, `V0CanonicalInv2V3`, `BdyV2_02` Wiring & Direct `hP1A_v3` Reduction
(`BKKPR15_16Stage4_SwarmP1AF3_V0_03B_Stage1ExtAndInv2V3Interface4D`)

Implements board `#99` / `#100` cleanly inside `SwarmP1AF3_V0_*` with **ZERO** edits to any
existing compiled or frozen file (`V0_01B`, `V0_01C`, `BdyV2_02`, `SwarmP1AExtra_03`, `hP1A_v3`):

1. **`V0Stage1ExtClear`** (clause (a) of `#99`/`#100`):
   Captures `SwarmTorusNeckGlue4D_V5:2002` (`hTm_ext`) on every `.parallelTorus` puncture `(k, j)`:
   there exists `ε_ext > 0` such that for all `(θ, φ) ∈ BoundaryS1 × BoundaryS1` with
   `(7 / 16)^2 < ‖θ - e₀‖^2 + ‖φ - e₀‖^2` (in particular ALL of `{θ = s32cOrthoS1 ∨ φ = s32cOrthoS1}`)
   and all `‖v‖ < 1 + ε_ext`, `torusThickMap θ φ v ∈ (S1.t k).torusOpenDom j` and
   `(S1.t k).torusMap j (torusThickMap θ φ v) = (swarmLiftParTorus ...).torusMap (torusThickMap θ φ v)`.
2. **`V0Round1WitnessV3Gen` / `V0Round1WitnessV3` / `V0CanonicalInv2V3`** (clause (b) of `#99`/`#100`):
   Monotonically strengthens `V0Round1WitnessV2` / `V0CanonicalInv2V2` by adding:
   - `hGA_openBody_clear_bB`: `(S2_r1.GA l j).bodyCarrier \ Set.range (basisA j).map` avoids `b_B m`,
   - `hGB_openBody_clear_bB`: `(S2_r1.GB l j).bodyCarrier \ Set.range (basisB j).map` avoids `b_B m`.
   Provides `V0CanonicalInv2V3.toV2` so ALL closed `V0_01C` / `V0_02B` / `BdyV2_02` / `V0_01B`
   modules compose verbatim!
3. **`V0Sub1_Stage1NeckHandoffExt`**, **`V0Sub2_Round1BranchHandoffExt`**,
   **`V0Sub3_Round2ExactCoreUpdateExt`**, and **`V0BdyV2Sub32FinWhitneyV3`**:
   - `v0_sub2Ext_of_sub2`: any `P1AStage4Sub2_Round1BranchHandoff Extra Inv2` immediately yields
     `V0Sub2_Round1BranchHandoffExt Extra Inv2`!
   - `v0_sub3V3_extraCore_of_finWhitneySub32V3` & `v0_sub3V3_extraFull_of_finWhitneySub32V3`:
     wires `V0_02B` (`capBdyClear` `S'`) + `BdyV2_02` (`Sub3.3` `FinWhitney`) + `V0_01B` (`Sub3.4`)
     directly into `V0Sub3_Round2ExactCoreUpdateExt _ V0CanonicalInv2V3`!
   - `v0_torus_of_sub1Ext_sub2V3_sub3V3` & `v0_hP1A_v3_of_sub1Ext_sub2V3_sub3V3_extraFull`:
     direct end-to-end reduction to untouched frozen `Poincare4DModern.Core.hP1A_v3`!
4. **`v0_stage2_parTorus_corridor_of_extClear`**:
   Direct 1-call bridge turning `V0Stage1ExtClear S1` into BOTH the `basisB` AND `basisA` `hCor`
   corridor clearances for `V0_03A.v0_stage2_basisA/B_corridor_cap_sq`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section V3Stage1AndInv2Definitions

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Clause (a) (`V0Stage1ExtClear`, board `#99`/`#100`)**:
Every `.parallelTorus` Stage-1 chart `(S1.t k).torusMap j` agrees pointwise with
`(swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap` on an open `(1 + ε_ext)` collar over
the entire exterior region `(7 / 16)^2 < ‖θ - e₀‖^2 + ‖φ - e₀‖^2` (which contains ALL of
`{θ = s32cOrthoS1 ∨ φ = s32cOrthoS1}`, natively proved by `SwarmTorusNeckGlue4D_V5:2002`!). -/
def V0Stage1ExtClear
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Prop :=
  ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), match S1.kind k j with
    | .localFill .. => True
    | .parallelTorus l sgn _α _ρ_par hα hρ0 hρ _ _ =>
        ∃ ε_ext : ℝ, 0 < ε_ext ∧
          ∀ (θ φ : BoundaryS1) (v : Euc 2),
            ((7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2) →
            ‖v‖ < 1 + ε_ext →
            torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
            (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) =
              (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap
                (torusThickMap θ.1 φ.1 v)

/-- Convenience projection of `V0Stage1ExtClear` onto `{θ = s32cOrthoS1 ∨ φ = s32cOrthoS1}` (`#99`). -/
lemma v0Stage1ExtClear_at_ortho
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hExt : V0Stage1ExtClear S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (l : Qv.Q.S.κ) (sgn : Bool) (α ρ_par : ℝ)
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ_par) (hρ : ρ_par ≤ 1 / 32)
    (hA hB)
    (hkind_eq : S1.kind k j = .parallelTorus l sgn α ρ_par hα hρ0 hρ hA hB) :
    ∃ ε_ext : ℝ, 0 < ε_ext ∧
      ∀ (θ φ : BoundaryS1) (v : Euc 2),
        (θ = s32cOrthoS1 ∨ φ = s32cOrthoS1) →
        ‖v‖ < 1 + ε_ext →
        torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
        (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) =
          (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap
            (torusThickMap θ.1 φ.1 v) := by
  have hk := hExt k j
  rw [hkind_eq] at hk
  obtain ⟨ε_ext, hε0, hEq⟩ := hk
  refine ⟨ε_ext, hε0, fun θ φ v hor hv => hEq θ φ v ?_ hv⟩
  have h2 : ‖(s32cOrthoS1 : Euc 2) - torusBaseE0‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [s32cOrthoS1, torusBaseE0]; norm_num
  rcases hor with rfl | rfl
  · rw [h2]; nlinarith [sq_nonneg ‖(φ : Euc 2) - torusBaseE0‖]
  · rw [h2]; nlinarith [sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖]

/-- **1-Call Bridge (`v0_stage2_parTorus_corridor_of_extClear`)**:
Directly converts `V0Stage1ExtClear S1` into BOTH the `basisB` AND `basisA` vertical-corridor
clearances (`hCor`) of `V0_03A.v0_stage2_basisA/B_corridor_cap_sq`! -/
theorem v0_stage2_parTorus_corridor_of_extClear
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hExt : V0Stage1ExtClear S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (l : Qv.Q.S.κ) (sgn : Bool) (α ρ_par : ℝ)
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ_par) (hρ : ρ_par ≤ 1 / 32)
    (hA hB)
    (hkind_eq : S1.kind k j = .parallelTorus l sgn α ρ_par hα hρ0 hρ hA hB) :
    ∃ ε_ext : ℝ, 0 < ε_ext ∧
      ∀ ε : ℝ, 0 < ε → ε < min ε_ext (1 / 8) →
        ∃ δ_x : ℝ, 0 < δ_x ∧ δ_x < Real.pi / 2 ∧
          (∀ x y : ℝ, (|x| ≤ δ_x ∨ x = Real.pi) →
            (S1.t k).torusMap j (torusThickMap (-(r2bUnitCircle y : Euc 2)) s32cOrthoS1.1
              ((1 + ε) • (-(r2bUnitCircle x : Euc 2)))) ∉ v6StepDKbB Qv) ∧
          (∀ x y : ℝ, (|x| ≤ δ_x ∨ x = Real.pi) →
            (S1.t k).torusMap j (torusThickMap s32cOrthoS1.1 (-(r2bUnitCircle y : Euc 2))
              ((1 + ε) • (r2bUnitCircle x : Euc 2))) ∉ v6StepDKbB Qv) := by
  obtain ⟨ε_ext, hε0, hOrtho⟩ := v0Stage1ExtClear_at_ortho hExt k j l sgn α ρ_par hα hρ0 hρ hA hB hkind_eq
  refine ⟨ε_ext, hε0, fun ε hεpos hεlt => ?_⟩
  have hε_ext : ε < ε_ext := hεlt.trans_le (min_le_left _ _)
  have hε_8 : ε ≤ 1 / 8 := (hεlt.trans_le (min_le_right _ _)).le
  refine v0_stage2_parTorus_corridor_of_eq Qv hLift hCorner_pw S1 k j l sgn hα hρ0 hρ hεpos hε_8
    (fun x y => ?_) (fun x y => ?_)
  · let θ_y : BoundaryS1 := ⟨-(r2bUnitCircle y : Euc 2), by
      rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp (r2bUnitCircle y).2⟩
    have hv : ‖(1 + ε) • (-(r2bUnitCircle x : Euc 2))‖ < 1 + ε_ext := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_neg, norm_eq_one_of_boundaryS1, mul_one]
      linarith
    exact (hOrtho θ_y s32cOrthoS1 _ (Or.inr rfl) hv).2
  · let φ_y : BoundaryS1 := ⟨-(r2bUnitCircle y : Euc 2), by
      rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp (r2bUnitCircle y).2⟩
    have hv : ‖(1 + ε) • (r2bUnitCircle x : Euc 2)‖ < 1 + ε_ext := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
      linarith
    exact (hOrtho s32cOrthoS1 φ_y _ (Or.inl rfl) hv).2

/-- **Monotonic V3 Round-1 Witness (`V0Round1WitnessV3Gen`, board `#99`/`#100`)**:
Extends `V0Round1WitnessV2Gen` with clause (b): every Stage-2 branch open body
(`bodyCarrier \ Set.range basisA/B.map`) is disjoint from every 3D B-cap attaching region `b_B m`. -/
structure V0Round1WitnessV3Gen
    {η η_branch : ControlRadius} (η_r1 η_body : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch) : Type where
  toV2 : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1
  hGA_openBody_clear_bB : ∀ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (m : Qv.Q.S.κ),
    Disjoint ((S2_r1.GA l j).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisA j).map)
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  hGB_openBody_clear_bB : ∀ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (m : Qv.Q.S.κ),
    Disjoint ((S2_r1.GB l j).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisB j).map)
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)

/-- A witness for a radius is a witness for every larger radius. -/
def V0Round1WitnessV3Gen.widen
    {η η_branch η_r1 η_r1' η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (hle : ∀ t : HalfLine, η_r1 t ≤ η_r1' t)
    (W : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2_r1) :
    V0Round1WitnessV3Gen η_r1' η_body Qv hLift S1 S2_r1 where
  toV2 := W.toV2.widen hle
  hGA_openBody_clear_bB := W.hGA_openBody_clear_bB
  hGB_openBody_clear_bB := W.hGB_openBody_clear_bB

lemma V0Round1WitnessV3Gen.widen_M_B
    {η η_branch η_r1 η_r1' η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (hle : ∀ t : HalfLine, η_r1 t ≤ η_r1' t)
    (W : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2_r1) :
    (W.widen hle).toV2.M_B = W.toV2.M_B := rfl

/-- Canonical-radius V3 Round-1→Round-2 witness. -/
abbrev V0Round1WitnessV3
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)) : Type :=
  V0Round1WitnessV3Gen (extra05_r1CapRadius η_fill)
    (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega)) Qv hLift S1 S2_r1

/-- **Monotonic V3 Witness-Chain Invariant (`V0CanonicalInv2V3`)**:
Strictly strengthens `V0CanonicalInv2V2` (`V0CanonicalInv2V3 → V0CanonicalInv2V2`) with clause (b). -/
def V0CanonicalInv2V3 : P1AStage4Round1InvPred :=
  fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift S1 S2_r1 =>
    Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)

/-- Monotonicity: `V0CanonicalInv2V3` immediately implies `V0CanonicalInv2V2`. -/
lemma V0CanonicalInv2V3.toV2
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    (h : V0CanonicalInv2V3 η_fill Qv hLift S1 S2_r1) :
    V0CanonicalInv2V2 η_fill Qv hLift S1 S2_r1 :=
  let ⟨W⟩ := h
  ⟨W.toV2⟩

/-- Combined `v6StepDKbB Qv` open-body clearance directly from `V0Round1WitnessV3Gen`. -/
lemma V0Round1WitnessV3Gen.openBody_clear_v6KbB
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (W3 : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) :
    Disjoint ((S2_r1.GA l j).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisA j).map)
      (v6StepDKbB Qv) ∧
    Disjoint ((S2_r1.GB l j).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisB j).map)
      (v6StepDKbB Qv) :=
  ⟨Set.disjoint_iUnion_right.mpr (W3.hGA_openBody_clear_bB l j),
   Set.disjoint_iUnion_right.mpr (W3.hGB_openBody_clear_bB l j)⟩

end V3Stage1AndInv2Definitions

/-! ## Section 2: V3 Stage-4 Sublemmas, `BdyV2_02` Monotonic Wiring & Direct `hP1A_v3` Reduction -/

section V3SublemmasAndReduction

/-- Strengthened Stage-1 clearance carrying `V0Stage1ExtClear S1` (clause (a)). -/
def V0Stage1ClearExt
    {η_fill : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (Z_extra : Set M)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Prop :=
  P1AStage4Stage1Clear ε Z_extra S1 ∧ V0Stage1ExtClear S1

/-- **Strengthened Sublemma 1 (`V0Sub1_Stage1NeckHandoffExt`)**:
Produces `S1` satisfying both `P1AStage4Stage1Clear ε Z_extra S1` AND `V0Stage1ExtClear S1`. -/
def V0Sub1_Stage1NeckHandoffExt : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (_hε : ∀ i, 0 < ε i)
    (Z_extra : Set M) (_hZ_cl : IsClosed Z_extra)
    (_hZ_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra)
    (_hZ_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra),
    ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
      V0Stage1ClearExt ε Z_extra S1

/-- **Strengthened Sublemma 2 (`V0Sub2_Round1BranchHandoffExt`)**:
Identical to `P1AStage4Sub2_Round1BranchHandoff` except taking `V0Stage1ClearExt ε Z_extra S1`
(weakening the requirement on `Sub2`, so any `P1AStage4Sub2_Round1BranchHandoff` immediately
implies `V0Sub2_Round1BranchHandoffExt`!). -/
def V0Sub2_Round1BranchHandoffExt
    (Extra : P1AStage3ExtraPred) (Inv2 : P1AStage4Round1InvPred) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∃ (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (Z_extra : Set M),
      (∀ i, 0 < ε i) ∧
      IsClosed Z_extra ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra) ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra) ∧
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearExt ε Z_extra S1 →
        ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
          Inv2 η_fill Qv hLift S1 S2_r1

/-- Zero-friction compatibility: any `P1AStage4Sub2_Round1BranchHandoff Extra Inv2` implies
`V0Sub2_Round1BranchHandoffExt Extra Inv2` immediately! -/
theorem v0_sub2Ext_of_sub2
    {Extra : P1AStage3ExtraPred} {Inv2 : P1AStage4Round1InvPred}
    (hSub2 : P1AStage4Sub2_Round1BranchHandoff Extra Inv2) :
    V0Sub2_Round1BranchHandoffExt Extra Inv2 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨ε, Z_extra, hε, hZ_cl, hZ_w, hZ_c, hBuild⟩ := hSub2 η_fill Qv hLift hEx
  exact ⟨ε, Z_extra, hε, hZ_cl, hZ_w, hZ_c, fun S1 hClearExt => hBuild S1 hClearExt.1⟩

/-- **Strengthened Sublemma 3 (`V0Sub3_Round2ExactCoreUpdateExt`)**:
Identical to `P1AStage4Sub3_Round2ExactCoreUpdate` except additionally supplying `V0Stage1ExtClear S1`! -/
def V0Sub3_Round2ExactCoreUpdateExt
    (Extra : P1AStage3ExtraPred) (Inv2 : P1AStage4Round1InvPred) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
      SwarmV5.SwarmOblig2BStage1KindClear S1 →
      V0Stage1ExtClear S1 →
      ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
        Inv2 η_fill Qv hLift S1 S2_r1 →
        Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData
          (η_branch := SwarmV5.swarmGuidePieceRadius η_fill)
          (η_capB := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
          S2_r1)

/-- **Obstruction-12-Free `FinWhitney` `Sub3.2` under `(V0Stage1ExtClear, V0CanonicalInv2V3)` +
`V0_02B` Globally `b_A ∪ b_B`-Clear Second Spheres (`V0BdyV2Sub32FinWhitneyV3`)**:
Exact single remaining leaf to close ALL of `V0Sub3_Round2ExactCoreUpdateExt _ V0CanonicalInv2V3`! -/
def V0BdyV2Sub32FinWhitneyV3 (Extra : P1AStage3ExtraPred) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
      SwarmV5.SwarmOblig2BStage1KindClear S1 →
      V0Stage1ExtClear S1 →
      ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
        (W3 : V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)
        (S' : V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W3.toV2.M_B),
        (∀ m k : Qv.Q.S.κ,
          Disjoint (Set.range (S'.sphere m).core)
            (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
             Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map)) →
        Nonempty (BdyV2Round2TubedWhitneyFamily η_fill Qv hLift S1 S2_r1)

/-- **Monotonic `BdyV2_02` + `V0_02B` + `V0_01B` Closure of `F3-Sub3` (`ExtraCore`, V3)**:
Closes `V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraCorePred V0CanonicalInv2V3` directly
from `V0BdyV2Sub32FinWhitneyV3 SwarmP1AStage3ExtraCorePred`! -/
theorem v0_sub3V3_extraCore_of_finWhitneySub32V3
    (h32 : V0BdyV2Sub32FinWhitneyV3 SwarmP1AStage3ExtraCorePred) :
    V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraCorePred V0CanonicalInv2V3 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx S1 hTorNS hKind hExt S2_r1 hInv3
  obtain ⟨W3⟩ := hInv3
  obtain ⟨S', hCapClear⟩ := swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_capBdyClear_extraCore
    η_fill Qv hLift hEx S1 hTorNS S2_r1 W3.toV2
  obtain ⟨D'⟩ := h32 η_fill Qv hLift hEx S1 hTorNS hKind hExt S2_r1 W3 S' hCapClear
  obtain ⟨sep⟩ := bdyV2_sub33_round2SeparatedCores_finWhitney η_fill Qv hLift S1 S2_r1 D'
  have hle : ∀ t : HalfLine,
      chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega) t ≤
        SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill) t := fun t =>
    (chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (chainControlRadius_le_self _ (by omega) t))
  exact swarmP1AF3_V0_sub3_4_coreUpdatePackaging_v2 S2_r1
    (fun k j => ⟨hasControlDiameter_mono_radius hle (W3.toV2.hBody_small k j).1,
      hasControlDiameter_mono_radius hle (W3.toV2.hBody_small k j).2⟩) sep

/-- **Monotonic `BdyV2_02` + `V0_02B` + `V0_01B` Closure of `F3-Sub3` (`ExtraFull`, V3)**:
Closes `V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3` directly
from `V0BdyV2Sub32FinWhitneyV3 SwarmP1AStage3ExtraFullPred`! -/
theorem v0_sub3V3_extraFull_of_finWhitneySub32V3
    (h32 : V0BdyV2Sub32FinWhitneyV3 SwarmP1AStage3ExtraFullPred) :
    V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull S1 hTorNS hKind hExt S2_r1 hInv3
  obtain ⟨W3⟩ := hInv3
  obtain ⟨S', hCapClear⟩ := swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_capBdyClear_extraFull
    η_fill Qv hLift hFull S1 hTorNS S2_r1 W3.toV2
  obtain ⟨D'⟩ := h32 η_fill Qv hLift hFull S1 hTorNS hKind hExt S2_r1 W3 S' hCapClear
  obtain ⟨sep⟩ := bdyV2_sub33_round2SeparatedCores_finWhitney η_fill Qv hLift S1 S2_r1 D'
  have hle : ∀ t : HalfLine,
      chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega) t ≤
        SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill) t := fun t =>
    (chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (chainControlRadius_le_self _ (by omega) t))
  exact swarmP1AF3_V0_sub3_4_coreUpdatePackaging_v2 S2_r1
    (fun k j => ⟨hasControlDiameter_mono_radius hle (W3.toV2.hBody_small k j).1,
      hasControlDiameter_mono_radius hle (W3.toV2.hBody_small k j).2⟩) sep

/-- **Parametric V3 Stage-4 Reduction (`v0_torus_of_sub1Ext_sub2V3_sub3V3`)**:
Combines `V0Sub1_Stage1NeckHandoffExt` + `V0Sub2_Round1BranchHandoffExt` +
`V0Sub3_Round2ExactCoreUpdateExt` with unconditionally closed Sub4/Sub5/Sub6 (`SwarmP1AExtra_03`)
to discharge `P1AStage4TorusAttachmentsWithExtraHyp Extra` verbatim! -/
theorem v0_torus_of_sub1Ext_sub2V3_sub3V3
    {Extra : P1AStage3ExtraPred} {Inv2 : P1AStage4Round1InvPred}
    (hSub1 : V0Sub1_Stage1NeckHandoffExt)
    (hSub2 : V0Sub2_Round1BranchHandoffExt Extra Inv2)
    (hSub3 : V0Sub3_Round2ExactCoreUpdateExt Extra Inv2) :
    P1AStage4TorusAttachmentsWithExtraHyp Extra := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨ε, Z_extra, hε, hZ_cl, hZ_whit, hZ_col, hS2⟩ :=
    hSub2 η_fill Qv hLift hEx
  obtain ⟨S1, hClear, hExt⟩ :=
    hSub1 η_fill Qv hLift ε hε Z_extra hZ_cl hZ_whit hZ_col
  obtain ⟨S2_r1, hInv2⟩ := hS2 S1 ⟨hClear, hExt⟩
  obtain ⟨U⟩ := hSub3 η_fill Qv hLift hEx S1 hClear.2.1 hClear.2.2.1 hExt S2_r1 hInv2
  obtain ⟨S2', D_round2, hTor, hS2c⟩ :=
    swarmP1AExtra_sub4_round2ContractionSpheres_uncond η_fill S2_r1 U
  obtain ⟨A, hA_eq, hB_eq, ⟨hPieces⟩, hTight⟩ :=
    swarmP1AExtra_sub5_basisAttachments_uncond η_fill S1 S2'
  have hFresh :=
    swarmP1AExtra_sub6_freshDualData_uncond η_fill Qv S1 S2' A hA_eq hB_eq hPieces hTight D_round2 hTor hS2c
  exact ⟨S1.δ, S1.B, S1.ρ, S1.t, A, ⟨hPieces⟩, hFresh⟩

/-- **Direct V3 End-to-End Reduction to Untouched Frozen `Poincare4DModern.Core.hP1A_v3`
(`v0_hP1A_v3_of_sub1Ext_sub2V3_sub3V3_extraFull`)**! -/
theorem v0_hP1A_v3_of_sub1Ext_sub2V3_sub3V3_extraFull
    {Inv2 : P1AStage4Round1InvPred}
    (hSub1 : V0Sub1_Stage1NeckHandoffExt)
    (hSub2 : V0Sub2_Round1BranchHandoffExt SwarmP1AStage3ExtraFullPred Inv2)
    (hSub3 : V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred Inv2) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AExtra_hP1A_v3_of_extra swarmP1AExtra_exists_v5_and_extraFull
    (v0_torus_of_sub1Ext_sub2V3_sub3V3 hSub1 hSub2 hSub3)

/-- **Direct V3 End-to-End Reduction to Untouched Frozen `Poincare4DModern.Core.hP1A_v3` (`ExtraCore`)**! -/
theorem v0_hP1A_v3_of_sub1Ext_sub2V3_sub3V3_extraCore
    {Inv2 : P1AStage4Round1InvPred}
    (hSub1 : V0Sub1_Stage1NeckHandoffExt)
    (hSub2 : V0Sub2_Round1BranchHandoffExt SwarmP1AStage3ExtraCorePred Inv2)
    (hSub3 : V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraCorePred Inv2) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AExtra_hP1A_v3_of_torusExtraCore
    (v0_torus_of_sub1Ext_sub2V3_sub3V3 hSub1 hSub2 hSub3)

end V3SublemmasAndReduction

#print axioms v0Stage1ExtClear_at_ortho
#print axioms v0_stage2_parTorus_corridor_of_extClear
#print axioms V0CanonicalInv2V3.toV2
#print axioms V0Round1WitnessV3Gen.openBody_clear_v6KbB
#print axioms v0_sub2Ext_of_sub2
#print axioms v0_sub3V3_extraCore_of_finWhitneySub32V3
#print axioms v0_sub3V3_extraFull_of_finWhitneySub32V3
#print axioms v0_torus_of_sub1Ext_sub2V3_sub3V3
#print axioms v0_hP1A_v3_of_sub1Ext_sub2V3_sub3V3_extraFull
#print axioms v0_hP1A_v3_of_sub1Ext_sub2V3_sub3V3_extraCore

end Poincare4DModern.Core
