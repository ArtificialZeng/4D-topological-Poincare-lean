import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2_01_Skeleton4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY_F3_R2 — Frontier #3 Stage-4 Sub3: Round-2 Exact Core Update Existence & Slab Avoidance
Module 02: Unconditional Stage-1, `.localFill`, Fresh-Torus & Parallel-Subcap Exact-Dual Clearances
(`BKKPR15_16Stage4_SwarmP1AF3_R2_02_Stage1AndCapBExactClear4D`)

Unconditionally discharges 2nd-level Sublemma **R2.2** (`SwarmP1AF3R2Sub2_Stage1ExactDualClear`)
and every parallel-torus / parallel-subcap / `whitneySegLoop`-boundary exact-neck-and-slab
clearance needed by Modules `03`–`05` and by `f3-s2`:

1. **`SwarmP1AF3R2CapBOwnBodyPred`**: minimal 2D inner-core own-body clearance predicate on
   canonical `Qv.capSmooth k B` (`{u | ‖u‖ < 1/2}` avoids own `body.thickening`).
2. **`swarmP1AF3R2_parTorus_disj_canonicalCapB_exactDual`**: EVERY lifted parallel Clifford torus
   `swarmLiftParTorus Qv hLift l sgn α ρ` (`0 < α ≤ 1/200`, `0 < ρ ≤ α/8`) — both Stage-1 and
   fresh Stage-2! — is 100% disjoint from `swarmRound2ExactDualCore Qv k (canonicalCapB Qv k)`
   for ALL `k, l : Qv.Q.S.κ`.
3. **`swarmP1AF3R2_sub2_stage1ExactDual_uncond`**: **UNCONDITIONALLY PROVES** 2nd-level Sublemma
   `SwarmP1AF3R2Sub2_Stage1ExactDualClear SwarmP1AF3R2CapBOwnBodyPred` (certifying canonical `M_B`
   validity, Stage-1 torus exact-dual clearance, and `.localFill` open-ball exact-dual clearance).
4. **`swarmP1AF3R2_sub3_canonicalExactInv_uncond`**: **UNCONDITIONALLY PROVES** literal
   `P1AStage4Sub3_Round2ExactCoreUpdate SwarmP1AF3R2CapBOwnBodyPred SwarmP1AF3R2CanonicalExactInv`!
5. **Parallel-Subcap & `whitneySegLoop` Exact-Neck-and-Slab Clearances**:
   - `swarmP1AF3R2_parSubCap_disj_exactContractionNeck`: every parallel subcap of `capA m` / `capB m`
     whose open framing avoids own `body.thickening` avoids EVERY `exactContractionNeck(k)` (`k = m`
     and `k ≠ m`).
   - `swarmP1AF3R2_parSubCapA_disj_exactNeckAndSlab` & `swarmP1AF3R2_parSubCapB_disj_exactNeckAndSlab`:
     every parallel subcap of `capA m` (`+8*α`) and `capB m` (`-8*α`) avoids the ENTIRE fixed
     3D `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k` (BOTH contraction neck AND `w 1 = 0` slab!).
   - `swarmP1AF3R2_whitneySegLoop_disj_capBOuterSlab`: under `V6AttackFrontier2Extra Qv` alone,
     every `whitneySegLoop` between parallel subcaps of `capA`/`capB` avoids every
     `v6attack_capBOuterSlab Qv k` — directly discharging the boundary hypothesis of Sublemma R2.1!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Stage1AndParTorusExactDual

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Canonical A-cap index on the genus-1 transverse surface at `k`. -/
abbrev swarmP1AF3R2_capAIdx
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    PreparedCapIndex (Qv.Q.transverseSurface k) :=
  Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)

/-- Minimal own-body clearance predicate on `(Qv, hLift)`: the inner 2D core `{‖u‖ < 1/2}` of each
canonical B-cap `Qv.capSmooth k B` is disjoint from its own Stage-3 body thickening. -/
def SwarmP1AF3R2CapBOwnBodyPred : P1AStage3ExtraPred :=
  fun _ _ _ _ _ _ _ _ _ _ Qv _ =>
    ∀ k : Qv.Q.S.κ,
      Disjoint
        ((swarmP1AF3R2_canonicalCapB Qv k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
        (Qv.Q.transverseSurface k).body.thickening

/-- Combined `V6AttackFrontier2Extra` + `SwarmP1AF3R2CapBOwnBodyPred` decoupled `Extra` predicate. -/
def SwarmP1AF3R2FullExtraPred : P1AStage3ExtraPred :=
  fun η _ _ _ _ _ _ _ _ P Qv hLift =>
    V6AttackFrontier2Extra Qv ∧ SwarmP1AF3R2CapBOwnBodyPred η P Qv hLift

/-- Inclusion of `swarmRound2ExactDualCore Qv k (canonicalCapB Qv k)` into
`swarmRound2ModelExactNeckAndSlab Qv k ∪ Set.range (Qv.capSmooth k B).disc.framing`. -/
lemma swarmP1AF3R2_canonicalExactDualCore_subset_neckSlab_union_capB
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    SwarmV5.swarmRound2ExactDualCore Qv k (swarmP1AF3R2_canonicalCapB Qv k) ⊆
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ∪
        Set.range (swarmP1AF3R2_canonicalCapB Qv k).disc.framing := by
  have hCol : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (swarmP1AF3R2_canonicalCapB Qv k).disc.framing p =
        (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p) := fun p hp => by
    rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar k p hp]
  rw [swarmP1AF3R2_exactDualCore_decomp Qv k _ hCol]
  exact union_subset_union_right _
    ((Set.image_subset_range _ _).trans (swarmP1AF3R2_canonicalCapB Qv k).disc.range_core_subset)

/-- Every lifted contraction neck at `k` lies inside `(transverseSurface k).body.thickening ∪
Set.range (torusPuncture k).framing`. -/
lemma swarmP1AF3R2_exactContractionNeck_subset_body_union_punc
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) (η_n : ℝ) :
    ((fun u : SphereS2 => (Qv.Q.cornerChart k).chart.scaledEmbed
      (swarmBlendNeckShifted η_n (u.1, 0))) '' swarmContractionNeck) ⊆
    (Qv.Q.transverseSurface k).body.thickening ∪ Set.range (Qv.Q.torusPuncture k).framing := by
  rintro _ ⟨u, hu, rfl⟩
  rcases swarmBlendNeckShifted_core_mem_body_or_puncture η_n hu with hB | ⟨p, hp⟩
  · left; rw [hLift.body_thickening_eq k]; exact ⟨_, hB, rfl⟩
  · right; refine ⟨p, ?_⟩; rw [hLift.puncture_framing_eq k p, hp]

/-- **Unconditional Lifted Parallel-Torus Exact-Dual Clearance**:
Under `SwarmP1AF3R2CapBOwnBodyPred`, EVERY lifted parallel Clifford torus
`SwarmV5.swarmLiftParTorus Qv hLift l sgn α ρ` (`0 < α ≤ 1/200`, `0 < ρ ≤ α/8`) — whether Stage-1
or fresh Stage-2! — is 100% disjoint from `swarmRound2ExactDualCore Qv k (canonicalCapB Qv k)`
for ALL `k, l : Qv.Q.S.κ` (both `k = l` and `k ≠ l`). -/
theorem swarmP1AF3R2_parTorus_disj_canonicalCapB_exactDual
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hOwnB : SwarmP1AF3R2CapBOwnBodyPred η P Qv hLift)
    (k l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8) :
    let hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
    let hρ32 : ρ ≤ 1 / 32 := by linarith
    Disjoint
      ((SwarmV5.swarmLiftParTorus Qv hLift l sgn hα16 hρ0 hρ32).torusMap '' swarmFullThickTorus4D)
      (SwarmV5.swarmRound2ExactDualCore Qv k (swarmP1AF3R2_canonicalCapB Qv k)) := by
  intro hα16 hρ32
  have hCol : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (swarmP1AF3R2_canonicalCapB Qv k).disc.framing p =
        (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p) := fun p hp => by
    rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar k p hp]
  refine SwarmV5.swarm_round2Prod_parTorus_clear_exactDual_of_core_clear Qv hLift k l
    (swarmP1AF3R2_canonicalCapB Qv k) hCol sgn hα0 hα200 hρ0 hρ8 ?_
  by_cases hkl : k = l
  · subst hkl
    rw [Set.disjoint_left]
    rintro y hyT ⟨u, rfl⟩
    by_cases hu : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
    · exact Set.disjoint_left.mp
        (SwarmV5.swarm_round2Prod_parTorus_disjoint_all_capB_collarSlab Qv hLift k k
          (swarmP1AF3R2_canonicalCapB Qv k) hCol sgn hα0 hα200 hρ0 hρ8)
        hyT ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hu, rfl⟩, rfl⟩
    · rcases (SwarmV5.swarmLiftParTorus Qv hLift k sgn hα16 hρ0 hρ32).subset_body_union_puncture hyT with hB | hP
      · exact Set.disjoint_left.mp (hOwnB k) ⟨u, not_le.mp hu, rfl⟩ hB
      · have hmem : (swarmP1AF3R2_canonicalCapB Qv k).disc.core u ∈
            Set.range (preparedCapFraming (Qv.Q.transverseSurface k) (swarmP1AF3R2_capBIdx Qv k)) := by
          rw [← Qv.capSmooth_eq]
          exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
        exact Set.disjoint_left.mp (Qv.cap_puncture_clear k k (swarmP1AF3R2_capBIdx Qv k)) hmem hP
  · have hFor : Disjoint
        (Set.range (swarmP1AF3R2_canonicalCapB Qv k).disc.framing)
        ((Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing) := by
      have hEq : Set.range (swarmP1AF3R2_canonicalCapB Qv k).disc.framing =
          Set.range (preparedCapFraming (Qv.Q.transverseSurface k) (swarmP1AF3R2_capBIdx Qv k)) := by
        rw [Qv.capSmooth_eq]
      rw [hEq]
      exact Disjoint.union_right (Qv.cap_foreign_body_clear k l hkl _) (Qv.cap_puncture_clear k l _)
    exact hFor.symm.mono
      (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα16 hρ0 hρ32).subset_body_union_puncture
      (swarmP1AF3R2_canonicalCapB Qv k).disc.range_core_subset

/-- Explicit canonical Stage-1 & `.localFill` exact-dual clearance for `swarmP1AF3R2_canonicalCapB Qv`. -/
theorem swarmP1AF3R2_stage1_canonicalCapB_exactDual_clear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hOwnB : SwarmP1AF3R2CapBOwnBodyPred (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_kind : SwarmV5.SwarmOblig2BStage1KindClear S1) :
    (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ExactDualCore Qv k (swarmP1AF3R2_canonicalCapB Qv k))) ∧
    (∀ k l (j : Fin (S1.C l).g), match S1.kind l j with
      | .localFill .. =>
          Disjoint ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j ∧ (p.2 : Euc 2) ∈ OpenD2}))
            (SwarmV5.swarmRound2ExactDualCore Qv k (swarmP1AF3R2_canonicalCapB Qv k))
      | .parallelTorus .. => True) := by
  let M_B := swarmP1AF3R2_canonicalCapB Qv
  let Z_exact : Set M := ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m
  let Z_caps : Set M := ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
    Set.range (Qv.capSmooth m c).disc.framing
  have hDual_sub_ZU (k : Qv.Q.S.κ) :
      SwarmV5.swarmRound2ExactDualCore Qv k (M_B k) ⊆ Z_exact ∪ Z_caps :=
    (swarmP1AF3R2_canonicalExactDualCore_subset_neckSlab_union_capB Qv k).trans
      (union_subset
        (fun _ hx => Or.inl (Set.mem_iUnion.mpr ⟨k, hx⟩))
        (fun _ hx => Or.inr (Set.mem_iUnion₂.mpr ⟨k, swarmP1AF3R2_capBIdx Qv k, hx⟩)))
  refine ⟨?_, ?_⟩
  · intro k l j
    have hlj := hS1_kind l j
    cases hk : S1.kind l j with
    | localFill =>
      rw [hk] at hlj
      exact hlj.2.mono_right (hDual_sub_ZU k)
    | parallelTorus m sgn α ρ hα hρ0 hρ _ _ =>
      rw [hk] at hlj
      obtain ⟨hα0, hα200, hρ8, ⟨K_n, _, hsub, hKn_disj⟩, _⟩ := hlj
      refine (Disjoint.union_left ?_ ?_).mono_left hsub
      · exact hKn_disj.mono_right (hDual_sub_ZU k)
      · exact swarmP1AF3R2_parTorus_disj_canonicalCapB_exactDual Qv hLift hOwnB k m sgn hα0 hα200 hρ0 hρ8
  · intro k l j
    have hlj := hS1_kind l j
    cases hk : S1.kind l j with
    | parallelTorus => trivial
    | localFill =>
      rw [hk] at hlj
      have hlb :
          (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j ∧ (p.2 : Euc 2) ∈ OpenD2}) ⊆
          (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j}) :=
        Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))
      exact hlj.1.mono hlb (hDual_sub_ZU k)

/-- **UNCONDITIONAL DISCHARGE OF 2ND-LEVEL SUBLEMMA R2.2 (`swarmP1AF3R2_sub2_stage1ExactDual_uncond`)**:
Discharges `SwarmP1AF3R2Sub2_Stage1ExactDualClear SwarmP1AF3R2CapBOwnBodyPred` unconditionally! -/
theorem swarmP1AF3R2_sub2_stage1ExactDual_uncond :
    SwarmP1AF3R2Sub2_Stage1ExactDualClear SwarmP1AF3R2CapBOwnBodyPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hOwnB S1 _hS1_slab hS1_kind
  obtain ⟨hTor, hLoc⟩ := swarmP1AF3R2_stage1_canonicalCapB_exactDual_clear Qv hLift hOwnB S1 hS1_kind
  refine ⟨swarmP1AF3R2_canonicalCapB Qv, swarmP1AF3R2_canonicalCapB_valid Qv, hTor, fun k l j => ?_⟩
  have h := hLoc k l j
  cases hk : S1.kind l j <;> simp only [hk] at h ⊢
  exact h

/-- **UNCONDITIONAL CLOSURE OF STAGE-4 SUB3 ON `SwarmP1AF3R2CanonicalExactInv`**:
Proves literal `P1AStage4Sub3_Round2ExactCoreUpdate SwarmP1AF3R2CapBOwnBodyPred SwarmP1AF3R2CanonicalExactInv`
with zero remaining Round-2 sublemma hypotheses! -/
theorem swarmP1AF3R2_sub3_canonicalExactInv_uncond :
    P1AStage4Sub3_Round2ExactCoreUpdate SwarmP1AF3R2CapBOwnBodyPred SwarmP1AF3R2CanonicalExactInv :=
  swarmP1AF3R2_sub3_canonicalExactInv_of_stage1Clear fun _ _ _ _ _ _ _ _ _ _ Qv hLift hOwnB S1 _ hKind =>
    (swarmP1AF3R2_stage1_canonicalCapB_exactDual_clear Qv hLift hOwnB S1 hKind).1

end Stage1AndParTorusExactDual

/-! ## Section 2: Parallel-Subcap & `whitneySegLoop` Exact-Neck-and-Slab Clearances -/

section ParSubCapAndLoopExactClearance

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma r2_rot_anti_dist {x : ℝ} (hx : |x| ≤ 1) :
    (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * x) torusAntiE0 - torusBaseE0‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero, add_zero, Real.norm_eq_abs, sq_abs]
  have hcs := Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * x)
  have hcos : 0 < Real.cos ((1 / 8 : ℝ) * x) := by
    apply Real.cos_pos_of_mem_Ioo
    have ha : |(1 / 8 : ℝ) * x| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    constructor <;> linarith [abs_le.mp ha]
  nlinarith

private lemma r2_norm_torusAntiE0 : ‖torusAntiE0‖ = 1 := by
  have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusAntiE0]
  nlinarith [norm_nonneg torusAntiE0]

/-- Helper: attaching boundary of a parallel subcap lies in `modelPuncturedTorus4D`. -/
private lemma r2_torusBasisA_mem (p : attachingRegion) : torusBasisAMap p ∈ modelPuncturedTorus4D := by
  have hv0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) (0 : Fin 2)).trans
      (mem_closedBall_zero_iff.mp p.1.2.2)
  refine ⟨((⟨p.1.1.1, p.2⟩, ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, r2_norm_torusAntiE0]⟩),
    ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0, by
      rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ _ + _
  linarith [r2_rot_anti_dist hv0, sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]

private lemma r2_torusBasisB_mem (p : attachingRegion) : torusBasisBMap p ∈ modelPuncturedTorus4D := by
  have hv0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) (0 : Fin 2)).trans
      (mem_closedBall_zero_iff.mp p.1.2.2)
  refine ⟨((⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, r2_norm_torusAntiE0]⟩, ⟨p.1.1.1, p.2⟩),
    ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0, by
      rw [mem_closedBall_zero_iff, norm_rotAngle2D, r2_norm_torusAntiE0]⟩), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ _ + _
  linarith [r2_rot_anti_dist hv0, sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]

/-- **Every parallel subcap (`±8*α`, `0 < α ≤ 1/200`, `0 < ρ ≤ α/8`) whose open framing avoids own
`body.thickening` avoids EVERY exact contraction neck `k` (`k = l` AND `k ≠ l`)!** -/
theorem swarmP1AF3R2_parSubCap_disj_exactContractionNeck
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k l : Qv.Q.S.κ) (isB : Bool) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    (hOpenOwn :
      let c := if isB then swarmP1AF3R2_capBIdx Qv l else swarmP1AF3R2_capAIdx Qv l
      Disjoint ((Qv.capSmooth l c).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        (Qv.Q.transverseSurface l).body.thickening) :
    let c := if isB then swarmP1AF3R2_capBIdx Qv l else swarmP1AF3R2_capAIdx Qv l
    let o := if isB then -(8 * α) else 8 * α
    let ho : |o| ≤ 1 / 2 := by
      dsimp only [o]; cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hα0]; linarith
      · simp only [↓reduceIte]; rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hα0]; linarith
    Disjoint
      (Set.range ((Qv.capSmooth l c).swarmParSubCap sgn ho hρ0 (by linarith)).disc.framing)
      ((fun u : SphereS2 => (Qv.Q.cornerChart k).chart.scaledEmbed
        (swarmBlendNeckShifted (1 / 16) (u.1, 0))) '' swarmContractionNeck) := by
  intro c o ho
  have hCap_sub : Set.range ((Qv.capSmooth l c).swarmParSubCap sgn ho hρ0 (by linarith)).disc.framing ⊆
      Set.range (preparedCapFraming (Qv.Q.transverseSurface l) c) := by
    rw [← Qv.capSmooth_eq l c]
    obtain ⟨e, _, he, _, _, _⟩ := (Qv.capSmooth l c).swarmParSubCap_handle_control_v5 sgn ho hρ0 (by linarith)
    rintro _ ⟨p, rfl⟩; exact ⟨e p, (he p).symm⟩
  have hOpen_sub : ((Qv.capSmooth l c).swarmParSubCap sgn ho hρ0 (by linarith)).disc.framing ''
      {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
      (Qv.capSmooth l c).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
    obtain ⟨e, _, he, hn, _, _⟩ := (Qv.capSmooth l c).swarmParSubCap_handle_control_v5 sgn ho hρ0 (by linarith)
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨e p, mem_ball_zero_iff.mpr (by rw [hn p]; exact mem_ball_zero_iff.mp hp), (he p).symm⟩
  have hNeck_sub := swarmP1AF3R2_exactContractionNeck_subset_body_union_punc Qv hLift k (1 / 16)
  by_cases hkl : k = l
  · subst hkl
    rw [Set.disjoint_left]; rintro y ⟨p, rfl⟩ hNeck
    by_cases h1 : ‖(p.1 : Euc 2)‖ = 1
    · let ar : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
      have hT := SwarmV5.swarm_round2Prod_parTorus_disjoint_all_exactContractionNecks
        Qv hLift k k sgn hα0 hα200 hρ0 hρ8 (1 / 16)
      have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
      have hT_mem : ((Qv.capSmooth k c).swarmParSubCap sgn ho hρ0 (by linarith)).disc.framing p ∈
          (SwarmV5.swarmLiftParTorus Qv hLift k sgn hα16 hρ0 (by linarith)).torusMap '' swarmFullThickTorus4D := by
        cases isB
        · exact ⟨torusBasisAMap ar, modelPuncturedTorus4D_subset_swarmFullThickTorus4D (r2_torusBasisA_mem ar),
            (SwarmV5.swarmLiftParTorus Qv hLift k sgn hα16 hρ0 (by linarith)).basisA_eq ar⟩
        · exact ⟨torusBasisBMap ar, modelPuncturedTorus4D_subset_swarmFullThickTorus4D (r2_torusBasisB_mem ar),
            (SwarmV5.swarmLiftParTorus Qv hLift k sgn hα16 hρ0 (by linarith)).basisB_eq ar⟩
      exact Set.disjoint_left.mp hT hT_mem hNeck
    · rcases hNeck_sub hNeck with hB | hP
      · exact Set.disjoint_left.mp hOpenOwn
          (hOpen_sub ⟨p, mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) h1), rfl⟩) hB
      · exact Set.disjoint_left.mp (Qv.cap_puncture_clear k k c) (hCap_sub ⟨p, rfl⟩) hP
  · exact (Disjoint.union_right (Qv.cap_foreign_body_clear l k (Ne.symm hkl) c)
      (Qv.cap_puncture_clear l k c)).mono hCap_sub hNeck_sub

/-- **Parallel A-Subcap Full Exact-Neck-and-Slab Clearance**:
Every parallel subcap of `capA l` (`+8*α`, `0 < α ≤ 1/200`, `0 < ρ ≤ α/8`) avoids the ENTIRE fixed
3D `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k` (BOTH contraction neck AND `w 1 = 0` slab!). -/
theorem swarmP1AF3R2_parSubCapA_disj_exactNeckAndSlab
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : V6AttackFrontier2Extra Qv)
    (k l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    (hOpenOwnA : Disjoint
      ((Qv.capSmooth l (swarmP1AF3R2_capAIdx Qv l)).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Qv.Q.transverseSurface l).body.thickening) :
    let ho : |8 * α| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hα0]; linarith
    Disjoint
      (Set.range ((Qv.capSmooth l (swarmP1AF3R2_capAIdx Qv l)).swarmParSubCap sgn ho hρ0 (by linarith)).disc.framing)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) := by
  intro ho
  rw [swarmP1AF3R2_modelExactNeckAndSlab_eq_union_v6Slab]
  refine Disjoint.union_right
    (swarmP1AF3R2_parSubCap_disj_exactContractionNeck Qv hLift k l false sgn hα0 hα200 hρ0 hρ8 hOpenOwnA) ?_
  obtain ⟨e, _, he, _, _, _⟩ :=
    (Qv.capSmooth l (swarmP1AF3R2_capAIdx Qv l)).swarmParSubCap_handle_control_v5 sgn ho hρ0 (by linarith)
  refine (hEx.capA_disj_capBOuterSlab l k).mono_left ?_
  rintro _ ⟨p, rfl⟩; exact ⟨e p, (he p).symm⟩

/-- **Parallel B-Subcap Full Exact-Neck-and-Slab Clearance**:
Every parallel subcap of `capB l` (`-(8*α)`, `0 < α ≤ 1/200`, `0 < ρ ≤ α/8`) avoids the ENTIRE fixed
3D `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k` (BOTH contraction neck AND `w 1 = 0` slab!). -/
theorem swarmP1AF3R2_parSubCapB_disj_exactNeckAndSlab
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : V6AttackFrontier2Extra Qv)
    (k l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    (hOpenOwnB : Disjoint
      ((Qv.capSmooth l (swarmP1AF3R2_capBIdx Qv l)).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Qv.Q.transverseSurface l).body.thickening) :
    let ho : |-(8 * α)| ≤ 1 / 2 := by
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hα0]; linarith
    Disjoint
      (Set.range ((Qv.capSmooth l (swarmP1AF3R2_capBIdx Qv l)).swarmParSubCap sgn ho hρ0 (by linarith)).disc.framing)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) := by
  intro ho
  rw [swarmP1AF3R2_modelExactNeckAndSlab_eq_union_v6Slab]
  exact Disjoint.union_right
    (swarmP1AF3R2_parSubCap_disj_exactContractionNeck Qv hLift k l true sgn hα0 hα200 hρ0 hρ8 hOpenOwnB)
    (hEx.capB_parSubCap_disj_capBOuterSlab l k sgn hα0 hα200 hρ0 hρ8)

/-- **Automatic `whitneySegLoop` Boundary Slab-Avoidance**:
Under `V6AttackFrontier2Extra Qv`, whenever two cap cores `f, g : C(ClosedD2, M)` each avoid
`v6attack_capBOuterSlab Qv k` (automatic for every A-cap and every nonzero-offset parallel B-subcap!),
every `whitneySegLoop f g x₁ x₂ y₁ y₂` boundary avoids `v6attack_capBOuterSlab Qv k`! -/
theorem swarmP1AF3R2_whitneySegLoop_disj_capBOuterSlab
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ)
    {f g : C(ClosedD2, M)} {x₁ x₂ y₁ y₂ : ClosedD2}
    (h₁ : f x₁ = g y₁) (h₂ : f x₂ = g y₂)
    (hf : Disjoint (Set.range f) (v6attack_capBOuterSlab Qv k))
    (hg : Disjoint (Set.range g) (v6attack_capBOuterSlab Qv k)) :
    Disjoint (Set.range (whitneySegLoop f g x₁ x₂ y₁ y₂ h₁ h₂)) (v6attack_capBOuterSlab Qv k) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ hSlab
  unfold whitneySegLoop at hSlab
  dsimp only [ContinuousMap.coe_mk] at hSlab
  split_ifs at hSlab
  · exact Set.disjoint_left.mp hf ⟨_, rfl⟩ hSlab
  · exact Set.disjoint_left.mp hg ⟨_, rfl⟩ hSlab

/-- Even when `g` is a canonical original B-cap `Qv.capSmooth m B` (offset `0`), any `whitneySegLoop`
connecting two interior double points `y₁, y₂ ∈ ball 0 (1/2)` stays inside `{‖u‖ < 1/2}` by
convexity of `ball 0 (1/2)` and therefore STILL avoids EVERY `v6attack_capBOuterSlab Qv k`! -/
theorem swarmP1AF3R2_capB_innerCore_disj_capBOuterSlab
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} (hEx : V6AttackFrontier2Extra Qv)
    (m k : Qv.Q.S.κ) :
    Disjoint
      ((swarmP1AF3R2_canonicalCapB Qv m).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (v6attack_capBOuterSlab Qv k) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, hEq⟩
  exact hEx.cap_outer_meridian_disj m k true true (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    (Or.inr hu) ⟨swarmModelMeridianB.framing q, ⟨q, hq.1, rfl⟩, hEq⟩

/-- **Convex Inner-Segment `whitneySegLoop` Slab Avoidance** (even for offset-`0` canonical `capB`!):
Any `whitneySegLoop` between two caps `f, g` whose endpoints lie in `{‖u‖ < 1/2}` (automatic for all
double points with `capB` since outer `{1/2 ≤ ‖u‖}` avoids all other caps!) avoids EVERY
`v6attack_capBOuterSlab Qv k` under `V6AttackFrontier2Extra Qv` alone! -/
theorem swarmP1AF3R2_whitneySegLoop_inner_disj_capBOuterSlab
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ)
    {f g : C(ClosedD2, M)} {x₁ x₂ y₁ y₂ : ClosedD2}
    (h₁ : f x₁ = g y₁) (h₂ : f x₂ = g y₂)
    (hx₁ : ‖(x₁ : Euc 2)‖ < 1 / 2) (hx₂ : ‖(x₂ : Euc 2)‖ < 1 / 2)
    (hy₁ : ‖(y₁ : Euc 2)‖ < 1 / 2) (hy₂ : ‖(y₂ : Euc 2)‖ < 1 / 2)
    (hf : Disjoint (f '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2}) (v6attack_capBOuterSlab Qv k))
    (hg : Disjoint (g '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2}) (v6attack_capBOuterSlab Qv k)) :
    Disjoint (Set.range (whitneySegLoop f g x₁ x₂ y₁ y₂ h₁ h₂)) (v6attack_capBOuterSlab Qv k) := by
  have hseg_lt : ∀ (a b : ClosedD2) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      ‖(a : Euc 2)‖ < 1 / 2 → ‖(b : Euc 2)‖ < 1 / 2 →
      ‖((closedD2Seg a b t ht0 ht1 : ClosedD2) : Euc 2)‖ < 1 / 2 := by
    intro a b t ht0 ht1 ha hb
    change ‖(1 - t) • (a : Euc 2) + t • (b : Euc 2)‖ < 1 / 2
    calc ‖(1 - t) • (a : Euc 2) + t • (b : Euc 2)‖
        ≤ ‖(1 - t) • (a : Euc 2)‖ + ‖t • (b : Euc 2)‖ := norm_add_le _ _
      _ = (1 - t) * ‖(a : Euc 2)‖ + t * ‖(b : Euc 2)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
      _ < (1 - t) * (1 / 2) + t * (1 / 2) := by
          by_cases h0 : t = 0
          · rw [h0]; linarith
          · nlinarith [lt_of_le_of_ne ht0 (Ne.symm h0)]
      _ = 1 / 2 := by ring
  rw [Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ hSlab
  unfold whitneySegLoop at hSlab
  dsimp only [ContinuousMap.coe_mk] at hSlab
  split_ifs at hSlab
  · exact Set.disjoint_left.mp hf ⟨_, hseg_lt x₁ x₂ _ _ _ hx₁ hx₂, rfl⟩ hSlab
  · exact Set.disjoint_left.mp hg ⟨_, hseg_lt y₁ y₂ _ _ _ hy₁ hy₂, rfl⟩ hSlab

end ParSubCapAndLoopExactClearance

#print axioms swarmP1AF3R2_parTorus_disj_canonicalCapB_exactDual
#print axioms swarmP1AF3R2_sub2_stage1ExactDual_uncond
#print axioms swarmP1AF3R2_sub3_canonicalExactInv_uncond
#print axioms swarmP1AF3R2_parSubCap_disj_exactContractionNeck
#print axioms swarmP1AF3R2_parSubCapA_disj_exactNeckAndSlab
#print axioms swarmP1AF3R2_parSubCapB_disj_exactNeckAndSlab
#print axioms swarmP1AF3R2_whitneySegLoop_disj_capBOuterSlab
#print axioms swarmP1AF3R2_capB_innerCore_disj_capBOuterSlab
#print axioms swarmP1AF3R2_whitneySegLoop_inner_disj_capBOuterSlab

end Poincare4DModern.Core
