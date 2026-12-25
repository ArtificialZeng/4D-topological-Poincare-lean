import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusRound2Prod_01A_ExactNeckContraction

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Obligation 2B — Module 01B: Exact-Slab Core-to-Framing Update & Bug-Free Two-Round Closer
(`BKKPR15_16Stage4_SwarmTorusRound2Prod_01B_ExactCoreUpdate`)

Completes the exact-neck replacement of AGY #33's `SwarmTwoRoundCoreUpdateData` (proved empty for
every non-clean Stage-1 handoff in Module `01A`):

1. **Unconditional Exact-Neck & Outer-Slab Clearance (`ExactContractionClearance`)**:
   - `swarm_round2Prod_modelMeridianB_w1Zero_fst_norm`: on the entire `w 1 = 0` normal slab
     (which contains `t • swarmContractionOffset s` for EVERY `t ∈ [0, 1]` and `s : Bool`!),
     `‖euc4FstCLM (swarmModelMeridianB.framing p)‖ = 63 / 64`.
   - `swarm_round2Prod_parTorus_disjoint_all_exactContractionNecks`: EVERY lifted parallel Clifford
     torus `swarmLiftParTorus Qv hLift l sgn α ρ` (`0 < α ≤ 1/200`, `0 < ρ ≤ α/8`) is
     unconditionally disjoint from EVERY contraction neck `k : Qv.Q.S.κ` (`k = l` AND `k ≠ l`!).
   - `swarm_round2Prod_parTorus_disjoint_all_capB_collarSlab`: EVERY lifted parallel Clifford torus
     (`0 < α ≤ 1/200`, `0 < ρ ≤ α/8`) is unconditionally disjoint from EVERY Round-2 B-cap outer
     half-collar `w 1 = 0` slab `{1/2 ≤ ‖p.1‖ ∧ p.2 1 = 0}` (`k = l` AND `k ≠ l`!).
   - `SmoothCap4D.exists_thinHalfCollar_slab_avoids_closed`: outer-half-collar-preserving normal
     thinning along the `w 1 = 0` slab: if closed `Z` avoids ONLY the outer half-collar slab
     `{1/2 ≤ ‖p.1‖ ∧ p.2 1 = 0}` and the 2D core `Set.range C.disc.core`, yields `C'` agreeing
     verbatim on `{1/2 ≤ ‖p.1‖}` whose ENTIRE `w 1 = 0` slab (hence BOTH contraction sheets
     `u ↦ C'.disc.framing (u, swarmContractionOffset s)`!) avoids `Z`!
2. **Satisfiable Exact Core-Update Closer (`ExactCoreUpdateCloser`)**:
   - `swarmRound2ExactDualCore Qv k M_B`: exact contraction neck + outer half-collar `w 1 = 0` slab
     + 2D core `Set.range M_B.disc.core`.
   - `SwarmRound2ExactCoreUpdateData S2`: corrected, satisfiable pure 2D core-level Round-2
     update interface (with `ofExistingTopCaps` single-round constructor).
   - `swarm_round2Prod_replaceTopCaps_and_exactContraction`: 2-pass exact-slab + top-cap normal
     thinning producing body-preserving `S2'`, thinned `M_B'`, and exact contraction spheres
     `D_round2` (via `exists_swarmRound2_exact_contraction_of_capB`) directly meeting every premise
     of hot `swarm_twoRound_torus_v4_canon_of_disjoint_spheres`!
   - `swarm_round2Prod_torus_v4_canon_of_exact_coreUpdate` and
     `swarm_round2Prod_torus_v4_canon_of_exact_punctured_resolution_direct`: zero-pre-budget,
     zero-vacuity master reductions discharging `P1AStage4TorusAttachments_v4_canon`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Exact-Neck & Outer-Slab Clearance + Slab-Preserving Half-Collar Thinning -/

section ExactContractionClearance

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Exact `w 1 = 0` normal slab inside `StandardHandle`, containing `t • swarmContractionOffset s`
for ALL `t ∈ [0, 1]` and `s : Bool`. -/
def swarmRound2W1ZeroSlab : Set StandardHandle :=
  {p : StandardHandle | (p.2 : Euc 2) 1 = 0}

lemma swarmRound2_contractionOffset_mem_w1ZeroSlab (u : ClosedD2) (s : Bool) :
    (u, swarmContractionOffset s) ∈ swarmRound2W1ZeroSlab := by
  change (swarmContractionOffset s : Euc 2) 1 = 0
  simp [swarmContractionOffset]

/-- On the entire `w 1 = 0` normal slab, `swarmModelMeridianB` has constant first-factor norm
`63 / 64` (strictly below `‖euc4FstCLM w‖ > 63 / 64` of EVERY parallel Clifford torus!). -/
lemma swarm_round2Prod_modelMeridianB_w1Zero_fst_norm
    (p : StandardHandle) (hw1 : (p.2 : Euc 2) 1 = 0) :
    ‖euc4FstCLM (swarmModelMeridianB.framing p)‖ = 63 / 64 := by
  change ‖euc4FstCLM (swarmMeridianBExt (handleToEuc4 p))‖ = 63 / 64
  unfold swarmMeridianBExt
  have hfst : euc4FstCLM (euc2ProdToEuc4 ((1 - (Real.cos ((euc4SndCLM (handleToEuc4 p)) 1 / 8) +
      Real.sin ((euc4SndCLM (handleToEuc4 p)) 1 / 8)) / 64) •
      rotAngle2D (swarmShiftAngle ((euc4SndCLM (handleToEuc4 p)) 0 / 8)) torusBaseE0,
      (1 - (Real.cos ((euc4SndCLM (handleToEuc4 p)) 1 / 8) -
      Real.sin ((euc4SndCLM (handleToEuc4 p)) 1 / 8)) / 64) •
      swarmDiskShift2D (-euc4FstCLM (handleToEuc4 p)))) =
      (1 - (Real.cos ((p.2 : Euc 2) 1 / 8) + Real.sin ((p.2 : Euc 2) 1 / 8)) / 64) •
        rotAngle2D (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) torusBaseE0 := by
    simp [handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [hfst, hw1, zero_div, Real.cos_zero, Real.sin_zero, norm_smul, norm_rotAngle2D,
    norm_torusBaseE0, mul_one, Real.norm_eq_abs]
  norm_num

/-- Every lifted parallel Clifford torus (`0 < α ≤ 1/200`, `0 < ρ ≤ α/8`) on ANY label `l` is
100% unconditionally disjoint from EVERY contraction neck `k` (both `k = l` AND `k ≠ l`!). -/
theorem swarm_round2Prod_parTorus_disjoint_all_exactContractionNecks
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    (k l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) (η_n : ℝ) :
    let hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
    let hρ32 : ρ ≤ 1 / 32 := by linarith
    Disjoint
      ((swarmLiftParTorus Qv hLift l sgn hα16 hρ0 hρ32).torusMap '' swarmFullThickTorus4D)
      ((fun u : SphereS2 => (Qv.Q.cornerChart k).chart.scaledEmbed
        (swarmBlendNeckShifted η_n (u.1, 0))) '' swarmContractionNeck) := by
  intro hα16 hρ32
  by_cases hkl : k = l
  · subst hkl
    exact swarmLiftParTorus_disjoint_lifted_contraction_neck Qv hLift k sgn hα0 hα hρ0 hρ η_n
  · have hT := (swarmLiftParTorus Qv hLift l sgn hα16 hρ0 hρ32).subset_body_union_puncture
    have hNeck_sub :
        ((fun u : SphereS2 => (Qv.Q.cornerChart k).chart.scaledEmbed
          (swarmBlendNeckShifted η_n (u.1, 0))) '' swarmContractionNeck) ⊆
        (Qv.Q.transverseSurface k).body.thickening ∪ Set.range (Qv.Q.torusPuncture k).framing := by
      rintro _ ⟨u, hu, rfl⟩
      rcases swarmBlendNeckShifted_core_mem_body_or_puncture η_n hu with hB | hP
      · left
        rw [hLift.body_thickening_eq k]
        exact ⟨_, hB, rfl⟩
      · right
        rcases hP with ⟨p, hp⟩
        refine ⟨p, ?_⟩
        rw [hLift.puncture_framing_eq k p, hp]
    have hBP : Disjoint
        ((Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing)
        ((Qv.Q.transverseSurface k).body.thickening ∪ Set.range (Qv.Q.torusPuncture k).framing) :=
      Disjoint.union_left
        (Disjoint.union_right (Qv.Q.body_pw (Ne.symm hkl))
          ((Qv.torusPuncture_foreign_clear k l hkl).mono_right subset_union_left).symm)
        (Qv.torusPuncture_foreign_clear l k (Ne.symm hkl))
    exact hBP.mono hT hNeck_sub

/-- Every lifted parallel Clifford torus (`0 < α ≤ 1/200`, `0 < ρ ≤ α/8`) on ANY label `l` is
100% unconditionally disjoint from EVERY Round-2 B-cap's outer half-collar `w 1 = 0` slab
`{1/2 ≤ ‖p.1‖ ∧ p.2 1 = 0}` at ANY label `k` (`k = l` AND `k ≠ l`!). -/
theorem swarm_round2Prod_parTorus_disjoint_all_capB_collarSlab
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    (k l : Qv.Q.S.κ)
    (M_B : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))))
    (hMB_collar : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p))
    (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) :
    let hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
    let hρ32 : ρ ≤ 1 / 32 := by linarith
    Disjoint
      ((swarmLiftParTorus Qv hLift l sgn hα16 hρ0 hρ32).torusMap '' swarmFullThickTorus4D)
      (M_B.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) := by
  intro hα16 hρ32
  by_cases hkl : k = l
  · subst hkl
    have hInj4 := (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨p, ⟨hp_half, hp_w1⟩, hEq⟩
    rw [hMB_collar p hp_half] at hEq
    change (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p) =
      (Qv.Q.cornerChart k).chart.scaledEmbed (swarmParTorusMap sgn α ρ z) at hEq
    have hm1 : swarmParTorusMap sgn α ρ z ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmParTorusMap_mem_ball2 sgn hα16 hρ0 hρ32 hz))
    have hm2 : swarmModelMeridianB.framing p ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩))
    have hpeq := hInj4 hm2 hm1 hEq
    have hgt := (swarmParTorusMap_norm_bounds sgn hα0 hα hρ0 hρ hz).2.2.2.2
    have h63 := swarm_round2Prod_modelMeridianB_w1Zero_fst_norm p hp_w1
    rw [hpeq] at h63
    linarith
  · have hT := (swarmLiftParTorus Qv hLift l sgn hα16 hρ0 hρ32).subset_body_union_puncture
    let jB : PreparedCapIndex (Qv.Q.transverseSurface k) :=
      Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
    have hSlab_sub :
        (M_B.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) ⊆
        Set.range (preparedCapFraming (Qv.Q.transverseSurface k) jB) := by
      rintro _ ⟨p, ⟨hp_half, _⟩, rfl⟩
      rw [hMB_collar p hp_half, ← Qv.capB_matches_model_collar k p hp_half]
      exact ⟨p, rfl⟩
    have hDisj : Disjoint
        ((Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing)
        (Set.range (preparedCapFraming (Qv.Q.transverseSurface k) jB)) :=
      Disjoint.union_left (Qv.cap_foreign_body_clear k l hkl jB).symm
        (Qv.cap_puncture_clear k l jB).symm
    exact hDisj.mono hT hSlab_sub

omit [SecondCountableTopology M] in
/-- **Slab-Preserving Outer-Half-Collar Normal Thinning (`SmoothCap4D.exists_thinHalfCollar_slab_avoids_closed`)**:
Given ANY `C : SmoothCap4D b` and ANY closed set `Z ⊆ M` disjoint from:
1. the outer half-collar `w 1 = 0` slab `C.disc.framing '' {p | 1/2 ≤ ‖p.1‖ ∧ p.2 1 = 0}`, AND
2. the 2D core `Set.range C.disc.core`,

produces a thinned `C' : SmoothCap4D b` agreeing verbatim with `C` on `{1/2 ≤ ‖p.1‖}` whose
**ENTIRE** `w 1 = 0` slab (hence BOTH contraction sheets `u ↦ C'.disc.framing (u, swarmContractionOffset s)`!)
avoids `Z`, even when `Z` intersects the outer half-collar away from `w 1 = 0` (such as EVERY
parallel Clifford torus!). -/
theorem SmoothCap4D.exists_thinHalfCollar_slab_avoids_closed
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {Z : Set M} (hZ_cl : IsClosed Z)
    (hcollar_slab_disj : Disjoint
      (C.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) Z)
    (hcore_disj : Disjoint (Set.range C.disc.core) Z) :
    ∃ C' : SmoothCap4D b,
      (∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → C'.disc.framing p = C.disc.framing p) ∧
      Disjoint (C'.disc.framing '' swarmRound2W1ZeroSlab) Z ∧
      (∀ s : Bool, Disjoint (Set.range fun u : ClosedD2 => C'.disc.framing (u, swarmContractionOffset s)) Z) ∧
      Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      C'.disc.doublePoints = C.disc.doublePoints := by
  let S : Set StandardHandle := C.disc.framing ⁻¹' Z ∩ swarmRound2W1ZeroSlab
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hSlab_cl : IsClosed swarmRound2W1ZeroSlab :=
    isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_snd)) continuous_const
  have hS_cpt : IsCompact S := ((hZ_cl.preimage C.disc.framing.continuous).inter hSlab_cl).isCompact
  have hSheet_of_slab : ∀ (C' : SmoothCap4D b),
      Disjoint (C'.disc.framing '' swarmRound2W1ZeroSlab) Z →
      ∀ s : Bool, Disjoint (Set.range fun u : ClosedD2 => C'.disc.framing (u, swarmContractionOffset s)) Z :=
    fun C' hDisj s => hDisj.mono_left (by
      rintro _ ⟨u, hu⟩
      exact ⟨(u, swarmContractionOffset s), swarmRound2_contractionOffset_mem_w1ZeroSlab u s, hu⟩)
  by_cases hS_ne : S.Nonempty
  · have hcont_u : Continuous (fun p : StandardHandle => ‖(p.1 : Euc 2)‖) :=
      (continuous_subtype_val.comp continuous_fst).norm
    have hcont_v : Continuous (fun p : StandardHandle => ‖(p.2 : Euc 2)‖) :=
      (continuous_subtype_val.comp continuous_snd).norm
    obtain ⟨pu, hpu, hpu_max⟩ := hS_cpt.exists_isMaxOn hS_ne hcont_u.continuousOn
    obtain ⟨pv, hpv, hpv_min⟩ := hS_cpt.exists_isMinOn hS_ne hcont_v.continuousOn
    have hpu_lt : ‖(pu.1 : Euc 2)‖ < 1 / 2 := lt_of_not_ge fun hge =>
      Set.disjoint_left.mp hcollar_slab_disj ⟨pu, ⟨hge, hpu.2⟩, rfl⟩ hpu.1
    have hpv_pos : 0 < ‖(pv.2 : Euc 2)‖ := by
      refine lt_of_le_of_ne (norm_nonneg _) fun heq => ?_
      have hv0 : (pv.2 : Euc 2) = 0 := norm_eq_zero.mp heq.symm
      have hpv_eq : pv = (pv.1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
        Prod.ext rfl (Subtype.ext hv0)
      have hmem : C.disc.framing pv ∈ Set.range C.disc.core := by
        rw [hpv_eq]; exact ⟨pv.1, rfl⟩
      exact Set.disjoint_left.mp hcore_disj hmem hpv.1
    let a : ℝ := max (1 / 4) ((‖(pu.1 : Euc 2)‖ + 1 / 2) / 2)
    have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have ha1 : a < 1 / 2 := max_lt (by norm_num) (by linarith)
    have hpu_lt_a : ‖(pu.1 : Euc 2)‖ < a := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    let ρ : ℝ := min 1 (‖(pv.2 : Euc 2)‖ / 2)
    have hρ0 : 0 < ρ := lt_min one_pos (half_pos hpv_pos)
    have hρ1 : ρ ≤ 1 := min_le_left _ _
    have hρ_lt_pv : ρ < ‖(pv.2 : Euc 2)‖ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    let C' := C.thinHalfCollar hρ0 hρ1 ha0 ha1
    have hDisj_slab : Disjoint (C'.disc.framing '' swarmRound2W1ZeroSlab) Z := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, hp_slab, rfl⟩ hpZ
      let s : ℝ := thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖)
      have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
      let q : StandardHandle := (p.1, ⟨s • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
      have hq_slab : q ∈ swarmRound2W1ZeroSlab := by
        change (s • (p.2 : Euc 2)) 1 = 0
        have hp1 : (p.2 : Euc 2) 1 = 0 := hp_slab
        simp [PiLp.smul_apply, hp1]
      have hqS : q ∈ S := ⟨hpZ, hq_slab⟩
      by_cases hpu_case : a ≤ ‖(p.1 : Euc 2)‖
      · have hle : ‖(q.1 : Euc 2)‖ ≤ ‖(pu.1 : Euc 2)‖ := hpu_max hqS
        change ‖(p.1 : Euc 2)‖ ≤ ‖(pu.1 : Euc 2)‖ at hle
        linarith
      · push Not at hpu_case
        have hs_eq : s = ρ := thinNormalScale_eq_rho (by linarith : 2 * a < 1) (by linarith)
        have hge : ‖(pv.2 : Euc 2)‖ ≤ ‖(q.2 : Euc 2)‖ := hpv_min hqS
        have hqn : ‖(q.2 : Euc 2)‖ ≤ ρ := by
          change ‖s • (p.2 : Euc 2)‖ ≤ ρ
          rw [hs_eq, norm_smul, Real.norm_of_nonneg hρ0.le]
          exact mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp p.2.2)
        linarith
    exact ⟨C', C.thinHalfCollar_eq_of_half hρ0 hρ1 ha0 ha1, hDisj_slab,
      hSheet_of_slab C' hDisj_slab,
      C.thinHalfCollar_range_subset hρ0 hρ1 ha0 ha1,
      C.thinHalfCollar_core_eq hρ0 hρ1 ha0 ha1,
      C.thinHalfCollar_doublePoints_eq hρ0 hρ1 ha0 ha1⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hS_ne
    have hDisj_slab : Disjoint (C.disc.framing '' swarmRound2W1ZeroSlab) Z := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, hp_slab, rfl⟩ hpZ
      have : p ∈ S := ⟨hpZ, hp_slab⟩
      rw [hS_ne] at this; exact this
    exact ⟨C, fun _ _ => rfl, hDisj_slab, hSheet_of_slab C hDisj_slab, Subset.rfl, fun _ => rfl, rfl⟩

end ExactContractionClearance

/-! ## Section 2: Exact Core-Update Data, Two-Pass Exact Contraction & Bug-Free Closer -/

section ExactCoreUpdateCloser

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Exact Round-2 dual core obstacle for a candidate B-cap `M_B` at label `k`:
the fixed `η = 1/16` contraction neck core, PLUS the outer half-collar `w 1 = 0` slab of `M_B`,
PLUS the 2D core `Set.range M_B.disc.core`. Unlike `Qv.swarmClosedTorusCarrier k ∪ halfCol`, every
lifted parallel Clifford torus `swarmLiftParTorus` automatically avoids the neck and outer slab! -/
def swarmRound2ExactDualCore
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P) (k : Qv.Q.S.κ)
    (M_B : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)))) : Set M :=
  ((fun u : SphereS2 => (Qv.Q.cornerChart k).chart.scaledEmbed
    (swarmBlendNeckShifted (1 / 16) (u.1, 0))) '' swarmContractionNeck) ∪
  (M_B.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) ∪
  Set.range M_B.disc.core

/-- **Corrected, Satisfiable Pure 2D Core-Level Round-2 Update Package (`SwarmRound2ExactCoreUpdateData`)**:
Direct bug-free replacement of AGY #33's `SwarmTwoRoundCoreUpdateData` (which was proved empty in
Module `01A` whenever `S1` has any `.parallelTorus` puncture!). Requires ONLY avoidance of
`swarmRound2ExactDualCore Qv k (M_B k)` — which is satisfied by every lifted parallel Clifford torus
on its neck + outer slab and requires ONLY pure 2D core separation against `Set.range (M_B k).disc.core`! -/
structure SwarmRound2ExactCoreUpdateData
    {η η_branch η_capB : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift}
    (S2 : SwarmTorusStage2BranchHandoff S1 η_branch) where
  AA' : ∀ k j (r : Fin (S2.GA k j).stage.toThickened.genus),
    SmoothCap4D ((S2.GA k j).stage.toThickened.basisA r)
  AB' : ∀ k j (r : Fin (S2.GA k j).stage.toThickened.genus),
    SmoothCap4D ((S2.GA k j).stage.toThickened.basisB r)
  BA' : ∀ k j (r : Fin (S2.GB k j).stage.toThickened.genus),
    SmoothCap4D ((S2.GB k j).stage.toThickened.basisA r)
  BB' : ∀ k j (r : Fin (S2.GB k j).stage.toThickened.genus),
    SmoothCap4D ((S2.GB k j).stage.toThickened.basisB r)
  hFinAA : ∀ k j r, (AA' k j r).disc.doublePoints.Finite
  hFinAB : ∀ k j r, (AB' k j r).disc.doublePoints.Finite
  hFinBA : ∀ k j r, (BA' k j r).disc.doublePoints.Finite
  hFinBB : ∀ k j r, (BB' k j r).disc.doublePoints.Finite
  hOwnBranch : ∀ k j,
    let ownA := (S1.T k).stage.toThickened.thickening ∪ (S2.GA k j).bodyCarrier
    let ownB := (S1.T k).stage.toThickened.thickening ∪ (S2.GB k j).bodyCarrier
    (∀ r, Disjoint (swarmTwoRoundOpenCap (AA' k j r)) ownA) ∧
    (∀ r, Disjoint (swarmTwoRoundOpenCap (AB' k j r)) ownA) ∧
    (∀ r, Disjoint (swarmTwoRoundOpenCap (BA' k j r)) ownB) ∧
    (∀ r, Disjoint (swarmTwoRoundOpenCap (BB' k j r)) ownB)
  hOtherOwnBranchCore : ∀ k j,
    let otherA := (⋃ j' : {j' // j' ≠ j}, (S2.GA k j'.1).bodyCarrier) ∪
      (⋃ j', (S2.GB k j').bodyCarrier)
    let otherB := (⋃ j', (S2.GA k j').bodyCarrier) ∪
      (⋃ j' : {j' // j' ≠ j}, (S2.GB k j'.1).bodyCarrier)
    (∀ r, Disjoint (Set.range (AA' k j r).disc.core) otherA) ∧
    (∀ r, Disjoint (Set.range (AB' k j r).disc.core) otherA) ∧
    (∀ r, Disjoint (Set.range (BA' k j r).disc.core) otherB) ∧
    (∀ r, Disjoint (Set.range (BB' k j r).disc.core) otherB)
  hForeignBodyCore : ∀ k m, m ≠ k → ∀ j,
    let bodyM := (S1.T m).stage.toThickened.thickening ∪
      (⋃ j', (S2.GA m j').bodyCarrier) ∪ (⋃ j', (S2.GB m j').bodyCarrier)
    (∀ r, Disjoint (Set.range (AA' k j r).disc.core) bodyM) ∧
    (∀ r, Disjoint (Set.range (AB' k j r).disc.core) bodyM) ∧
    (∀ r, Disjoint (Set.range (BA' k j r).disc.core) bodyM) ∧
    (∀ r, Disjoint (Set.range (BB' k j r).disc.core) bodyM)
  hOwnCollarCore : ∀ k j,
    let ownC := (Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf
    (∀ r, Disjoint (Set.range (AA' k j r).disc.core) ownC) ∧
    (∀ r, Disjoint (Set.range (AB' k j r).disc.core) ownC) ∧
    (∀ r, Disjoint (Set.range (BA' k j r).disc.core) ownC) ∧
    (∀ r, Disjoint (Set.range (BB' k j r).disc.core) ownC)
  hForeignCollarCore : ∀ k m, m ≠ k → ∀ j,
    let forC := Set.range (Qv.Q.S.outerCollar m).collarMap
    (∀ r, Disjoint (Set.range (AA' k j r).disc.core) forC) ∧
    (∀ r, Disjoint (Set.range (AB' k j r).disc.core) forC) ∧
    (∀ r, Disjoint (Set.range (BA' k j r).disc.core) forC) ∧
    (∀ r, Disjoint (Set.range (BB' k j r).disc.core) forC)
  hSmallA : ∀ k j,
    HasControlDiameter r η_branch
      ((S2.GA k j).bodyCarrier ∪
        ((⋃ r, swarmTwoRoundOpenCap (AA' k j r)) ∪ (⋃ r, swarmTwoRoundOpenCap (AB' k j r))))
  hSmallB : ∀ k j,
    HasControlDiameter r η_branch
      ((S2.GB k j).bodyCarrier ∪
        ((⋃ r, swarmTwoRoundOpenCap (BA' k j r)) ∪ (⋃ r, swarmTwoRoundOpenCap (BB' k j r))))
  M_B : ∀ k : Qv.Q.S.κ, SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
    (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)))
  hMB_collar : ∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
    (M_B k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)
  hMB_small : ∀ k, HasControlDiameter r η_capB (Set.range (M_B k).disc.framing)
  hMB_collar_core : ∀ k l : Qv.Q.S.κ,
    Disjoint (Set.range (M_B k).disc.core) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hMB_whitney_core : ∀ k l : Qv.Q.S.κ,
    Disjoint (Set.range (M_B k).disc.core) (Set.range (Qv.Q.S.whitney l).core)
  /-- Stage-1 tori avoid the exact dual core (contraction neck + outer `w 1 = 0` slab + `M_B` core). -/
  hTor_clear_exact : ∀ k l j,
    Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (swarmRound2ExactDualCore Qv k (M_B k))
  /-- Stage-2 bodies avoid the exact dual core. -/
  hS2Body_clear_exact : ∀ k l j,
    Disjoint (S2.GA l j).bodyCarrier (swarmRound2ExactDualCore Qv k (M_B k)) ∧
    Disjoint (S2.GB l j).bodyCarrier (swarmRound2ExactDualCore Qv k (M_B k))
  /-- Pure 2D core-to-exact-dual-core separation for updated Stage-2 top caps. -/
  hTopCore_clear_exact : ∀ k l j,
    let dualCore := swarmRound2ExactDualCore Qv k (M_B k)
    (∀ r, Disjoint (Set.range (AA' l j r).disc.core) dualCore) ∧
    (∀ r, Disjoint (Set.range (AB' l j r).disc.core) dualCore) ∧
    (∀ r, Disjoint (Set.range (BA' l j r).disc.core) dualCore) ∧
    (∀ r, Disjoint (Set.range (BB' l j r).disc.core) dualCore)

omit [SecondCountableTopology M] in
private lemma r2p01b_height1_carrier_sub {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (G : SmoothModelGrope4D b 1) : G.carrier ⊆ G.bodyCarrier ∪ G.openCapsCarrier := by
  rintro y (hyB | (hA | hB))
  · exact Or.inl hyB
  · rcases Set.mem_iUnion.mp hA with ⟨l, p, rfl⟩
    by_cases hp : (p.1 : Euc 2) ∈ OpenD2
    · exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨l, ⟨p, hp, rfl⟩⟩))
    · have hpn : ‖(p.1 : Euc 2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
          (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
      let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hpn⟩
      exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, ⟨q, ((G.childA l).disc.agrees_boundary q).symm⟩⟩)))
  · rcases Set.mem_iUnion.mp hB with ⟨l, p, rfl⟩
    by_cases hp : (p.1 : Euc 2) ∈ OpenD2
    · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨l, ⟨p, hp, rfl⟩⟩))
    · have hpn : ‖(p.1 : Euc 2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
          (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
      let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hpn⟩
      exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, ⟨q, ((G.childB l).disc.agrees_boundary q).symm⟩⟩))

/-- **Exact Two-Pass Slab-and-Top-Cap Normal Thinning Closer
(`swarm_round2Prod_replaceTopCaps_and_exactContraction`)**:
Upgrades ANY `U : SwarmRound2ExactCoreUpdateData S2` to:
1. Body-preserving `S2' : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill)`,
2. Exact-slab-thinned Round-2 B-caps `M_B' k`, AND
3. Exact contraction spheres `D_round2 k : SwarmGuideContractionSphere Qv k (swarmGuideDualCoreRadius η_fill)`
   (built via `exists_swarmRound2_exact_contraction_of_capB`) whose 2D cores are **literally**
   `swarmRound2ExactSphereCore Qv k (M_B' k)` and are 100% disjoint from ALL Stage-1 tori and
   ALL Stage-2 carriers `(S2'.GA/GB l j).carrier`! -/
theorem swarm_round2Prod_replaceTopCaps_and_exactContraction
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift}
    (S2 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill))
    (U : SwarmRound2ExactCoreUpdateData
      (η_branch := swarmGuidePieceRadius η_fill)
      (η_capB := chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega)) S2) :
    ∃ (S2' : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill))
      (M_B' : ∀ k : Qv.Q.S.κ, SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
        (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))))
      (D_round2 : ∀ k : Qv.Q.S.κ, SwarmGuideContractionSphere Qv k (swarmGuideDualCoreRadius η_fill)),
      (∀ k j, (S2'.GA k j).bodyCarrier = (S2.GA k j).bodyCarrier) ∧
      (∀ k j, (S2'.GB k j).bodyCarrier = (S2.GB k j).bodyCarrier) ∧
      (∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
        (M_B' k).disc.framing p =
          (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)) ∧
      (∀ k, Set.range (M_B' k).disc.framing ⊆ Set.range (U.M_B k).disc.framing) ∧
      (∀ k, Set.range (D_round2 k).sphere.core = swarmRound2ExactSphereCore Qv k (M_B' k)) ∧
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (Set.range (D_round2 k).sphere.core)) ∧
      (∀ k l,
        (∀ j, Disjoint (S2'.GA l j).carrier (Set.range (D_round2 k).sphere.core)) ∧
        (∀ j, Disjoint (S2'.GB l j).carrier (Set.range (D_round2 k).sphere.core))) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hObs := swarm_twoRound_candidate_grope_lf_and_closed S1 S2 U.AA' U.AB' U.BA' U.BB'
    U.hSmallA U.hSmallB
  let bodyK (k : Qv.Q.S.κ) : Set M :=
    (S1.T k).stage.toThickened.thickening ∪
      (⋃ j, (S2.GA k j).bodyCarrier) ∪ (⋃ j, (S2.GB k j).bodyCarrier)
  let Z_col : Set M := ⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap
  let Z_w : Set M := ⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.whitney l).core
  let Z_tor : Set M := ⋃ l, ⋃ j, (S1.t l).torusMap j '' modelPuncturedTorus4D
  let Z_s2b : Set M := ⋃ l, (⋃ j, (S2.GA l j).bodyCarrier) ∪ (⋃ j, (S2.GB l j).bodyCarrier)
  let Z_tc : Set M := ⋃ l,
    (⋃ j, (⋃ r, Set.range (U.AA' l j r).disc.core) ∪ (⋃ r, Set.range (U.AB' l j r).disc.core)) ∪
    (⋃ j, (⋃ r, Set.range (U.BA' l j r).disc.core) ∪ (⋃ r, Set.range (U.BB' l j r).disc.core))
  let Z_pass1 : Set M := (Z_col ∪ Z_w) ∪ (Z_tor ∪ Z_s2b ∪ Z_tc)
  have hZ_pass1_cl : IsClosed Z_pass1 :=
    ((swarm_twoRound_isClosed_allOuterCollars Qv).union
      (swarm_twoRound_isClosed_allWhitneyCores Qv)).union
      ((hObs.2.2.1.union hObs.2.2.2.1).union hObs.2.2.2.2)
  -- Pass 1: Slab-preserving half-collar thinning on every `U.M_B k` so BOTH contraction sheets avoid `Z_pass1`!
  have hThinMB (k : Qv.Q.S.κ) :
      ∃ C' : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
        (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))),
        (∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
          C'.disc.framing p = (U.M_B k).disc.framing p) ∧
        (∀ s : Bool, Disjoint (Set.range fun u : ClosedD2 => C'.disc.framing (u, swarmContractionOffset s)) Z_pass1) ∧
        Set.range C'.disc.framing ⊆ Set.range (U.M_B k).disc.framing := by
    have hHalfSlab : Disjoint ((U.M_B k).disc.framing ''
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) Z_pass1 := by
      refine Disjoint.union_right
        ((swarm_twoRound_capB_collar_clear_collars_whitney Qv k (U.M_B k) (U.hMB_collar k)).mono_left
          (Set.image_mono (by exact fun _ hp => hp.1))) ?_
      refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
      · exact disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun j =>
          ((U.hTor_clear_exact k l j).mono_right (subset_union_right.trans subset_union_left)).symm
      · exact disjoint_iUnion_right.mpr fun l => Disjoint.union_right
          (disjoint_iUnion_right.mpr fun j =>
            ((U.hS2Body_clear_exact k l j).1.mono_right
              (subset_union_right.trans subset_union_left)).symm)
          (disjoint_iUnion_right.mpr fun j =>
            ((U.hS2Body_clear_exact k l j).2.mono_right
              (subset_union_right.trans subset_union_left)).symm)
      · exact disjoint_iUnion_right.mpr fun l => Disjoint.union_right
          (disjoint_iUnion_right.mpr fun j => Disjoint.union_right
            (disjoint_iUnion_right.mpr fun r =>
              ((U.hTopCore_clear_exact k l j).1 r |>.mono_right
                (subset_union_right.trans subset_union_left)).symm)
            (disjoint_iUnion_right.mpr fun r =>
              ((U.hTopCore_clear_exact k l j).2.1 r |>.mono_right
                (subset_union_right.trans subset_union_left)).symm))
          (disjoint_iUnion_right.mpr fun j => Disjoint.union_right
            (disjoint_iUnion_right.mpr fun r =>
              ((U.hTopCore_clear_exact k l j).2.2.1 r |>.mono_right
                (subset_union_right.trans subset_union_left)).symm)
            (disjoint_iUnion_right.mpr fun r =>
              ((U.hTopCore_clear_exact k l j).2.2.2 r |>.mono_right
                (subset_union_right.trans subset_union_left)).symm))
    have hCore : Disjoint (Set.range (U.M_B k).disc.core) Z_pass1 := by
      refine Disjoint.union_right
        (Disjoint.union_right
          (disjoint_iUnion_right.mpr (U.hMB_collar_core k))
          (disjoint_iUnion_right.mpr (U.hMB_whitney_core k)))
        (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_)
      · exact disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun j =>
          ((U.hTor_clear_exact k l j).mono_right subset_union_right).symm
      · exact disjoint_iUnion_right.mpr fun l => Disjoint.union_right
          (disjoint_iUnion_right.mpr fun j =>
            ((U.hS2Body_clear_exact k l j).1.mono_right subset_union_right).symm)
          (disjoint_iUnion_right.mpr fun j =>
            ((U.hS2Body_clear_exact k l j).2.mono_right subset_union_right).symm)
      · exact disjoint_iUnion_right.mpr fun l => Disjoint.union_right
          (disjoint_iUnion_right.mpr fun j => Disjoint.union_right
            (disjoint_iUnion_right.mpr fun r =>
              ((U.hTopCore_clear_exact k l j).1 r |>.mono_right subset_union_right).symm)
            (disjoint_iUnion_right.mpr fun r =>
              ((U.hTopCore_clear_exact k l j).2.1 r |>.mono_right subset_union_right).symm))
          (disjoint_iUnion_right.mpr fun j => Disjoint.union_right
            (disjoint_iUnion_right.mpr fun r =>
              ((U.hTopCore_clear_exact k l j).2.2.1 r |>.mono_right subset_union_right).symm)
            (disjoint_iUnion_right.mpr fun r =>
              ((U.hTopCore_clear_exact k l j).2.2.2 r |>.mono_right subset_union_right).symm))
    obtain ⟨C', hc_eq, -, hsheets, hsub, -, -⟩ :=
      (U.M_B k).exists_thinHalfCollar_slab_avoids_closed hZ_pass1_cl hHalfSlab hCore
    exact ⟨C', hc_eq, hsheets, hsub⟩
  choose M_B' hMB'_half hMB'_sheets hMB'_sub using hThinMB
  have hMB'_collar : ∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      (M_B' k).disc.framing p =
        (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p) :=
    fun k p hp => (hMB'_half k p hp).trans (U.hMB_collar k p hp)
  have hMB'_small (k : Qv.Q.S.κ) :
      HasControlDiameter r (chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega))
        (Set.range (M_B' k).disc.framing) :=
    (U.hMB_small k).mono (hMB'_sub k)
  have hChart_small : ∀ t, stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega) t := fun t =>
    (stage4PieceRadius_le_fill (stage4TwoRoundEta_v4 η_fill) t).trans
      ((swarmTorusTwoRoundChainBudget η_fill t).trans (by
        unfold swarmGuideDualCoreRadius swarmGuidePieceRadius
        exact le_rfl))
  -- Build exact-core Round-2 contraction spheres `D_round2 k` directly from `M_B' k`!
  have hBuildD (k : Qv.Q.S.κ) :
      ∃ D : SwarmGuideContractionSphere Qv k (swarmGuideDualCoreRadius η_fill),
        Set.range D.sphere.core = swarmRound2ExactSphereCore Qv k (M_B' k) := by
    obtain ⟨D, -, -, hEq⟩ := exists_swarmRound2_exact_contraction_of_capB Qv hLift k (M_B' k)
      (hMB'_collar k)
      (fun s l => (hMB'_sheets k s).mono_right fun _ hy =>
        Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l, hy⟩)))
      (fun s l => (hMB'_sheets k s).mono_right fun _ hy =>
        Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hy⟩)))
      (hMB'_small k) hChart_small
    exact ⟨D, hEq⟩
  choose D_round2 hD_eq using hBuildD
  -- Exact closed union of all Round-2 contraction sphere cores!
  let Z_dualAll : Set M := ⋃ m : Qv.Q.S.κ, Set.range (D_round2 m).sphere.core
  have hZ_dualAll_cl : IsClosed Z_dualAll := by
    have hD_lf : LocallyFinite (fun m => Set.range (D_round2 m).sphere.core) :=
      (swarmGuide_contraction_lf Qv D_round2).subset fun m => (D_round2 m).sphere.range_core_subset
    have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    exact hD_lf.isClosed_iUnion fun m => (isCompact_range (D_round2 m).sphere.core.continuous).isClosed
  have hOwnCol_cl (k : Qv.Q.S.κ) :
      IsClosed ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) := by
    have hHalf_cpt : IsCompact (outerCollarClosedHalf : Set outerCollarAnnulus) := by
      have hAnn_cl : IsClosed (outerCollarAnnulus : Set StandardHandle) :=
        isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
      let : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnn_cl.isCompact
      exact (isClosed_le continuous_const
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm)).isCompact
    exact (hHalf_cpt.image (Qv.Q.S.outerCollar k).isEmbedding.continuous).isClosed
  let Z_extA (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) : Set M :=
    Z_dualAll ∪
    ((⋃ j' : {j' // j' ≠ j}, (S2.GA k j'.1).bodyCarrier) ∪ (⋃ j', (S2.GB k j').bodyCarrier)) ∪
    (⋃ m : {m : Qv.Q.S.κ // m ≠ k}, bodyK m.1) ∪
    ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) ∪
    (⋃ m : {m : Qv.Q.S.κ // m ≠ k}, Set.range (Qv.Q.S.outerCollar m.1).collarMap)
  let Z_extB (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) : Set M :=
    Z_dualAll ∪
    ((⋃ j', (S2.GA k j').bodyCarrier) ∪ (⋃ j' : {j' // j' ≠ j}, (S2.GB k j'.1).bodyCarrier)) ∪
    (⋃ m : {m : Qv.Q.S.κ // m ≠ k}, bodyK m.1) ∪
    ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) ∪
    (⋃ m : {m : Qv.Q.S.κ // m ≠ k}, Set.range (Qv.Q.S.outerCollar m.1).collarMap)
  have hZ_extA_cl (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) :
      IsClosed (Z_extA k j) :=
    (((hZ_dualAll_cl.union
      ((isCompact_iUnion fun j' : {j' // j' ≠ j} => (S2.GA k j'.1).isCompact_bodyCarrier).union
        (isCompact_iUnion fun j' => (S2.GB k j').isCompact_bodyCarrier)).isClosed).union
      (hObs.2.1 k)).union (hOwnCol_cl k)).union (swarm_twoRound_isClosed_foreignOuterCollars Qv k)
  have hZ_extB_cl (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) :
      IsClosed (Z_extB k j) :=
    (((hZ_dualAll_cl.union
      ((isCompact_iUnion fun j' => (S2.GA k j').isCompact_bodyCarrier).union
        (isCompact_iUnion fun j' : {j' // j' ≠ j} =>
          (S2.GB k j'.1).isCompact_bodyCarrier)).isClosed).union
      (hObs.2.1 k)).union (hOwnCol_cl k)).union (swarm_twoRound_isClosed_foreignOuterCollars Qv k)
  -- Helper: disjointness from `Set.range (D_round2 m).sphere.core` follows from neck + two sheets!
  have hDisj_D_of (m : Qv.Q.S.κ) {A : Set M}
      (hNeck : Disjoint A ((fun u : SphereS2 => (Qv.Q.cornerChart m).chart.scaledEmbed
        (swarmBlendNeckShifted (1 / 16) (u.1, 0))) '' swarmContractionNeck))
      (hSheet : ∀ s : Bool, Disjoint A (Set.range fun u : ClosedD2 =>
        (M_B' m).disc.framing (u, swarmContractionOffset s))) :
      Disjoint A (Set.range (D_round2 m).sphere.core) := by
    rw [hD_eq m]
    exact Disjoint.union_right (Disjoint.union_right hNeck (hSheet true)) (hSheet false)
  have hBodyA_disj_ext (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) :
      Disjoint (S2.GA k j).bodyCarrier (Z_extA k j) := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      ?_ ?_) ?_) ?_) ?_
    · refine disjoint_iUnion_right.mpr fun m => hDisj_D_of m
        ((U.hS2Body_clear_exact m k j).1.mono_right (subset_union_left.trans subset_union_left))
        (fun s => ((hMB'_sheets m s).mono_right
          ((subset_union_right.trans subset_union_left).trans subset_union_right)).symm.mono_left
          (fun _ hy => Set.mem_iUnion.mpr ⟨k, Or.inl (Set.mem_iUnion.mpr ⟨j, hy⟩)⟩))
    · refine Disjoint.union_right
        (disjoint_iUnion_right.mpr fun j' => ?_)
        (disjoint_iUnion_right.mpr fun j' => ?_)
      · have hne : (⟨k, Sum.inl j⟩ : Σ k', Fin (S1.T k').stage.toThickened.genus ⊕
            Fin (S1.T k').stage.toThickened.genus) ≠ ⟨k, Sum.inl j'.1⟩ := fun heq =>
          j'.2 (Sum.inl.inj (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)).symm
        exact S2.branchBodiesDisjoint_global hne
      · have hne : (⟨k, Sum.inl j⟩ : Σ k', Fin (S1.T k').stage.toThickened.genus ⊕
            Fin (S1.T k').stage.toThickened.genus) ≠ ⟨k, Sum.inr j'⟩ := fun heq => by
          have := eq_of_heq (Sigma.mk.inj_iff.mp heq).2; cases this
        exact S2.branchBodiesDisjoint_global hne
    · refine disjoint_iUnion_right.mpr fun m => Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
      · exact S2.branchBodyDisjointForeignStage1 k m.1 m.2.symm (.inl j)
      · refine disjoint_iUnion_right.mpr fun j' => ?_
        have hne : (⟨k, Sum.inl j⟩ : Σ k', Fin (S1.T k').stage.toThickened.genus ⊕
            Fin (S1.T k').stage.toThickened.genus) ≠ ⟨m.1, Sum.inl j'⟩ := fun heq =>
          m.2.symm (congrArg Sigma.fst heq)
        exact S2.branchBodiesDisjoint_global hne
      · refine disjoint_iUnion_right.mpr fun j' => ?_
        have hne : (⟨k, Sum.inl j⟩ : Σ k', Fin (S1.T k').stage.toThickened.genus ⊕
            Fin (S1.T k').stage.toThickened.genus) ≠ ⟨m.1, Sum.inr j'⟩ := fun heq =>
          m.2.symm (congrArg Sigma.fst heq)
        exact S2.branchBodiesDisjoint_global hne
    · exact (S2.branchOwnCollar k (.inl j)).mono_left subset_union_left
    · exact disjoint_iUnion_right.mpr fun m =>
        (S2.branchForeignCollar k m.1 m.2.symm (.inl j)).mono_left subset_union_left
  have hBodyB_disj_ext (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) :
      Disjoint (S2.GB k j).bodyCarrier (Z_extB k j) := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      ?_ ?_) ?_) ?_) ?_
    · refine disjoint_iUnion_right.mpr fun m => hDisj_D_of m
        ((U.hS2Body_clear_exact m k j).2.mono_right (subset_union_left.trans subset_union_left))
        (fun s => ((hMB'_sheets m s).mono_right
          ((subset_union_right.trans subset_union_left).trans subset_union_right)).symm.mono_left
          (fun _ hy => Set.mem_iUnion.mpr ⟨k, Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)⟩))
    · refine Disjoint.union_right
        (disjoint_iUnion_right.mpr fun j' => ?_)
        (disjoint_iUnion_right.mpr fun j' => ?_)
      · have hne : (⟨k, Sum.inr j⟩ : Σ k', Fin (S1.T k').stage.toThickened.genus ⊕
            Fin (S1.T k').stage.toThickened.genus) ≠ ⟨k, Sum.inl j'⟩ := fun heq => by
          have := eq_of_heq (Sigma.mk.inj_iff.mp heq).2; cases this
        exact S2.branchBodiesDisjoint_global hne
      · have hne : (⟨k, Sum.inr j⟩ : Σ k', Fin (S1.T k').stage.toThickened.genus ⊕
            Fin (S1.T k').stage.toThickened.genus) ≠ ⟨k, Sum.inr j'.1⟩ := fun heq =>
          j'.2 (Sum.inr.inj (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)).symm
        exact S2.branchBodiesDisjoint_global hne
    · refine disjoint_iUnion_right.mpr fun m => Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
      · exact S2.branchBodyDisjointForeignStage1 k m.1 m.2.symm (.inr j)
      · refine disjoint_iUnion_right.mpr fun j' => ?_
        have hne : (⟨k, Sum.inr j⟩ : Σ k', Fin (S1.T k').stage.toThickened.genus ⊕
            Fin (S1.T k').stage.toThickened.genus) ≠ ⟨m.1, Sum.inl j'⟩ := fun heq =>
          m.2.symm (congrArg Sigma.fst heq)
        exact S2.branchBodiesDisjoint_global hne
      · refine disjoint_iUnion_right.mpr fun j' => ?_
        have hne : (⟨k, Sum.inr j⟩ : Σ k', Fin (S1.T k').stage.toThickened.genus ⊕
            Fin (S1.T k').stage.toThickened.genus) ≠ ⟨m.1, Sum.inr j'⟩ := fun heq =>
          m.2.symm (congrArg Sigma.fst heq)
        exact S2.branchBodiesDisjoint_global hne
    · exact (S2.branchOwnCollar k (.inr j)).mono_left subset_union_left
    · exact disjoint_iUnion_right.mpr fun m =>
        (S2.branchForeignCollar k m.1 m.2.symm (.inr j)).mono_left subset_union_left
  -- Pass 2: Thin EVERY Stage-2 top cap `(AA', AB', BA', BB')` against `Z_extA/B`!
  have hThinCap {b' : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
      (C : SmoothCap4D b') (hFin : C.disc.doublePoints.Finite)
      {Z_e : Set M} (hZ_cl : IsClosed Z_e)
      (hb_disj : Disjoint (Set.range b'.map) Z_e)
      (hcore_disj : Disjoint (Set.range C.disc.core) Z_e) :
      ∃ C' : SmoothCap4D b',
        Disjoint (Set.range C'.disc.framing) Z_e ∧
        swarmTwoRoundOpenCap C' ⊆ swarmTwoRoundOpenCap C ∧
        C'.disc.doublePoints.Finite := by
    obtain ⟨C', hd, hsub, -, hdp⟩ := C.exists_thinNormal_avoids_closed hZ_cl hb_disj hcore_disj
    refine ⟨C', hd, ?_, hdp.symm ▸ hFin⟩
    rintro y ⟨p, hp, rfl⟩
    obtain ⟨q, hq⟩ := hsub ⟨p, rfl⟩
    by_cases hqo : (q.1 : Euc 2) ∈ OpenD2
    · exact ⟨q, hqo, hq⟩
    · exfalso
      have hqn : ‖(q.1 : Euc 2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp q.1.2)
          (le_of_not_gt fun h => hqo (mem_ball_zero_iff.mpr h))
      let qb : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr hqn⟩
      exact Set.disjoint_left.mp C'.open_disj_bdy ⟨p, hp, rfl⟩
        ⟨qb, (C.disc.agrees_boundary qb).symm.trans hq⟩
  have hThinAA (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (r : Fin (S2.GA k j).stage.toThickened.genus) :=
    hThinCap (U.AA' k j r) (U.hFinAA k j r) (hZ_extA_cl k j)
      ((hBodyA_disj_ext k j).mono_left fun _ hy => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨r, hy⟩)))
      (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
        (disjoint_iUnion_right.mpr fun m => hDisj_D_of m
          (((U.hTopCore_clear_exact m k j).1 r).mono_right (subset_union_left.trans subset_union_left))
          (fun s => ((hMB'_sheets m s).mono_right (subset_union_right.trans subset_union_right)).symm.mono_left
            fun _ hy => Set.mem_iUnion.mpr ⟨k, Or.inl (Set.mem_iUnion.mpr ⟨j, Or.inl (Set.mem_iUnion.mpr ⟨r, hy⟩)⟩)⟩))
        ((U.hOtherOwnBranchCore k j).1 r))
        (disjoint_iUnion_right.mpr fun m => (U.hForeignBodyCore k m.1 m.2 j).1 r))
        ((U.hOwnCollarCore k j).1 r))
        (disjoint_iUnion_right.mpr fun m => (U.hForeignCollarCore k m.1 m.2 j).1 r))
  have hThinAB (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (r : Fin (S2.GA k j).stage.toThickened.genus) :=
    hThinCap (U.AB' k j r) (U.hFinAB k j r) (hZ_extA_cl k j)
      ((hBodyA_disj_ext k j).mono_left fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨r, hy⟩))
      (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
        (disjoint_iUnion_right.mpr fun m => hDisj_D_of m
          (((U.hTopCore_clear_exact m k j).2.1 r).mono_right (subset_union_left.trans subset_union_left))
          (fun s => ((hMB'_sheets m s).mono_right (subset_union_right.trans subset_union_right)).symm.mono_left
            fun _ hy => Set.mem_iUnion.mpr ⟨k, Or.inl (Set.mem_iUnion.mpr ⟨j, Or.inr (Set.mem_iUnion.mpr ⟨r, hy⟩)⟩)⟩))
        ((U.hOtherOwnBranchCore k j).2.1 r))
        (disjoint_iUnion_right.mpr fun m => (U.hForeignBodyCore k m.1 m.2 j).2.1 r))
        ((U.hOwnCollarCore k j).2.1 r))
        (disjoint_iUnion_right.mpr fun m => (U.hForeignCollarCore k m.1 m.2 j).2.1 r))
  have hThinBA (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (r : Fin (S2.GB k j).stage.toThickened.genus) :=
    hThinCap (U.BA' k j r) (U.hFinBA k j r) (hZ_extB_cl k j)
      ((hBodyB_disj_ext k j).mono_left fun _ hy => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨r, hy⟩)))
      (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
        (disjoint_iUnion_right.mpr fun m => hDisj_D_of m
          (((U.hTopCore_clear_exact m k j).2.2.1 r).mono_right (subset_union_left.trans subset_union_left))
          (fun s => ((hMB'_sheets m s).mono_right (subset_union_right.trans subset_union_right)).symm.mono_left
            fun _ hy => Set.mem_iUnion.mpr ⟨k, Or.inr (Set.mem_iUnion.mpr ⟨j, Or.inl (Set.mem_iUnion.mpr ⟨r, hy⟩)⟩)⟩))
        ((U.hOtherOwnBranchCore k j).2.2.1 r))
        (disjoint_iUnion_right.mpr fun m => (U.hForeignBodyCore k m.1 m.2 j).2.2.1 r))
        ((U.hOwnCollarCore k j).2.2.1 r))
        (disjoint_iUnion_right.mpr fun m => (U.hForeignCollarCore k m.1 m.2 j).2.2.1 r))
  have hThinBB (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (r : Fin (S2.GB k j).stage.toThickened.genus) :=
    hThinCap (U.BB' k j r) (U.hFinBB k j r) (hZ_extB_cl k j)
      ((hBodyB_disj_ext k j).mono_left fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨r, hy⟩))
      (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
        (disjoint_iUnion_right.mpr fun m => hDisj_D_of m
          (((U.hTopCore_clear_exact m k j).2.2.2 r).mono_right (subset_union_left.trans subset_union_left))
          (fun s => ((hMB'_sheets m s).mono_right (subset_union_right.trans subset_union_right)).symm.mono_left
            fun _ hy => Set.mem_iUnion.mpr ⟨k, Or.inr (Set.mem_iUnion.mpr ⟨j, Or.inr (Set.mem_iUnion.mpr ⟨r, hy⟩)⟩)⟩))
        ((U.hOtherOwnBranchCore k j).2.2.2 r))
        (disjoint_iUnion_right.mpr fun m => (U.hForeignBodyCore k m.1 m.2 j).2.2.2 r))
        ((U.hOwnCollarCore k j).2.2.2 r))
        (disjoint_iUnion_right.mpr fun m => (U.hForeignCollarCore k m.1 m.2 j).2.2.2 r))
  choose AA'' hAA_ext hAA_open hAA_fin using hThinAA
  choose AB'' hAB_ext hAB_open hAB_fin using hThinAB
  choose BA'' hBA_ext hBA_open hBA_fin using hThinBA
  choose BB'' hBB_ext hBB_open hBB_fin using hThinBB
  have hAvoidBodies : ∀ (k m : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
      (∀ r, Disjoint (swarmTwoRoundOpenCap (AA'' k j r)) (bodyK m)) ∧
      (∀ r, Disjoint (swarmTwoRoundOpenCap (AB'' k j r)) (bodyK m)) ∧
      (∀ r, Disjoint (swarmTwoRoundOpenCap (BA'' k j r)) (bodyK m)) ∧
      (∀ r, Disjoint (swarmTwoRoundOpenCap (BB'' k j r)) (bodyK m)) := by
    intro k m j
    by_cases hmk : m = k
    · subst hmk
      refine ⟨fun r => ?_, fun r => ?_, fun r => ?_, fun r => ?_⟩
      · refine Disjoint.union_right (Disjoint.union_right
          (((U.hOwnBranch m j).1 r).mono (hAA_open m j r) subset_union_left)
          (disjoint_iUnion_right.mpr fun j' => ?_))
          (disjoint_iUnion_right.mpr fun j' =>
            (hAA_ext m j r).mono (Set.image_subset_range _ _)
              (fun _ hy => Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨j', hy⟩)))))))
        by_cases hj' : j' = j
        · subst hj'; exact ((U.hOwnBranch m j').1 r).mono (hAA_open m j' r) subset_union_right
        · exact (hAA_ext m j r).mono (Set.image_subset_range _ _)
            (fun _ hy => Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨⟨j', hj'⟩, hy⟩))))))
      · refine Disjoint.union_right (Disjoint.union_right
          (((U.hOwnBranch m j).2.1 r).mono (hAB_open m j r) subset_union_left)
          (disjoint_iUnion_right.mpr fun j' => ?_))
          (disjoint_iUnion_right.mpr fun j' =>
            (hAB_ext m j r).mono (Set.image_subset_range _ _)
              (fun _ hy => Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨j', hy⟩)))))))
        by_cases hj' : j' = j
        · subst hj'; exact ((U.hOwnBranch m j').2.1 r).mono (hAB_open m j' r) subset_union_right
        · exact (hAB_ext m j r).mono (Set.image_subset_range _ _)
            (fun _ hy => Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨⟨j', hj'⟩, hy⟩))))))
      · refine Disjoint.union_right (Disjoint.union_right
          (((U.hOwnBranch m j).2.2.1 r).mono (hBA_open m j r) subset_union_left)
          (disjoint_iUnion_right.mpr fun j' =>
            (hBA_ext m j r).mono (Set.image_subset_range _ _)
              (fun _ hy => Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨j', hy⟩))))))))
          (disjoint_iUnion_right.mpr fun j' => ?_)
        by_cases hj' : j' = j
        · subst hj'; exact ((U.hOwnBranch m j').2.2.1 r).mono (hBA_open m j' r) subset_union_right
        · exact (hBA_ext m j r).mono (Set.image_subset_range _ _)
            (fun _ hy => Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨⟨j', hj'⟩, hy⟩))))))
      · refine Disjoint.union_right (Disjoint.union_right
          (((U.hOwnBranch m j).2.2.2 r).mono (hBB_open m j r) subset_union_left)
          (disjoint_iUnion_right.mpr fun j' =>
            (hBB_ext m j r).mono (Set.image_subset_range _ _)
              (fun _ hy => Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨j', hy⟩))))))))
          (disjoint_iUnion_right.mpr fun j' => ?_)
        by_cases hj' : j' = j
        · subst hj'; exact ((U.hOwnBranch m j').2.2.2 r).mono (hBB_open m j' r) subset_union_right
        · exact (hBB_ext m j r).mono (Set.image_subset_range _ _)
            (fun _ hy => Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨⟨j', hj'⟩, hy⟩))))))
    · have hsubA : bodyK m ⊆ Z_extA k j :=
        (subset_iUnion (fun x : {x // x ≠ k} => bodyK x.1) ⟨m, hmk⟩).trans
          (subset_union_right.trans (subset_union_left.trans subset_union_left))
      have hsubB : bodyK m ⊆ Z_extB k j :=
        (subset_iUnion (fun x : {x // x ≠ k} => bodyK x.1) ⟨m, hmk⟩).trans
          (subset_union_right.trans (subset_union_left.trans subset_union_left))
      exact ⟨fun r => (hAA_ext k j r).mono (Set.image_subset_range _ _) hsubA,
        fun r => (hAB_ext k j r).mono (Set.image_subset_range _ _) hsubA,
        fun r => (hBA_ext k j r).mono (Set.image_subset_range _ _) hsubB,
        fun r => (hBB_ext k j r).mono (Set.image_subset_range _ _) hsubB⟩
  have hOwnC : ∀ k j,
      let ownC := (Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf
      (∀ r, Disjoint (swarmTwoRoundOpenCap (AA'' k j r)) ownC) ∧
      (∀ r, Disjoint (swarmTwoRoundOpenCap (AB'' k j r)) ownC) ∧
      (∀ r, Disjoint (swarmTwoRoundOpenCap (BA'' k j r)) ownC) ∧
      (∀ r, Disjoint (swarmTwoRoundOpenCap (BB'' k j r)) ownC) := fun k j =>
    let hsubA : (Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf ⊆ Z_extA k j :=
      subset_union_right.trans subset_union_left
    let hsubB : (Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf ⊆ Z_extB k j :=
      subset_union_right.trans subset_union_left
    ⟨fun r => (hAA_ext k j r).mono (Set.image_subset_range _ _) hsubA,
     fun r => (hAB_ext k j r).mono (Set.image_subset_range _ _) hsubA,
     fun r => (hBA_ext k j r).mono (Set.image_subset_range _ _) hsubB,
     fun r => (hBB_ext k j r).mono (Set.image_subset_range _ _) hsubB⟩
  have hForC : ∀ k m, k ≠ m → ∀ j,
      let forC := Set.range (Qv.Q.S.outerCollar m).collarMap
      (∀ r, Disjoint (swarmTwoRoundOpenCap (AA'' k j r)) forC) ∧
      (∀ r, Disjoint (swarmTwoRoundOpenCap (AB'' k j r)) forC) ∧
      (∀ r, Disjoint (swarmTwoRoundOpenCap (BA'' k j r)) forC) ∧
      (∀ r, Disjoint (swarmTwoRoundOpenCap (BB'' k j r)) forC) := fun k m hkm j =>
    let hsubA : Set.range (Qv.Q.S.outerCollar m).collarMap ⊆ Z_extA k j :=
      (subset_iUnion (fun x : {x // x ≠ k} => Set.range (Qv.Q.S.outerCollar x.1).collarMap)
        ⟨m, hkm.symm⟩).trans subset_union_right
    let hsubB : Set.range (Qv.Q.S.outerCollar m).collarMap ⊆ Z_extB k j :=
      (subset_iUnion (fun x : {x // x ≠ k} => Set.range (Qv.Q.S.outerCollar x.1).collarMap)
        ⟨m, hkm.symm⟩).trans subset_union_right
    ⟨fun r => (hAA_ext k j r).mono (Set.image_subset_range _ _) hsubA,
     fun r => (hAB_ext k j r).mono (Set.image_subset_range _ _) hsubA,
     fun r => (hBA_ext k j r).mono (Set.image_subset_range _ _) hsubB,
     fun r => (hBB_ext k j r).mono (Set.image_subset_range _ _) hsubB⟩
  have hSmA' : ∀ k j,
      HasControlDiameter r (swarmGuidePieceRadius η_fill)
        ((S2.GA k j).bodyCarrier ∪
          ((⋃ r, swarmTwoRoundOpenCap (AA'' k j r)) ∪ (⋃ r, swarmTwoRoundOpenCap (AB'' k j r)))) :=
    fun k j => (U.hSmallA k j).mono (union_subset_union_right _
      (union_subset_union (iUnion_mono (hAA_open k j)) (iUnion_mono (hAB_open k j))))
  have hSmB' : ∀ k j,
      HasControlDiameter r (swarmGuidePieceRadius η_fill)
        ((S2.GB k j).bodyCarrier ∪
          ((⋃ r, swarmTwoRoundOpenCap (BA'' k j r)) ∪ (⋃ r, swarmTwoRoundOpenCap (BB'' k j r)))) :=
    fun k j => (U.hSmallB k j).mono (union_subset_union_right _
      (union_subset_union (iUnion_mono (hBA_open k j)) (iUnion_mono (hBB_open k j))))
  let S2' := S2.replaceTopCaps AA'' AB'' BA'' BB'' hAvoidBodies
    hAA_fin hAB_fin hBA_fin hBB_fin hOwnC hForC hSmA' hSmB'
  have hBodyEq := S2.replaceTopCaps_bodyCarrier_eq AA'' AB'' BA'' BB'' hAvoidBodies
    hAA_fin hAB_fin hBA_fin hBB_fin hOwnC hForC hSmA' hSmB'
  have hTor_clear : ∀ k l j,
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (Set.range (D_round2 k).sphere.core) := fun k l j =>
    hDisj_D_of k
      ((U.hTor_clear_exact k l j).mono_right (subset_union_left.trans subset_union_left))
      (fun s => ((hMB'_sheets k s).mono_right
        ((subset_union_left.trans subset_union_left).trans subset_union_right)).symm.mono_left
        (fun _ hy => Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j, hy⟩⟩))
  have hS2_clear : ∀ k l,
      (∀ j, Disjoint (S2'.GA l j).carrier (Set.range (D_round2 k).sphere.core)) ∧
      (∀ j, Disjoint (S2'.GB l j).carrier (Set.range (D_round2 k).sphere.core)) := by
    intro k l
    have hDual_sub : Set.range (D_round2 k).sphere.core ⊆ Z_dualAll :=
      fun _ hy => Set.mem_iUnion.mpr ⟨k, hy⟩
    constructor
    · intro j
      refine (Disjoint.union_left ?_ ?_).mono_left (r2p01b_height1_carrier_sub (S2'.GA l j))
      · rw [hBodyEq.1 l j]
        exact (hBodyA_disj_ext l j).mono_right
          (hDual_sub.trans (subset_union_left.trans (subset_union_left.trans
            (subset_union_left.trans subset_union_left))))
      · refine Disjoint.union_left
          (disjoint_iUnion_left.mpr fun r =>
            (hAA_ext l j r).mono (Set.image_subset_range _ _)
              (hDual_sub.trans (subset_union_left.trans (subset_union_left.trans
                (subset_union_left.trans subset_union_left)))))
          (disjoint_iUnion_left.mpr fun r =>
            (hAB_ext l j r).mono (Set.image_subset_range _ _)
              (hDual_sub.trans (subset_union_left.trans (subset_union_left.trans
                (subset_union_left.trans subset_union_left)))))
    · intro j
      refine (Disjoint.union_left ?_ ?_).mono_left (r2p01b_height1_carrier_sub (S2'.GB l j))
      · rw [hBodyEq.2 l j]
        exact (hBodyB_disj_ext l j).mono_right
          (hDual_sub.trans (subset_union_left.trans (subset_union_left.trans
            (subset_union_left.trans subset_union_left))))
      · refine Disjoint.union_left
          (disjoint_iUnion_left.mpr fun r =>
            (hBA_ext l j r).mono (Set.image_subset_range _ _)
              (hDual_sub.trans (subset_union_left.trans (subset_union_left.trans
                (subset_union_left.trans subset_union_left)))))
          (disjoint_iUnion_left.mpr fun r =>
            (hBB_ext l j r).mono (Set.image_subset_range _ _)
              (hDual_sub.trans (subset_union_left.trans (subset_union_left.trans
                (subset_union_left.trans subset_union_left)))))
  exact ⟨S2', M_B', D_round2, hBodyEq.1, hBodyEq.2, hMB'_collar, hMB'_sub, hD_eq, hTor_clear, hS2_clear⟩

/-- Single-round direct constructor for `SwarmRound2ExactCoreUpdateData` when existing Stage-2
top caps already avoid `swarmRound2ExactDualCore Qv k (M_B k)` at the 2D core level! -/
def SwarmRound2ExactCoreUpdateData.ofExistingTopCaps
    {η η_branch η_capB : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift}
    (S2 : SwarmTorusStage2BranchHandoff S1 η_branch)
    (M_B : ∀ k : Qv.Q.S.κ, SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))))
    (hMB_collar : ∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      (M_B k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p))
    (hMB_small : ∀ k, HasControlDiameter r η_capB (Set.range (M_B k).disc.framing))
    (hMB_collar_core : ∀ k l : Qv.Q.S.κ,
      Disjoint (Set.range (M_B k).disc.core) (Set.range (Qv.Q.S.outerCollar l).collarMap))
    (hMB_whitney_core : ∀ k l : Qv.Q.S.κ,
      Disjoint (Set.range (M_B k).disc.core) (Set.range (Qv.Q.S.whitney l).core))
    (hTor_clear_exact : ∀ k l j,
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (swarmRound2ExactDualCore Qv k (M_B k)))
    (hS2Body_clear_exact : ∀ k l j,
      Disjoint (S2.GA l j).bodyCarrier (swarmRound2ExactDualCore Qv k (M_B k)) ∧
      Disjoint (S2.GB l j).bodyCarrier (swarmRound2ExactDualCore Qv k (M_B k)))
    (hTopCore_clear_exact : ∀ k l j,
      let dualCore := swarmRound2ExactDualCore Qv k (M_B k)
      (∀ r, Disjoint (Set.range ((S2.GA l j).childA r).disc.core) dualCore) ∧
      (∀ r, Disjoint (Set.range ((S2.GA l j).childB r).disc.core) dualCore) ∧
      (∀ r, Disjoint (Set.range ((S2.GB l j).childA r).disc.core) dualCore) ∧
      (∀ r, Disjoint (Set.range ((S2.GB l j).childB r).disc.core) dualCore)) :
    SwarmRound2ExactCoreUpdateData (η_branch := η_branch) (η_capB := η_capB) S2 :=
  have hCoreSub {b' : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
      (G : SmoothModelGrope4D b' 1) (isB : Bool) (r : Fin G.stage.toThickened.genus) :
      Set.range (if isB then (G.childB r).disc.core else (G.childA r).disc.core) ⊆
        G.bodyCarrier ∪ G.openCapsCarrier := by
    rintro _ ⟨u, rfl⟩
    let p : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    cases isB
    · dsimp only [Bool.false_eq_true, ↓reduceIte]
      exact r2p01b_height1_carrier_sub G (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨r, p, rfl⟩)))
    · dsimp only [↓reduceIte]
      exact r2p01b_height1_carrier_sub G (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨r, p, rfl⟩)))
  { AA' := fun k j r => (S2.GA k j).childA r
    AB' := fun k j r => (S2.GA k j).childB r
    BA' := fun k j r => (S2.GB k j).childA r
    BB' := fun k j r => (S2.GB k j).childB r
    hFinAA := S2.finiteAA
    hFinAB := S2.finiteAB
    hFinBA := S2.finiteBA
    hFinBB := S2.finiteBB
    hOwnBranch := fun k j =>
      ⟨fun r => (S2.openCapsAvoidAllBodies k k (.inl j)).mono
          (fun _ hy => Or.inl (Set.mem_iUnion.mpr ⟨r, hy⟩))
          (fun _ hy => hy.elim (fun h => Or.inl (Or.inl h))
            (fun h => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩)))),
       fun r => (S2.openCapsAvoidAllBodies k k (.inl j)).mono
          (fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨r, hy⟩))
          (fun _ hy => hy.elim (fun h => Or.inl (Or.inl h))
            (fun h => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩)))),
       fun r => (S2.openCapsAvoidAllBodies k k (.inr j)).mono
          (fun _ hy => Or.inl (Set.mem_iUnion.mpr ⟨r, hy⟩))
          (fun _ hy => hy.elim (fun h => Or.inl (Or.inl h))
            (fun h => Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩))),
       fun r => (S2.openCapsAvoidAllBodies k k (.inr j)).mono
          (fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨r, hy⟩))
          (fun _ hy => hy.elim (fun h => Or.inl (Or.inl h))
            (fun h => Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩)))⟩
    hOtherOwnBranchCore := fun k j => by
      dsimp only
      have hA_other : Disjoint ((S2.GA k j).bodyCarrier ∪ (S2.GA k j).openCapsCarrier)
          ((⋃ j' : {j' // j' ≠ j}, (S2.GA k j'.1).bodyCarrier) ∪
            (⋃ j', (S2.GB k j').bodyCarrier)) :=
        Disjoint.union_left
          (Disjoint.union_right
            (disjoint_iUnion_right.mpr fun j' =>
              S2.branchBodiesDisjoint_global (i := ⟨k, Sum.inl j⟩) (j := ⟨k, Sum.inl j'.1⟩)
                fun heq => j'.2 (Sum.inl.inj (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)).symm)
            (disjoint_iUnion_right.mpr fun j' =>
              S2.branchBodiesDisjoint_global (i := ⟨k, Sum.inl j⟩) (j := ⟨k, Sum.inr j'⟩)
                fun heq => by have := eq_of_heq (Sigma.mk.inj_iff.mp heq).2; cases this))
          ((S2.openCapsAvoidAllBodies k k (.inl j)).mono_right fun _ hy => by
            rcases hy with h1 | h2
            · rcases Set.mem_iUnion.mp h1 with ⟨j', hj'⟩
              exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j'.1, hj'⟩))
            · exact Or.inr h2)
      have hB_other : Disjoint ((S2.GB k j).bodyCarrier ∪ (S2.GB k j).openCapsCarrier)
          ((⋃ j', (S2.GA k j').bodyCarrier) ∪
            (⋃ j' : {j' // j' ≠ j}, (S2.GB k j'.1).bodyCarrier)) :=
        Disjoint.union_left
          (Disjoint.union_right
            (disjoint_iUnion_right.mpr fun j' =>
              S2.branchBodiesDisjoint_global (i := ⟨k, Sum.inr j⟩) (j := ⟨k, Sum.inl j'⟩)
                fun heq => by have := eq_of_heq (Sigma.mk.inj_iff.mp heq).2; cases this)
            (disjoint_iUnion_right.mpr fun j' =>
              S2.branchBodiesDisjoint_global (i := ⟨k, Sum.inr j⟩) (j := ⟨k, Sum.inr j'.1⟩)
                fun heq => j'.2 (Sum.inr.inj (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)).symm))
          ((S2.openCapsAvoidAllBodies k k (.inr j)).mono_right fun _ hy => by
            rcases hy with h1 | h2
            · exact Or.inl (Or.inr h1)
            · rcases Set.mem_iUnion.mp h2 with ⟨j', hj'⟩
              exact Or.inr (Set.mem_iUnion.mpr ⟨j'.1, hj'⟩))
      exact ⟨fun r => hA_other.mono_left (hCoreSub (S2.GA k j) false r),
        fun r => hA_other.mono_left (hCoreSub (S2.GA k j) true r),
        fun r => hB_other.mono_left (hCoreSub (S2.GB k j) false r),
        fun r => hB_other.mono_left (hCoreSub (S2.GB k j) true r)⟩
    hForeignBodyCore := fun k m hmk j => by
      dsimp only
      have hA_for : Disjoint ((S2.GA k j).bodyCarrier ∪ (S2.GA k j).openCapsCarrier)
          ((S1.T m).stage.toThickened.thickening ∪
            (⋃ j', (S2.GA m j').bodyCarrier) ∪ (⋃ j', (S2.GB m j').bodyCarrier)) :=
        Disjoint.union_left
          (Disjoint.union_right (Disjoint.union_right
            (S2.branchBodyDisjointForeignStage1 k m hmk.symm (.inl j))
            (disjoint_iUnion_right.mpr fun j' =>
              S2.branchBodiesDisjoint_global (i := ⟨k, Sum.inl j⟩) (j := ⟨m, Sum.inl j'⟩)
                fun heq => hmk.symm (congrArg Sigma.fst heq)))
            (disjoint_iUnion_right.mpr fun j' =>
              S2.branchBodiesDisjoint_global (i := ⟨k, Sum.inl j⟩) (j := ⟨m, Sum.inr j'⟩)
                fun heq => hmk.symm (congrArg Sigma.fst heq)))
          (S2.openCapsAvoidAllBodies k m (.inl j))
      have hB_for : Disjoint ((S2.GB k j).bodyCarrier ∪ (S2.GB k j).openCapsCarrier)
          ((S1.T m).stage.toThickened.thickening ∪
            (⋃ j', (S2.GA m j').bodyCarrier) ∪ (⋃ j', (S2.GB m j').bodyCarrier)) :=
        Disjoint.union_left
          (Disjoint.union_right (Disjoint.union_right
            (S2.branchBodyDisjointForeignStage1 k m hmk.symm (.inr j))
            (disjoint_iUnion_right.mpr fun j' =>
              S2.branchBodiesDisjoint_global (i := ⟨k, Sum.inr j⟩) (j := ⟨m, Sum.inl j'⟩)
                fun heq => hmk.symm (congrArg Sigma.fst heq)))
            (disjoint_iUnion_right.mpr fun j' =>
              S2.branchBodiesDisjoint_global (i := ⟨k, Sum.inr j⟩) (j := ⟨m, Sum.inr j'⟩)
                fun heq => hmk.symm (congrArg Sigma.fst heq)))
          (S2.openCapsAvoidAllBodies k m (.inr j))
      exact ⟨fun r => hA_for.mono_left (hCoreSub (S2.GA k j) false r),
        fun r => hA_for.mono_left (hCoreSub (S2.GA k j) true r),
        fun r => hB_for.mono_left (hCoreSub (S2.GB k j) false r),
        fun r => hB_for.mono_left (hCoreSub (S2.GB k j) true r)⟩
    hOwnCollarCore := fun k j =>
      ⟨fun r => (S2.branchOwnCollar k (.inl j)).mono_left (hCoreSub (S2.GA k j) false r),
       fun r => (S2.branchOwnCollar k (.inl j)).mono_left (hCoreSub (S2.GA k j) true r),
       fun r => (S2.branchOwnCollar k (.inr j)).mono_left (hCoreSub (S2.GB k j) false r),
       fun r => (S2.branchOwnCollar k (.inr j)).mono_left (hCoreSub (S2.GB k j) true r)⟩
    hForeignCollarCore := fun k m hmk j =>
      ⟨fun r => (S2.branchForeignCollar k m hmk.symm (.inl j)).mono_left (hCoreSub (S2.GA k j) false r),
       fun r => (S2.branchForeignCollar k m hmk.symm (.inl j)).mono_left (hCoreSub (S2.GA k j) true r),
       fun r => (S2.branchForeignCollar k m hmk.symm (.inr j)).mono_left (hCoreSub (S2.GB k j) false r),
       fun r => (S2.branchForeignCollar k m hmk.symm (.inr j)).mono_left (hCoreSub (S2.GB k j) true r)⟩
    hSmallA := fun k j => S2.branchSmall k (.inl j)
    hSmallB := fun k j => S2.branchSmall k (.inr j)
    M_B := M_B
    hMB_collar := hMB_collar
    hMB_small := hMB_small
    hMB_collar_core := hMB_collar_core
    hMB_whitney_core := hMB_whitney_core
    hTor_clear_exact := hTor_clear_exact
    hS2Body_clear_exact := hS2Body_clear_exact
    hTopCore_clear_exact := hTopCore_clear_exact }

/-- **Master Bug-Free Two-Round Multi-Punctured Closer (`swarm_round2Prod_torus_v4_canon_of_exact_coreUpdate`)**:
Replaces AGY #33's provably-empty `SwarmTwoRoundCoreUpdateData` with our satisfiable exact-neck /
exact-slab `SwarmRound2ExactCoreUpdateData`, discharging `P1AStage4TorusAttachments_v4_canon`
directly via hot `swarm_twoRound_torus_v4_canon_of_disjoint_spheres` with ZERO pre-base budget! -/
theorem swarm_round2Prod_torus_v4_canon_of_exact_coreUpdate
    (hData : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq Qv),
      ∃ (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
        (R : SwarmTwoRoundBranchResolution S1 (swarmGuidePieceRadius η_fill)),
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
  refine swarm_twoRound_torus_v4_canon_of_disjoint_spheres fun η_fill M _ _ _ _ r K ι P Qv hLift => ?_
  obtain ⟨S1, R, hRound2⟩ := hData η_fill Qv hLift
  obtain ⟨S2_r1, hBA, hBB, hOA, hOB, -, -⟩ := swarm_twoRound_stage2_of_punctured_branches S1
    (swarmGuide_twoRound_loopFill_le_pieceRadius η_fill) R
  obtain ⟨U⟩ := hRound2 S2_r1 hBA hBB hOA hOB
  obtain ⟨S2', -, D_round2, -, -, -, -, -, hTor, hS2c⟩ :=
    swarm_round2Prod_replaceTopCaps_and_exactContraction S2_r1 U
  exact ⟨S1, S2', D_round2, hTor, hS2c⟩

/-- **Direct Single-Round Exact-Dual Closer (`swarm_round2Prod_torus_v4_canon_of_exact_punctured_resolution_direct`)**:
When `R`'s envelopes already avoid `swarmRound2ExactDualCore Qv k (M_B k)`, closes
`P1AStage4TorusAttachments_v4_canon` directly without any Round-2 top-cap edits! -/
theorem swarm_round2Prod_torus_v4_canon_of_exact_punctured_resolution_direct
    (hData : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq Qv),
      ∃ (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
        (R : SwarmTwoRoundBranchResolution S1 (swarmGuidePieceRadius η_fill))
        (M_B : ∀ k : Qv.Q.S.κ, SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
          (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)))),
        (∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
          (M_B k).disc.framing p =
            (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)) ∧
        (∀ k, HasControlDiameter r
          (chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega))
          (Set.range (M_B k).disc.framing)) ∧
        (∀ k l, Disjoint (Set.range (M_B k).disc.core)
          (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
        (∀ k l, Disjoint (Set.range (M_B k).disc.core)
          (Set.range (Qv.Q.S.whitney l).core)) ∧
        (∀ k l j,
          Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
            (swarmRound2ExactDualCore Qv k (M_B k))) ∧
        (∀ k l i,
          Disjoint (R.totalBodyEnv l i ∪ R.totalOpenCapsEnv l i)
            (swarmRound2ExactDualCore Qv k (M_B k)))) :
    P1AStage4TorusAttachments_v4_canon := by
  refine swarm_round2Prod_torus_v4_canon_of_exact_coreUpdate
    fun η_fill M _ _ _ _ r K ι P Qv hLift => ?_
  obtain ⟨S1, R, M_B, hCol, hSm, hMB_c, hMB_w, hTor, hEnv⟩ := hData η_fill Qv hLift
  refine ⟨S1, R, fun S2_r1 hBA hBB hOA hOB => ⟨?_⟩⟩
  have hCoreIn {b' : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
      (G : SmoothModelGrope4D b' 1) (isB : Bool) (r' : Fin G.stage.toThickened.genus) :
      Set.range (if isB then (G.childB r').disc.core else (G.childA r').disc.core) ⊆
        G.bodyCarrier ∪ G.openCapsCarrier := by
    rintro _ ⟨u, rfl⟩
    let p : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    cases isB
    · dsimp only [Bool.false_eq_true, ↓reduceIte]
      exact r2p01b_height1_carrier_sub G (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨r', p, rfl⟩)))
    · dsimp only [↓reduceIte]
      exact r2p01b_height1_carrier_sub G (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨r', p, rfl⟩)))
  exact SwarmRound2ExactCoreUpdateData.ofExistingTopCaps S2_r1 M_B hCol hSm hMB_c hMB_w hTor
    (fun k l j => ⟨(hEnv k l (.inl j)).mono_left ((hBA l j).trans subset_union_left),
      (hEnv k l (.inr j)).mono_left ((hBB l j).trans subset_union_left)⟩)
    (fun k l j =>
      ⟨fun r' => (hEnv k l (.inl j)).mono_left
        ((hCoreIn (S2_r1.GA l j) false r').trans (union_subset_union (hBA l j) (hOA l j))),
       fun r' => (hEnv k l (.inl j)).mono_left
        ((hCoreIn (S2_r1.GA l j) true r').trans (union_subset_union (hBA l j) (hOA l j))),
       fun r' => (hEnv k l (.inr j)).mono_left
        ((hCoreIn (S2_r1.GB l j) false r').trans (union_subset_union (hBB l j) (hOB l j))),
       fun r' => (hEnv k l (.inr j)).mono_left
        ((hCoreIn (S2_r1.GB l j) true r').trans (union_subset_union (hBB l j) (hOB l j)))⟩)

end ExactCoreUpdateCloser

#print axioms swarm_round2Prod_parTorus_disjoint_all_exactContractionNecks
#print axioms swarm_round2Prod_parTorus_disjoint_all_capB_collarSlab
#print axioms SmoothCap4D.exists_thinHalfCollar_slab_avoids_closed
#print axioms swarm_round2Prod_replaceTopCaps_and_exactContraction
#print axioms swarm_round2Prod_torus_v4_canon_of_exact_coreUpdate
#print axioms swarm_round2Prod_torus_v4_canon_of_exact_punctured_resolution_direct

end Poincare4DModern.Core
