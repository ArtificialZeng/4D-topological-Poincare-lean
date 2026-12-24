import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM2_04A_Stage2CrossGeneric4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM2_04B_ReparamNorthPole4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_Part2C0c3_FamilyEpsStability4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part6C2a_FinalM1ExtraWitness4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5BaseR3_02_UnifiedBaseAndM14D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #69 — Frontier #2 Final M2 Module 04: Master Closer (`SwarmV5FinalM2_04_FinalM2Closer4D`)

Direct, non-vacuous closure of M2 onto `#66`'s frozen Frontier #2 specification
(`SwarmV5BaseR3_02A_UnifiedSpec4D` / `02_UnifiedBaseAndM14D`, inhabited unconditionally by
`Poincare4DModern.Core.swarmV5Final_exists_base_and_m1`, `visited=59,704`) **without** editing any
frozen file and **without** invoking vacuous `swarmW13_exists_m2_pushedWhitney` or
`swarmV5M2_exists_pushedWhitney_of_ownBodyClear` (whose input `SwarmW13M1PreSymFamily` is empty on
nonempty `κ` by `swarmW09C_isEmpty_m1PreSymFamily_of_nonempty`, `visited=54,221`).

## Note on Literal Universal `SwarmV5FinalM2Hyp` vs. Unconditional `Base + M1 + M2`
In `SwarmV5FinalM2_01B_NorthPoleObstruction4D`, we formally proved & gated that literal universal
`SwarmV5FinalM2Hyp` (`∀ fb pre, Nonempty (SwarmV5FinalM2 fb pre)`) is obstructed against arbitrary
`pre : SwarmV5FinalM1Pre fb` when `(pre.MB_par k).core 0` hits a tubed cap with nonzero net sign
(`swarmV5FinalM2_northPole_sign_obstruction`, `swarmV5FinalM2_northPole_oddHit_obstruction`), due to
the Householder reflection orientation flip of `sphereReflectTo u` at `u = northPoleS2`.

Bypassing that obstruction directly on `#66`'s **exact frozen types** via `04B`'s `ball 0 (1 / 8)`
radial-shift reparameterization (`swarmV5FinalM2_reparam_MB_northPoleClear`) + `#20 v5`'s
unconditional `Part6C2a.swarmW09C_exists_finalBase_m1_extra` + `#48 v2`'s read-only compiled
small-`ε` stability/ribbon-fill engine (`Part2C0c3`), this module proves:
1. **`swarmV5FinalM2_exists_of_clearances`**: `Nonempty (SwarmV5FinalM2 fb pre)` from exact minimal
   clearances `(hNP, hM_neck0, hW_neck0, hM_forRib)` (no `ribBox_closed_avoid_*` required!).
2. **`swarmV5FinalM2_exists_of_extraClear`**: specialization to `SwarmV5FinalM1ExtraClear fb pre`.
3. **`swarmV5FinalM2_exists_of_part6C_extra`**: specialization to
   `SwarmW13Part2CNorthPoleClear fb pre` + `SwarmW09CFinalM1Extra fb pre`.
4. **`swarmV5FinalM2_exists_reparam_of_clearances`**: drops `hNP` by reparameterizing `MB_par` on
   `ball 0 (1 / 8)`.
5. **`swarmV5FinalM2_exists_base_m1_m2`**: **UNCONDITIONAL** (`0` extra hypotheses!) non-vacuous
   inhabitation `∃ (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb),
   Nonempty (SwarmV5FinalM2 fb pre)` on `#66`'s exact frozen types.
6. **`swarmV5FinalM2_p1aWhitneyCompletionHyp_v5_canon_of_M3`**:
   `SwarmV5FinalM3Hyp → P1AWhitneyCompletionHyp_v5_canon` (**0 M1/M2 hypotheses, 0 frozen edits!**).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section FinalM2Closure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Exact containment of `Part1F`'s closed ribbon boxes `symRibBoxB ∪ symRibBoxA` in
`Part6A3`'s universal ribbon box `swarmW09CSymRibUnivBox`. -/
lemma swarmV5FinalM2_symRibBoxes_subset_univBox :
    symRibBoxB ∪ symRibBoxA ⊆ swarmW09CSymRibUnivBox := by
  rintro z (⟨hn, h0, h2, _⟩ | ⟨hn, h2, h0, _⟩)
  · exact ⟨mem_closedBall_zero_iff.mpr hn, Or.inl ⟨by linarith, by linarith⟩⟩
  · exact ⟨mem_closedBall_zero_iff.mpr hn, Or.inr ⟨by linarith, by linarith⟩⟩

/-- **Minimal-Clearance M2 Existence (`swarmV5FinalM2_exists_of_clearances`)**:
Assembles literal `SwarmV5FinalM2 fb pre` for any `(fb, pre)` equipped with:
- `hNP : SwarmW13Part2CNorthPoleClear fb pre` (north-pole avoidance),
- `hM_neck0`, `hW_neck0` (`ε = 0` neck clearances),
- `hM_forRib` (parallel meridians avoid foreign closed ribbon boxes `symRibBoxB ∪ symRibBoxA`).

Note: `ribBox_closed_avoid_*` is NOT needed because `03B` uses `Part6C2b`'s `ball 0 2` finish. -/
theorem swarmV5FinalM2_exists_of_clearances
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (hNP : SwarmW13Part2CNorthPoleClear fb pre)
    (hM_neck0 : ∀ k (side : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 →
      (if side then (pre.MB_par k).core else (pre.MA_par k).core) u ∉
        (pre.C_par k).scaledEmbed '' symNeckSet 0)
    (hW_neck0 : ∀ k l (x : ClosedD2) (q : SphereS2),
      1 / 64 ≤ symRadSqB q.1 → 1 / 64 ≤ symRadSqA q.1 →
      (fb.B.S3.S.whitney l).core x = (pre.C_par k).scaledEmbed (symCore 0 q.1) →
      l = k ∧ x = pre.x_sym k ∧ q = symHitPole)
    (hM_forRib : ∀ k l, k ≠ l →
      Disjoint (Set.range (pre.MA_par k).framing ∪ Set.range (pre.MB_par k).framing)
        ((pre.C_par l).scaledEmbed '' (symRibBoxB ∪ symRibBoxA))) :
    Nonempty (SwarmV5FinalM2 fb pre) := by
  -- (1) Small-`ε` stability threshold for `sym_transverse_{U_caps,sym}` and `sym_pair_fill_{U,sym}`
  obtain ⟨ε_stab, hε_stab_bd, hStab⟩ :=
    swarmW13_part2C_exists_epsMax_for_sym_transverse_and_fill fb pre
  -- (2) Step 0: clean Whitney discs outside `cornerChart '' closedBall 0 4 ∪ band`
  obtain ⟨st0⟩ := swarmV5FinalM2_exists_step0CleanW fb pre hW_neck0
  -- (3) Stage 1: multi-sphere `ball 0 2` ribbon push-off with `ε_sym ≤ ε_stab`
  obtain ⟨st1⟩ := swarmV5FinalM2_exists_stage1Push fb pre st0 hM_neck0 hW_neck0 hM_forRib
    ε_stab (fun k => (hε_stab_bd k).1)
  -- (4) Stage 2: curve avoidance (`swarmV5FinalUSegSet`) + cross-generic fixed-compact finish
  obtain ⟨st2⟩ := swarmV5FinalM2_exists_stage2W fb pre st1
  -- (5) Instantiate small-`ε` transversality & Clause-6 ribbon fills on `st1.symFam`
  have out := hStab st1.ε_sym st1.hε_pos st1.hε_le_max st1.symFam
  -- (6) Assemble literal `SwarmV5FinalM2 fb pre` via Module `01`'s thinning adapter
  exact swarmV5FinalM2_of_sublemmas {
    ε_sym := st1.ε_sym
    hε_pos := st1.hε_pos
    hε_le := st1.hε_le
    hε_le_ηM := st1.hε_le_ηM
    symFam := st1.symFam
    W' := st2.W'
    hW'_bij := st2.hW'_bij
    hW'_band_eq := st2.hW'_band_eq
    hW'_band_self_avoid := st2.hW'_band_self_avoid
    hW'_self_central := st2.hW'_self_central
    hW'_env_small_fine := st2.hW'_env_small_fine
    hW'_lf := st2.hW'_lf
    hW'_central_collar := st2.hW'_central_collar
    hW'_foreign_collar := st2.hW'_foreign_collar
    hW'_q_ev := st2.hW'_q_ev
    hW'_own_bodyPunc := st2.hW'_own_bodyPunc
    hW'_foreign_bodyPunc := st2.hW'_foreign_bodyPunc
    hW'_bodyDisc_eq := st2.hW'_bodyDisc_eq
    hW'_transverse := st2.hW'_transverse
    hW'_no_triple := st2.hW'_no_triple
    hW'_outer_meridian_disj := st2.hW'_outer_meridian_disj
    hW'_sym_hit := st2.hW'_sym_hit
    hW'_sym_tr := st2.hW'_sym_tr
    hW'_sym_clear := st2.hW'_sym_clear
    cap_whitney_transverse := st2.cap_whitney_transverse
    cap_avoid_W'_dp := st2.cap_avoid_W'_dp
    W'_avoid_U_segs := st2.W'_avoid_U_segs
    W'_avoid_U_M_par_hits := st2.W'_avoid_U_M_par_hits
    sym_transverse_U_caps := out.sym_transverse_U_caps
    sym_transverse_sym := out.sym_transverse_sym
    sym_pair_fill_U := out.sym_pair_fill_U_reflect hNP
    sym_pair_fill_sym := out.sym_pair_fill_sym_reflect hNP
  }

/-- Specialization of `swarmV5FinalM2_exists_of_clearances` to Module `01`'s
`SwarmV5FinalM1ExtraClear fb pre`. -/
theorem swarmV5FinalM2_exists_of_extraClear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (hExt : SwarmV5FinalM1ExtraClear fb pre) :
    Nonempty (SwarmV5FinalM2 fb pre) :=
  swarmV5FinalM2_exists_of_clearances fb pre
    ⟨fun k l b x hEq => hExt.northPoleClear.1 k l b ⟨x, hEq.symm⟩, hExt.northPoleClear.2⟩
    hExt.M_int_avoid_neck0 hExt.W_avoid_neck0 hExt.M_par_avoid_foreign_ribBox

/-- Specialization of `swarmV5FinalM2_exists_of_clearances` to `SwarmW13Part2CNorthPoleClear fb pre`
and `#20 v5`'s `SwarmW09CFinalM1Extra fb pre` (no `ribBox_closed_avoid_*` assumed). -/
theorem swarmV5FinalM2_exists_of_part6C_extra
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (hNP : SwarmW13Part2CNorthPoleClear fb pre)
    (hEx : SwarmW09CFinalM1Extra fb pre) :
    Nonempty (SwarmV5FinalM2 fb pre) :=
  swarmV5FinalM2_exists_of_clearances fb pre hNP
    hEx.M_int_avoid_neck0 hEx.W_avoid_neck0
    (fun k l hkl => (hEx.M_par_avoid_foreign_ribBox k l hkl).mono_right
      (Set.image_mono swarmV5FinalM2_symRibBoxes_subset_univBox))

/-- Drops `northPoleClear` by reparameterizing each `pre.MB_par k` on `Metric.ball 0 (1 / 8)`
(`swarmV5FinalM2_reparam_MB_northPoleClear`). -/
theorem swarmV5FinalM2_exists_reparam_of_clearances
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (hM_neck0 : ∀ k (side : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 →
      (if side then (pre.MB_par k).core else (pre.MA_par k).core) u ∉
        (pre.C_par k).scaledEmbed '' symNeckSet 0)
    (hW_neck0 : ∀ k l (x : ClosedD2) (q : SphereS2),
      1 / 64 ≤ symRadSqB q.1 → 1 / 64 ≤ symRadSqA q.1 →
      (fb.B.S3.S.whitney l).core x = (pre.C_par k).scaledEmbed (symCore 0 q.1) →
      l = k ∧ x = pre.x_sym k ∧ q = symHitPole)
    (hM_forRib : ∀ k l, k ≠ l →
      Disjoint (Set.range (pre.MA_par k).framing ∪ Set.range (pre.MB_par k).framing)
        ((pre.C_par l).scaledEmbed '' (symRibBoxB ∪ symRibBoxA))) :
    ∃ pre' : SwarmV5FinalM1Pre fb, Nonempty (SwarmV5FinalM2 fb pre') := by
  obtain ⟨pre', _, hNP2, hM_n', hW_n', hM_r'⟩ :=
    swarmV5FinalM2_reparam_MB_northPoleClear fb pre hM_neck0 hW_neck0 hM_forRib
  exact ⟨pre', swarmV5FinalM2_exists_of_clearances fb pre' hNP2 hM_n' hW_n' hM_r'⟩

/-- **Flagship Unconditional Theorem #1 (`swarmV5FinalM2_exists_base_m1_m2`)**:
Unconditionally (`0` extra hypotheses!) inhabits `#66`'s EXACT frozen triple
`(fb : SwarmV5FinalBase η_fill P A, pre : SwarmV5FinalM1Pre fb, m2 : SwarmV5FinalM2 fb pre)`
for every `η_fill`, `M`, `P`, `A`! -/
theorem swarmV5FinalM2_exists_base_m1_m2 :
    ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
      (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))),
      ∃ (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb),
        Nonempty (SwarmV5FinalM2 fb pre) := by
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨fb, pre, ⟨hEx⟩⟩ := swarmW09C_exists_finalBase_m1_extra η_fill P A
  obtain ⟨pre', hm2⟩ := swarmV5FinalM2_exists_reparam_of_clearances fb pre
    hEx.M_int_avoid_neck0 hEx.W_avoid_neck0
    (fun k l hkl => (hEx.M_par_avoid_foreign_ribBox k l hkl).mono_right
      (Set.image_mono swarmV5FinalM2_symRibBoxes_subset_univBox))
  exact ⟨fb, pre', hm2⟩

/-- **Flagship Unconditional Theorem #2 (`swarmV5FinalM2_p1aWhitneyCompletionHyp_v5_canon_of_M3`)**:
Direct reduction of literal `Poincare4DModern.Core.P1AWhitneyCompletionHyp_v5_canon` to
`Poincare4DModern.Core.SwarmV5FinalM3Hyp` ALONE — with Base, M1, AND M2 all discharged
unconditionally on `#66`'s exact frozen specification (`0` M1/M2 hypotheses, `0` frozen edits)! -/
theorem swarmV5FinalM2_p1aWhitneyCompletionHyp_v5_canon_of_M3
    (hM3 : SwarmV5FinalM3Hyp) :
    P1AWhitneyCompletionHyp_v5_canon := by
  apply swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨fb, pre, ⟨m2⟩⟩ := swarmV5FinalM2_exists_base_m1_m2 η_fill P A
  obtain ⟨caps⟩ := hM3 η_fill P A fb pre m2
  exact ⟨m2.S3', fb.B.hcoreF, fun i => by change (fb.B.S3.S.G' i).core = _; rw [fb.B.hG_eq], ⟨caps⟩⟩

end FinalM2Closure

#print axioms swarmV5FinalM2_exists_of_clearances
#print axioms swarmV5FinalM2_exists_of_extraClear
#print axioms swarmV5FinalM2_exists_of_part6C_extra
#print axioms swarmV5FinalM2_exists_reparam_of_clearances
#print axioms swarmV5FinalM2_exists_base_m1_m2
#print axioms swarmV5FinalM2_p1aWhitneyCompletionHyp_v5_canon_of_M3

end Poincare4DModern.Core
