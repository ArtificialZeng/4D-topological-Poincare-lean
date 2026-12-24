import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalA1_01_SpecAndM44D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM2_03A_Stage1Setup4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_Part2C0c1_SymStabilityHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #70 — Final Spec Amendment **A1** M2 Adapter & Ribbon-Fill Bridge (`SwarmV5FinalA1_03_M2AdapterA14D`)

Connects `#69`'s already-compiled `SwarmV5FinalM2_01_AdapterAudit4D`, `02_Step0CleanW4D`
(`swarmV5FinalM2_exists_step0CleanW`), and `03A_Stage1Setup4D` (`swarmV5FinalM2_exists_stage1LocalSetup`)
together with `#48 v2`'s already-compiled `Part2C0a`, `Part2C0b1`, `Part2C0b2`
(`swarmW13_part2C_sym_ribbonA_fill`, `swarmW13_part2C_sym_ribbonB_fill`,
`swarmW13_part2C_segHomotopy_to_disc`), and `Part2C0c1` directly onto **`SwarmV5FinalM2_A1`**!

Key highlights:
1. **Zero `NorthPoleClear` hypothesis!** Under Amendment **A1**, `sym_pair_fill_U` and
   `sym_pair_fill_sym` use globally orientation-consistent `sphereLocalCoreMap4D` (matching
   `Part2C0b1.symCap{B,A}_local_sign_eq` everywhere including `northPoleS2` / `u = 0`).
2. **`swarmW12FineFillRadius η_fill` ribbon-fill upgrade (`Section 1`)**:
   - `swarmV5FinalA1_env_union_fineFill`: upgrades `Part2C0c1.swarmW13_part2C_env_union_small` from
     `η_fill` to `swarmW12FineFillRadius η_fill` (via `stage4PieceRadius_A3 η_fill ≤ swarmW12FineFillRadius η_fill`).
   - `swarmV5FinalA1_cap_fill_both_fineFill` & `swarmV5FinalA1_cap_fill_disc_fineFill`: directly
     wraps `#48 v2`'s compiled 3-leg ribbon fillers `Part2C0b2.swarmW13_part2C_sym_ribbon{A,B}_fill`
     and `swarmW13_part2C_segHomotopy_to_disc` to emit continuous filling discs `D : C(ClosedD2, M)`
     avoiding `bodyObstacle_v4` with **`HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range D)`**!
   - `SwarmV5FinalA1SymStabilityOutput` + `.ofCoreEq`: exact A1 small-`ε` stability package with
     automatic transport across any core-preserving sphere thinning (`swarmV5FinalM2_thin_sym_avoid_closed`).
3. **Full 37-field M2_A1 adapter (`Section 2`)**:
   - Automatically discharges all 10 derived/mechanical fields (`sym_framing_sub_env`,
     `sym_avoid_bodyObs`, `sym_avoid_collar`, `sym_avoid_outer_meridian`, `sym_model_disj_own_caps`,
     `sym_off_diag`, `hW'_small`, `hW'_band_core_clear`, `hW'_dp_open`, `hW'_finite_dp`).
   - Cleanly decouples literal `SwarmV5FinalM2Hyp_A1` into the two orthogonal remaining sub-goals:
     - `SwarmV5FinalM2PushedWHyp_A1` (pushed + cross-generic `W'` from Stage 1 + Stage 2, and
       `SwarmV5FinalM2Step0ToWHyp_A1` explicitly feeding `#69`'s compiled `swarmV5FinalM2_exists_step0CleanW`!), and
     - `SwarmV5FinalM2SymStabilityHyp_A1` (unconditional small-`ε` stability with `sphereLocalCoreMap4D`
       and `swarmW12FineFillRadius η_fill`).
   - Exports flagship theorems:
     - `swarmV5FinalM2_A1_of_sublemmas`
     - `swarmV5FinalM2_A1_of_push_and_stability`
     - `swarmV5FinalM2_A1_of_step0_push_and_stability`
     - `swarmV5Final_m4_A1_of_M2sublemmas_and_M3`

All declarations depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Fine-Fill 3-Leg Ribbon Wrappers & Core-Eq Stability Transport -/

section FineFillRibbonHelpersA1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Exact `swarmW12FineFillRadius η_fill` upgrade of `Part2C0c1.swarmW13_part2C_env_union_small`:
since `pre.env_small k` and `hS` both have radius `chainControlRadius (stage4PieceRadius_A3 η_fill) 3 _`,
their overlapping union has diameter `< stage4PieceRadius_A3 η_fill ≤ swarmW12FineFillRadius η_fill`. -/
lemma swarmV5FinalA1_env_union_fineFill
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb) (k : fb.B.S3.S.κ)
    {S : Set M}
    (hS : HasControlDiameter r (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega)) S)
    (hmeet : (pre.closedEnvelope k ∩ S).Nonempty) :
    HasControlDiameter r (swarmW12FineFillRadius η_fill) (pre.closedEnvelope k ∪ S) := by
  have hst := hasControlDiameter_star_union (ι := Unit) (pre.env_small k)
    (fun _ => hS) (fun _ => hmeet)
  exact hasControlDiameter_mono_radius (swarmV5FinalA1_stage4Piece_le_fineFill η_fill)
    (hst.mono (by rintro x (hx | hx); exact Or.inl hx; exact Or.inr (Set.mem_iUnion.mpr ⟨(), hx⟩)))

/-- **Direct 3-Leg Ribbon Homotopy Filler at `swarmW12FineFillRadius η_fill`**:
Upgrades `Part2C0c1.swarmW13_part2C_cap_fill_both` using `#48 v2`'s compiled
`Part2C0b2.swarmW13_part2C_sym_ribbonA_fill` and `swarmW13_part2C_sym_ribbonB_fill` to certify
exact A1 control diameter `swarmW12FineFillRadius η_fill` (unconditionally, including `u = 0`). -/
theorem swarmV5FinalA1_cap_fill_both_fineFill
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (k : fb.B.S3.S.κ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) (hεM : ε ≤ pre.ηM_sym k / 2)
    (S : SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k) ε (pre.ηM_sym k))
    (s : Bool) (u_pos u_neg : ClosedD2) {γ₂ : C(Set.Icc (0 : ℝ) 1, M)}
    (H_fib : SwarmW09BSegHomotopy M
      ((swarmW13_part2C_Mdisc pre k s).framing.comp ((closedD2SegPath u_pos u_neg).prodMk
        (closedD2SegPath (symSheetOffset hε0 (pre.hηM_pos k) hεM true)
                         (symSheetOffset hε0 (pre.hηM_pos k) hεM false))))
      γ₂)
    (hH_obs : Disjoint (Set.range H_fib.toContinuousMap) fb.B.S3.pkg.bodyObstacle_v4)
    (hH_sm : HasControlDiameter r (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
      (Set.range H_fib.toContinuousMap)) :
    ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2))
      (H : SwarmW09BSegHomotopy M (S.sphere.core.comp γS) γ₂),
      γS swarmUnitI0 = swarmW13_part2C_capPt s u_pos true ∧
      γS swarmUnitI1 = swarmW13_part2C_capPt s u_neg false ∧
      (∀ t, γS t ≠ symHitPole) ∧
      Disjoint (Set.range H.toContinuousMap) fb.B.S3.pkg.bodyObstacle_v4 ∧
      HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range H.toContinuousMap) := by
  have hM_obs := swarmW13_part2C_Mpar_disj_bodyObs fb pre k
  have hRib_obs := pre.ribBox_avoid_bodyObs k
  have hRib_sub : (pre.C_par k).scaledEmbed ''
      (Metric.ball (0 : Euc4) 2 ∩ swarmW09CSymRibUnivBox) ⊆ pre.closedEnvelope k := by
    rintro _ ⟨z, ⟨hz2, _⟩, rfl⟩; exact Or.inr ⟨z, Metric.ball_subset_closedBall hz2, rfl⟩
  cases s
  · obtain ⟨γS, H, h0, h1, hne, hrng⟩ := swarmW13_part2C_sym_ribbonA_fill (pre.hR_par k)
      hε0 (hε1.trans (by norm_num)) (pre.hηM_pos k) hεM
      (fun p hp => pre.hMA_col k p (by linarith)) S u_pos u_neg H_fib
    have hdisj : Disjoint (Set.range H.toContinuousMap) fb.B.S3.pkg.bodyObstacle_v4 :=
      (((hM_obs.mono_left Set.subset_union_left).union_left hRib_obs).union_left hH_obs).mono_left hrng
    have hmeet : (pre.closedEnvelope k ∩ Set.range H_fib.toContinuousMap).Nonempty := by
      refine ⟨H_fib.toContinuousMap (swarmUnitI0, swarmUnitI0), ?_, ⟨_, rfl⟩⟩
      rw [H_fib.top_eq]; exact Or.inl (Or.inl ⟨_, rfl⟩)
    have hsm : HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range H.toContinuousMap) :=
      (swarmV5FinalA1_env_union_fineFill fb pre k hH_sm hmeet).mono
        (hrng.trans (Set.union_subset_union_left _ (Set.union_subset
          (fun _ hx => Or.inl (Or.inl hx)) hRib_sub)))
    exact ⟨γS, H, h0, h1, hne, hdisj, hsm⟩
  · obtain ⟨γS, H, h0, h1, hne, hrng⟩ := swarmW13_part2C_sym_ribbonB_fill (pre.hR_par k)
      hε0 (hε1.trans (by norm_num)) (pre.hηM_pos k) hεM
      (fun p hp => pre.hMB_col k p (by linarith)) S u_pos u_neg H_fib
    have hdisj : Disjoint (Set.range H.toContinuousMap) fb.B.S3.pkg.bodyObstacle_v4 :=
      (((hM_obs.mono_left Set.subset_union_right).union_left hRib_obs).union_left hH_obs).mono_left hrng
    have hmeet : (pre.closedEnvelope k ∩ Set.range H_fib.toContinuousMap).Nonempty := by
      refine ⟨H_fib.toContinuousMap (swarmUnitI0, swarmUnitI0), ?_, ⟨_, rfl⟩⟩
      rw [H_fib.top_eq]; exact Or.inl (Or.inr ⟨_, rfl⟩)
    have hsm : HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range H.toContinuousMap) :=
      (swarmV5FinalA1_env_union_fineFill fb pre k hH_sm hmeet).mono
        (hrng.trans (Set.union_subset_union_left _ (Set.union_subset
          (fun _ hx => Or.inl (Or.inr hx)) hRib_sub)))
    exact ⟨γS, H, h0, h1, hne, hdisj, hsm⟩

/-- Direct continuous-disc version of `swarmV5FinalA1_cap_fill_both_fineFill` via
`Part2C0b2.swarmW13_part2C_segHomotopy_to_disc`, yielding the exact `swarmV5FinalBdyParam` boundary
formula and `HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range D)`. -/
theorem swarmV5FinalA1_cap_fill_disc_fineFill
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (k : fb.B.S3.S.κ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) (hεM : ε ≤ pre.ηM_sym k / 2)
    (S : SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k) ε (pre.ηM_sym k))
    (s : Bool) (u_pos u_neg : ClosedD2) {γ₂ : C(Set.Icc (0 : ℝ) 1, M)}
    (H_fib : SwarmW09BSegHomotopy M
      ((swarmW13_part2C_Mdisc pre k s).framing.comp ((closedD2SegPath u_pos u_neg).prodMk
        (closedD2SegPath (symSheetOffset hε0 (pre.hηM_pos k) hεM true)
                         (symSheetOffset hε0 (pre.hηM_pos k) hεM false))))
      γ₂)
    (hH_obs : Disjoint (Set.range H_fib.toContinuousMap) fb.B.S3.pkg.bodyObstacle_v4)
    (hH_sm : HasControlDiameter r (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
      (Set.range H_fib.toContinuousMap)) :
    ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
      γS ⟨0, left_mem_Icc.mpr zero_le_one⟩ = swarmW13_part2C_capPt s u_pos true ∧
      γS ⟨1, right_mem_Icc.mpr zero_le_one⟩ = swarmW13_part2C_capPt s u_neg false ∧
      (∀ t, γS t ≠ symHitPole) ∧
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        if 0 ≤ z.1 1 then S.sphere.core (γS (swarmV5FinalBdyParam z))
        else γ₂ (swarmV5FinalBdyParam z)) ∧
      Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
      HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range D) := by
  obtain ⟨γS, H, h0, h1, hne, hobs, hsm⟩ :=
    swarmV5FinalA1_cap_fill_both_fineFill fb pre k hε0 hε1 hεM S s u_pos u_neg H_fib hH_obs hH_sm
  obtain ⟨D, hbdy, hrng⟩ := swarmW13_part2C_segHomotopy_to_disc H
  exact ⟨γS, D, h0, h1, hne, hbdy, hobs.mono_left hrng, hsm.mono hrng⟩

/-- **Exact Amendment-A1 Small-`ε` Symmetric-Sphere Stability Package** (NO `NorthPoleClear`!):
Contains the exact 4 symmetric-sphere transversality & Clause-6 ribbon-fill obligations of
`SwarmV5FinalM2_A1` (`sphereLocalCoreMap4D` at `sphereLocalCoord4D` + `swarmW12FineFillRadius η_fill`). -/
structure SwarmV5FinalA1SymStabilityOutput
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (ε : fb.B.S3.S.κ → ℝ)
    (sym : ∀ k, SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k)
      (ε k) (pre.ηM_sym k)) where
  sym_transverse_U_caps : ∀ k l (b : Bool) (u : SphereS2) (x : ClosedD2),
    IsManifoldTransverseAt 4 (swarmV5SphereCoreAt (sym k).sphere u)
      (if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l))
      0 x.1
  sym_transverse_sym : ∀ k l (u v : SphereS2), (k, u) ≠ (l, v) →
    IsManifoldTransverseAt 4 (swarmV5SphereCoreAt (sym k).sphere u)
      (swarmV5SphereCoreAt (sym l).sphere v) 0 0
  sym_pair_fill_U : ∀ k l (b : Bool),
    let f : C(SphereS2, M) := (sym k).sphere.core
    let g : C(ClosedD2, M) := swarmV5FinalUCore fb l b
    let gMap : Euc 2 → M :=
      if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l)
    ∃ inv : {p : SphereS2 × ClosedD2 | f p.1 = g p.2} → {p : SphereS2 × ClosedD2 | f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (sym k).sphere (inv p).1.1) gMap
          (sphereLocalCoord4D (inv p).1.1) (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (sym k).sphere p.1.1) gMap
          (sphereLocalCoord4D p.1.1) p.1.2.1))) ∧
      (∀ p : {p : SphereS2 × ClosedD2 | f p.1 = g p.2},
        ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γS ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
        γS ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        (∀ t, γS t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f (γS (swarmV5FinalBdyParam z))
          else g (closedD2SegPath p.1.2 (inv p).1.2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range D))
  sym_pair_fill_sym : ∀ k l,
    let f : C(SphereS2, M) := (sym k).sphere.core
    let g : C(SphereS2, M) := (sym l).sphere.core
    ∃ inv : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2} →
        {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (sym k).sphere (inv p).1.1)
          (sphereLocalCoreMap4D (sym l).sphere (inv p).1.2)
          (sphereLocalCoord4D (inv p).1.1) (sphereLocalCoord4D (inv p).1.2)) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (sym k).sphere p.1.1)
          (sphereLocalCoreMap4D (sym l).sphere p.1.2)
          (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)))) ∧
      (∀ p : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2},
        ∃ (γ1 γ2 : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γ1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
        γ1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        γ2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.2 ∧
        γ2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.2 ∧
        (∀ t, γ1 t ≠ symHitPole) ∧ (∀ t, γ2 t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f (γ1 (swarmV5FinalBdyParam z))
          else g (γ2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range D))

private lemma a1_sphereLocalCoreMap4D_eq_of_core_eq
    {S₁ S₂ : CInfFramedSphere M K} (hc : S₁.core = S₂.core) (u : SphereS2) :
    sphereLocalCoreMap4D S₁ u = sphereLocalCoreMap4D S₂ u := by
  funext v
  have hmem : sphereLocalParam4D u v ∈ SphereS2 := by
    unfold sphereLocalParam4D; split_ifs
    · exact sphereS2HemispherePlus_mem_sphere v
    · rw [SphereS2, mem_sphere_zero_iff_norm]; unfold sphereS2HemisphereMinusOriented
      set w : Euc 2 := WithLp.toLp 2 ![v 0, -v 1]; have hd := stereoDenom_ne_zero w
      have hsq : ‖sphereS2HemisphereMinus w‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [sphereS2HemisphereMinus, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        unfold stereoDenom at hd ⊢; field_simp [hd]; ring
      nlinarith [norm_nonneg (sphereS2HemisphereMinus w)]
  let q : SphereS2 := ⟨sphereLocalParam4D u v, hmem⟩
  change S₁.extMap (q.1, (0 : Euc 2)) = S₂.extMap (q.1, (0 : Euc 2))
  rw [S₁.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩,
    S₂.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩]
  exact congrArg (fun f : C(SphereS2, M) => f q) hc

/-- Transport `SwarmV5FinalA1SymStabilityOutput` across any sphere thinning preserving `.core`! -/
def SwarmV5FinalA1SymStabilityOutput.ofCoreEq
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {ε : fb.B.S3.S.κ → ℝ}
    {sym sym' : ∀ k, SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k)
      (ε k) (pre.ηM_sym k)}
    (h : SwarmV5FinalA1SymStabilityOutput fb pre ε sym)
    (hcore : ∀ k, (sym' k).sphere.core = (sym k).sphere.core) :
    SwarmV5FinalA1SymStabilityOutput fb pre ε sym' where
  sym_transverse_U_caps := fun k l b u x => by
    rw [swarmW13_sphereCoreAt_eq_of_core_eq (hcore k) u]
    exact h.sym_transverse_U_caps k l b u x
  sym_transverse_sym := fun k l u v hne => by
    rw [swarmW13_sphereCoreAt_eq_of_core_eq (hcore k) u,
      swarmW13_sphereCoreAt_eq_of_core_eq (hcore l) v]
    exact h.sym_transverse_sym k l u v hne
  sym_pair_fill_U := fun k l b => by
    have hcp : ∀ q, (sym' k).sphere.core q = (sym k).sphere.core q := fun q =>
      congrArg (fun f : C(SphereS2, M) => f q) (hcore k)
    have hloc := a1_sphereLocalCoreMap4D_eq_of_core_eq (hcore k)
    obtain ⟨inv, hi, hnf, hsgn, hfill⟩ := h.sym_pair_fill_U k l b
    let toO : {p : SphereS2 × ClosedD2 | (sym' k).sphere.core p.1 = swarmV5FinalUCore fb l b p.2} →
        {p : SphereS2 × ClosedD2 | (sym k).sphere.core p.1 = swarmV5FinalUCore fb l b p.2} :=
      fun p => ⟨p.1, (hcp p.1.1).symm.trans p.2⟩
    let ofO : {p : SphereS2 × ClosedD2 | (sym k).sphere.core p.1 = swarmV5FinalUCore fb l b p.2} →
        {p : SphereS2 × ClosedD2 | (sym' k).sphere.core p.1 = swarmV5FinalUCore fb l b p.2} :=
      fun p => ⟨p.1, (hcp p.1.1).trans p.2⟩
    refine ⟨fun p => ofO (inv (toO p)),
      fun p => Subtype.ext (congrArg (fun x => x.1) (hi (toO p))),
      fun p he => hnf (toO p) (Subtype.ext (congrArg (fun x => x.1) he)),
      fun p => by dsimp only [ofO, toO]; rw [hloc, hloc]; exact hsgn (toO p),
      fun p => by
        obtain ⟨γS, D, h0, h1, hne, hbdy, hobs, hsm⟩ := hfill (toO p)
        refine ⟨γS, D, h0, h1, hne, fun z => ?_, hobs, hsm⟩
        dsimp only [ofO, toO]; rw [hbdy z]; split_ifs with hz
        · exact (hcp _).symm
        · rfl⟩
  sym_pair_fill_sym := fun k l => by
    have hcpk : ∀ q, (sym' k).sphere.core q = (sym k).sphere.core q := fun q =>
      congrArg (fun f : C(SphereS2, M) => f q) (hcore k)
    have hcpl : ∀ q, (sym' l).sphere.core q = (sym l).sphere.core q := fun q =>
      congrArg (fun f : C(SphereS2, M) => f q) (hcore l)
    have hlock := a1_sphereLocalCoreMap4D_eq_of_core_eq (hcore k)
    have hlocl := a1_sphereLocalCoreMap4D_eq_of_core_eq (hcore l)
    obtain ⟨inv, hi, hnf, hsgn, hfill⟩ := h.sym_pair_fill_sym k l
    let toO : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ (sym' k).sphere.core p.1 = (sym' l).sphere.core p.2} →
        {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ (sym k).sphere.core p.1 = (sym l).sphere.core p.2} :=
      fun p => ⟨p.1, p.2.1, ((hcpk p.1.1).symm.trans p.2.2).trans (hcpl p.1.2)⟩
    let ofO : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ (sym k).sphere.core p.1 = (sym l).sphere.core p.2} →
        {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ (sym' k).sphere.core p.1 = (sym' l).sphere.core p.2} :=
      fun p => ⟨p.1, p.2.1, ((hcpk p.1.1).trans p.2.2).trans (hcpl p.1.2).symm⟩
    refine ⟨fun p => ofO (inv (toO p)),
      fun p => Subtype.ext (congrArg (fun x => x.1) (hi (toO p))),
      fun p he => hnf (toO p) (Subtype.ext (congrArg (fun x => x.1) he)),
      fun p => by dsimp only [ofO, toO]; rw [hlock, hlocl, hlock, hlocl]; exact hsgn (toO p),
      fun p => by
        obtain ⟨γ1, γ2, D, h0, h1, h2, h3, hne1, hne2, hbdy, hobs, hsm⟩ := hfill (toO p)
        refine ⟨γ1, γ2, D, h0, h1, h2, h3, hne1, hne2, fun z => ?_, hobs, hsm⟩
        dsimp only [ofO, toO]; rw [hbdy z]; split_ifs with hz
        · exact (hcpk _).symm
        · exact (hcpl _).symm⟩

end FineFillRibbonHelpersA1

/-! ## Section 2: Complete 37-Field `SwarmV5FinalM2_A1` Adapter & Decoupled Sublemmas -/

section M2A1AdapterAndSublemmas

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Pushed + Cross-Generic Whitney Disc Package (`SwarmV5FinalM2PushedW_A1 fb pre ε_sym symFam`)**:
The exact geometric output of Step 0 (`swarmV5FinalM2_exists_step0CleanW`, already compiled!) +
Stage 1 multi-sphere ribbon push + Stage 2 cross-generic finish, with all 10 derived/mechanical
fields omitted (discharged automatically in `swarmV5FinalM2_A1_build_of_sublemmas`). -/
structure SwarmV5FinalM2PushedW_A1
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (ε_sym : fb.B.S3.S.κ → ℝ)
    (symFam : SwarmV5FinalSymSphereFamily fb pre.C_par pre.MA_par pre.MB_par pre.ηM_sym pre.x_sym ε_sym) where
  W' : ∀ k, CInfFramedDisc (fb.B.S3.S.b_W k)
  hW'_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((W' k).extMap (handleToEuc4 p)) ∘ (W' k).extMap) (handleToEuc4 p))
  hW'_band_eq : ∀ k (p : StandardHandle), fb.B.S3.bandStart k ≤ ‖(p.1 : Euc 2)‖ →
    (W' k).framing p = (fb.B.S3.S.whitney k).framing p
  hW'_band_self_avoid : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < fb.B.S3.bandStart l →
    (W' l).core x ∉
      (fb.B.S3.S.whitney l).framing '' {p : StandardHandle | fb.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖}
  hW'_self_central : ∀ k (x y : ClosedD2), x ≠ y → (W' k).core x = (W' k).core y →
    ‖(x : Euc 2)‖ < fb.B.S3.bandStart k ∧ ‖(y : Euc 2)‖ < fb.B.S3.bandStart k
  hW'_env_small_fine : ∀ l, HasControlDiameter r
    (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
    (Set.range (W' l).framing ∪ pre.closedEnvelope l)
  hW'_lf : LocallyFinite fun k => Set.range (W' k).framing
  hW'_central_collar : ∀ k (x : ClosedD2), ‖(x : Euc 2)‖ < 1 →
    (W' k).core x ∉ (fb.B.S3.S.outerCollar k).collarMap '' outerCollarClosedHalf
  hW'_foreign_collar : ∀ k l, k ≠ l →
    Disjoint (Set.range (W' k).core) (Set.range (fb.B.S3.S.outerCollar l).collarMap)
  hW'_q_ev : ∀ k (x : ClosedD2), (fb.B.S3.S.whitney k).core x = fb.B.S3.pkg.q k →
    discCoreMap4D (W' k) =ᶠ[𝓝 x.1] discCoreMap4D (fb.B.S3.S.whitney k)
  hW'_own_bodyPunc : ∀ k (x : ClosedD2),
    (W' k).core x ∈ (fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (fb.B.S3.pkg.lift k).punctureCap.disc.framing →
    (W' k).core x = (fb.B.S3.S.whitney k).core x
  hW'_foreign_bodyPunc : ∀ k l, k ≠ l →
    Disjoint (Set.range (W' l).core)
      ((fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
        Set.range (fb.B.S3.pkg.lift k).punctureCap.disc.framing)
  hW'_bodyDisc_eq : ∀ l (x : ClosedD2),
    (fb.B.S3.S.whitney l).core x ∈ (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' swarmV5SealBodyModelDisc →
    (W' l).core x = (fb.B.S3.S.whitney l).core x
  hW'_transverse : ∀ (k l : fb.B.S3.S.κ) (x y : ClosedD2), (k, x) ≠ (l, y) →
    IsManifoldTransverseAt 4 (discCoreMap4D (W' k)) (discCoreMap4D (W' l)) x.1 y.1
  hW'_no_triple : ∀ (k l m : fb.B.S3.S.κ) (x y z : ClosedD2),
    (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
    (W' k).core x = (W' l).core y → (W' k).core x ≠ (W' m).core z
  hW'_outer_meridian_disj : ∀ k l (b : Bool),
    Disjoint (Set.range (W' l).core)
      (fb.B.S3.pkg.rawMeridianFraming k b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  hW'_sym_hit : ∀ k, (W' k).core (pre.x_sym k) = pre.sym_q k
  hW'_sym_tr : ∀ k, IsManifoldTransverseAt 4 (discCoreMap4D (W' k))
    (swarmV5SphereCoreAt (symFam.sph k).sphere symHitPole) (pre.x_sym k).1 0
  hW'_sym_clear : ∀ l k (x : ClosedD2) (u : SphereS2),
    (symFam.sph k).sphere.core u = (W' l).core x → l = k ∧ x = pre.x_sym k ∧ u = symHitPole
  cap_whitney_transverse : ∀ k l (b : Bool) (x y : ClosedD2),
    IsManifoldTransverseAt 4
      (if b then discCoreMap4D (fb.U.meridianB_tubed k) else discCoreMap4D (fb.U.meridianA_tubed k))
      (discCoreMap4D (W' l)) x.1 y.1
  cap_avoid_W'_dp : ∀ k b (x : ClosedD2) (l₁ l₂ : fb.B.S3.S.κ) (y₁ y₂ : ClosedD2),
    (l₁, y₁) ≠ (l₂, y₂) → (W' l₁).core y₁ = (W' l₂).core y₂ →
    swarmV5FinalUCore fb k b x ≠ (W' l₁).core y₁
  W'_avoid_U_segs : ∀ k l (b : Bool) (x : ClosedD2),
    x ∈ swarmV5FinalUSegSet fb k b → swarmV5FinalUCore fb k b x ∉ Set.range (W' l).core
  W'_avoid_U_M_par_hits : ∀ k l m (b s : Bool) (x u : ClosedD2),
    swarmV5FinalUCore fb k b x = (if s then (pre.MB_par m).core else (pre.MA_par m).core) u →
    swarmV5FinalUCore fb k b x ∉ Set.range (W' l).core

/-- **Minimal Audited M2_A1 Sublemmas Bundle (`SwarmV5FinalM2Sublemmas_A1 fb pre`)**:
Combines `(ε_sym, symFam)`, `pushedW : SwarmV5FinalM2PushedW_A1`, and
`stab : SwarmV5FinalA1SymStabilityOutput` (**zero `NorthPoleClear`!**). -/
structure SwarmV5FinalM2Sublemmas_A1
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb) where
  ε_sym : fb.B.S3.S.κ → ℝ
  hε_pos : ∀ k, 0 < ε_sym k
  hε_le : ∀ k, ε_sym k ≤ 1 / 64
  hε_le_ηM : ∀ k, ε_sym k ≤ pre.ηM_sym k / 2
  symFam : SwarmV5FinalSymSphereFamily fb pre.C_par pre.MA_par pre.MB_par pre.ηM_sym pre.x_sym ε_sym
  pushedW : SwarmV5FinalM2PushedW_A1 fb pre ε_sym symFam
  stab : SwarmV5FinalA1SymStabilityOutput fb pre ε_sym symFam.sph

/-- **Full 37-Field `SwarmV5FinalM2_A1` Assembler**:
Automatically discharges all 10 derived/mechanical fields (`sym_framing_sub_env`,
`sym_avoid_bodyObs`, `sym_avoid_collar`, `sym_avoid_outer_meridian`, `sym_model_disj_own_caps`,
`sym_off_diag`, `hW'_small`, `hW'_band_core_clear`, `hW'_dp_open`, `hW'_finite_dp`) using
`#69`'s compiled `swarmV5FinalM2_thin_sym_avoid_closed`, `swarmV5M2_collar_stability_self`,
and `SwarmV5FinalA1SymStabilityOutput.ofCoreEq`. -/
theorem swarmV5FinalM2_A1_build_of_sublemmas
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (sub : SwarmV5FinalM2Sublemmas_A1 fb pre) :
    Nonempty (SwarmV5FinalM2_A1 fb pre) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let pw := sub.pushedW
  have hThin_ex : ∀ k : fb.B.S3.S.κ,
      ∃ S' : SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k)
          (sub.ε_sym k) (pre.ηM_sym k),
        S'.sphere.core = (sub.symFam.sph k).sphere.core ∧
        (∀ q w, ∃ w', S'.sphere.framing (q, w) = (sub.symFam.sph k).sphere.framing (q, w')) ∧
        Set.range S'.sphere.framing ⊆ Set.range (sub.symFam.sph k).sphere.framing ∧
        Disjoint (Set.range S'.sphere.framing)
          (⋃ l : fb.B.S3.S.κ, if l = k then (∅ : Set M) else Set.range (pw.W' l).core) := fun k => by
    let F : fb.B.S3.S.κ → Set M := fun l => if l = k then ∅ else Set.range (pw.W' l).core
    have hF_lf : LocallyFinite F := pw.hW'_lf.subset fun l => by
      dsimp only [F]; split_ifs
      · exact empty_subset _
      · exact (pw.W' l).range_core_subset
    have hZ_cl : IsClosed (⋃ l, F l) := hF_lf.isClosed_iUnion fun l => by
      dsimp only [F]; split_ifs
      · exact isClosed_empty
      · exact (isCompact_range (pw.W' l).core.continuous).isClosed
    have hZ_disj : Disjoint (Set.range (sub.symFam.sph k).sphere.core) (⋃ l, F l) := by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hmem
      obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hmem
      dsimp only [F] at hl; split_ifs at hl with hlk
      · exact hl
      · obtain ⟨x, hx⟩ := hl
        exact hlk (pw.hW'_sym_clear l k x u hx.symm).1
    exact swarmV5FinalM2_thin_sym_avoid_closed (pre.hR_par k) (sub.hε_pos k)
      ((sub.hε_le k).trans (by norm_num)) (pre.hηM_pos k)
      (fun p hp => pre.hMA_col k p (by linarith))
      (fun p hp => pre.hMB_col k p (by linarith))
      (sub.symFam.sph k) hZ_cl hZ_disj
  choose sym' hsym_core hsym_fib hsym_sub hsym_disj using hThin_ex
  let stab' := sub.stab.ofCoreEq hsym_core
  have hdp_open : ∀ k (x y : ClosedD2), x ≠ y → (pw.W' k).core x = (pw.W' k).core y →
      (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2 := fun k x y hne hEq => by
    have hc := pw.hW'_self_central k x y hne hEq
    have hlt : fb.B.S3.bandStart k < 1 := (fb.B.S3.bandStart_lt_half k).trans (by norm_num)
    exact ⟨mem_ball_zero_iff.mpr (hc.1.trans hlt), mem_ball_zero_iff.mpr (hc.2.trans hlt)⟩
  refine ⟨{
    ε_sym := sub.ε_sym
    hε_pos := sub.hε_pos
    hε_le := sub.hε_le
    hε_le_ηM := sub.hε_le_ηM
    sym := sym'
    sym_framing_sub_env := fun k => (hsym_sub k).trans (sub.symFam.framing_sub_env k)
    sym_avoid_bodyObs := fun k => (sub.symFam.framing_disj_bodyObs k).mono_left (hsym_sub k)
    sym_avoid_collar := fun k l => (sub.symFam.framing_disj_outerCollar k l).mono_left (hsym_sub k)
    sym_avoid_outer_meridian := fun k l b =>
      (sub.symFam.framing_disj_outer_rawMer k l b).mono_left (hsym_sub k)
    W' := pw.W'
    hW'_bij := pw.hW'_bij
    hW'_band_eq := pw.hW'_band_eq
    hW'_band_core_clear := fun k x q hx hq _ hEq =>
      pw.hW'_band_self_avoid k x hx ⟨q, hq, hEq.symm⟩
    hW'_dp_open := hdp_open
    hW'_finite_dp := fun k =>
      (swarmV5M2_collar_stability_self P.orient (pw.W' k) (pw.hW'_bij k)
        (fun x y hne hEq => let h := hdp_open k x y hne hEq; ⟨mem_ball_zero_iff.mp h.1, mem_ball_zero_iff.mp h.2⟩)
        (fun x y hne hEq => (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr
          (pw.hW'_transverse k k x y (fun h => hne (by cases h; rfl))))).1
    hW'_small := fun k =>
      (hasControlDiameter_mono_radius
        (chainControlRadius_le_self (stage4PieceRadius_A3 η_fill) (by omega))
        (pw.hW'_env_small_fine k)).mono Set.subset_union_left
    hW'_lf := pw.hW'_lf
    hW'_central_collar := pw.hW'_central_collar
    hW'_foreign_collar := pw.hW'_foreign_collar
    hW'_q_ev := pw.hW'_q_ev
    hW'_own_bodyPunc := pw.hW'_own_bodyPunc
    hW'_foreign_bodyPunc := pw.hW'_foreign_bodyPunc
    hW'_transverse := pw.hW'_transverse
    hW'_no_triple := pw.hW'_no_triple
    hW'_outer_meridian_disj := pw.hW'_outer_meridian_disj
    sym_hit_unique := fun k => ⟨pre.x_sym k, pw.hW'_sym_hit k,
      by rw [swarmW13_sphereCoreAt_eq_of_core_eq (hsym_core k) symHitPole]; exact pw.hW'_sym_tr k,
      fun u y hEq => by
        rw [hsym_core k] at hEq
        obtain ⟨_, hy, hu⟩ := pw.hW'_sym_clear k k y u hEq
        exact ⟨hu, hy⟩⟩
    sym_off_diag := fun k l hkl => (hsym_disj k).mono_right fun y hy =>
      Set.mem_iUnion.mpr ⟨l, by simp [Ne.symm hkl, hy]⟩
    cap_whitney_transverse := pw.cap_whitney_transverse
    hW'_env_small_fine := pw.hW'_env_small_fine
    hW'_band_self_avoid := pw.hW'_band_self_avoid
    hW'_bodyDisc_eq := pw.hW'_bodyDisc_eq
    cap_avoid_W'_dp := pw.cap_avoid_W'_dp
    W'_avoid_U_segs := pw.W'_avoid_U_segs
    W'_avoid_U_M_par_hits := pw.W'_avoid_U_M_par_hits
    sym_model_disj_own_caps := fun l q q' w w' hB hA hcap hEq => by
      obtain ⟨w₁, hw₁⟩ := hsym_fib l q w
      obtain ⟨w₂, hw₂⟩ := hsym_fib l q' w'
      rw [hw₁, hw₂] at hEq
      exact sub.symFam.model_disj_own_caps l q q' w₁ w₂ hB hA hcap hEq
    sym_transverse_U_caps := stab'.sym_transverse_U_caps
    sym_transverse_sym := stab'.sym_transverse_sym
    sym_pair_fill_U := stab'.sym_pair_fill_U
    sym_pair_fill_sym := stab'.sym_pair_fill_sym
  }⟩

/-- Gateable Prop-level bundle of `SwarmV5FinalM2Sublemmas_A1`. -/
def SwarmV5FinalM2SublemmasHyp_A1 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb),
    Nonempty (SwarmV5FinalM2Sublemmas_A1 fb pre)

/-- **Orthogonal M2_A1 Residual #1 (`#48 v2` Small-`ε` Stability, NO `NorthPoleClear`)**:
Every `(fb, pre)` admits a positive threshold `ε_stab : κ → ℝ` such that ANY `symFam` with
`0 < ε k ≤ min (1/64) (min (pre.ηM_sym k / 2) (ε_stab k))` achieves `SwarmV5FinalA1SymStabilityOutput`
(`sym_transverse_U_caps`, `sym_transverse_sym`, and the two A1 Clause-6 ribbon fillers at
`sphereLocalCoreMap4D` + `swarmW12FineFillRadius η_fill`). -/
def SwarmV5FinalM2SymStabilityHyp_A1 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb),
    ∃ ε_stab : fb.B.S3.S.κ → ℝ, (∀ k, 0 < ε_stab k) ∧
      ∀ (ε : fb.B.S3.S.κ → ℝ),
        (∀ k, 0 < ε k) → (∀ k, ε k ≤ 1 / 64) → (∀ k, ε k ≤ pre.ηM_sym k / 2) →
        (∀ k, ε k ≤ ε_stab k) →
        ∀ (symFam : SwarmV5FinalSymSphereFamily fb pre.C_par pre.MA_par pre.MB_par pre.ηM_sym pre.x_sym ε),
          Nonempty (SwarmV5FinalA1SymStabilityOutput fb pre ε symFam.sph)

/-- **Orthogonal M2_A1 Residual #2 (`#69` Multi-Sphere Ribbon Push + Cross-Generic Finish)**:
Given any positive upper bound `ε_cap : κ → ℝ`, construct `ε ≤ ε_cap`, `symFam`, and pushed
cross-generic Whitney discs `SwarmV5FinalM2PushedW_A1 fb pre ε symFam`. -/
def SwarmV5FinalM2PushedWHyp_A1 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (ε_cap : fb.B.S3.S.κ → ℝ), (∀ k, 0 < ε_cap k) →
    ∃ (ε : fb.B.S3.S.κ → ℝ)
      (_ : ∀ k, 0 < ε k) (_ : ∀ k, ε k ≤ 1 / 64) (_ : ∀ k, ε k ≤ pre.ηM_sym k / 2)
      (_ : ∀ k, ε k ≤ ε_cap k)
      (symFam : SwarmV5FinalSymSphereFamily fb pre.C_par pre.MA_par pre.MB_par pre.ηM_sym pre.x_sym ε),
      Nonempty (SwarmV5FinalM2PushedW_A1 fb pre ε symFam)

/-- **Step-0-Seeded Variant (`SwarmV5FinalM2Step0ToWHyp_A1`)**:
Accepts `#69`'s already-compiled `st0 : SwarmV5FinalStep0W fb pre` (produced by
`swarmV5FinalM2_exists_step0CleanW`) directly, isolating Stage 1 (multi-sphere ribbon push) +
Stage 2 (cross-generic finish) after Step 0! -/
def SwarmV5FinalM2Step0ToWHyp_A1 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (_st0 : SwarmV5FinalStep0W fb pre)
    (ε_cap : fb.B.S3.S.κ → ℝ), (∀ k, 0 < ε_cap k) →
    ∃ (ε : fb.B.S3.S.κ → ℝ)
      (_ : ∀ k, 0 < ε k) (_ : ∀ k, ε k ≤ 1 / 64) (_ : ∀ k, ε k ≤ pre.ηM_sym k / 2)
      (_ : ∀ k, ε k ≤ ε_cap k)
      (symFam : SwarmV5FinalSymSphereFamily fb pre.C_par pre.MA_par pre.MB_par pre.ηM_sym pre.x_sym ε),
      Nonempty (SwarmV5FinalM2PushedW_A1 fb pre ε symFam)

/-- `W_avoid_neck0` static M1 clearance predicate consumed by `#69`'s compiled
`swarmV5FinalM2_exists_step0CleanW`. -/
def SwarmV5FinalM2Neck0ClearHyp : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (k l : fb.B.S3.S.κ) (x : ClosedD2) (q : SphereS2),
    1 / 64 ≤ symRadSqB q.1 → 1 / 64 ≤ symRadSqA q.1 →
    (fb.B.S3.S.whitney l).core x = (pre.C_par k).scaledEmbed (symCore 0 q.1) →
    l = k ∧ x = pre.x_sym k ∧ q = symHitPole

/-- **Flagship A1-M2 Theorem #1 (`swarmV5FinalM2_A1_of_sublemmas`)**:
Reduces literal `SwarmV5FinalM2Hyp_A1` to `SwarmV5FinalM2SublemmasHyp_A1`, discharging all 10
derived/mechanical framing and self-dp fields automatically (ZERO `NorthPoleClear`!). -/
theorem swarmV5FinalM2_A1_of_sublemmas
    (hSub : SwarmV5FinalM2SublemmasHyp_A1) :
    SwarmV5FinalM2Hyp_A1 := by
  intro η_fill M _ _ _ _ r K ι P A fb pre
  obtain ⟨sub⟩ := hSub η_fill P A fb pre
  exact swarmV5FinalM2_A1_build_of_sublemmas sub

/-- **Flagship A1-M2 Theorem #2 (`swarmV5FinalM2_A1_of_push_and_stability`)**:
Cleanly decouples `SwarmV5FinalM2Hyp_A1` into `#69`'s `SwarmV5FinalM2PushedWHyp_A1` and `#48 v2`'s
unconditional `SwarmV5FinalM2SymStabilityHyp_A1`. -/
theorem swarmV5FinalM2_A1_of_push_and_stability
    (hPush : SwarmV5FinalM2PushedWHyp_A1)
    (hStab : SwarmV5FinalM2SymStabilityHyp_A1) :
    SwarmV5FinalM2Hyp_A1 := by
  apply swarmV5FinalM2_A1_of_sublemmas
  intro η_fill M _ _ _ _ r K ι P A fb pre
  obtain ⟨ε_stab, hε_stab_pos, hstab_spec⟩ := hStab η_fill P A fb pre
  obtain ⟨ε, hε0, hε64, hεM, hε_le_s, symFam, ⟨pw⟩⟩ := hPush η_fill P A fb pre ε_stab hε_stab_pos
  obtain ⟨stab⟩ := hstab_spec ε hε0 hε64 hεM hε_le_s symFam
  exact ⟨{
    ε_sym := ε, hε_pos := hε0, hε_le := hε64, hε_le_ηM := hεM,
    symFam := symFam, pushedW := pw, stab := stab
  }⟩

/-- **Flagship A1-M2 Theorem #3 (`swarmV5FinalM2_A1_of_step0_push_and_stability`)**:
Explicitly invokes `#69`'s compiled `swarmV5FinalM2_exists_step0CleanW` to discharge Step 0
(`W₀ ↦ W₁`) before handing off to Stage 1 + Stage 2 (`SwarmV5FinalM2Step0ToWHyp_A1`) and
`SwarmV5FinalM2SymStabilityHyp_A1`. -/
theorem swarmV5FinalM2_A1_of_step0_push_and_stability
    (hNeck0 : SwarmV5FinalM2Neck0ClearHyp)
    (hStage12 : SwarmV5FinalM2Step0ToWHyp_A1)
    (hStab : SwarmV5FinalM2SymStabilityHyp_A1) :
    SwarmV5FinalM2Hyp_A1 :=
  swarmV5FinalM2_A1_of_push_and_stability
    (fun η_fill _ _ _ _ _ _ _ _ P A fb pre ε_cap hε_cap => by
      obtain ⟨st0⟩ := swarmV5FinalM2_exists_step0CleanW fb pre (hNeck0 η_fill P A fb pre)
      exact hStage12 η_fill P A fb pre st0 ε_cap hε_cap)
    hStab

/-- **Direct A1-M4 Composition from M2_A1 Sublemmas + M3_A1**:
BASE & M1 discharged unconditionally via `swarmV5Final_exists_base_and_m1`. -/
theorem swarmV5Final_m4_A1_of_M2sublemmas_and_M3
    (hM2Sub : SwarmV5FinalM2SublemmasHyp_A1)
    (hM3 : SwarmV5FinalM3Hyp_A1) :
    P1AWhitneyCompletionHyp_v5_canon :=
  swarmV5Final_m4_A1_p1aWhitneyCompletionHyp_v5_canon_of_M2_M3
    (swarmV5FinalM2_A1_of_sublemmas hM2Sub) hM3

end M2A1AdapterAndSublemmas

#print axioms swarmV5FinalA1_cap_fill_disc_fineFill
#print axioms swarmV5FinalM2_A1_of_sublemmas
#print axioms swarmV5FinalM2_A1_of_push_and_stability
#print axioms swarmV5FinalM2_A1_of_step0_push_and_stability
#print axioms swarmV5Final_m4_A1_of_M2sublemmas_and_M3

end Poincare4DModern.Core
