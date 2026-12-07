import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3_05_Clause6AndFinalCloser4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM2_04_FinalM2Closer4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalA1_04_SymStabilityAndM2Close4D

/-!
# AGY #68 — Swarm V5 Final M3 Part 6: Unconditional End-to-End Frontier #2 Bridge

Combines:
- `#20 v5`'s compiled unconditional `Part6C2a.swarmW09C_exists_finalBase_m1_extra` (`BASE + M1` + 3 static clearances),
- `#69`'s compiled `SwarmV5FinalM2_04B.swarmV5FinalM2_reparam_MB_northPoleClear`, Step 0, Stage 1, Stage 2,
  `swarmV5FinalM2_thin_sym_avoid_closed`, and `#48 v2`'s `Part2C0c3` small-`ε` stability (`out69`),
- `#70`'s compiled Amendment-A1 unconditional `swarmV5FinalM2_A1_exists_epsMax_stability` (`outA1`, matching
  our `SwarmV5FinalM2SymFillRepaired` verbatim!), and
- `#68`'s full 30-field M3 closer `swarmV5FinalM3_exists_of_repairedFill` (`05_Clause6AndFinalCloser4D`),

with **ZERO** edits to any frozen or sibling file and **ZERO** `Accept/*` / `Final/*` changes, to prove:
1. **`swarmV5FinalM3_exists_base_m1_m2_repaired`** (**UNCONDITIONAL, 0 extra hypotheses**):
   inhabits `(fb : SwarmV5FinalBase η_fill P A, pre : SwarmV5FinalM1Pre fb, m2 : SwarmV5FinalM2 fb pre,
   rep : SwarmV5FinalM2SymFillRepaired fb pre m2)` simultaneously on `#66`'s exact frozen types
   (establishing 100% non-vacuity of `swarmV5FinalM3_exists_of_repairedFill`!).
2. **`swarmV5FinalM3_p1aWhitneyCompletionHyp_v5_canon : P1AWhitneyCompletionHyp_v5_canon`**
   (**UNCONDITIONAL, 0 extra hypotheses**): literal closure of Frontier #2 (`P1AWhitneyCompletionHyp_v5_canon`)!

All declarations depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section UncondBridge

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
private lemma transport_fill_U_eq
    (orient : SmoothOrientation4D M) (η_fill : ControlRadius) (bodyObs : Set M)
    {f₁ f₂ : C(SphereS2, M)} {g : C(ClosedD2, M)}
    {c₁ c₂ : SphereS2 → Euc 2 → M} {gMap : Euc 2 → M}
    (hf : f₁ = f₂) (hc : ∀ u, c₁ u = c₂ u)
    (h : ∃ inv : {p : SphereS2 × ClosedD2 | f₁ p.1 = g p.2} → {p : SphereS2 × ClosedD2 | f₁ p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D orient (c₁ (inv p).1.1) gMap 0 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D orient (c₁ p.1.1) gMap 0 p.1.2.1))) ∧
      (∀ p, ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γS ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
        γS ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        (∀ t, γS t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f₁ (γS (swarmV5FinalBdyParam z))
          else g (closedD2SegPath p.1.2 (inv p).1.2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) bodyObs ∧ HasControlDiameter r η_fill (Set.range D))) :
    ∃ inv : {p : SphereS2 × ClosedD2 | f₂ p.1 = g p.2} → {p : SphereS2 × ClosedD2 | f₂ p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D orient (c₂ (inv p).1.1) gMap 0 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D orient (c₂ p.1.1) gMap 0 p.1.2.1))) ∧
      (∀ p, ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γS ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
        γS ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        (∀ t, γS t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f₂ (γS (swarmV5FinalBdyParam z))
          else g (closedD2SegPath p.1.2 (inv p).1.2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) bodyObs ∧ HasControlDiameter r η_fill (Set.range D)) := by
  subst hf
  have hcf : c₁ = c₂ := funext hc
  subst hcf
  exact h

omit [SecondCountableTopology M] in
private lemma transport_fill_sym_eq
    {κ : Type*} (orient : SmoothOrientation4D M) (η_fill : ControlRadius) (bodyObs : Set M)
    (k l : κ) {f₁ f₂ g₁ g₂ : C(SphereS2, M)}
    {c₁ c₂ d₁ d₂ : SphereS2 → Euc 2 → M}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (hc : ∀ u, c₁ u = c₂ u) (hd : ∀ u, d₁ u = d₂ u)
    (h : ∃ inv : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f₁ p.1 = g₁ p.2} →
        {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f₁ p.1 = g₁ p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D orient (c₁ (inv p).1.1) (d₁ (inv p).1.2) 0 0) =
        !(decide (0 < manifoldTransverseSign4D orient (c₁ p.1.1) (d₁ p.1.2) 0 0))) ∧
      (∀ p, ∃ (γ1 γ2 : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γ1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
        γ1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        γ2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.2 ∧
        γ2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.2 ∧
        (∀ t, γ1 t ≠ symHitPole) ∧ (∀ t, γ2 t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f₁ (γ1 (swarmV5FinalBdyParam z))
          else g₁ (γ2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) bodyObs ∧ HasControlDiameter r η_fill (Set.range D))) :
    ∃ inv : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f₂ p.1 = g₂ p.2} →
        {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f₂ p.1 = g₂ p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D orient (c₂ (inv p).1.1) (d₂ (inv p).1.2) 0 0) =
        !(decide (0 < manifoldTransverseSign4D orient (c₂ p.1.1) (d₂ p.1.2) 0 0))) ∧
      (∀ p, ∃ (γ1 γ2 : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γ1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
        γ1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        γ2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.2 ∧
        γ2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.2 ∧
        (∀ t, γ1 t ≠ symHitPole) ∧ (∀ t, γ2 t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f₂ (γ1 (swarmV5FinalBdyParam z))
          else g₂ (γ2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) bodyObs ∧ HasControlDiameter r η_fill (Set.range D)) := by
  subst hf; subst hg
  have hcf : c₁ = c₂ := funext hc
  have hdf : d₁ = d₂ := funext hd
  subst hcf; subst hdf
  exact h

/-- **UNCONDITIONAL NON-VACUITY (`swarmV5FinalM3_exists_base_m1_m2_repaired`)**:
For every `(η_fill, P, A)`, simultaneously inhabits `#66`'s frozen `(fb, pre, m2)` together with
`rep : SwarmV5FinalM2SymFillRepaired fb pre m2` — zero extra hypotheses! -/
theorem swarmV5FinalM3_exists_base_m1_m2_repaired
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    ∃ (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
      (m2 : SwarmV5FinalM2 fb pre), Nonempty (SwarmV5FinalM2SymFillRepaired fb pre m2) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  obtain ⟨fb, pre0, ⟨hEx⟩⟩ := swarmW09C_exists_finalBase_m1_extra η_fill P A
  obtain ⟨pre, _, hNP, hM_n, hW_n, hM_r⟩ := swarmV5FinalM2_reparam_MB_northPoleClear fb pre0
    hEx.M_int_avoid_neck0 hEx.W_avoid_neck0
    (fun k l hkl => (hEx.M_par_avoid_foreign_ribBox k l hkl).mono_right
      (Set.image_mono swarmV5FinalM2_symRibBoxes_subset_univBox))
  obtain ⟨ε69, hε69, hStab69⟩ := swarmW13_part2C_exists_epsMax_for_sym_transverse_and_fill fb pre
  obtain ⟨εA1, hεA1, hStabA1⟩ := swarmV5FinalM2_A1_exists_epsMax_stability fb pre
  let ε_both : fb.B.S3.S.κ → ℝ := fun k => min (ε69 k) (εA1 k)
  obtain ⟨st0⟩ := swarmV5FinalM2_exists_step0CleanW fb pre hW_n
  obtain ⟨st1⟩ := swarmV5FinalM2_exists_stage1Push fb pre st0 hM_n hW_n hM_r
    ε_both (fun k => lt_min (hε69 k).1 (hεA1 k).1)
  obtain ⟨st2⟩ := swarmV5FinalM2_exists_stage2W fb pre st1
  have out69 := hStab69 st1.ε_sym st1.hε_pos (fun k => (st1.hε_le_max k).trans (min_le_left _ _)) st1.symFam
  have outA1 := hStabA1 st1.ε_sym st1.hε_pos (fun k => (st1.hε_le_max k).trans (min_le_right _ _)) st1.symFam
  -- Single shared sphere thinning preserving `.sphere.core` identically for both `m2` and `rep`
  have hThin_ex : ∀ k : fb.B.S3.S.κ,
      ∃ S' : SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k)
          (st1.ε_sym k) (pre.ηM_sym k),
        S'.sphere.core = (st1.symFam.sph k).sphere.core ∧
        (∀ q w, ∃ w', S'.sphere.framing (q, w) = (st1.symFam.sph k).sphere.framing (q, w')) ∧
        Set.range S'.sphere.framing ⊆ Set.range (st1.symFam.sph k).sphere.framing ∧
        Disjoint (Set.range S'.sphere.framing)
          (⋃ l : fb.B.S3.S.κ, if l = k then (∅ : Set M) else Set.range (st2.W' l).core) := fun k => by
    let F : fb.B.S3.S.κ → Set M := fun l => if l = k then ∅ else Set.range (st2.W' l).core
    have hF_lf : LocallyFinite F := st2.hW'_lf.subset fun l => by
      dsimp only [F]; split_ifs
      · exact empty_subset _
      · exact (st2.W' l).range_core_subset
    have hZ_cl : IsClosed (⋃ l, F l) := hF_lf.isClosed_iUnion fun l => by
      dsimp only [F]; split_ifs
      · exact isClosed_empty
      · exact (isCompact_range (st2.W' l).core.continuous).isClosed
    have hZ_disj : Disjoint (Set.range (st1.symFam.sph k).sphere.core) (⋃ l, F l) := by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hmem
      obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hmem
      dsimp only [F] at hl; split_ifs at hl with hlk
      · exact hl
      · obtain ⟨x, hx⟩ := hl; exact hlk (st2.hW'_sym_clear l k x u hx.symm).1
    exact swarmV5FinalM2_thin_sym_avoid_closed (pre.hR_par k) (st1.hε_pos k)
      ((st1.hε_le k).trans (by norm_num)) (pre.hηM_pos k)
      (fun p hp => pre.hMA_col k p (by linarith))
      (fun p hp => pre.hMB_col k p (by linarith))
      (st1.symFam.sph k) hZ_cl hZ_disj
  choose sym' hsym_core hsym_fib hsym_sub hsym_disj using hThin_ex
  have hcoreAt_eq : ∀ k u, swarmV5SphereCoreAt (sym' k).sphere u =
      swarmV5SphereCoreAt (st1.symFam.sph k).sphere u :=
    fun k u => swarmW13_sphereCoreAt_eq_of_core_eq (hsym_core k) u
  have hdp_open : ∀ k (x y : ClosedD2), x ≠ y → (st2.W' k).core x = (st2.W' k).core y →
      (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2 := fun k x y hne hEq => by
    have hc := st2.hW'_self_central k x y hne hEq
    have hlt : fb.B.S3.bandStart k < 1 := (fb.B.S3.bandStart_lt_half k).trans (by norm_num)
    exact ⟨mem_ball_zero_iff.mpr (hc.1.trans hlt), mem_ball_zero_iff.mpr (hc.2.trans hlt)⟩
  let outA1' := outA1.ofCoreEq hsym_core
  let m2 : SwarmV5FinalM2 fb pre := {
    ε_sym := st1.ε_sym, hε_pos := st1.hε_pos, hε_le := st1.hε_le, hε_le_ηM := st1.hε_le_ηM
    sym := sym'
    sym_framing_sub_env := fun k => (hsym_sub k).trans (st1.symFam.framing_sub_env k)
    sym_avoid_bodyObs := fun k => (st1.symFam.framing_disj_bodyObs k).mono_left (hsym_sub k)
    sym_avoid_collar := fun k l => (st1.symFam.framing_disj_outerCollar k l).mono_left (hsym_sub k)
    sym_avoid_outer_meridian := fun k l b =>
      (st1.symFam.framing_disj_outer_rawMer k l b).mono_left (hsym_sub k)
    W' := st2.W', hW'_bij := st2.hW'_bij, hW'_band_eq := st2.hW'_band_eq
    hW'_band_core_clear := fun k x q hx hq _ hEq => st2.hW'_band_self_avoid k x hx ⟨q, hq, hEq.symm⟩
    hW'_dp_open := hdp_open
    hW'_finite_dp := fun k =>
      (swarmV5M2_collar_stability_self P.orient (st2.W' k) (st2.hW'_bij k)
        (fun x y hne hEq => let h := hdp_open k x y hne hEq; ⟨mem_ball_zero_iff.mp h.1, mem_ball_zero_iff.mp h.2⟩)
        (fun x y hne hEq => (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr
          (st2.hW'_transverse k k x y (fun h => hne (by cases h; rfl))))).1
    hW'_small := fun k =>
      (hasControlDiameter_mono_radius
        (chainControlRadius_le_self (stage4PieceRadius_A3 η_fill) (by omega))
        (st2.hW'_env_small_fine k)).mono Set.subset_union_left
    hW'_lf := st2.hW'_lf
    hW'_central_collar := st2.hW'_central_collar
    hW'_foreign_collar := st2.hW'_foreign_collar
    hW'_q_ev := st2.hW'_q_ev
    hW'_own_bodyPunc := st2.hW'_own_bodyPunc
    hW'_foreign_bodyPunc := st2.hW'_foreign_bodyPunc
    hW'_transverse := st2.hW'_transverse
    hW'_no_triple := st2.hW'_no_triple
    hW'_outer_meridian_disj := st2.hW'_outer_meridian_disj
    sym_hit_unique := fun k => ⟨pre.x_sym k, st2.hW'_sym_hit k,
      by rw [hcoreAt_eq]; exact st2.hW'_sym_tr k,
      fun u y hEq => by
        rw [hsym_core k] at hEq
        obtain ⟨_, hy, hu⟩ := st2.hW'_sym_clear k k y u hEq
        exact ⟨hu, hy⟩⟩
    sym_off_diag := fun k l hkl => (hsym_disj k).mono_right fun y hy =>
      Set.mem_iUnion.mpr ⟨l, by simp [Ne.symm hkl, hy]⟩
    cap_whitney_transverse := st2.cap_whitney_transverse
    hW'_env_small_fine := st2.hW'_env_small_fine
    hW'_band_self_avoid := st2.hW'_band_self_avoid
    hW'_bodyDisc_eq := st2.hW'_bodyDisc_eq
    cap_avoid_W'_dp := st2.cap_avoid_W'_dp
    W'_avoid_U_segs := st2.W'_avoid_U_segs
    W'_avoid_U_M_par_hits := st2.W'_avoid_U_M_par_hits
    sym_model_disj_own_caps := fun l q q' w w' hB hA hcap hEq => by
      obtain ⟨w₁, hw₁⟩ := hsym_fib l q w; obtain ⟨w₂, hw₂⟩ := hsym_fib l q' w'
      rw [hw₁, hw₂] at hEq; exact st1.symFam.model_disj_own_caps l q q' w₁ w₂ hB hA hcap hEq
    sym_transverse_U_caps := fun k l b u x => by
      rw [hcoreAt_eq]; exact out69.sym_transverse_U_caps k l b u x
    sym_transverse_sym := fun k l u v hne => by
      rw [hcoreAt_eq, hcoreAt_eq]; exact out69.sym_transverse_sym k l u v hne
    sym_pair_fill_U := fun k l b =>
      transport_fill_U_eq (r := r) P.orient η_fill fb.B.S3.pkg.bodyObstacle_v4
        (hsym_core k).symm (fun u => (hcoreAt_eq k u).symm) (out69.sym_pair_fill_U_reflect hNP k l b)
    sym_pair_fill_sym := fun k l =>
      transport_fill_sym_eq (r := r) P.orient η_fill fb.B.S3.pkg.bodyObstacle_v4 k l
        (hsym_core k).symm (hsym_core l).symm
        (fun u => (hcoreAt_eq k u).symm) (fun u => (hcoreAt_eq l u).symm)
        (out69.sym_pair_fill_sym_reflect hNP k l)
  }
  exact ⟨fb, pre, m2, ⟨{
    sym_pair_fill_U_repaired := outA1'.sym_pair_fill_U
    sym_pair_fill_sym_repaired := outA1'.sym_pair_fill_sym
  }⟩⟩

end UncondBridge

/-- **UNCONDITIONAL CLOSURE OF FRONTIER #2 (`swarmV5FinalM3_p1aWhitneyCompletionHyp_v5_canon`)**:
Proves literal `Poincare4DModern.Core.P1AWhitneyCompletionHyp_v5_canon` with **ZERO** hypotheses,
complete kernel proof, standard axioms `[propext, Classical.choice, Quot.sound]` only,
and **ZERO** edits to any frozen or tracked file! -/
theorem swarmV5FinalM3_p1aWhitneyCompletionHyp_v5_canon :
    P1AWhitneyCompletionHyp_v5_canon := by
  apply swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨fb, pre, m2, ⟨rep⟩⟩ := swarmV5FinalM3_exists_base_m1_m2_repaired η_fill P A
  obtain ⟨caps⟩ := swarmV5FinalM3_exists_of_repairedFill fb pre m2 rep
  exact ⟨m2.S3', fb.B.hcoreF, fun i => by change (fb.B.S3.S.G' i).core = _; rw [fb.B.hG_eq], ⟨caps⟩⟩

end Poincare4DModern.Core
