import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EuclideanContractionHits4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part6C_FinalM2A1Closure4D

/-! In the single Whitney-label case the repaired Whitney disk and the clean
contracted sphere can be chosen together at one contraction width. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η))}
  {fb : SwarmV5FinalBase η P A} (pre : SwarmV5FinalM1Pre fb)

theorem cdxAstra25_choose_clean_second_piping_input [Subsingleton fb.B.S3.S.κ]
    (extra : SwarmW09CFinalM1Extra fb pre)
    (clean : ∀ i j (x y : ClosedD2),
      cdxAstra25_precursorFrame pre i (x,⟨0,mem_closedBall_self zero_le_one⟩) =
      cdxAstra25_precursorFrame pre j (y,⟨0,mem_closedBall_self zero_le_one⟩) → i = j ∧ x = y) :
    ∃ m2 : SwarmV5FinalM2_A1 fb pre,
      (∀ l k b u v, (m2.sym l).sphere.core u ≠ swarmV5FinalUCore fb k b v) ∧
      Injective (fun i : fb.B.S3.S.κ × SphereS2 => (m2.sym i.1).sphere.core i.2) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨a,ha,stable⟩ := swarmW09C_finalM2_symStabilityHyp_A1 η P A fb pre
  obtain ⟨e,he,clear⟩ := cdxAstra25_clean_contraction_width pre clean
  obtain ⟨st0⟩ := swarmV5FinalM2_exists_step0CleanW fb pre extra.W_avoid_neck0
  obtain ⟨st1⟩ := swarmV5FinalM2_exists_stage1Push fb pre st0 extra.M_int_avoid_neck0
    extra.W_avoid_neck0 (fun k l ne => (ne (Subsingleton.elim k l)).elim)
    (fun k => min (a k) (e k)) (fun k => lt_min (ha k) (he k).1)
  obtain ⟨st2⟩ := swarmV5FinalM2_exists_stage2W fb pre st1
  obtain ⟨stab⟩ := stable st1.ε_sym st1.hε_pos st1.hε_le st1.hε_le_ηM
    (fun k => (st1.hε_le_max k).trans (min_le_left ..)) st1.symFam
  obtain ⟨mixed,spheres⟩ := clear st1.ε_sym st1.hε_pos
    (fun k => (st1.hε_le_max k).trans (min_le_right ..)) st1.symFam
  have hdp_open : ∀ k (x y : ClosedD2), x ≠ y → (st2.W' k).core x = (st2.W' k).core y →
      (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2 := fun k x y hne hEq => by
    have hc := st2.hW'_self_central k x y hne hEq
    have hlt : fb.B.S3.bandStart k < 1 := (fb.B.S3.bandStart_lt_half k).trans (by norm_num)
    exact ⟨mem_ball_zero_iff.mpr (hc.1.trans hlt), mem_ball_zero_iff.mpr (hc.2.trans hlt)⟩
  let m2 : SwarmV5FinalM2_A1 fb pre := {
    ε_sym := st1.ε_sym
    hε_pos := st1.hε_pos
    hε_le := st1.hε_le
    hε_le_ηM := st1.hε_le_ηM
    sym := st1.symFam.sph
    sym_framing_sub_env := st1.symFam.framing_sub_env
    sym_avoid_bodyObs := st1.symFam.framing_disj_bodyObs
    sym_avoid_collar := st1.symFam.framing_disj_outerCollar
    sym_avoid_outer_meridian := st1.symFam.framing_disj_outer_rawMer
    W' := st2.W'
    hW'_bij := st2.hW'_bij
    hW'_band_eq := st2.hW'_band_eq
    hW'_band_core_clear := fun k x q hx hq _ hEq =>
      st2.hW'_band_self_avoid k x hx ⟨q, hq, hEq.symm⟩
    hW'_dp_open := hdp_open
    hW'_finite_dp := fun k =>
      (swarmV5M2_collar_stability_self P.orient (st2.W' k) (st2.hW'_bij k)
        (fun x y hne hEq => let h := hdp_open k x y hne hEq; ⟨mem_ball_zero_iff.mp h.1, mem_ball_zero_iff.mp h.2⟩)
        (fun x y hne hEq => (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr
          (st2.hW'_transverse k k x y (fun h => hne (by cases h; rfl))))).1
    hW'_small := fun k =>
      (hasControlDiameter_mono_radius
        (chainControlRadius_le_self (stage4PieceRadius_A3 η) (by omega))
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
    sym_hit_unique := fun k => ⟨pre.x_sym k, st2.hW'_sym_hit k,st2.hW'_sym_tr k,fun u y h => by
      obtain ⟨_,hy,hu⟩ := st2.hW'_sym_clear k k y u h
      exact ⟨hu,hy⟩⟩
    sym_off_diag := fun k l ne => (ne (Subsingleton.elim k l)).elim
    cap_whitney_transverse := st2.cap_whitney_transverse
    hW'_env_small_fine := st2.hW'_env_small_fine
    hW'_band_self_avoid := st2.hW'_band_self_avoid
    hW'_bodyDisc_eq := st2.hW'_bodyDisc_eq
    cap_avoid_W'_dp := st2.cap_avoid_W'_dp
    W'_avoid_U_segs := st2.W'_avoid_U_segs
    W'_avoid_U_M_par_hits := st2.W'_avoid_U_M_par_hits
    sym_model_disj_own_caps := st1.symFam.model_disj_own_caps
    sym_transverse_U_caps := stab.sym_transverse_U_caps
    sym_transverse_sym := stab.sym_transverse_sym
    sym_pair_fill_U := stab.sym_pair_fill_U
    sym_pair_fill_sym := stab.sym_pair_fill_sym
  }

  refine ⟨m2,?_,?_⟩
  · intro l k b u v
    cases b
    · exact mixed l k false u v
    · exact mixed l k true u v
  · rintro ⟨k,q⟩ ⟨l,p⟩ hit
    exact spheres k l q p hit

#print axioms cdxAstra25_choose_clean_second_piping_input
end Poincare4DModern.Core
