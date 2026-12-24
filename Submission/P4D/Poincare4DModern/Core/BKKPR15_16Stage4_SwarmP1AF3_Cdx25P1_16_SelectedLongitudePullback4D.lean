import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25Seal_01_ConcreteSub25Assembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_08C_CloseChildAPiece2_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_05A1_ChildACollarEntry4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_17_BumpedCaseAFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellCaseALongitudeCollar4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
The actual selected Case-A shell determines a longitude pullback, not
merely a range inclusion. Both angular corrections preserve the full
attaching region. The original plan's opposite-cap margin places that
pullback in the outer collar of the generic B cap, hence in the opposite
Round-1 cap by the literal collar equality.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep η_tor : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}

/-- Outer generic collar containment in the exact opposite cap. -/
theorem cdx25p1_opp_generic_outer_sub
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (q : StandardHandle)
    (hq : G.r_col (s2bOppBranch y) ≤ ‖(q.1 : Euc 2)‖) :
    (G.C (s2bOppBranch y)).disc.framing q ∈
      Set.range (r2bChildAMOppCap sep (r2bChildATargetLabel sep y) y.2.1.isRight).disc.framing := by
  have hhalf := ((G.hr_col (s2bOppBranch y)).1.trans hq)
  have heq := r2b_C_opp_collar_eq_Mcap_parSubCap sep G (s2bOppBranch y) q hq hhalf
  rcases y with ⟨k, ⟨j | j, h⟩⟩
  · simp only [s2bOppBranch, Sum.isRight, ↓reduceIte] at heq
    simp only [s2bOppBranch]
    rw [heq]
    exact (sep.M_B1 _).swarmParSubCap_range_subset _ _ _ _ ⟨q, rfl⟩
  · simp only [s2bOppBranch, Sum.isRight, Bool.false_eq_true, ↓reduceIte] at heq
    simp only [s2bOppBranch]
    rw [heq]
    exact (sep.M_A1 _).swarmParSubCap_range_subset _ _ _ _ ⟨q, rfl⟩

/-- Exact boundary-pullback datum for one selected pinched shell. The
stronger angular bounds are deliberately explicit: the global shell
structure currently records only the coarser admissibility bounds. -/
theorem cdx25p1_selected_pinched_longitude_pullback
    (Plan : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B)
    (p : S2BPuncIdx Sel)
    (hτ : |Plan.τ_star p| ≤ 1 / 32)
    (hs : |Plan.s_star p| ≤ 1 / 64)
    (sgn : Bool)
    (q : attachingRegion) :
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    let yopp := s2bBranchOfTor sep.hG_eq t (!y.2.1.isRight)
    let z := s2bShellPinched y.2.1.isRight (Plan.τ_star p) (Plan.φ_star p)
      (Plan.s_star p) (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) sgn (torusBasisAMap q)
    z ∈ (Plan.tr yopp).V_col ∧
    max (G.r_col yopp) (3 / 4) < ‖euc4FstCLM ((Plan.tr yopp).H_inv z)‖ ∧
    ‖euc4FstCLM ((Plan.tr yopp).H_inv z)‖ < 1 ∧
    ‖euc4SndCLM ((Plan.tr yopp).H_inv z)‖ < 7 / 8 := by
  dsimp only
  let y := (Sel.partner p.1 p.2).1
  let t := s2bParBranchTorusIdx y
  let yopp := s2bBranchOfTor sep.hG_eq t (!y.2.1.isRight)
  let θ := rotAngle2D (Plan.φ_star p) (-q.1.1.1)
  let w := childA_wIn (Plan.τ_star p) (Plan.s_star p) (Plan.ε_t1 p) sgn q.1.2.1
  let d := childA_t0 (Plan.ε_s p) (Plan.ε_t0 p) q.1.2.1
  have hp := Plan.hp_params p
  have hθ : ‖θ‖ = 1 := by
    dsimp [θ]
    rw [norm_rotAngle2D, norm_neg, mem_sphere_zero_iff_norm.mp q.2]
  have hw : ‖w‖ < 13 / 16 :=
    childA_wIn_norm_lt_13_16 hτ hs hp.hεt1_pos
      (by linarith [hp.hεt1_le, hp.hεs_le]) sgn (mem_closedBall_zero_iff.mp q.1.2.2)
  have hdabs := Real.abs_cos_le_one ((1 / 8 : ℝ) * q.1.2.1 1)
  have hdlo : 0 < d := by
    dsimp [d, childA_t0]
    have h := mul_le_mul_of_nonneg_left (abs_le.mp hdabs).1 hp.hεt0_pos.le
    linarith [hp.hεs0, hp.hεt0_le, hp.hεt1_le]
  have hdhi : d < Plan.δ_col_opp t y.2.1.isRight := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp hdabs).2 hp.hεt0_pos.le
    have hh : d ≤ Plan.ε_s p + Plan.ε_t0 p := by dsimp [d, childA_t0]; linarith
    exact hh.trans_lt (Plan.hShell_col_opp p)
  have hcol := (Plan.hδcol_opp t y.2.1.isRight).2.2 hθ (hw.le.trans (by norm_num)) hdlo hdhi
  rw [childA_shellPinched_at_basisA_eq_collarOutPt]
  have hv := norm_sub_norm_le (euc4SndCLM ((Plan.tr yopp).H_inv
    (s2bCollarOutPt (!y.2.1.isRight) θ w d))) w
  exact ⟨hcol.1, hcol.2.1, hcol.2.2.1, by linarith [hcol.2.2.2.2]⟩

/-- The selected wide and original bumped Case-A longitude maps both lie
in the mandatory Round-1 B cap. This is a statement on the actual mapped
attaching region, before gluing or independent of the neck width. -/
theorem cdx25p1_selected_bumped_longitude_sub_Mopp
    (Plan : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B)
    (p : S2BPuncIdx Sel)
    (hA : (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hτ : |Plan.τ_star p| ≤ 1 / 32)
    (hs : |Plan.s_star p| ≤ 1 / 64)
    (sgn : Bool) (q : attachingRegion) :
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    let T := (S1.t t.1).torusMap t.2.1
    let cap := r2bChildAMOppCap sep (r2bChildATargetLabel sep y) y.2.1.isRight
    T (cdxUltra25_bumpedPinchedA (Plan.τ_star p) (Plan.φ_star p) (Plan.s_star p)
      (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) sgn (torusBasisAMap q)) ∈ Set.range cap.disc.framing ∧
    T (cdxUltra25_widePinchedA (Plan.τ_star p) (Plan.φ_star p) (Plan.s_star p)
      (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) sgn (torusBasisAMap q)) ∈ Set.range cap.disc.framing := by
  dsimp only
  let y := (Sel.partner p.1 p.2).1
  let t := s2bParBranchTorusIdx y
  let yopp := s2bBranchOfTor sep.hG_eq t (!y.2.1.isRight)
  let z := s2bShellPinched y.2.1.isRight (Plan.τ_star p) (Plan.φ_star p)
    (Plan.s_star p) (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) sgn (torusBasisAMap q)
  have hcol := cdx25p1_selected_pinched_longitude_pullback Plan p hτ hs sgn q
  let w := (Plan.tr yopp).H_inv z
  let a : StandardHandle := (⟨euc4FstCLM w, mem_closedBall_zero_iff.mpr hcol.2.2.1.le⟩,
    ⟨euc4SndCLM w, mem_closedBall_zero_iff.mpr (hcol.2.2.2.le.trans (by norm_num))⟩)
  have ha : handleToEuc4 a = w := euc2ProdToEuc4_euc4ToEuc2Prod w
  have hya : yopp = s2bOppBranch y := by
    have hh := s2b_eq_branchOfTor_of_torusIdx (s2bParBranchTorusIdx_opp y)
    rw [s2bOppBranch_isRight] at hh
    exact hh.symm
  have hnorm : G.r_col (s2bOppBranch y) ≤ ‖(a.1 : Euc 2)‖ := by
    rw [← hya]
    exact (le_max_left _ _).trans hcol.2.1.le
  have hm := cdx25p1_opp_generic_outer_sub (G := G) y a hnorm
  rw [← hya, ← (G.C yopp).disc.extMap_eq a, ha] at hm
  have heq := (Plan.tr yopp).hCHinv z hcol.1
  rw [heq] at hm
  have ht : s2bParBranchTorusIdx yopp = t := s2bParBranchTorusIdx_branchOfTor _ _ _
  have hmem : (S1.t t.1).torusMap t.2.1 z ∈
      Set.range (r2bChildAMOppCap sep (r2bChildATargetLabel sep y) y.2.1.isRight).disc.framing := by
    change (S1.t (s2bParBranchTorusIdx yopp).1).torusMap (s2bParBranchTorusIdx yopp).2.1 z ∈
      Set.range (r2bChildAMOppCap sep (r2bChildATargetLabel sep y) y.2.1.isRight).disc.framing at hm
    rw [ht] at hm
    exact hm
  have hz : z = s2bShellPinched false (Plan.τ_star p) (Plan.φ_star p)
    (Plan.s_star p) (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) sgn (torusBasisAMap q) := by
    dsimp only [z, y]; rw [hA]
  rw [hz] at hmem
  have hb := cdxUltra25_bumpedPinchedA_basisA_eq (Plan.hp_params p) sgn q
  have hw := cdxUltra25_widePinchedA_basisA_eq (Plan.hp_params p) sgn q
  rw [hb, hw]
  exact ⟨hmem, hmem⟩

#print axioms cdx25p1_opp_generic_outer_sub
#print axioms cdx25p1_selected_pinched_longitude_pullback
#print axioms cdx25p1_selected_bumped_longitude_sub_Mopp
end Poincare4DModern.Core
