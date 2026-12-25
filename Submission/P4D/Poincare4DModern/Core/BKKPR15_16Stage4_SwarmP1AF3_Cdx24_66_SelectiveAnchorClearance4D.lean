import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_65_SelectiveExactLeaf4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private sub24_p_wCore_on_lower_bdry sub24_p_wCore_on_upper_bdry
  from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05D2_StepFParam4D

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {Z_slab : Set M} {C0 : Sub24Stage0CleanFamily η_fill Qv hLift oc S1 Z_slab}
  {B : S24CStepBRawCollars η_fill Qv hLift oc S1 Z_slab C0}
  {K_par : Set M}

theorem cdx24_exactGuard_sub_bodyAndNeckSlab
    (hLift : SwarmCliffordModelLiftEq_v5 Qv) :
    cdx24ExactClosedParGuardUnion Qv ⊆ extra05_bodyAndNeckSlabObs Qv :=
  Set.subset_union_right.trans
    (s24cBaseObs_subset_bodyAndNeckSlab Qv hLift
      (cdx24_exactClosedParGuardUnion_sub_narrow.trans (s24cNarrowParShellClUnion_sub_shell Qv)))

/-- Even after Step E.1 the whole Whitney boundary avoids the exact
closed guard. This follows from the unchanged actual raw boundary,
which lies in the body-clear filling. -/
theorem cdx24_innerWhitney_bdry_clear_exactGuard
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift oc S1 Z_slab C0 B K_par)
    (i : B.Idx) :
    Disjoint ((D.W i).wCore '' parabLensBdry2D) (cdx24ExactClosedParGuardUnion Qv) := by
  rw [Set.disjoint_left]
  rintro y ⟨p,hp,rfl⟩ hy
  have he : (D.W i).wCore p = B.f_raw i p := by
    rw [B.hf_raw_bdry i p hp]
    rcases hp.2 with hlo | hhi
    · rw [sub24_p_wCore_on_lower_bdry (D.W i) hp.1 hlo,
        D.hF_eq i (p 0) 0 (by linarith [hp.1,(D.W i).hrtop_pos])
          (by have h := (D.W i).hrtop_pos; rw [abs_zero]; linarith)]
      congr 1
      ext t; fin_cases t <;> simp [parabSheetF,hlo]
    · rw [sub24_p_wCore_on_upper_bdry (D.W i) hp.1 hhi,
        D.hG_eq i 0 (p 0) (by linarith [hp.1,(D.W i).hrtop_pos])
          (by have h := (D.W i).hrtop_pos; rw [abs_zero]; linarith)]
      congr 1
      ext t; fin_cases t <;> simp [parabSheetG,hhi]
  have hpL : p ∈ parabLens2D := by
    have hs : (p 0)^2 ≤ 1 := by rw [← sq_abs]; nlinarith [hp.1,abs_nonneg (p 0)]
    rcases hp.2 with hlo | hhi
    · exact ⟨hp.1,hlo.ge,by linarith⟩
    · exact ⟨hp.1,by linarith,hhi.le⟩
  exact Set.disjoint_left.mp (B.hf_raw_disj_bodyNeckSlab i)
    ⟨p,hpL,he.symm⟩ (cdx24_exactGuard_sub_bodyAndNeckSlab hLift hy)

/-- Every original interior hit of any base cap (including B) is off the
whole closed guard, even though the intervening Whitney core may meet it. -/
theorem cdx24_innerWhitney_hit_clear_exactGuard
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift oc S1 Z_slab C0 B K_par)
    (h : Sub24E2PHitIdx D) :
    (D.W h.1.1).wCore h.1.2.2.1 ∉ cdx24ExactClosedParGuardUnion Qv := by
  intro hy
  rcases h with ⟨⟨i,α,p,v⟩,hp,he⟩
  have hv := D.hM0_hit_inner i α p v hp he
  obtain ⟨l,z,hz,hzeq⟩ := Set.mem_iUnion.mp hy
  have hb := s24cParTorusShell_sub_carrier Qv hLift l
    ⟨z,(cdx24_modelExactClosedParGuard_sub_narrow hz).1,hzeq⟩
  exact Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc oc α l)
    ⟨(v,⟨0,mem_closedBall_self zero_le_one⟩),
      mem_ball_zero_iff.mpr (hv.trans (by norm_num : (1/2:ℝ) < 1)),he.symm⟩ hb

end
#print axioms cdx24_exactGuard_sub_bodyAndNeckSlab
#print axioms cdx24_innerWhitney_bdry_clear_exactGuard
#print axioms cdx24_innerWhitney_hit_clear_exactGuard
end Poincare4DModern.Core
