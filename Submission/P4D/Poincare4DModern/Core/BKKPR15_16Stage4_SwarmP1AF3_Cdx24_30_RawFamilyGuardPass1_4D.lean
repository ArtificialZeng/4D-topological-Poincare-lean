import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_29_NonemptyGuardPass1_4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- The actual first pass of Step C, with all local-fill balls and a nonempty
admissible parallel-shell guard preserved. No whole-Step-C oracle, chosen UF,
normal-face clearance or stronger Stage-1 handoff is required. -/
theorem cdx24_stepC_rawFamily_pass1_of_extra
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra K_par : Set M}
    (hClear : V0Stage1ClearV3 ε Z_extra S1)
    (kp : R2BKeptBaseProbe Qv hLift)
    (hKept_sub : kp.Z_kept ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hPar_sub : K_par ⊆ Z_extra)
    (hK_cl : IsClosed K_par)
    (hK_sub : K_par ⊆ s24cParTorusShellUnion Qv)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0) :
    ∃ f₁ : B.Idx → Euc 2 → M,
      (∀ i, ContinuousOn (f₁ i) parabLens2D) ∧
      (∀ i p, p ∈ parabLensBdry2D →
        f₁ i p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      (∀ i, Disjoint (f₁ i '' parabLens2D) (s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1)) ∧
      (∀ i p, p ∈ parabLens2D →
        dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f₁ i p)) <
          (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := by
  have hKept : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) kp.Z_kept :=
    fun l => (hClear.1.2.2.2.2.1 l).mono_right hKept_sub
  have hEach : ∀ i : B.Idx, ∃ f : Euc 2 → M,
      ContinuousOn f parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f '' parabLens2D) (s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1) ∧
      (∀ p ∈ parabLens2D, dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f p)) <
        (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill
          (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := by
    intro i
    have hth_sub : Metric.thickening (B.ρ_c i) parabLensBdry4D ⊆
        Metric.thickening (B.ρ_hi i) parabLensBdry4D :=
      Metric.thickening_mono (B.hρc_lt_hi i).le _
    exact cdx24_stepC_pass1_of_localData Qv hLift hFull S1 hK_cl hK_sub
      (fun l j _ => kp.hLoc_chart S1 hKept l j)
      (kp.hLoc_pw S1 hKept)
      (cdx24_hLoc_disj_baseObs_of_extra Qv hLift hCresc_sub hPar_sub S1 hClear.1)
      (B.hρc0 i) ((B.hρc_lt_hi i).trans (B.hρhi_lt i))
      ((B.hΦ_sm i).mono hth_sub) ((B.hΦ_inj i).mono hth_sub)
      (fun z hz => B.hΦ_bij i z (hth_sub hz))
      ((B.hCol_disj_stage1Obs i).mono_left (Set.image_mono hth_sub))
      (fun y hy => B.hCol_shell i y (Set.image_mono hth_sub hy))
      (B.hf_raw_cont i) (B.hf_raw_bdry i)
      ((B.hf_raw_disj_bodyNeckSlab i).mono_right
        (s24cBaseObs_subset_bodyAndNeckSlab Qv hLift hK_sub))
      (B.hf_raw_shell i)
  choose f hf₁ hf₂ hf₃ hf₄ using hEach
  exact ⟨f, hf₁, hf₂, hf₃, hf₄⟩

/-- A pre-Stage-1 admissible obstacle obtaining all the hypotheses of the first pass,
including coverage of every permitted punctured parallel torus. -/
theorem cdx24_exists_guard_for_rawFamily_pass1
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    ∃ (kp : R2BKeptBaseProbe Qv hLift) (Z : Set M),
      IsClosed Z ∧ Z ⊆ s24cParTorusShellUnion Qv ∧
      Cdx24PuncturedShellCover Qv hLift Z ∧
      IsClosed (Z ∪ kp.Z_kept) ∧
      (∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) (Z ∪ kp.Z_kept)) ∧
      (∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) (Z ∪ kp.Z_kept)) := by
  obtain ⟨kp⟩ := r2b_exists_keptBaseProbe Qv hLift
  obtain ⟨Z, hZcl, hZsub, hw, hc, hcover⟩ := cdx24_exists_admissible_punctured_shell Qv hLift hFull
  exact ⟨kp, Z, hZcl, hZsub, hcover, hZcl.union kp.hClosed,
    fun k => (hw k).union_right (kp.hDisj_whitney k),
    fun k => (hc k).union_right (kp.hDisj_collar k)⟩

end
#print axioms cdx24_stepC_rawFamily_pass1_of_extra
#print axioms cdx24_exists_guard_for_rawFamily_pass1
end Poincare4DModern.Core
