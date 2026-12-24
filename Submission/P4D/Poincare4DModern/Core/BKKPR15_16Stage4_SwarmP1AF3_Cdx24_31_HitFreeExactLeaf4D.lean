import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_30_RawFamilyGuardPass1_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05B3_ClosePiece2_4D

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
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {Z_slab : Set M}
  {C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab}

/-- Precisely the nonvacuous inputs at which Step C is invoked: a genuine hit of
a clean parallel cap with an original base cap. -/
theorem cdx24_rawIdx_nonempty_iff_hit
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0) :
    Nonempty B.Idx ↔ ∃ (c : Sub24ParCapIdx S1) (α : Sub24BaseCapIdx Qv) (u v : ClosedD2),
      (C0.C_par c).disc.core u = (sub24_baseCap0 outCaps α).disc.core v := by
  constructor
  · rintro ⟨i⟩
    exact ⟨B.parIdx i, B.baseIdx i, B.uPos i, B.vPos i, B.hHitPos i⟩
  · rintro ⟨c, α, u, v, he⟩
    obtain ⟨i, _⟩ := B.hCoverHits α c u v he
    exact ⟨i⟩

theorem cdx24_stepC_fullShell_of_no_hits
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    (h : ∀ (c : Sub24ParCapIdx S1) (α : Sub24BaseCapIdx Qv) (u v : ClosedD2),
      (C0.C_par c).disc.core u ≠ (sub24_baseCap0 outCaps α).disc.core v) :
    Nonempty (S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B
      (s24cParTorusShellUnion Qv)) := by
  have hi : ∀ i : B.Idx, False := fun i =>
    h (B.parIdx i) (B.baseIdx i) (B.uPos i) (B.vPos i) (B.hHitPos i)
  exact ⟨{ f_core := B.f_raw
           hf_cont := B.hf_raw_cont
           hf_bdry := B.hf_raw_bdry
           hf_disj := fun i => (hi i).elim
           hf_shell := fun i => (hi i).elim }⟩

/-- Hit-free Step C implies literal full-shell separated caps, not the NoPar
bundle. No closed-local-face or UF hypothesis is needed in this case. -/
theorem cdx24_exact_separatedCaps_of_no_hits
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
        extra05E_crescentUnion Qv ∪ s24cAngZoneUnion Qv) S1)
    (hZsl_cl : IsClosed Z_slab)
    (hZsl_disj : Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv))
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    (h : ∀ (c : Sub24ParCapIdx S1) (α : Sub24BaseCapIdx Qv) (u v : ClosedD2),
      (C0.C_par c).disc.core u ≠ (sub24_baseCap0 outCaps α).disc.core v) :
    Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) := by
  obtain ⟨SC⟩ := cdx24_stepC_fullShell_of_no_hits B h
  obtain ⟨SD⟩ := s24c_stepD_finWhitney_sweep Qv hLift hFull outCaps S1 C0 B
    (s24cParTorusShellUnion_isClosed Qv hFull.cornerChart_lf) SC
  exact sub24_piece2_pushOffAndMove_uncond η_fill Qv hLift hFull outCaps probe hε hεA S1
    hClear Z_slab hZsl_cl hZsl_disj C0 B SD

end
#print axioms cdx24_rawIdx_nonempty_iff_hit
#print axioms cdx24_stepC_fullShell_of_no_hits
#print axioms cdx24_exact_separatedCaps_of_no_hits
end Poincare4DModern.Core
