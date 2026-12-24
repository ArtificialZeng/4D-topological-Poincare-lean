import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellWideGlobalGNInterface4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellCaseALongitudeCollar4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The actual global glued wide shell retains the old framed longitude
attachment exactly. Child-A entry formulas may be reused without a
transport across merely homotopic boundaries. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep η_tor η_branch : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}

variable {η_arm : ControlRadius}
  (W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B)
  (GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W)

/-- Exact relative equality at the entire longitude attaching region,
after the actual neck construction and arbitrary allowed normal thinning. -/
theorem cdxUltra25_wideGlued_basisA_old_eq
    (p : S2BPuncIdx Sel)
    (hCaseA : (Sel.partner p.1 p.2).1.2.1.isRight = false)
    {ρ' : ℝ} (hρ0 : 0 < ρ') (hρmax : ρ' ≤ GN.ρ_cap p)
    (q : attachingRegion) :
    (GN.glued p).torusMap ρ' (torusBasisAMap q) =
      s2bPlanTEnd W.old p (GN.glued p).sgnV1 (torusBasisAMap q) := by
  rw [(GN.glued p).hbasisA_eq hρ0 (hρmax.trans (GN.hρcap_le_max p))]
  unfold cdxUltra25_widePlanTEnd s2bPlanTEnd
  simp only [Function.comp_apply,hCaseA]
  rw [cdxUltra25_widePinchedA_basisA_eq (W.old.hp_params p) (GN.glued p).sgnV1 q]

#print axioms cdxUltra25_wideGlued_basisA_old_eq
end Poincare4DModern.Core
