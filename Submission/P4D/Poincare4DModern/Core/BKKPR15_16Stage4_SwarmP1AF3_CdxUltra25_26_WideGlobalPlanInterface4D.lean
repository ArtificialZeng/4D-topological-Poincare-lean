import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_25_SmallGlobalShellPlan4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_21_ChangedRegionFramingClear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_18_SeamSafeCaseAFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2C1_GluedNecksAndOuterShells4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual simultaneous wide Case-A shell charts with the original matched
ray/arm plan and all positive normal margins chosen before shell selection.
The closed high-band union captures every changed point and avoids the full
generic core/seam union. These are raw end charts for the neck construction. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
section Generic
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

def cdxUltra25_widePlanTEnd
    (Plan : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B)
    (p : S2BPuncIdx Sel) (sgn : Bool) : Euc4 → M :=
  let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  (S1.t t.1).torusMap t.2.1 ∘
    cdxUltra25_widePinchedA (Plan.τ_star p) (Plan.φ_star p) (Plan.s_star p)
      (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) sgn

set_option maxHeartbeats 2500000 in
structure CdxUltra25WideGlobalPlanGen
    (η_branch : ControlRadius)
    (Sel : Extra05EPunctureSelection G)
    (V : S2BParTorusVoronoiData η_tor Qv hLift S1)
    (ρ_B : Qv.Q.S.κ → ℝ) where
  old : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B
  tilt : ∀ p, |old.τ_star p| + (5/4 : ℝ)*old.ε_t1 p ≤ 1/16
  Z : Set M
  hZclosed : IsClosed Z
  hZclear : Disjoint Z (cdxUltra25_genericCoreSeamUnion G)
  band_sub : ∀ p,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    (S1.t t.1).torusMap t.2.1 '' Metric.cthickening (old.ε_s p) cdxUltra25_highBandTorus ⊆ Z
  changed : ∀ p s z, z ∈ swarmParTorusOpenDom →
    cdxUltra25_widePlanTEnd old p s z ≠ s2bPlanTEnd old p s z →
    cdxUltra25_widePlanTEnd old p s z ∈ Z
  regular : ∀ p s,
    let F := cdxUltra25_widePlanTEnd old p s
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F swarmParTorusOpenDom ∧
    (∀ z ∈ swarmParTorusOpenDom, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) ∧
    Set.InjOn F swarmParTorusOpenDom ∧
    Disjoint (F '' swarmParTorusOpenDom)
      (v6StepDKbB Qv ∪ (⋃ l, (S1.T l).stage.toThickened.thickening) ∪ cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
    HasControlDiameter r η (F '' swarmParTorusOpenDom) ∧
    HasControlDiameter r η_branch (F '' swarmParTorusOpenDom)
  shell_pw : ∀ p q : S2BPuncIdx Sel, p ≠ q → ∀ s t : Bool,
    Disjoint (cdxUltra25_widePlanTEnd old p s '' swarmFullThickTorus4D)
      (cdxUltra25_widePlanTEnd old q t '' swarmFullThickTorus4D)
  core_far : ∀ p s,
    Disjoint (Set.range (G.C (Sel.partner p.1 p.2).1).disc.core)
      (cdxUltra25_widePlanTEnd old p s '' (swarmFullThickTorus4D ∩
        {z : Euc4 | (old.r_H p / 2)^2 ≤ ‖torusThickInvTheta z - torusBaseE0‖^2 +
          ‖torusThickInvPhi z - torusBaseE0‖^2}))
  core_other : ∀ p s x, x ≠ (Sel.partner p.1 p.2).1 →
    Disjoint (cdxUltra25_widePlanTEnd old p s '' swarmFullThickTorus4D)
      (Set.range (G.C x).disc.core)

end Generic

section Canonical
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}


abbrev CdxUltra25WideGlobalPlan
    (Sel : Extra05EPunctureSelection G)
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
    (ρ_B : Qv.Q.S.κ → ℝ) :=
  CdxUltra25WideGlobalPlanGen (SwarmV5.swarmGuidePieceRadius η_fill) Sel V ρ_B

end Canonical
end Poincare4DModern.Core
