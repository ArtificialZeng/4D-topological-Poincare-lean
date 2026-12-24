import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_18_SeamSafeCaseAFamily4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A further closed obstacle may be included in the wide shell plan as
soon as it is disjoint from the exposed compact Stage-1 torus. In particular
this is the precise additional guard needed for full closed local-fill
balls (rather than only the actual local-fill grope carriers). -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

theorem cdxUltra25_wideCaseA_clear_additional_guard
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    {Z : Set M} (hZ : IsClosed Z)
    (hDisj : Disjoint ((S1.t k).torusMap j '' cdxUltra25_exposedTorus) Z) :
    ∃ a : ℝ, 0 < a ∧
      ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ},
        S2BShellParams τ φ s ε_s ε_t0 ε_t1 → ∀ sgn : Bool,
        |τ| + (5/4 : ℝ)*ε_t1 ≤ 1/16 → ε_s < a →
        Disjoint (((S1.t k).torusMap j ∘ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn) ''
          swarmParTorusOpenDom) Z := by
  obtain ⟨a,ha,hBound⟩ := cdxUltra25_uniform_exterior_clear k j hZ hDisj
  refine ⟨a,ha,?_⟩
  intro τ φ s ε_s ε_t0 ε_t1 hp sgn ht hs
  rw [Set.disjoint_left]
  rintro _ ⟨z,hz,rfl⟩ hObs
  obtain ⟨δ,Φ,v,hδ,_,hv,hEq⟩ := cdxUltra25_widePinchedA_repr hp sgn ht hz
  let Θ : BoundaryS1 := ⟨rotAngle2D (cdxUltra25_wideBumpedAngle δ v) torusBaseE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D,norm_torusBaseE0])⟩
  have hQ := cdxUltra25_wideBumpedAngle_exterior hδ Φ.1 v
  have hClear := (hBound Θ Φ v ε_s hp.hεs0.le hs hQ.le hv.le).2
  apply hClear
  change (S1.t k).torusMap j (cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn z) ∈ Z at hObs
  rw [hEq] at hObs
  exact hObs

#print axioms cdxUltra25_wideCaseA_clear_additional_guard
end Poincare4DModern.Core
