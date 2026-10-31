import BoundaryIntegerDegreeTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualBoundaryIntegerDegreeBridge
open Set Function Metric Topology
open ActualIntegerFramingObstruction
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

theorem turnWindingNativeTarget_holds : turnWindingNativeTarget := by
  intro g
  have hl : ((↑) : ℝ → Turns) ∘ turnLift g=turnLoopPath g := by
    funext t
    exact turnLift_lifts g t
  have hw := AddCircle.windingNumber_eq_div (turnLoopPath g) (turnLift g) hl
  apply Int.cast_injective (α:=ℝ)
  exact (turnWinding_endpoint g).symm.trans ((div_one _).symm.trans hw.symm)

/-- Exact pointwise source AND target phase-coordinate convention. -/
theorem boundary_angle_eq_phaseTurns {r : ℝ} {f : ℂ → ℂ} (hr : 0<r)
    (hf : ContinuousOn f (closedBall 0 r)) (hb : ∀ z∈sphere 0 r,f z≠0) :
    ComplexBoundaryDegree.boundaryAngle hr hf hb=phaseTurns (boundaryLoop hr hf hb) := by
  apply ContinuousMap.ext
  intro θ
  rw [ComplexBoundaryDegree.boundaryAngle_apply]
  change FiniteOuterTorusTwist.phaseCoordinate.symm
    (FramingInvariant.phase (f (r • (FiniteOuterTorusTwist.phaseCoordinate θ:ℂ))) _) =
      circleParameter.symm (phase (boundaryLoop hr hf hb (circleParameter θ)))
  change circleParameter.symm (FramingInvariant.phase (f (r • (circleParameter θ:ℂ))) _) =
    circleParameter.symm (phase (boundaryLoop hr hf hb (circleParameter θ)))
  apply congrArg circleParameter.symm
  apply Subtype.ext
  rw [FramingInvariant.phase_coe]
  rfl

theorem mapped_base_loop (g : C(Turns,Turns)) :
    FramingInvariant.baseCircleLoop.map g.continuous=turnLoopPath g := by
  ext t
  change g (FramingInvariant.baseCircleLoop t)=g ((t:ℝ):Turns)
  rw [FramingInvariant.baseCircleLoop_apply]

theorem boundaryWindingIntegerTarget_holds : boundaryWindingIntegerTarget := by
  intro r f hr hf hb
  have ha := boundary_angle_eq_phaseTurns hr hf hb
  unfold ComplexBoundaryDegree.boundaryWinding
  rw [mapped_base_loop]
  exact (turnWindingNativeTarget_holds (ComplexBoundaryDegree.boundaryAngle hr hf hb)).symm.trans
    (congrArg turnWinding ha)

theorem normalIndexIntegerTarget_holds : normalIndexIntegerTarget := by
  intro r f hr hf hfinite hb hd hdet
  exact (CircleDegreeWinding.normalIndex_eq_boundaryWinding hr hf hfinite hb hd hdet).trans
    (boundaryWindingIntegerTarget_holds r f hr hf hb)

end Poincare4D.ActualBoundaryIntegerDegreeBridge
#print axioms Poincare4D.ActualBoundaryIntegerDegreeBridge.turnWindingNativeTarget_holds
#print axioms Poincare4D.ActualBoundaryIntegerDegreeBridge.boundaryWindingIntegerTarget_holds
#print axioms Poincare4D.ActualBoundaryIntegerDegreeBridge.normalIndexIntegerTarget_holds
