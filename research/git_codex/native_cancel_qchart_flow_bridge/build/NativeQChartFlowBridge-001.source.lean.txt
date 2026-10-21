import NativeQChartFlowBridgeTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.QChartFlowBridge
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Specialize the existing manifold chain rule to the SAME cancellation
field. This does not replace it by the old gradient field. -/
theorem qChartFlowCoordinateTarget_holds :
    qChartFlowCoordinateTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hp hq k Φ hΦ x s hball
  obtain ⟨z,hz,hzx⟩ := hball
  have hzb : z∈Metric.ball (0:Fin 5→ℝ) (D.chart q hq).R' :=
    mem_ball_of_morseNorm_lt
      ((k.norm_lt_rm_of_sq_lt_three_ε hq hz).trans (D.rm_lt_R' q hq))
  have hY :
      mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (D.chart q hq).χ.symm (Φ s x)
        (k.field (Φ s x)) = actualQVelocity k ((D.chart q hq).χ.symm (Φ s x)) := by
    rw [←hzx,(D.chart q hq).χ.left_inv ((D.chart q hq).hball hzb)]
    exact k.pullback_field_q_of_sq_lt hz
  have hsymm := ((D.chart q hq).mdifferentiableAt_symm ⟨z,hzb,hzx⟩).hasMFDerivAt
  have hcomp := HasMFDerivAt.comp s hsymm (hΦ x s)
  have hfd := hasMFDerivAt_iff_hasFDerivAt.mp hcomp
  rw [hasDerivAt_iff_hasFDerivAt]
  apply hfd.congr_fderiv
  apply ContinuousLinearMap.ext
  intro u
  change (mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (D.chart q hq).χ.symm (Φ s x))
    ((id u:ℝ) • k.field (Φ s x)) =
    (id u:ℝ) • actualQVelocity k ((D.chart q hq).χ.symm (Φ s x))
  rw [map_smul,hY]
  rfl

#print axioms qChartFlowCoordinateTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.QChartFlowBridge
