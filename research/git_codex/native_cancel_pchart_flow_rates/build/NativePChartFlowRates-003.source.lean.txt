import NativePChartFlowRatesTarget

/-! Actual same-S p-flow rates. The coordinate-chain-rule specialization follows
root's frozen q bridge (312630139cfbf80de895979019ccf86364ded5ec), using the
literal p pullback instead. The scalar derivative reuses the already proved
all-points radial-defect producer (6faf20e7278b78c169b91989adb19ff28c22a7f7).
No norm derivative at zero, angular-weight bound or exit claim is introduced. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.PChartFlowRates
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

variable {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  (k : NativeCancelFieldAssembly.Parameters D F hp hq)
  (Φ : Flow ℝ (CappedCylinder (U:Set P)))
  (hΦ : ∀z, IsMIntegralCurve (fun t=>Φ t z) k.field)
  (x : CappedCylinder (U:Set P)) (s : ℝ)
  (hball : Φ s x∈(D.chart p hp).χ '' {y | morseNorm 5 y^2<3*k.ε})

include hΦ hball in
/-- Differentiate the actual chart coordinates of an actual SAME-field curve.
The velocity is definitionally the literal existing p-pullback RHS. -/
theorem coordinate_rate :
    HasDerivAt (fun t=>(D.chart p hp).χ.symm (Φ t x))
      (actualPVelocity k ((D.chart p hp).χ.symm (Φ s x))) s := by
  obtain ⟨z,hz,hzx⟩ := hball
  have hzb : z∈Metric.ball (0:Fin 5→ℝ) (D.chart p hp).R' :=
    mem_ball_of_morseNorm_lt
      ((k.norm_lt_rm_of_sq_lt_three_ε hp hz).trans (D.rm_lt_R' p hp))
  have hY :
      mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (D.chart p hp).χ.symm (Φ s x)
        (k.field (Φ s x)) = actualPVelocity k ((D.chart p hp).χ.symm (Φ s x)) := by
    rw [←hzx,(D.chart p hp).χ.left_inv ((D.chart p hp).hball hzb)]
    exact k.pullback_field_p_of_sq_lt hz
  have hsymm := ((D.chart p hp).mdifferentiableAt_symm ⟨z,hzb,hzx⟩).hasMFDerivAt
  have hcomp := HasMFDerivAt.comp s hsymm (hΦ x s)
  have hfd := hasMFDerivAt_iff_hasFDerivAt.mp hcomp
  rw [hasDerivAt_iff_hasFDerivAt]
  apply hfd.congr_fderiv
  apply ContinuousLinearMap.ext
  intro u
  change (mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (D.chart p hp).χ.symm (Φ s x))
    ((id u:ℝ) • k.field (Φ s x)) =
    (id u:ℝ) • actualPVelocity k ((D.chart p hp).χ.symm (Φ s x))
  rw [map_smul,hY]
  rfl

include hΦ hball in
/-- Actual nonnormalized radial-defect derivative for any fixed e. No
unit-axis, nonzero or norm-derivative hypothesis is necessary. -/
theorem radialDefect_rate (e : Fin 5→ℝ) :
    HasDerivAt (fun t=>NativePChartRadialDefect.radialDefect e ((D.chart p hp).χ.symm (Φ t x)))
      (NativePChartRadialDefect.radialDefectRate e ((D.chart p hp).χ.symm (Φ s x))
        (actualPVelocity k ((D.chart p hp).χ.symm (Φ s x)))) s :=
  NativePChartRadialDefect.hasDerivAt_radialDefect e (coordinate_rate k Φ hΦ x s hball)

include hΦ hball in
/-- Explicit actual-curve origin case: the defect rate is zero there,
without asserting differentiability of the bare norm at zero. -/
theorem radialDefect_rate_at_zero (e : Fin 5→ℝ)
    (h0 : (D.chart p hp).χ.symm (Φ s x)=0) :
    HasDerivAt (fun t=>NativePChartRadialDefect.radialDefect e ((D.chart p hp).χ.symm (Φ t x))) 0 s := by
  simpa only [h0,NativePChartRadialDefect.radialDefectRate_zero] using
    radialDefect_rate k Φ hΦ x s hball e

/-- Exact original-W/raw-canonical consumer, with the same actual e1 and S. -/
theorem pChartFlowRatesTarget_holds :
    pChartFlowRatesTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hp hq hg ε hε hchart hlt C Φ
  dsimp only
  intro hΦ x s hball
  let k := NativeCancelOutsideTargets.canonicalFieldParameters D F hp hq hg hε hchart hlt C
  have hc := coordinate_rate k Φ hΦ x s hball
  exact ⟨hc,NativePChartRadialDefect.hasDerivAt_radialDefect k.e₁ hc⟩

#print axioms pChartFlowRatesTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.PChartFlowRates
