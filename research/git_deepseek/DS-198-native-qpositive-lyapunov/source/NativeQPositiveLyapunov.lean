import NativeQPositiveLyapunovTarget

/-! DS198: actual same-canonical-field q positive-square Lyapunov derivative.

CP1 proves the literal `qPositiveRate` is strictly negative on the whole
actual q-ball: the actual DS197 strict coefficient inside the actual canonical
oriented tube, and the literal `-theta` definition outside it (`theta > 0` for
the actual chart radius).  CP2 feeds that sign into Codex's recovered original
same-field three-rate theorem; the derivative itself, including both axes and
the origin, is the already proved raw same-`k.field` coordinate derivative.
No desired rate, Good, Boundaryless, nonaxis, stay or escape certificate is
assumed.  This is a local Lyapunov sign/zero-set supplier; it does not prove
finite exit.
-/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveLyapunovTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts NativeCancelOutsideTargets NativeTransverseFieldTargets
open NativeQPositiveCoefficientTargets NativeQChartFlowODETargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hp : p ∈ ({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q ∈ ({p,q}:Finset (CappedCylinder (U:Set P)))}

/-- Exact DS198 target: the literal same-canonical-field positive-square rate
is strictly negative everywhere in the actual q-ball, and along any actual
same-`k.field` flow the literal positive-coordinate norm square has that exact
derivative, nonpositive, vanishing exactly when the positive part does. -/
theorem nativeQPositiveLyapunovTarget_proof [_instT2 : T2Space P] :
    nativeQPositiveLyapunovTarget (P := P) (U := U) (g := g) (a := a) (b := b) := by
  intro p q D F hp hq hg ε hε hchart hlt C
  dsimp only
  -- CP1: strict negativity of the literal rate on the whole actual q-ball.
  let k := canonicalFieldParameters D F hp hq hg hε hchart hlt C
  have hmiddle : k.middle = C.middleParameters hg hε hchart hlt := rfl
  have hrate_neg : ∀ y : Fin 5 → ℝ, morseNorm 5 y^2 < 3*ε → qPositiveRate k y < 0 := by
    intro y hy
    by_cases hmem : (D.chart q hq).χ y ∈ k.middle.orientedTube
    · -- Inside the actual oriented tube: the existing DS197 strict coefficient.
      have hneg := NativeQPositiveNegativeTargets.nativeQPositiveNegativeTarget_proof
        (P := P) (U := U) (g := g) (a := a) (b := b)
        D F hp hq hg hε hchart hlt C y hy (by rwa [hmiddle] at hmem)
      have hneg' : qPositiveCoefficient k.middle y < 0 := by rwa [hmiddle]
      simpa only [qPositiveRate, ite_eq_left hmem] using hneg'
    · -- Outside the tube the literal rate is `-theta`, and `theta > 0`.
      have htheta : 0 < ModelField.theta (D.chart q hq).r₀ y :=
        ModelField.theta_pos (D.chart q hq).hr₀ y
      have hval : qPositiveRate k y = -ModelField.theta (D.chart q hq).r₀ y := by
        simp only [qPositiveRate, ite_eq_right hmem,
          NativeCancelFieldAssembly.Parameters.rq]
      rw [hval]
      linarith
  constructor
  · exact hrate_neg
  · -- CP2: any actual same-field flow and actual local q-ball membership.
    intro Φ hΦ x s hball
    let Kfield := canonicalFieldParameters D F hp hq hg hε hchart hlt C
    let y : ℝ → Fin 5 → ℝ := fun t => (D.chart q hq).χ.symm (Φ t x)
    -- Codex's recovered original three-rate theorem gives the exact derivative.
    have hthree := NativeQChartFlowODERecovery.nativeQChartFlowODETarget_holds
      (P := P) (U := U) (g := g) (a := a) (b := b)
      D F hp hq hg hε hchart hlt C Φ hΦ x s hball
    have hpos : HasDerivAt (fun t => ‖posPart (D.chart q hq).hk (y t)‖^2)
        (2*qPositiveRate Kfield (y s)*‖posPart (D.chart q hq).hk (y s)‖^2) s :=
      hthree.2.1
    -- The actual local membership is the q-ball membership at the same time.
    have hy : morseNorm 5 (y s)^2 < 3*ε := by
      obtain ⟨z, hz, hzx⟩ := hball
      have hzb : z ∈ Metric.ball (0 : Fin 5 → ℝ) (D.chart q hq).R' :=
        mem_ball_of_morseNorm_lt
          ((Kfield.norm_lt_rm_of_sq_lt_three_ε hq hz).trans (D.rm_lt_R' q hq))
      have hyz : y s = z := by
        change (D.chart q hq).χ.symm (Φ s x) = z
        rw [← hzx, (D.chart q hq).χ.left_inv ((D.chart q hq).hball hzb)]
      rw [hyz]
      exact hz
    have hneg : qPositiveRate Kfield (y s) < 0 := hrate_neg (y s) hy
    refine ⟨hpos, ?_, ?_⟩
    · -- Exact rate nonpositive, with both axes and the origin retained.
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    · -- Exact zero set: the coefficient is nonzero, so the rate vanishes iff
      -- the positive coordinate itself does (both axes and origin included).
      constructor
      · intro hzero
        have hcne : 2*qPositiveRate Kfield (y s) ≠ 0 :=
          mul_ne_zero (by norm_num) (ne_of_lt hneg)
        have hv : ‖posPart (D.chart q hq).hk (y s)‖^2 = 0 :=
          (mul_eq_zero.mp hzero).resolve_left hcne
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv)
      · intro hzero
        rw [hzero]
        simp

end Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveLyapunovTargets
