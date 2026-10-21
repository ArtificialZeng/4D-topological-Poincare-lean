import NativeNegativeDualChartCheckpoint

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeRelativeCriticalSwap.NativeNegativeDualStrip
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeFlow NativeBoundaryFlow RegularLevelSmoothTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

open NativeNegativeDualTargets NativeNegativeDualCharts

open NativeNegativeDualChartCheckpoint NativeNegativeDualCoordinates

variable (hM : MorseStrip fiveModel g a b) (D : GradientLikeStrip fiveModel g a b crit)

theorem rate_neg_neg (x : CappedCylinder (U:Set P)) :
    dfV fiveModel (fun z=>-g z) (fun z=>-D.V z) x=dfV fiveModel g D.V x := by
  have hn : mfderiv fiveModel 𝓘(ℝ,ℝ) (fun z=>-g z) x= -mfderiv fiveModel 𝓘(ℝ,ℝ) g x := mfderiv_neg
  unfold dfV
  rw [hn]
  simp only [ContinuousLinearMap.neg_apply,map_neg,neg_neg]
  rfl

theorem chart_model_neg (p : CappedCylinder (U:Set P)) (hp : p∈crit) (y : Fin 5→ℝ)
    (hy : morseNorm 5 y<D.rm p hp) :
    mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (chartFamily hM D p hp).χ.symm ((chartFamily hM D p hp).χ y)
      (-D.V ((chartFamily hM D p hp).χ y))=
      ModelField.modelField (5-(D.chart p hp).k) (D.chart p hp).r₀ y := by
  let d := D.chart p hp
  let x := d.χ (coordinateEquiv y)
  have hCy : morseNorm 5 (coordinateEquiv y)<D.rm p hp := by
    simpa only [coordinateEquiv_apply,morseNorm_reverse] using hy
  have hx : x∈d.χ '' Metric.ball 0 d.R' :=
    ⟨coordinateEquiv y,d.mem_ball_of_le (hCy.le.trans (D.hrm p hp).2),rfl⟩
  have hc : HasMFDerivAt 𝓘(ℝ,Fin 5→ℝ) 𝓘(ℝ,Fin 5→ℝ) coordinateEquiv.symm (d.χ.symm x)
      coordinateEquiv.symm.toContinuousLinearMap := hasMFDerivAt_iff_hasFDerivAt.mpr coordinateEquiv.symm.hasFDerivAt
  have hchain := congrArg (fun L=>L (-D.V x))
    (mfderiv_comp x hc.mdifferentiableAt (d.mdifferentiableAt_symm hx))
  rw [hc.mfderiv] at hchain
  change mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (coordinateEquiv.symm ∘ d.χ.symm) x (-D.V x)=_
  calc
    _=coordinateEquiv (mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) d.χ.symm x (-D.V x)) := hchain
    _= -coordinateEquiv (mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) d.χ.symm (d.χ (coordinateEquiv y))
      (D.V (d.χ (coordinateEquiv y)))) := by rw [map_neg,map_neg]
    _= -coordinateEquiv (ModelField.modelField d.k d.r₀ (coordinateEquiv y)) := by rw [D.model p hp _ hCy]
    _=ModelField.modelField (5-d.k) d.r₀ y := by
      simpa only [map_neg] using modelField_reverse d.hk d.r₀ y

/-- Real reversed gradient strip, with exactly the old numerical radii and
carriers, on the SAME capped W. -/
def reversedStrip : GradientLikeStrip fiveModel (fun x=>-g x) (-b) (-a) crit where
  V := fun x=>-D.V x
  smooth := D.smooth.neg_section
  compact := by
    change IsCompact (tsupport (-D.V))
    rw [tsupport_neg]
    exact D.compact
  rate := by
    intro x
    change -1≤dfV fiveModel (fun x=>-g x) (fun x=>-D.V x) x ∧ dfV fiveModel (fun x=>-g x) (fun x=>-D.V x) x≤0
    rw [rate_neg_neg D x]
    exact D.rate x
  chart := chartFamily hM D
  disjoint := by
    intro p hp q hq hpq
    change Disjoint ((chartFamily hM D p hp).χ '' Metric.ball 0 (D.chart p hp).R')
      ((chartFamily hM D q hq).χ '' Metric.ball 0 (D.chart q hq).R')
    rw [show (chartFamily hM D p hp).χ '' Metric.ball 0 (D.chart p hp).R'=
      (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' from negatedChart_image_ball _ _ _,
      show (chartFamily hM D q hq).χ '' Metric.ball 0 (D.chart q hq).R'=
      (D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R' from negatedChart_image_ball _ _ _]
    exact D.disjoint p hp q hq hpq
  inStrip := by
    intro p hp x hx
    change x∈(chartFamily hM D p hp).χ '' Metric.ball 0 (D.chart p hp).R' at hx
    rw [show (chartFamily hM D p hp).χ '' Metric.ball 0 (D.chart p hp).R'=
      (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' from negatedChart_image_ball _ _ _] at hx
    exact Poincare4D.NativeNegativeDualReference.NegDual.neg_mem_Ioo_iff.mpr (D.inStrip p hp hx)
  unit := by
    intro x hx hballs
    change dfV fiveModel (fun z=>-g z) (fun z=>-D.V z) x= -1
    rw [rate_neg_neg D x]
    apply D.unit x (Poincare4D.NativeNegativeDualReference.NegDual.neg_mem_Icc_iff.mp hx)
    intro p hp hold
    apply hballs p hp
    change x∈(chartFamily hM D p hp).χ '' {y | morseNorm 5 y<(D.chart p hp).r₀}
    rw [show (chartFamily hM D p hp).χ '' {y | morseNorm 5 y<(D.chart p hp).r₀}=
      (D.chart p hp).χ '' {y | morseNorm 5 y<(D.chart p hp).r₀} from negatedChart_image_morse_lt _ _ _]
    exact hold
  neg := by
    intro x hx hxc
    change dfV fiveModel (fun z=>-g z) (fun z=>-D.V z) x<0
    rw [rate_neg_neg D x]
    exact D.neg x (Poincare4D.NativeNegativeDualReference.NegDual.neg_mem_Icc_iff.mp hx) hxc
  rm := D.rm
  hrm := D.hrm
  model := chart_model_neg hM D

end Poincare4D.NativeRelativeCriticalSwap.NativeNegativeDualStrip
